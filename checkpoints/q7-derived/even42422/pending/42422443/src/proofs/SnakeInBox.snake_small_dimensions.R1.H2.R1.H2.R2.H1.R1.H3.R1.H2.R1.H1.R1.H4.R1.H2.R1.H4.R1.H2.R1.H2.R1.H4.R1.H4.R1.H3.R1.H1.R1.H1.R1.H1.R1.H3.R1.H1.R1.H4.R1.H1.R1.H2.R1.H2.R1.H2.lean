import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s27457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (node (lf 368677) (lf 8486340035802906968104) (lf 368677) (lf 368677)) (node (lf 14295916691) (lf 135802974240838) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 7305649328194964455450) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 147336437276676) (lf 1008911878976176192) (lf 147336437276676) (lf 147336437276676)) (node (lf 1098981675319574692) (lf 1080962878292787246) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839366271999406669852) (lf 7305757404690416893960) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974935) (lf 999920069864292432) (lf 974935) (lf 974935))) (node (node (lf 120409073885339) (lf 8412580072309605793816) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311901) (lf 131956429357152) (lf 68723839311901) (lf 68723839311901)) (node (lf 1056865) (lf 8117414146134136815628) (lf 1056865) (lf 1056865)) (lf 115457138711701987074490430)) (node (node (lf 15235063971) (lf 9297996768450533867548) (lf 15235063971) (lf 15235063971)) (node (lf 15302557896) (lf 1071933684510515212) (lf 15302557896) (lf 15302557896)) (node (lf 1621353597059760168) (lf 1071934784022380558) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3195163))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 9150548923247225389096) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976631495) (lf 1112516666074136668) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363561) (lf 1071941381092147226) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13892968591) (lf 7822122132363240767512) (lf 13892968591) (lf 13892968591)) (node (lf 2023575) (lf 9150422829054728552500) (lf 2023575) (lf 2023575)) (node (lf 1135028616763703452) (lf 8560280116893024223240) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615723) (lf 8707863122861712195676) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 8265105198911463276568) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 1080990368768245846) (lf 139101174472885) (lf 139101174472885)) (node (lf 1053968771944571042) (lf 8707854071681992327180) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70927023808577)) (node (node (lf 95119098552453) (lf 1080987066340999196) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177416278150) (lf 1044913186862333966) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9150666052579048063144) (lf 10335420442) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 131404458745999) (lf 9297969755648862617644) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510256153) (lf 6936615357632695353352) (lf 6510256153) (lf 6510256153)) (node (lf 2056439) (lf 1153011673150914596) (lf 2056439) (lf 2056439))) (node (node (lf 5838725143) (lf 8264898033328603856920) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 1135017069743407162) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 8190993956846249820172) (lf 140202833862815) (lf 140202833862815)) (lf 70926889492573)) (node (node (lf 52228882915343) (lf 6346391615862070296604) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 135802974158899) (lf 4228341807) (lf 4228341807)) (node (lf 134706081112293) (lf 120955809267726) (lf 134706081112293) (lf 134706081112293)) (lf 141304224555201)) (node (node (lf 11745435815) (lf 1080958479172468766) (lf 11745435815) (lf 11745435815)) (node (lf 1925339) (lf 974928) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 108864268189756) (lf 1941613) (lf 1941613)) (lf 3522875))) (node (node (node (lf 9740061028098481635332) (lf 3416479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417827) (lf 9150539918246993887276) (lf 417827) (lf 417827)) (node (lf 14967087323) (lf 6051225685288554807304) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 1062958370958999622) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268885128) (lf 8264925054926368129048) (lf 10268885128) (lf 10268885128)) (node (lf 1548349) (lf 9150548936441364922432) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 6051225687487578062860) (lf 70925010329693) (lf 70925010329693)) (lf 141304224522429)) (node (node (lf 6509813785) (lf 900814493943431196) (lf 6509813785) (lf 6509813785)) (node (lf 532543) (lf 1112510063367127048) (lf 532543) (lf 532543)) (node (lf 131407277777123) (lf 9445471634152094990350) (lf 131407277777123) (lf 131407277777123)) (lf 3260681)) (node (node (lf 92919941079177) (lf 8412724190796216795166) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 1062947928685772826) (lf 14966972615) (lf 14966972615)) (node (lf 1135039063399416036) (lf 14898937936) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293515)))) (node (node (node (node (lf 155655) (lf 3293533) (lf 155655) (lf 155655)) (node (lf 7315234853) (lf 8265006128515753967656) (lf 7315234853) (lf 7315234853)) (node (lf 981902380739747986) (lf 1153030368271532102) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 131407411994799) (lf 9445471640749164757018) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10537246853) (lf 136352864755832) (lf 10537246853) (lf 10537246853)) (node (lf 1564857) (lf 9150422825756193669166) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 891787498379329544) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023639) (lf 1153042459476590672) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 9298023787849274884120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 138554572865660) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101313244) (lf 8560181039900245147660) (lf 15101313244) (lf 15101313244)) (lf 141304358887615)) (node (node (lf 55528894308389) (lf 8412580074508629049372) (lf 55528894308389) (lf 55528894308389)) (node (lf 15302557828) (lf 16577052686) (lf 15302557828) (lf 15302557828)) (node (lf 136904835916005) (lf 8781641049076476379150) (lf 136904835916005) (lf 136904835916005)) (lf 3211553))) (node (node (node (lf 729663413244969092) (lf 3309929) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 129754989961380) (lf 9371954888128416448552) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553951430) (lf 5239505895649074839560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753663541480) (lf 8781650062872800903194) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9530605704) (lf 6862900447727854010392) (lf 9530605704) (lf 9530605704)) (node (lf 3825639465) (lf 9298023803242437673012) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 8707863076682223829000) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 8781695135152958406748) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730829) (lf 9371909843336049639448) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 9150612004428334268512) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745951333) (lf 8707863078881247084556) (lf 64328745951333) (lf 64328745951333)) (lf 70926889394241)) (node (node (lf 125906229502117) (lf 9150620974244193681436) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 12013748250) (lf 13490512009) (lf 13490512009)) (node (lf 7315742819) (lf 129752707727386) (lf 7315742819) (lf 7315742819)) (lf 3244337))) (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (node (lf 130854635823246) (lf 9297996777246626889772) (lf 130854635823246) (lf 130854635823246)) (node (lf 1549291054145634328) (lf 9445372551661757775880) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056403) (lf 8707863092075386617892) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 900814493674995736) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 9150593969139103825978) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579599) (lf 9445372553860781031436) (lf 140202699579599) (lf 140202699579599)) (lf 68726792364093)) (node (node (lf 122608365592731) (lf 6641584557038233780252) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 9127223304) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 130851414065166) (lf 15638241445) (lf 15638241445)) (lf 141303419248833)) (node (node (lf 15503515811) (lf 7084360459103108497438) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 16577708126) (lf 1695823) (lf 1695823)) (node (lf 1639370194860933164) (lf 127555966140476) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3309885))) (node (node (node (lf 1188972293469052932) (lf 3441023) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1466531) (lf 9150548925446248644652) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 8117261021547782684680) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 8707854103567829532742) (lf 16712114405) (lf 16712114405))) (node (node (lf 12349284488) (lf 7896017195049270280216) (lf 12349284488) (lf 12349284488)) (node (lf 68723839311931) (lf 9150593972437638709312) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 8117261023746805940236) (lf 794719) (lf 794719)) (lf 139104127525053)) (node (node (lf 6510092317) (lf 1080958479038251036) (lf 6510092317) (lf 6510092317)) (node (lf 532537) (lf 1153057303420731400) (lf 532537) (lf 532537)) (node (lf 131407143526599) (lf 8781496933888400261134) (lf 131407143526599) (lf 131407143526599)) (lf 3195149)) (node (node (lf 128104447385737) (lf 7084324435803647606824) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972559) (lf 1112497970618089508) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399366828) (lf 17180917840) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (node (lf 3020201997) (lf 9371810772940340330536) (lf 3020201997) (lf 3020201997)) (node (lf 14832804051) (lf 127555362160720) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762366017742) (lf 8560181047596826542106) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1215997190170861574) (lf 1135030260728823904) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564851) (lf 131954818531374) (lf 1564851) (lf 1564851)) (node (lf 139103053766813) (lf 8707754990291166740488) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956283577) (lf 1153043558988234832) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 4093878299) (lf 131954818351128) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187757) (lf 1080987070099095636) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 990868890010124300) (lf 6913040483) (lf 6913040483)) (lf 9445881521099734106302)) (node (node (lf 88255274414894044026257412) (lf 9298023790048298139676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664488512300269574) (lf 846775145766289422) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404841) (lf 8707908115977032499214) (lf 132506789404841) (lf 132506789404841)) (lf 3326241))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1135039058768003112) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 8117197971152999383048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007667) (lf 891802891542118436) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 8264852997332330070040) (lf 1812127763) (lf 1812127763)) (node (lf 8120705081) (lf 9371900851529957670964) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 9445777875628221857800) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980598971) (lf 8781695136252470034526) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282651873420) (lf 9150593950447406153752) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 1144046261780856928) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604255219359170596) (lf 8781695091172493295628) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304359002337)) (node (node (lf 8412490009117514285188) (lf 9372080982320913285148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 647235) (lf 16577232932) (lf 647235) (lf 647235)) (node (lf 876643) (lf 108862657576996) (lf 876643) (lf 876643)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 4362444841) (lf 9150449846254446313516) (lf 4362444841) (lf 4362444841)) (node (lf 6376104027) (lf 108860778528776) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 8191246184813662093372) (lf 1728691) (lf 1728691))) (node (node (lf 14429642887) (lf 1080958478769815576) (lf 14429642887) (lf 14429642887)) (node (lf 8254873627) (lf 1008916280579457088) (lf 8254873627) (lf 8254873627)) (node (lf 8265145767599913156766) (lf 108861046964236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224768221)) (node (node (lf 999886538786652302) (lf 8412471988117571960860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 806229004821676040) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 8559982882616152113166) (lf 16443547813) (lf 16443547813)) (lf 9482770506746634698944)) (node (node (lf 2751782921) (lf 8264979101420431556638) (lf 2751782921) (lf 2751782921)) (node (lf 5436465167) (lf 16577822828) (lf 5436465167) (lf 5436465167)) (node (lf 132507057873125) (lf 13288210502) (lf 132507057873125) (lf 132507057873125)) (lf 3211591))) (node (node (node (lf 11342651529) (lf 837753102903230488) (lf 11342651529) (lf 11342651529)) (node (lf 11363716799950966136882) (lf 9298167914032467279916) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846119067) (lf 6936714436824497684488) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 8707863110767084290118) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673615379) (lf 7896044216647034552344) (lf 32437673615379) (lf 32437673615379)) (node (lf 33539064438813) (lf 1080990367291850816) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 9445426597056309575692) (lf 6510321745) (lf 6510321745)) (lf 9445872513899808129212)) (node (node (lf 1297089473536049180) (lf 6862999529118679597084) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1153027620231151800) (lf 98415686582284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266394278) (lf 8560181040999756775438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326221)) (node (node (lf 1044936279962468488) (lf 6862972514117985091624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 22549241934) (lf 135800692539428) (lf 22549241934) (lf 22549241934)) (node (lf 13503584176538450182222) (lf 130856648556636) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 8265096200508301541416) (lf 7315234829) (lf 7315234829)) (node (lf 5839151175) (lf 135805524607056) (lf 5839151175) (lf 5839151175)) (node (lf 9372026984762097385646) (lf 990876586591518746) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671480967) (lf 6198808653873847435288) (lf 10671480967) (lf 10671480967)) (node (lf 1564823) (lf 7084387492795500675124) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 1044909887320621064) (lf 139103053717661) (lf 139103053717661)) (node (lf 1121531563521933496) (lf 1071986461069115472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569883) (lf 1080980469002698776) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 1080987070233313366) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 1071933684510752780) (lf 15369789603) (lf 15369789603)) (lf 70927023841401)) (node (node (lf 99517413499043) (lf 1135017067730141212) (lf 99517413499043) (lf 99517413499043)) (node (lf 118210990497927) (lf 135799216144398) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 9445795893325266255886) (lf 136904835899593) (lf 136904835899593)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 909359) (lf 6862999537914772619308) (lf 909359) (lf 909359)) (node (lf 8120967255) (lf 8781280757807751200776) (lf 8120967255) (lf 8120967255)) (node (lf 2056437) (lf 8781541981979301953572) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 7084306412609045069848) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 8412580091001303466042) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 6936615359831718608908) (lf 123710025195735) (lf 123710025195735)) (lf 16846250171)) (node (node (lf 2080595991) (lf 1135039057694261272) (lf 2080595991) (lf 2080595991)) (node (lf 9298023808193998979228) (lf 1080990369707769956) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108474425509) (lf 90169483231246) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751857)) (node (node (lf 3154452519) (lf 6420241643651337650206) (lf 3154452519) (lf 3154452519)) (node (lf 1486246157188972610) (lf 16577429564) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 127554355527716) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 167130062766120) (lf 131954818514988) (lf 167130062766120) (lf 167130062766120)) (node (lf 6376087635) (lf 127552476479496) (lf 6376087635) (lf 6376087635)) (node (lf 8121131093) (lf 8781695117560772362300) (lf 8121131093) (lf 8121131093))) (node (node (lf 204823) (lf 6862972505321892069400) (lf 204823) (lf 204823)) (node (lf 1126004373065261234) (lf 1080980471687053376) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 127552744914956) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224719085)) (node (node (lf 2080612377) (lf 9297915703657241051164) (lf 2080612377) (lf 2080612377)) (node (lf 12819226783) (lf 846775145363636232) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 8117306060842591354894) (lf 61029942616135) (lf 61029942616135)) (lf 3383707)) (node (node (lf 57727112224777) (lf 1080969474288910366) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 1112497969947000858) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091621) (lf 129755660517446) (lf 139104396091621) (lf 139104396091621)) (lf 3342663))) (node (node (node (lf 1155211) (lf 131952939196460) (lf 1155211) (lf 1155211)) (node (lf 846777897163571364) (lf 9372062976718496792620) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718605909) (lf 8191093033839028895752) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443416757) (lf 8781695123058330501190) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426366930962) (lf 9150422813661565763608) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977629) (lf 1144046259633373248) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 8191093036038052151308) (lf 6510321745) (lf 6510321745)) (lf 70927023726687)) (node (node (lf 303139) (lf 9297969746852769595420) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1112511163147206668) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 990869989521752078) (lf 66527500755045) (lf 66527500755045)) (lf 3260687)) (node (node (lf 1342130966160048162) (lf 1080962877890134056) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839167571) (lf 1044933530847346724) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090855) (lf 130856782774366) (lf 132507192090855) (lf 132507192090855)) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 499757) (lf 1080966176425066536) (lf 499757) (lf 499757)) (node (lf 14698602707) (lf 1112510067527876678) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735759) (lf 738675006653104154) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 147337511018500) (lf 131954281373760) (lf 147337511018500) (lf 147337511018500)) (node (lf 516119) (lf 7084387489496965791790) (lf 516119) (lf 516119)) (node (lf 12839492374438441861148) (lf 8117414143935113560072) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2040055) (lf 1044956066809086032) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 8486367048604578218008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 1117015866312949856) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838161) (lf 891789697402585100) (lf 8657838161) (lf 8657838161)) (lf 141304358985967)) (node (node (lf 15235080355) (lf 900825489059872796) (lf 15235080355) (lf 15235080355)) (node (lf 14228717700) (lf 1071933685114978316) (lf 14228717700) (lf 14228717700)) (node (lf 1621361843598311464) (lf 1152999578523009038) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3244315))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 1080987067146305576) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631447) (lf 1112516666208354398) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419347177) (lf 1153006175592775706) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842271574514024582) (lf 8264843990133075312664) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9076653869361316282518) (lf 9297996781644673400884) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 8781641045777941495816) (lf 1826911) (lf 1826911)) (node (lf 8389615707) (lf 8781650099156684619868) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 1080981568514342936) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 1117024663345496150) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 8781641047976964751372) (lf 1876069) (lf 1876069)) (lf 70927023611969)) (node (node (lf 125905692598437) (lf 8486529180390187106332) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789254) (lf 1112516660839645198) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052578913616040) (lf 120956614574106) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (node (lf 104465350049934) (lf 7084387488397454164012) (lf 104465350049934) (lf 104465350049934)) (node (lf 8120868889) (lf 639585919246123016) (lf 8120868889) (lf 8120868889)) (node (lf 2023651) (lf 8191345250811324891172) (lf 2023651) (lf 2023651))) (node (node (lf 10268893331) (lf 1080956279746527256) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 8265105217603160948794) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 8559928838321111941132) (lf 140202699612375) (lf 140202699612375)) (lf 70926889492541)) (node (node (lf 87421577519247) (lf 7084261378811794538524) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 630578718045208584) (lf 4228341791) (lf 4228341791)) (node (lf 15906709733) (lf 122055320911886) (lf 15906709733) (lf 15906709733)) (lf 141303956250849)) (node (node (lf 11342766215) (lf 9371720695450234617886) (lf 11342766215) (lf 11342766215)) (node (lf 1794187) (lf 2023504) (lf 1794187) (lf 1794187)) (node (lf 68726792478821) (lf 12617121852) (lf 68726792478821) (lf 68726792478821)) (lf 3178813))) (node (node (node (lf 1188963496369373188) (lf 3359103) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 417811) (lf 9371900847131911159852) (lf 417811) (lf 417811)) (node (lf 14832853203) (lf 6936669400828223897608) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 1153030364848586822) (lf 7852564533) (lf 7852564533))) (node (node (lf 12349284502) (lf 9150368770466037219352) (lf 12349284502) (lf 12349284502)) (node (lf 35738222026805) (lf 9298122889031309770816) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 6936669403027247153164) (lf 6510338141) (lf 6510338141)) (lf 139104664527069)) (node (node (lf 6510092319) (lf 7822194192156302082076) (lf 6510092319) (lf 6510092319)) (node (lf 532541) (lf 1112511162878771208) (lf 532541) (lf 532541)) (node (lf 128108608643271) (lf 7305757407988951777294) (lf 128108608643271) (lf 128108608643271)) (lf 3293449)) (node (node (lf 128104447402149) (lf 8486511167091189219358) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 846775147242684452) (lf 16040714439) (lf 16040714439)) (node (lf 1080994218402152620) (lf 15570108496) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342667)))) (node (node (node (node (lf 286727) (lf 3162463) (lf 286727) (lf 286727)) (node (lf 7315365933) (lf 8412580081105698816040) (lf 7315365933) (lf 7315365933)) (node (lf 1744981) (lf 122057803939920) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 8560136011600552755226) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11611119757) (lf 131956428857440) (lf 11611119757) (lf 11611119757)) (node (lf 1515687) (lf 8265006131814288850990) (lf 1515687) (lf 1515687)) (node (lf 123709890977949) (lf 8117459179931387346952) (lf 123709890977949) (lf 123709890977949)) (node (lf 2039929) (lf 1044957166320730192) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 9371810764144247308312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95507501207548606221221916) (lf 8265105231896812109908) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140752589668572) (lf 8707754992490189996044) (lf 140752589668572) (lf 140752589668572)) (lf 140204578824415)) (node (node (lf 88253503491431971867082756) (lf 8486367050803601473564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 806229005224329230) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 8560289127390813863950) (lf 128108608659657) (lf 128108608659657)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 129753983254668) (lf 1080989266169593896) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951382) (lf 76974940848136) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753663525096) (lf 8707908122574102265882) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1163404) (lf 7084261376612771282968) (lf 1163404) (lf 1163404)) (node (lf 3825639449) (lf 9371810779537410097204) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451415) (lf 9445732839631948070920) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114833147) (lf 9445777921807710224476) (lf 17114833147) (lf 17114833147))) (node (node (lf 103364630364300) (lf 8412724187497681911832) (lf 103364630364300) (lf 103364630364300)) (node (lf 139100905971885) (lf 1080990369439334496) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971941) (lf 8781650055176219508748) (lf 59930430971941) (lf 59930430971941)) (lf 70926620958785)) (node (node (lf 125906229436549) (lf 1117024659453181980) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 16577151002) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255283307) (lf 130852219371546) (lf 8255283307) (lf 8255283307)) (lf 3309873))) (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (node (lf 3154485289) (lf 8265006130714777223212) (lf 3154485289) (lf 3154485289)) (node (lf 12691900407449786155032) (lf 84671522357256) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056371) (lf 8781650068370359042084) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 7822194189957278826520) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 84671790792716) (lf 140202699579551) (lf 140202699579551)) (lf 114852675792889672658419772)) (node (node (lf 122606218043535) (lf 6862945485923151052828) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 12013600776) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 7305604285601620901902) (lf 16443613413) (lf 16443613413)) (lf 9482770506747171700960)) (node (node (lf 11745419399) (lf 8264952079822667284510) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 16577790056) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399517228) (lf 129754989428796) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3350935))) (node (node (node (lf 11342520455) (lf 3473791) (lf 11342520455) (lf 11342520455)) (node (lf 1466515) (lf 9371909854331165917228) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 8191047997842755108872) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 8781641079862801956934) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 1080962876816392216) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 9298167925027583557696) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329681) (lf 8559982881516640485388) (lf 70925010329681) (lf 70925010329681)) (lf 9445872513900345131228)) (node (node (lf 6510092313) (lf 9150359765465805717532) (lf 6510092313) (lf 6510092313)) (node (lf 1056833) (lf 16577036300) (lf 1056833) (lf 1056833)) (node (lf 131407143526567) (lf 891790796914212878) (lf 131407143526567) (lf 131407143526567)) (lf 3244301)) (node (node (lf 828755251310133384) (lf 900814494748737576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040714383) (lf 90165322604580) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 122060555403356) (lf 1957999) (lf 1957999)) (lf 3244369)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315234853) (lf 1008916278968844328) (lf 7315234853) (lf 7315234853)) (node (lf 16443482325) (lf 127551335628880) (lf 16443482325) (lf 16443482325)) (node (lf 9372026984762366017710) (lf 8707755000186771390490) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1216014782356905990) (lf 136355549110392) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466535) (lf 1080987067548958766) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 8781541966586139164680) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 1062977062656868432) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6241361947) (lf 1117002668952191000) (lf 6241361947) (lf 6241361947)) (node (lf 106115557187741) (lf 9150593983432754987092) (lf 106115557187741) (lf 106115557187741)) (node (lf 6778806307) (lf 999876089399083020) (lf 6778806307) (lf 6778806307)) (lf 9445881521099733975230)) (node (node (lf 88255274414894044227608580) (lf 954873082634993692) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736546106338197510) (lf 891811142040076302) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 8781695092272004923406) (lf 136905372803301) (lf 136905372803301)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 385063) (lf 9298275998224501112872) (lf 385063) (lf 385063)) (node (lf 6510272597) (lf 8190984947447971807240) (lf 6510272597) (lf 6510272597)) (node (lf 811091) (lf 8117459195324550135844) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 9150296712871999160344) (lf 5570256915) (lf 5570256915)) (node (lf 8120639529) (lf 1080981570393391156) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 8781713103371979554824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816747) (lf 8781713150650979549278) (lf 17114816747) (lf 17114816747))) (node (node (lf 990895282651873420) (lf 9298167903037351002136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697948) (lf 9298276029010826690656) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418583777316) (lf 9445777877827245113356) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141304359002305)) (node (node (lf 8412526037914533249156) (lf 6862945487022662680606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 12616958003) (lf 745551) (lf 745551)) (node (lf 1007723) (lf 11006509092) (lf 1007723) (lf 1007723)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474180087848) (lf 9298023798844391161900) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6241869907) (lf 9127460872) (lf 6241869907) (lf 6241869907)) (node (lf 9224480056518695862450) (lf 8560181066288524214332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 9150359763266782461976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 7896161332227578953792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 9395896332) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139105067180253)) (node (node (lf 999903581552459926) (lf 8486258964412544385052) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325103) (lf 806234502379896840) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 6936714440123032567822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 9482761497348356702400)) (node (node (lf 7046766631) (lf 8486340030305348829214) (lf 7046766631) (lf 7046766631)) (node (lf 6375989319) (lf 15972810803) (lf 6375989319) (lf 6375989319)) (node (lf 132507057873069) (lf 120959567364166) (lf 132507057873069) (lf 132507057873069)) (lf 3227975))) (node (node (node (lf 13490135177) (lf 1008889885857701912) (lf 13490135177) (lf 13490135177)) (node (lf 11363716797751741530148) (lf 9371954890327439704108) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 8781650087062056714310) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404224882845128286226) (lf 8264979098121896673304) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860077) (lf 9298194946625347829824) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 7305649320498383061004) (lf 8657838173) (lf 8657838173)) (lf 9335178535360133824700)) (node (node (lf 1297089473536049176) (lf 7084360458003596869660) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 140750441922748) (lf 135799081926668) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076843046387410583718) (lf 8707754993589701623822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162383)) (node (node (lf 1044936279962452104) (lf 8264925063722461151272) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184724396580942) (lf 1112510065246175268) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 140752253354076) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 9150539916047970631720) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376054855) (lf 130853897093200) (lf 6376054855) (lf 6376054855)) (node (lf 9372022478413690945710) (lf 999883785980477466) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11745222791) (lf 6346382606463792283672) (lf 11745222791) (lf 11745222791)) (node (lf 2023615) (lf 900822192135553076) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520916) (lf 1062924286098538504) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153058410315186360) (lf 1153051255569743952) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4093878285) (lf 9150539907251877609496) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021021) (lf 9150593984532266614870) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 1152998479011381260) (lf 15772475619) (lf 15772475619)) (lf 70927023841377)) (node (node (lf 125905692565667) (lf 9371900838335818137628) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044231) (lf 990890333842407438) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899561) (lf 90170288537626) (lf 136904835899561) (lf 136904835899561)) (lf 3162411))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 7449468943) (lf 7084360466799689891884) (lf 7449468943) (lf 7449468943)) (node (lf 6510272537) (lf 9445363544462503018504) (lf 6510272537) (lf 6510272537)) (node (lf 2007267) (lf 990882084149657636) (lf 2007267) (lf 2007267))) (node (node (lf 945853788618670227) (lf 900812294651707416) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416622745) (lf 1080969476167958586) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 7305550241306580729868) (lf 140202833862875) (lf 140202833862875)) (lf 16846119099)) (node (node (lf 2080595983) (lf 9298275989428408090648) (lf 2080595983) (lf 2080595983)) (node (lf 4362592303) (lf 1117024664285020260) (lf 4362592303) (lf 4362592303)) (node (lf 15906676963) (lf 103363622961166) (lf 15906676963) (lf 15906676963)) (lf 141304224751809)) (node (node (lf 6912548903) (lf 7084324430306089467934) (lf 6912548903) (lf 6912548903)) (node (lf 1794255) (lf 13289021510) (lf 1794255) (lf 1794255)) (node (lf 16040943843) (lf 129753378816036) (lf 16040943843) (lf 16040943843)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 167130062749736) (lf 7896161321232462676012) (lf 167130062749736) (lf 167130062749736)) (node (lf 6376087579) (lf 129751499767816) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 990900775847329862) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410057) (lf 7084333434206809341976) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150620029082) (lf 8265105220901695832128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297)) (lf 141304224719069)) (node (node (lf 4362330141) (lf 6641602571436743295004) (lf 4362330141) (lf 4362330141)) (node (lf 17114325167) (lf 1112497968739041288) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 8191093037137563779086) (lf 57731273252903) (lf 57731273252903)) (lf 3178761)) (node (node (lf 3825541129) (lf 7896161313535881281566) (lf 3825541129) (lf 3825541129)) (node (lf 6375989263) (lf 98416626106394) (lf 6375989263) (lf 6375989263)) (node (lf 132507057823917) (lf 130855172161606) (lf 132507057823917) (lf 132507057823917)) (lf 3162443))) (node (node (node (lf 1171595) (lf 1008908580441292858) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424759972) (lf 9372080991117006307372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718605853) (lf 8707601867903835865096) (lf 68725718605853) (lf 68725718605853)) (node (lf 991351) (lf 8781713137456840015942) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501148690) (lf 9297996766251510611992) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311925) (lf 1008923977697722454) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 8707601870102859120652) (lf 8657838173) (lf 8657838173)) (lf 115457138711704186634747998)) (node (node (lf 319523) (lf 7084387479601361141788) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1044912086343639052) (lf 680003) (lf 680003)) (node (lf 57731273498665) (lf 999877188910710798) (lf 57731273498665) (lf 57731273498665)) (lf 3293455)) (node (node (lf 1342130966965370924) (lf 7084387486198430908456) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6107619411) (lf 891816092325429308) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735787) (lf 129757942218856) (lf 140203907735787) (lf 140203907735787)) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3244381) (lf 286725) (lf 286725)) (node (lf 368653) (lf 7822284270745919422504) (lf 368653) (lf 368653)) (node (lf 14430134419) (lf 1112511167039520838) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 8117306067439661121562) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 147337511141389) (lf 1116998270033264704) (lf 147337511141389) (lf 147337511141389)) (node (lf 93696104730989123072213014) (lf 8264979110216524578862) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492372788973043740) (lf 8560136001704948105224) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089207) (lf 1062970465587003472) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 1080969473886257176) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 131956832010342) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490653) (lf 8117459182130410602508) (lf 141302345490653) (lf 141302345490653)) (lf 141304358985919)) (node (node (lf 1017911383462019235) (lf 7896071240443822080028) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15302459524) (lf 1112519959240359948) (lf 15302459524) (lf 15302459524)) (node (lf 1621361843598295080) (lf 8560280120191559106574) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3277083))) (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (node (lf 130304812884109) (lf 9150593959243499175976) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 1112518865902731368) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990184) (lf 8560280126788628873242) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9597722761) (lf 1080949682676662296) (lf 9597722761) (lf 9597722761)) (node (lf 1515577) (lf 7896071253637961613364) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 9445723832432693313544) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 9445732885811436437596) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 9150548914451132366872) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 1135039061855010902) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930430972003) (lf 9445723834631716569100) (lf 59930430972003) (lf 59930430972003)) (lf 70926889590881)) (node (node (lf 125905424130181) (lf 9150611967044938924060) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575865442438) (lf 1062947927880466446) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 122056126218266) (lf 1925227) (lf 1925227)) (lf 3178801))) (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (node (lf 130854635823270) (lf 8264979109117012951084) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967193) (lf 8117206978352254140424) (lf 8120967193) (lf 8120967193)) (node (lf 2023635) (lf 8707854084876131860516) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 9150341748868272947224) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 9150548933142830039098) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 8707502790911056789516) (lf 122610245099679) (lf 122610245099679)) (lf 70926889361469)) (node (node (lf 105014032031887) (lf 8264852999531353325596) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 630578722608611336) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 127552879132686) (lf 130307766132901) (lf 130307766132901)) (lf 141303956250817)) (node (node (lf 15503532199) (lf 1080959578684112926) (lf 15503532199) (lf 15503532199)) (node (lf 1925259) (lf 14764703795) (lf 1925259) (lf 1925259)) (node (lf 68726792478765) (lf 120958896275516) (lf 68726792478765) (lf 68726792478765)) (lf 3195197))) (node (node (node (lf 1188972292462395396) (lf 3383707) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482931) (lf 8265105209906579554348) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 7305604282303086018568) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 8191345269503022563398) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338640520) (lf 6862999526919656341528) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026797) (lf 8486511185782886891584) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338129) (lf 7305604284502109274124) (lf 6510338129) (lf 6510338129)) (lf 139104664527037)) (node (node (lf 4362313753) (lf 7895981168451274506268) (lf 4362313753) (lf 4362313753)) (node (lf 8657575997) (lf 1044933528968298504) (lf 8657575997) (lf 8657575997)) (node (lf 131407277777095) (lf 8117414147233648443406) (lf 131407277777095) (lf 131407277777095)) (lf 3326217)) (node (node (lf 101716168319113) (lf 1080987066475216926) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 1112492473059868708) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399415980) (lf 15838576720) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3457359)))) (node (node (node (node (lf 548871) (lf 3211615) (lf 548871) (lf 548871)) (node (lf 7315234829) (lf 1080969474959999016) (lf 7315234829) (lf 7315234829)) (node (lf 6241820755) (lf 135804584968272) (lf 6241820755) (lf 6241820755)) (node (lf 140203773452463) (lf 891797393983979546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774704907278172292) (lf 131956428505155) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515671) (lf 8412580084404233699374) (lf 1515671) (lf 1515671)) (node (lf 139103053766869) (lf 8191246156226359771144) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034793) (lf 1062971565098647632) (lf 8658034793) (lf 8658034793))) (node (node (lf 1286173) (lf 963880281621315608) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919622172) (lf 1080981572540874836) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 17181712606) (lf 8781541968785162420236) (lf 17181712606) (lf 17181712606)) (lf 140203773386943)) (node (node (lf 88255274414894044227608610) (lf 1080969474154692636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687948871) (lf 806234502782550030) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659625) (lf 8707863079980758712334) (lf 128108608659625) (lf 128108608659625)) (lf 3277089))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 129754989961356) (lf 1080990365681238056) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108003719927611542) (lf 6051162634893771505672) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958563) (lf 7305757420083579682852) (lf 958563) (lf 958563))) (node (node (lf 1163400) (lf 7822131139562495524888) (lf 1163400) (lf 1163400)) (node (lf 8120639541) (lf 131954818580532) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451359) (lf 8707908112678497615880) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980599019) (lf 8781713149551467921500) (lf 16980599019) (lf 16980599019))) (node (node (lf 120956816408716) (lf 8486511163792654336024) (lf 120956816408716) (lf 120956816408716)) (node (lf 139100905971869) (lf 1117024664016584800) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918501) (lf 9445732841830971326476) (lf 64328745918501) (lf 64328745918501)) (lf 14167680482238421270592)) (node (node (lf 6641602578041397330052) (lf 9298275991627431346204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012041) (lf 11006271524) (lf 15638012041) (lf 15638012041)) (node (lf 893035) (lf 140747824168986) (lf 893035) (lf 893035)) (lf 3326257))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 4362461229) (lf 8412580083304722071596) (lf 4362461229) (lf 4362461229)) (node (lf 1549304248956256280) (lf 90169080578056) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1859795) (lf 8781713118765142343716) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 7895981166252251250712) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 9150620990736868098106) (lf 4094124059) (lf 4094124059)) (node (lf 140202699514015) (lf 90169349013516) (lf 140202699514015) (lf 140202699514015)) (lf 114852675792889672658288700)) (node (node (lf 122608365592719) (lf 7084306414808068325404) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 9127780360) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 693632413309550606) (lf 134706081079461) (lf 134706081079461)) (lf 9482770506747171700928)) (node (node (lf 15503581351) (lf 9150395795362336374814) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 15839158380) (lf 6376005711) (lf 6376005711)) (node (lf 13429788191944845590572) (lf 130854501072956) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3547567))) (node (node (node (lf 13490004103) (lf 3211649) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 1080987067414741036) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 8559982879317617229832) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 9445723866517553774662) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437539397651) (lf 7084387477402337886232) (lf 32437539397651) (lf 32437539397651)) (node (lf 33539064504349) (lf 9371954901322555981888) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 8707556834106585333772) (lf 6510338129) (lf 6510338129)) (lf 9445872513900345131196)) (node (node (lf 1297071879068287000) (lf 9297933718055750565916) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 141300197744829) (lf 1112479277309526028) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143297191) (lf 8117459183229922230286) (lf 131407143297191) (lf 131407143297191)) (lf 3260685)) (node (node (lf 1044936279962468516) (lf 8264916056523206393896) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 184724396580942) (lf 98417297195044) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324327) (lf 127558113624156) (lf 69826438324327) (lf 69826438324327)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 4094009357) (lf 131954818482216) (lf 4094009357) (lf 4094009357)) (node (lf 134155184283858) (lf 135805256138832) (lf 134155184283858) (lf 134155184283858)) (node (lf 8855513644349823500462) (lf 8781541976481743814682) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1216014783430647814) (lf 1135043454868357240) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466519) (lf 1117024660661141550) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 9445624753240890982408) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445854497302812360888) (lf 1071984262045827152) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025421) (lf 7896161310237346398232) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472891) (lf 1117024663211278420) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 1044912086343876620) (lf 15504023779) (lf 15504023779)) (lf 9445881518900173848766)) (node (node (lf 95119098552483) (lf 1035937875927810076) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736550504384708614) (lf 1112497969141694478) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388489) (lf 9445777878926756741134) (lf 132506789388489) (lf 132506789388489)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 516143) (lf 9372080988917983051816) (lf 516143) (lf 516143)) (node (lf 8120885333) (lf 8559919828922833928200) (lf 8120885333) (lf 8120885333)) (node (lf 111830139851395718072385586) (lf 8191246171619522560036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 6346436649659320827928) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 1080987067951611956) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 9445804897225986129928) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 8781713156148537688168) (lf 17114816731) (lf 17114816731))) (node (node (lf 120958896808076) (lf 9371954879332323426328) (lf 120958896808076) (lf 120958896808076)) (node (lf 9298023808194401632412) (lf 9372063005305799114848) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307766132963) (lf 8781713105571002810380) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904033)) (node (node (lf 8412526040113556504708) (lf 8264898036627138740254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876623) (lf 12617932860) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 120957285662756) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 167128854790184) (lf 9371810775139363586092) (lf 167128854790184) (lf 167128854790184)) (node (lf 8255152219) (lf 120955406614536) (lf 8255152219) (lf 8255152219)) (node (lf 8389599349) (lf 8707755018878469062716) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 9297933715856727310360) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 8265096213702441074752) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 120955675049996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139105067180221)) (node (node (lf 999903581552459918) (lf 1080956280014962716) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325087) (lf 738665113665699848) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 7305649321597894688782) (lf 1892455) (lf 1892455)) (lf 3195139)) (node (node (lf 2751766537) (lf 9150422816960100646942) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 16577839214) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 122059079008326) (lf 139104127639781) (lf 139104127639781)) (lf 3260743))) (node (node (node (lf 13490266249) (lf 131951596429336) (lf 13490266249) (lf 13490266249)) (node (lf 103916265447589) (lf 1117024660526923820) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 738665111048454152) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 9445732873716808532038) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404368998033204142098) (lf 8486340027006813945880) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860061) (lf 1117024661869101120) (lf 68723570860061) (lf 68723570860061)) (node (lf 794717) (lf 738667310071709708) (lf 794717) (lf 794717)) (lf 9445872510601273245884)) (node (node (lf 1297089473536032792) (lf 900818891990007836) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 140750441922744) (lf 999876089398845452) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870067985174806694) (lf 8781541969884674048014) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211535)) (node (node (lf 7181033517) (lf 6862999535715749363752) (lf 7181033517) (lf 7181033517)) (node (lf 184724396580942) (lf 999889283538378788) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538449985582) (lf 127558247841886) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 59927477723149) (lf 8265105207707556298792) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839052823) (lf 135805658841168) (lf 5839052823) (lf 5839052823)) (node (lf 132507192107241) (lf 1044919782925271066) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745353871) (lf 6862891440528599253016) (lf 11745353871) (lf 11745353871)) (node (lf 1368215) (lf 8264979113515059462196) (lf 1368215) (lf 1368215)) (node (lf 1008927827197329564) (lf 1152996279988125704) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056315) (lf 1153052355081388112) (lf 2056315) (lf 2056315))) (node (node (lf 6241361933) (lf 9298113859841822457880) (lf 6241361933) (lf 6241361933)) (node (lf 106115557138605) (lf 9371954913417183887446) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 8191345237617185357836) (lf 15504007331) (lf 15504007331)) (lf 70927023841345)) (node (node (lf 125906229436579) (lf 8412724189696705167388) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575865450695) (lf 1044913185855266830) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803273) (lf 103364428267546) (lf 136905372803273) (lf 136905372803273)) (lf 3195179))) (node (node (node (lf 1351813) (lf 3309935) (lf 1351813) (lf 1351813)) (node (lf 7449468943) (lf 8264952087519248678956) (lf 7449468943) (lf 7449468943)) (node (lf 8120885273) (lf 78074452492296) (lf 8120885273) (lf 8120885273)) (node (lf 2007251) (lf 999889283538616356) (lf 2007251) (lf 2007251))) (node (node (lf 2080579607) (lf 7822176175558769311768) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 9298023806540972556346) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 639588118269378572) (lf 123710025162911) (lf 123710025162911)) (lf 2072701)) (node (node (lf 6375596059) (lf 9372062965723380514840) (lf 6375596059) (lf 6375596059)) (node (lf 4362592287) (lf 1117024664419237990) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 108861181181966) (lf 130307497681061) (lf 130307497681061)) (lf 141304224686305)) (node (node (lf 6912598055) (lf 7895981169550786134046) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 16577511494) (lf 1925327) (lf 1925327)) (node (lf 16846282987) (lf 130852890460196) (lf 16846282987) (lf 16846282987)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 434227) (lf 8265096202707324796972) (lf 434227) (lf 434227)) (node (lf 6107586587) (lf 130851011411976) (lf 6107586587) (lf 6107586587)) (node (lf 8389566565) (lf 999907975236288582) (lf 8389566565) (lf 8389566565))) (node (node (lf 204809) (lf 7822203197156533583896) (lf 204809) (lf 204809)) (node (lf 1126003273486450842) (lf 8486466149786613104704) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338141) (lf 130851279847436) (lf 6510338141) (lf 6510338141)) (lf 141304224653533)) (node (node (lf 6509813789) (lf 6862963500321660567580) (lf 6509813789) (lf 6509813789)) (node (lf 17114325151) (lf 98415418146824) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 8707601871202370748430) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 7046897705) (lf 9150539910550412492830) (lf 7046897705) (lf 7046897705)) (node (lf 7449731087) (lf 84670381948954) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091565) (lf 140750776959046) (lf 139104396091565) (lf 139104396091565)) (lf 3195211))) (node (node (node (lf 1269899) (lf 131953878720570) (lf 1269899) (lf 1269899)) (node (lf 1098981675520925874) (lf 6862999539014284247086) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057693) (lf 8781388844198808289288) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 9445795924111591833670) (lf 1040503) (lf 1040503))) (node (node (lf 87421711769747) (lf 7896071238244798824472) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738221912093) (lf 131955758268502) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838161) (lf 8781388846397831544844) (lf 8657838161) (lf 8657838161)) (lf 115457138711704186634747966)) (node (node (lf 811043) (lf 900822190524940316) (lf 811043) (lf 811043)) (node (lf 811075) (lf 1044912087350706188) (lf 811075) (lf 811075)) (node (lf 66527500754985) (lf 1044913185855504398) (lf 66527500754985) (lf 66527500754985)) (lf 3326223)) (node (node (lf 1342130966965354530) (lf 900822191330246696) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430150867) (lf 1112497972228702268) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 130857453863016) (lf 132507192090799) (lf 132507192090799)) (lf 3473755))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 892973) (lf 7896071247040891846696) (lf 892973) (lf 892973)) (node (lf 14698569875) (lf 1062958375723958342) (lf 14698569875) (lf 14698569875)) (node (lf 132507191861423) (lf 8191093043734633545754) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1206988891270258692) (lf 1135012668542779456) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515699) (lf 8486340039101441851438) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441811996) (lf 8781496930589865377800) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023655) (lf 1071977664975962192) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 9150449835259330035736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810909) (lf 136355549610104) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589668572) (lf 8191246158425383026700) (lf 140752589668572) (lf 140752589668572)) (lf 141304358887647)) (node (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 125358554284164) (lf 12013649934) (lf 125358554284164) (lf 125358554284164)) (node (lf 132506789404901) (lf 8707854072781503954958) (lf 132506789404901) (lf 132506789404901)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 103365704188044) (lf 9298167911833444024360) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976533143) (lf 1112519965682810988) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753663541484) (lf 8781641055673546145818) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9530605704) (lf 6641539518842936737816) (lf 9530605704) (lf 9530605704)) (node (lf 4362543157) (lf 8412580087702768582708) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 8560289124092278980616) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833435) (lf 8707908158857985982556) (lf 8523833435) (lf 8523833435))) (node (node (lf 121508719730843) (lf 9298122867041077215256) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 1080989269927690336) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520101) (lf 8560289126291302236172) (lf 59930162520101) (lf 59930162520101)) (lf 70926889590849)) (node (node (lf 99517413499013) (lf 1080990364875931676) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012103) (lf 1112518859862933518) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 127553684439066) (lf 7449976939) (lf 7449976939)) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3424627) (lf 2617368583) (lf 2617368583)) (node (lf 130853629116558) (lf 9150422824656682041388) (lf 130853629116558) (lf 130853629116558)) (node (lf 1549304248956272724) (lf 8559928836122088685576) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056419) (lf 8781641061171104284708) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 7084324427007554584600) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 8486511182484352008250) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 8781289767206029213708) (lf 140202699612319) (lf 140202699612319)) (lf 68727329366109)) (node (node (lf 122606218076303) (lf 9150296715071022415900) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 1112466082901360648) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 129751902421006) (lf 16443580645) (lf 16443580645)) (lf 141303956119745)) (node (node (lf 11745419427) (lf 6862999530218191224862) (lf 11745419427) (lf 11745419427)) (node (lf 128657491869834) (lf 14765416540) (lf 128657491869834) (lf 128657491869834)) (node (lf 1639378441399517284) (lf 122058407919676) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277117))) (node (node (node (lf 1188972293469052934) (lf 3408255) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1532083) (lf 1080981569856520236) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 693629114774667272) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 8560280150977884684358) (lf 16980582645) (lf 16980582645))) (node (node (lf 101165338640520) (lf 7084360455804573614104) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026781) (lf 1080987068756918336) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838175) (lf 693631313797922828) (lf 8657838175) (lf 8657838175)) (lf 139104664395965)) (node (node (lf 6509797401) (lf 8264916049926136627228) (lf 6509797401) (lf 6509797401)) (node (lf 8657575997) (lf 1112516660436992008) (lf 8657575997) (lf 8657575997)) (node (lf 128108608413863) (lf 8560136005003482988558) (lf 128108608413863) (lf 128108608413863)) (lf 3178765)) (node (node (lf 128105521160357) (lf 6862963506918730334248) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040845519) (lf 891811143516471332) (lf 16040845519) (lf 16040845519)) (node (lf 1135037413930598572) (lf 15972810832) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 4094009381) (lf 9150449844055423057960) (lf 4094009381) (lf 4094009381)) (node (lf 7852499029) (lf 127550328799283) (lf 7852499029) (lf 7852499029)) (node (lf 140203773255855) (lf 8117459189826991996954) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1171471) (lf 1117015862219309152) (lf 1171471) (lf 1171471)) (node (lf 2023609) (lf 1008916279371497518) (lf 2023609) (lf 2023609)) (node (lf 121510733455517) (lf 8560181037701221892104) (lf 121510733455517) (lf 121510733455517)) (node (lf 113643749955258445950943288) (lf 1071978764487606352) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378253) (lf 1008916277895102488) (lf 1946378253) (lf 1946378253)) (node (lf 95509714830349899516968988) (lf 9150548947436481200212) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17181712604) (lf 9445624755439914237964) (lf 17181712604) (lf 17181712604)) (lf 9445881521099734106334)) (node (node (lf 88255274378863047984037892) (lf 9150449837458353291292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504854511682) (lf 1112479277443743758) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404873) (lf 8781650056275731136526) (lf 132506789404873) (lf 132506789404873)) (lf 3293473))) (node (node (node (lf 2483101701) (lf 3260781) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 1117024660258488360) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553853078) (lf 7305541231908302716936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007715) (lf 8117414159328276348964) (lf 1007715) (lf 1007715))) (node (node (lf 1147016) (lf 7895918115857467949080) (lf 1147016) (lf 1147016)) (node (lf 4362543145) (lf 1135017069340753972) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 8781695088973470040072) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599003) (lf 8707908159957497610334) (lf 16980599003) (lf 16980599003))) (node (node (lf 120958896808090) (lf 1080987066072563736) (lf 120958896808090) (lf 120958896808090)) (node (lf 7084401006900703232156) (lf 1135039062526099552) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134568226422340206628) (lf 8707908114877520871436) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304359002361)) (node (node (lf 8412526040113757855906) (lf 9372062967922403770396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127556839325832) (lf 12013830180) (lf 127556839325832) (lf 127556839325832)) (node (lf 909419) (lf 103365099356196) (lf 909419) (lf 909419)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 4362461225) (lf 1080969475228434476) (lf 4362461225) (lf 4362461225)) (node (lf 1794139) (lf 103363220307976) (lf 1794139) (lf 1794139)) (node (lf 1859763) (lf 8117459208518689669180) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 8264916047727113371672) (lf 14429708439) (lf 14429708439)) (node (lf 4228341787) (lf 9298276008120105762874) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161194702) (lf 103363488743436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224768237)) (node (node (lf 855771350710796430) (lf 8264898035527627112476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 16577003528) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 8117261024846317568014) (lf 15906676901) (lf 15906676901)) (lf 9482770506747171569856)) (node (node (lf 1384489) (lf 7084387480700872769566) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 15838666860) (lf 7449747535) (lf 7449747535)) (node (lf 1639378441399468076) (lf 140750105870396) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3162439))) (node (node (node (lf 13490004101) (lf 774702703288090648) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337380) (lf 9150593961442522431532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 9445426594857286320136) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 8560289158177139441734) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 900822190256504856) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860085) (lf 1080989267780206656) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838175) (lf 8781343810401557757964) (lf 8657838175) (lf 8657838175)) (lf 9445872513900345000124)) (node (node (lf 1297089471254331416) (lf 7084333436405832597532) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 106115624304824) (lf 1112497969007476748) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870068535266394310) (lf 8191246159524894654478) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293453)) (node (node (lf 1044928033423917192) (lf 1080958479843557416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 184724396580942) (lf 90167940087844) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 129757136912476) (lf 69826438291503) (lf 69826438291503)) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 7315365933) (lf 7896161319033439420456) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 129754385449040) (lf 1761367) (lf 1761367)) (node (lf 9372026984762365821102) (lf 9445624763136495632410) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1216014783430770703) (lf 5829873772398985314328) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564839) (lf 1135039059170656302) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 990866690986868744) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284664) (lf 1153049056546455632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069837) (lf 8265096191712208519192) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021045) (lf 8412724221582542372950) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 1062926485121794060) (lf 15772459235) (lf 15772459235)) (lf 2105473)) (node (node (lf 125905424130211) (lf 131954818383900) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 98415820800014) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 8781713106670514438158) (lf 132506789388457) (lf 132506789388457)) (lf 3309861))) (node (node (node (lf 1122437) (lf 3211631) (lf 1122437) (lf 1122437)) (node (lf 385039) (lf 7084333445201925619756) (lf 385039) (lf 385039)) (node (lf 5839167513) (lf 8707493781512778776584) (lf 5839167513) (lf 5839167513)) (node (lf 2023669) (lf 8707755005684329529380) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 6862945483724127797272) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 1117024661063794740) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424395685918) (lf 78074720927756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 17114816699)) (node (node (lf 1302559) (lf 1117024659184746520) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 9372081019704308629600) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15638241507) (lf 84671925010446) (lf 15638241507) (lf 15638241507)) (lf 141304358904001)) (node (node (lf 8412526040113757855876) (lf 1080956280149180446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 12617441340) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 122056797306916) (lf 15906726115) (lf 15906726115)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 167130062766124) (lf 1008916279237279788) (lf 167130062766124) (lf 167130062766124)) (node (lf 6241869851) (lf 122054918258696) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 8781541995173441486908) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910025) (lf 9371720692151699734552) (lf 1677910025) (lf 1677910025)) (node (lf 855787295844221082) (lf 8486457142587358347328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918370892693662) (lf 122055186694156) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139105067049149)) (node (node (lf 999903581552427150) (lf 9150341751067296202780) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 1112479277041090568) (lf 17114325179) (lf 17114325179)) (node (lf 57731273482311) (lf 738668409583337486) (lf 57731273482311) (lf 57731273482311)) (lf 3318163)) (node (node (lf 7046766629) (lf 8265006123018195828766) (lf 7046766629) (lf 7046766629)) (node (lf 5302181903) (lf 1112479278249050138) (lf 5302181903) (lf 5302181903)) (node (lf 130307900350637) (lf 127556637229126) (lf 130307900350637) (lf 130307900350637)) (lf 3293511))) (node (node (node (lf 7379454317793297612932) (lf 1008898681950724136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702859460773) (lf 9298276000423524368428) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057755) (lf 8117306057544056471560) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547829) (lf 8707908146763358076998) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501156891) (lf 1080966175351324696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738221977645) (lf 1135039060378615872) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313297) (lf 8117306059743079727116) (lf 70925010313297) (lf 70925010313297)) (lf 2089087)) (node (node (lf 1335331) (lf 8264952078723155656732) (lf 1335331) (lf 1335331)) (node (lf 140750441906360) (lf 999876091076919308) (lf 140750441906360) (lf 140750441906360)) (node (lf 1908841) (lf 9445624756539425865742) (lf 1908841) (lf 1908841)) (lf 3244303)) (node (node (lf 1342104577880981538) (lf 7084360464600666636328) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 22549364817) (lf 1112511164757819428) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538181550126) (lf 129757271130206) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3227993)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1080981569588084776) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038389123694614) (lf 140754065293392) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419363565) (lf 1062934181703188506) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13892837519) (lf 7084252369413516525592) (lf 13892837519) (lf 13892837519)) (node (lf 2023591) (lf 8486340042399976734772) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520860) (lf 8191345235418162102280) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8523849851) (lf 8560289170271767347292) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241624093) (lf 9371900836136794882072) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138589) (lf 1080989269256601686) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772442787) (lf 8560280119092047478796) (lf 15772442787) (lf 15772442787)) (lf 70927023808609)) (node (node (lf 99517413531813) (lf 8486511165991677591580) (lf 99517413531813) (lf 99517413531813)) (node (lf 963883583378350214) (lf 1044933529370951694) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132506789159081) (lf 108861986488346) (lf 132506789159081) (lf 132506789159081)) (lf 3260715))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 9150395803058917769260) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967253) (lf 6051171642093026263048) (lf 8120967253) (lf 8120967253)) (node (lf 2007219) (lf 1062939679261327396) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 7895963151853741735960) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 9371810782835944980538) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 8117206980551277395980) (lf 140202833862863) (lf 140202833862863)) (lf 68727732019293)) (node (node (lf 6375596047) (lf 9372080980121890029592) (lf 6375596047) (lf 6375596047)) (node (lf 8523358271) (lf 1144050660901109880) (lf 8523358271) (lf 8523358271)) (node (lf 15369789605) (lf 9530114062) (lf 15369789605) (lf 15369789605)) (lf 141304224686273)) (node (node (lf 11342766243) (lf 8264916051025648255006) (lf 11342766243) (lf 11342766243)) (node (lf 1695883) (lf 1466448) (lf 1695883) (lf 1695883)) (node (lf 1126030764565946594) (lf 140748495257636) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 1080980470344876076) (lf 483379) (lf 483379)) (node (lf 104576584825608357357961242) (lf 140746616209416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566549) (lf 1044943972181082182) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165338640520) (lf 7895990173451506008088) (lf 101165338640520) (lf 101165338640520)) (node (lf 1126004372998078618) (lf 1080981571198697536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051153) (lf 140746884644876) (lf 53332690051153) (lf 53332690051153)) (lf 141304224653501)) (node (node (lf 4362330137) (lf 7084324429206577840156) (lf 4362330137) (lf 4362330137)) (node (lf 1581121) (lf 135798813491208) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 8781388847497343172622) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227913)) (node (node (lf 7046766601) (lf 9150548917749667250206) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929432590) (lf 135800021450778) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 14764703824) (lf 139104127590573) (lf 139104127590573)) (lf 3260747))) (node (node (node (lf 1155085) (lf 1116994971498381370) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 7084360467899201519662) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861204) (lf 9445471630853560107016) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974951) (lf 9445804931310846591046) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 8265006119719660945432) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311917) (lf 1117010368754810966) (lf 68723839311917) (lf 68723839311917)) (node (lf 794705) (lf 7305757406889440149516) (lf 794705) (lf 794705)) (lf 115457138711704186634616894)) (node (node (lf 11208532131) (lf 8486340029205837201436) (lf 11208532131) (lf 11208532131)) (node (lf 15369674953) (lf 1112516660705427468) (lf 15369674953) (lf 15369674953)) (node (lf 66527500738601) (lf 1062927584633421838) (lf 66527500738601) (lf 66527500738601)) (lf 3162395)) (node (node (lf 1417261) (lf 8264979106917989695528) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 108863664291910) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735783) (lf 130857722298476) (lf 140203907735783) (lf 140203907735783)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p27457 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c30b46b18d620b627d8c2cd06191f1642d87c49f5f0b041b74fad89c2120a7d5c4e902e130266048dd09f53046c6684fa7842e08546854fa58f961dc2604cc0907a234f273ec1371cf930266e08c091f470f346ea4fa190761e327cec7a704ad1e6e3cd88590f493e5e42c877f1f0f0b3407b4f8390b6200a604cc091caa0ed47c185cb1bb13e0e0a3882f10761f1c1b18f830222367a7c1c30d059a367a73ec4ff02e130261e883cf1caa0f341e483b51f0e30246ba8d731ade35dc6b18f930b9635b4417883b100e0ecc7ce4c0998123702728c689085930261e78e551f0e0f341e483b507663e0c0528c0919223e5c2e58e7d191530261e68c091ca23e7e416885b1ed71fa473fc4ff07ed302672a8f87076a0ecc6048dd90b9620bc41d88071cfe3e747364e7f876a39546ec85cb1cfe0f247b5870709aa0f041b183c9076620b4417885b10761e9c403825704b608c40ef86170c42399c7cec4f91f193dae72a83b509b637642e5882d10b63daa73fc3cf076a0ecc73d8e6b0b9639f627c811f105e3bb42414c0986c60f3c72a8f8700f60f241da84611f3e39fc73e83730b9620b442d87a70fd2095c11880a3003e0f1c2de8f9d18121c3444a82d91576042c1668e169f3f0f247ca87071bb53e7626a84db07ed3e0e03d83c906c63e0c42d87a704ae08c47cdc0a31f3301340574f83876a20b42e58f829f2f32346498c951f2711843838f929f2b11847c9c50509a9395610182071ca93e4627b83f69f1f19c43764f8d823e120a7c5c03b1f1315241c24f87876a37642e5882d10b61fa47c2c4fd07ed3e0e68587691f03046c0424f7f8ee21f2c3f883f69efb125c7bdc08b14a53de61e88d7300f60f240528c9101ba0fdc3f787f110261f2c3d5879104ae05d411881110146384c00f86f49ca30ed47388e51042e172a7bbc4d515ce3dd644a86269ee700b40414f7187ee3dbe12d8f6d9e9a1fba7b5c7e907ed3da6344868509b13d9e3448685099d09b613681b29ecb00b4032478590761e127b1c70709a93d8601b80769ebf014c1d483a09ebb090c30d4f5b8d92087409085cb1d820212404cf4110113d66135826900513d5e76085ca9eab077c50a4ef7805a077c77b4f538aca0e9c1d04f518d7a172a7a7c7530c0a1d3a7a6c8130f553d267a48f4b9e9613942788ea49e973d2474484dd1d213d2627384fd09e63a02011c023003202327a3c1bb03413d1627c83f69e873b042e44f41902620c226bc03d070d134e26b83bb09a53cfe1de83c109a1225630185fb078d223e065842a8e271a14389488584ca0aec13e4155910a055444a888e8fc71f8c1dc4f3d81063cee1f78f398ee21f2c3f846978d061a5a78ec84d0ebd1a6e34182c30b3a1a6a431cf1d10c53cde3ba8f3590b620b276ac6831da93cce1a8873706e90b4e12f82d29e6301f403d828d0512053a432c86510c53cbe03c807b015522160aa88849e5b0a641ba4f2b819e3ca61fe842c8eef1f4c42687769e4f202c42c87e68f7721943dd41c58b2207142b94f25869a3c92786c5350ca50b1634182c51e193c960e0824291270d6c30a48839116224c39588829e470afc1a8837084e309741384f218d0a1aac3874f1f84ca0c8415b867304f93c76432884e9e37099c35b82de912319bc377428184ca0a02443c265056e09f2440c10f1b3905560aa88910e4e22020aac7250e56221a0a8c1510532055278cc85b0f113c5e6ce81171b893c5633986ee9e2738940878d1e9047210441148438d0619b415e86948eb31d6442186349e2314542b94f0f90c21ec23d9c7590f660a1240ec86510393c3633386949e1719dc13f427b84ca09ea13fc26504fd225639488948fe708342d685ca849321943f94247848e0a5c1244f0991a610fc46546f588ce041213cc26504f11bc637a86390de127de4a689f705da27ea783c2670d620b72782c689018e0ff4215491b8d0619a448d4a0f8c8e154a16bc26705ad281e33886f2927b1a0c49e4a058d0e072428e857086ef283c5038435140903a631c864908290386074828d01c10dce1bb828906e528465088a090e3e283a414ca4b0e4229ca3abc75710513c0e14b83709e0300ec1c24eff8d060b1434d41f383e60a6438a49258d1217ec1e3840309861ad421582990e2507ce342842b0c921c3a0f7c1ef051607ca48dc2c50d31245e48b891b124a10cc498493d858e1a6248bc929124210d448b4929887210fc48a491f927a24a421a891e9dfb073428a85709df719a43494ef98062084477bc0831deb0954779c76910b61e9a778c8590f353bbe3b68eed9076201a775c5b51dd6006c0c285730a9e18441c485e10d6a19c41ff86529dd707240e386149dd300bc0ec80648f431d5c3d04ee78b6a0f1a3cbc8130f2d3b9623486529dc7216c3ce4ee180923b7e11d80949dbb0254761cec30f393b6e23683c68f2b00c43ca80829db3010c0324ed78b5e08e40fc4ed58cce1a5a769c2c106e93b4643088448f9f21643e74ecf8f26216c3ae4ecd8b5a1722765c79b10b21d9a764c04901293b1e04a83b503f11dce42c87729d8b21643bf4ec390b61dd2760c83110261dba3cac18f0ed621343ca4ebf8a56172275ec3e70c313aee1f580a2834b065c0d280289d730b040734b3d967a15ec5174eb7838a15c20d0c5110ab906560ca81a10051) (q (ReplayFast.packedGroup 6 0xc344a0848309f6261426d8968930b0b34711496986c61c1c26a83c1059a319c12b825b0462077c30b86211c3925061668e1890db00840d8475f842e0f2c1e4874b0c421d7c7414831871a301c1e983cb076a20c47408d131eb63a32418c38d180e0f5c1e583b5106232f46bc8f5b1afd20c660383cb06c60f247ed8c0707960e341da821710da04dc0a389410d92172c41888130ede3ca24a0cd111f2e3862436cc0707960e3410b898506c608b4436894106e61bc452986c30d923a224a0c13512be1d244b4486d87960f5443683c91f3608b41208217130a0d8c4a0813108da3d8c7dc49858236047c688494192be25044b3836f02c20b0444d486d876a3a1c7ad8d18871b2e647c0850d180e3ddc60383d707960e3469f472d887a2612216c2cd1a990e366038b991eae3e0426d83cb071a10b40a38fd4885b043410b836308c201e460383cb07920ed47b48de90d86172c416885b10da1cb437b84d91faa1bd405c80b508590e366038b991eae3e041b9836308c201e41ea83cb07923f7464e84bd15c626344c283c7071a17e44c54ae380f20f2c1e484971bd21b0c57b8ae3078e0e342fc8af2993b0d8c230837300f202947b48c9d131a0f1c7ba85fd0b7a13640518055085a18f41fe86ed0941327610b836301c232743618f7c993b327406e808b118d3e066038b990a0a3efa7abc0ab09b60f2c1e483631f9a345c10a811b1eae3e027e6c3cb07aa136c7e6850506c611841e483b5042e3f8409b81471fae1b0c2e5882d1062216c40987890ede3e047da8ce78222339a7f0c3731f363f8408d8cd29fc301ec7ee822d149e3f7e2fe83c69fbb3a7431386c3131a125c57b4fcd87ae0f4c1e583c91a263a346bd821902360d8c7e68f578ede1da4409885b0f561e2412b8171046204dc7cd4b99980e0f5c1e58b991a7e3efc7ab8f769fa70c3407b8ec50f853dde1e58de49eaf11847ab837307920ed410b83631fba172c417883b0f8e3ddc0a383cb1fa53f461ea83cb1bcd3dde26a80791eee3dd47e84fcf9f9e293a7eec3cb0d8637a27abc3d707960ed47ef8fdd197a35fc6c182190d863d5c7c04fdf87a60f2c1da8d131d223a3410c86c31eae3f327eec3cb079211841b18fb91fb7345c10a8f810ede204c3d5825704623e6c09b81471f2e387a7dcc36307960ed410b8fb9026e051c7eb86c30b9620bc418883b10261f1c3b78f8119ce3f660888fb09faf346c7cb8e229f73085c1b183d507960f241da8f9b09aa08c47dc86c30b9620b442d8f9c9f730dcc7dc8e9c9733301c1e58b991bc93e5e08883b3042a3e047cb87669733301c1eb83cb173234fc1e983cb1bc20ed410b85cb105e20ec3e383d507960f246f38f93028e3f4e7ea83631fa53f560888da09fa70c341668da09fa32764527815d1f9f022c4c64fcd87a60f2c7c08d129e533e046694b99980e0f541eb83d307960f2435e8b990d7a301c7948fbe9f97148c2e44fbf87a60f2c6f04f2987aa0f2c1e48f291bcd2e665cc8d7b1b0211847df474b8e0e1d2a7e4c83b0ec13f1e0ef8fc581ba019a7e1c13d09d203740b74fc189023ef67c187e8980f301c6e04751905a216c3f4474b8ea21d2c161836f029a090426a83c10c2d3ede11882569f57105c2244f299f26052c794475f83be01a61b180dd04b61ea4426875f00cf01a400080669f533ae41608fa785320dba7c3cf8709353e8e20984111ca93e1e2098f2b88223de2734c6891e55383e3a8874b05860dba6b6c8e705de23b20e0c1c104890b6613382d8980f301c6e84c098efe21643c34c0798120f446038d6d1c1e02947d18e6919220d8c27c811f01ba3e1c7a24fa38d92374a603cc071f453e1e0ba87f11c271f2c3c84c07879e0f4460486bd079211846038d73172a35d43618fc0980f0f3c60486bd0766301c09b814702963e9c3618e130a0604447da878910b61e047c34fa78792376c7948ddc9ef339541e34f2988c21414383849b099e39f63448f289cab16f42dd8652980f383c72a8c091cfa1b0c1b28503180e04947bc4c079812383c1e78e551cfa1b0c2818e7b180e1c5c1b9836508c201e41e48e13078e16f416e8f79059a022c5214e7d87923eac1e78dda9c1f302473e8e0f1cc21b2472d4e0f981239f47db8fa707920ecc1e8836302363e043b787670ed2204c42c885b0f561dfc3c48257046235b47d48f9b026e051c7da84f91f0e383a7cdc07b1f3535b66b986c91ad93ede68586c91a093ed61b181709f573e4c6ee4e7d9f4e39f47d48d031cba0f6c6b5807b1f693ea67d383cd1a0e046c1e88d6f00f63eaa73ecfa718121af42308e7d1cc2340c3618f8106c6398c3b785051026127c3d5825704620f2405580af00f601347de80a29cfb3edc05783631f4e342c7c0876f10261eac12b82310ed2216c3c483d11ae601ec7d483c9009a39f27e0cd770a0a3efe7c9870709363cac2674fb798121b0c1e78fa70d7a0f2405580af009a3edc2308d0f1a1a14147c98fbd093d3ede1b1807b1f520f247db4fbd828e04aa7dac11b1f5702ac057804d07923ed46818e5d010a0d8c3b787691026216c3d5878904ae08c405181371f553ed602683c9079a3ed46834fbb879e0f347394fb586c63ed40424fb98c0a08b45274fb79f023ed63b787691026216c3d5878904ae08c473ece7d01451c3638684d49f67) (ReplayFast.packedGroup 6 0x106c42349258aca1852430c3e3073d14e629c85610a41217e1f280590145216e041800101291ade2d6823703f50d5e35b835705b1216611d8ec890a70024049484d8b4e08ec2fa484b8aca0e82424c0590fc1211e024839090830eec775483b8c0624923afc6410ebd20d61e583f08e130fac384470d87ce1c32413c67f1e8d07ce34281f29037111449441a18cfe06822afc67f0abd157633f855c883f1a0420f468f8cf61a3a37fc67d0dfd1c0633e87008df719f437d46fd8cfa1bf21c7c379071d0e4e1bc839284df0974137427384ba09ca1c8c37907211ac613386b0902b0f2c7dd47e187c63d4a3e6c3e71f251f063e687c08f97214c3f0428590a60a123d1c7cb0f451e663e587988efb1f2c3be47db90b61f6a009c85b00251e4e42d87928fbf20543ef43df90820f7a40cc8411035035e43080d69027218442f480b90c220623dec8610f791f2640987c88ff320ec3fc47ff909a209a3fbc84d0fed1f4e42687d28f6b21643da47fd90b220d23fdc859101518d642586348fcb212431a47e1908e18d222fc7fd08bd1f7e3ff845e8fbb1fec22f43df8fca0f7a1dcc7df07711f6e3ee83b88f6f1f841dc47b58fb60ee2142c7b705091d563da828480271d540094ec987ae3b2277dc03707091a6e3a2869a838b1a1c0e2488f880a223a779c6871e213b4639b8f228deb01f437a4ebd8d063bea75dc6871df9041e03e8106820701f4081410980fa0422085c07d02153ade03d8eba814701ec051470f8d0a1c3a16fc26705bd0b7613382dc8e231a14388410580fa0412046c07901191a6634186988d2b1a0c34a46938d061a4a38ac6850e2902ee13580ba84fb099413e45738d0e15ca2bac6870ae915be343856e92371a1c75b45718d0e15c20c2c269030910a6344842888631a24218442b8d1210aa217c689085d166e2cd891a902320ec4084eb9807a104c74dc55107113a1e1f183c695ef119457b4e2188360ee41c887dd10b61f4241ec8131079386629b85470ca535fe1d783849a331be42fa4d01809e01441514ce98b4e17d23b2c7cb0ec91dc63b887cb0fe20fc2673c66f0dd9338e3648482993b010c7b24c1781ba13d40ba4c0780861e425eec2850c6a3b443da41b787a637420d7c1e70545006e0db801b035d2e661ff847295ef118c3294af3800a002c0304ae38236339a3dcc2850f9a1ee23c0c85b0f011e367e4878c946b0afc1b74a3382ea200e78c880292d31e240ba49419e2e338c0898d00908b077c03348318eba1da642d8768905f068c0f7482d86d6373a410c03d0709201e016830e8f8f1ad438947b18d92172a3d6cef304b51eae5198a270e3e28d23cfc28904891e7677982568e131c2412086168f230374031477f8236044408f8ce88ebf191c2de85730c350b6e13382da8e970a2c12246f186c6095a216c85310410ec60908dde872b1f2c3d6438d87fa194a1a0c00500c50c3e0ef8ed880d3301c1e580691b85035e422863480d3301c1e983cb1bc220c41c68c0707ae0f2c06b8e851afe047c1b1820300d204dc0a38e1f061e0b341d98fd2861f301c1e580d707ae35fc1c6883100d2051c70f813704060d8c742811f0d7a1b1474d82cd07960f5474c83d71afe0f241d980f7014a1dfc64d8859085a1e1c0ef81711d26136c310874a80d30f2c1eb8d7f04060d8c742811f014a326c187846d00d20dcc3788e9b0d8a3dec4c8406980860d8c1e583d51d320f241d8870709aa136426d841701ba05d4034878f0f22077c40987cb1d261eac3ec862104ae0e5411885551d790c3e1e58e1f059a0d8c08f83b507660c3c18687c70f8620ec42c879f0efe0d02187c3cb1c3e0b341b1811f0d8a3a6c1e583d51d321c1c70f83c907ae35fc0528c9b182e01e418780a300aa10b40ef8e930c42185c7e785bd1d720b7406e88f6885b0ed41d9825b0f4e216c3c0879d068303e400781fc861f0ed411882570f4e3b8c0fd40d790620e3460383d7079634fc21683cb028e035c154c111023e386206bc42d028e04dc1b1821707960ed41d98fd10ebe172c416882f10b620ec3c487a70f8e201c1868941090a0d8c1878665061a0f2c12b825b02da029406b8fb118cd035e15483410372097406b81d504e61ec443087b5050a0b345ee475f86c6085c1e483b30d7a1b0c3648e891c32250407b877f10b21e943c3875f1d0618843a584db02e11d7e12d81df014a325a216c363042e0f541eb83cb07920ed41d989690ebe35e46c086c90b9620bc41d87c7100e0c3424184db09f6360c38384d508da10b24b4c11f1bbd1d7e1b1821700f20f541e583b512d211b4571875f0b9620b4417885b10761e9c3e3830d0596042c00f8fb71d751d7e1e583d500f20f24052896908da2b8c1b18217076a0ec436186c90ebe3a2464b84db0e0e010c26c80dd00d2105c0ba81cf03be1e243c88e8310b61f2c310882d0fb23f3c2e483950e8e148c2aa85a095c70d8c10b83c9076a3a1c36485cb105a20bc42d883b0f4e1f1c12b830d04620b2c051801f021525a61e480a506c6085c1ea83cb076a0ecc571896907960f54571812f014a0d8c10b86c30d923a2464b80dd00d2077c74186211f9e3ea4452475f814a0f2c3648c970d863a2435e875e95c70d8c10b83b51d0e388436485cb105e20ec3e38fb092d3172c416882f10b620ec3d387c7100e))) (q (q (ReplayFast.packedGroup 6 0x244e33c827e921f1a7c37e86cd1026219a486c90d15fe243c21c891295ff10f421d8b02921b2bec486844515fd448e3b9912187a2025a560c30705da2b0288fc4e5223b0f341fa511b83be075c63d50738cb641ca88cc3c107762c4e34386850c212c3e02080649617016c1d0491784ae01a47a690b09037245c40d8b0b087610dc5894b0b961e110458d481b8886206c21e8b0a9a03340403b51178b4e0f3c3da44b7826e105c25b50c1a1820fca88ac2190b95444e09b84d09ddf3bbc24051118fd20fc2887c451079a1f6a886c10f04320212885c3d30836415a884c5ad03f9441e0218390a20b1804881c1cd0ae144062368106a1ff00a47ac81c705451abe35686af078d43f600a8021036943ee11c81fa90970eac029884aa15f00c429590ae8d531aa416950f986960b6a37ec69f0df943de2ff8714a1eb0f441f8877d012943ce2da85e4a1e31aac3894fad88a23eb2877c46121db0f9c1e34d7f807a35fa875c0310436020a874c3cf07e11f5e2ac87d6a1cf010c872d0e31df91f5e2c087570fad438e85b88348103047404090bea19b113c8664f3f877a3cfc267835d0e2143860bd81bd03f140ae8158104a1bf118485950dd8782178a86dc467093943661e0849ca1af14147db50d189fe43443c850d59e7242fa869c3cb09fe301c868c76507dd433e2338108a19b1af424f4fb787ce3eda83acee30ed216b410687db0106113c0029075021103be77187690b5a08343ed8085010603bc00281fca1971a0c2d050c98a863f42863c03d0a920e22031c76900c61fa41f750c58b7216dc20990c38822194a031c0430ece1dac3e78f1d00c610ec1c8477d8efa1fc2860c7b50fcd1e661048798a17f13e41f747998b5a14ac2e490b90f3220ca1f6c7e707d942f60178ed9106a1d963b287f0a1771b7424d4d7f8a9e35fa85cc179031d42de3e987ea81033ce404050b59f7a121a859c3e909a142c63f783f0a15f17247608082a15b3ce404150ab88ae1f6a854c255012e429e3b987a4a14b146428a802907460e841f0888ea147141424f50a1846e1dcc7788edf213f002c83c509d87c23c1284dc3e10741426623681568d6f081c1eb86b6a12f002c03250478462411a84ac3af1e01424e767818e9dbb00bc76e5091883612ca806c3d52019423e235846920cd42362d682070b923d043db48578f72215a845c5192113071c0c2508780920f5c04950858efa40ba841c5ad0fb542061d6901ea0ff1c1c308507d87c63de283dc23b012d41e62d6820703f141de2d681f8a0eb0b2c0fe5029821240a40824edf87ba3b7a839c2ad0d1d41c614e8244a0df127c24e86710d5a194a836c8130d9541ae1fe84148f1b1e340b7506988e211bc833c53b0a96194a832cf3520b9418e0e4851d0309418620d8a64a0bf033c217505d8b4e172282dc66f0aa53eae7d583a4a0b30f643da5057821e116c09e84b3101a203c3c087d301ea00241c850558812194a829c7670f9e1dbc3d08efd00163b5a828c14b029a0a8a827c4051ca13b76603804307a6106c76e504d87d20f1a825c3c702121ae416c50499f4a020a211c4230811411e09b80a28f830674014463585a61f0431a504582fe0a8a821c13d08b603d2820c5af03f1015e02a8057054540fe01e847108de3c5c1c44efd87aa3bf281ed019078d40ee01081b2a073395476d503789b2134481ac7070a1d40ce7d08778a0630174151502f87b604fc049502d8b6a3b6e03e8edaa0571284084902986aa1ac276cc1d91db1212e1f1884a89c3138423f4ec78a863c025eec23702f23b1a167c2cf05a22f72813c22300720232812c5b51d0d408e2b383a2a043084404150098cda402280fc5431df5406e20d901aa03b0f6c0a08096900b106c7c0880520370f542ac838ea03316e42db8652a02f19dc14050158d7a11fa402c7d31009404e7a68254a023106c1c8423d8b5e05e411e44e78d1a139c58d500f95ee194c2dc83c6a00701ec1f5861d0b6a1514801500d8b5e1f6a805c5e30bce1b7431449258b6a0f8c30e8924a0130af434b5007804e06c2802c54f104120c610881d510623272764c3930eee3b22801c5391ff5400629d854b06fe2bdc2508fff8baa0f1a7fec46f0ca53fee2f08ff98dc62bdc1e34ff786a61ac2403c807106320c47b94ff59e3a018a7f9c5f3106e20e477187d31dae3fc600583929fdf1b643294fed8dba17827f5c00b01293fa61d4854f1df53b2e0188179010e3b2c76b4fe79fba1dd43b480849fcb0ae433c827c9fc700f42a783889e1b15047864fe18a2a15c27eec2371d913f6e1de85e29faf1af42424fd387fa10aa7abc3dd1ead3f462da861d0bc5221633c88849f9f115c07c4f8188a23e027e6c54b0bce19c41c44fc98ce21bba7dfc5e709320e227ddc40101753ee600281f89f6f1c1c26740cd819203340144fb18d82173a7cbc17903f13e4e2b2839c9f0313742404edb87ce3b6a7bec3831ef719d42a94f778a46102c1c44f7580a600a27b2c6c10b953d8e11b8f630eea02527b1cee30b5a08dc3ed801103f13b763ad87cf07211ade11b8edd0d6d3d6e0fc87a30fc53d5e0208ede8a73060429c4f5381ae207a11ec23d03f13d1e1f280590462028a794c17f00513c8e2e58f19876e120a78bc53f0aa2194a788c40b09013bf62ac83929dd717cc41e87d69253) (ReplayFast.packedGroup 6 0x483e2338106a0df41bc1e3520d847217ca905c36b04b5482603d804d006a3d623e0c1ab0f81401e00c90069103046c4405207803e042a902c3c10bc9480e343868900b20e92900c11b1b8947fe1e783cd1d4547f61e783cb192547ee26f84f7195542b685683f0a3f31a1c1d2504182f241028fbc3cd08b61ed282cc4510b5e416277ec0431df947d61e783cb1cd547ce22d813d01ed47c6135826702113dae1e78f6a9d4b13b42818ea49ffb11c47fe51ef8782179a8f6c7e9223947ae339827ca3d31e8c3f851e787d2028a8f2c275003544de1de85e684f719dc13d50cb8d12033c15150a58d0e432a68cc3d91a31190e32190a4a0af0f4c82b475b84021d6a42dc3d110b51f661eb87d8a26b44dc89a51e3879642fa857c21b215d1ade02486b69d970814765492987ae24a28c0c03523011a7e19f869ea24b0f8c89246a9868a1aa2413c57b104d47861f4814d06b6028a489c03b07050aee15d89128a7316ec29c488f8d12223a8efc3bd0bc947762338e86a3b70dac12b4fcf88a212ca131c26304be3f3a449c8930c21476628a858d1235135e2a484d6a3af13e424051d5807602328e9c3a91df545be1e5916ea3a3119c09384a09dc313a420d83d309651dde02483d70eee3b8279cd0bf1e7246928e7c3e1078d427e3f387730fd23b8c11b909f0129473611185e6a38b00bc8e251cb805e07548c351c98cd61a4a030c0610016063a7bcc41109123de2410c5491041471e1bc845107a61ed28e2c1d90f31470e0219010a29712041e68eed2295470601b83a9070501960ea8201008200bc3ad806497bb0f4485f475b8eb61dcc3ae8ee317b946fe1fe8428a37b114482c46198422021a18cc3191fed184e30c83bd0c253ca602e8f28a0230f4c8084941818e038a307c60b0c1e0f1a3bfc77f128146ee32b857f05670acc34751b98cc209c28dbc67304f546d603d8d46a367198436651b18d4a0b4a34fc71d0d3e1bfa1a9c35305bd24f6334893c8cdb044c04842bd9de23b140fd81f7076e003c07c42858d9a204c42840478cda0af2022c045008e0a128d7c0e9140d0af615e8698910f19e444351ad8ea2172a7f3c2051fcd1dde3bb8efca3570a6421551a9812e429c12b51a79eda095a848c4512121469608e8084855f09541578256a34704a48c651a1824a02328cfc1791dad40860189020a33b020c3b487e921d11b9e3738652a33701640145199841e4212897c773225d465e11b9195812a429c12a518d807246328c9c23704a946467098c16a31f0d8c08f8c16a31b087c046518b81c2233a186c365061943ee2d790fa9f8b3c747e25189805e301a8c3c0430eca20d27dec185005112d602c87ef096a20f41db85f090db3ef42414015802a21b28c2c021140a0e8276cc02f1db13bae1ea8eeb22dd20fe2f987a3107d460e02983a09deb14542b747658eca01921d9cef501090c36362830c812304ec0b887890f0e1e043b9809701220ecc00480f484f30ae413c518183c205fc0d645f78a9a14f432944b587ca1fbc3f3883d0ff612d42588137082e028c1d282310aaa17da88ec4df223945fe01b83868f73097c1a187b88abf14442af517d87d601642b483a0a2f70f3c1f9517980fa11c41e3484787ae211a8bbc54d0a7a2bda8bac5b521de1f1c1e347b790d21bfa3c2c54504463f4213bc1b10036060413b8652877316b410582cd07721edc3c287a101f2003c884508586c6096a3ecc929009242143ec517388ae044c07a4ce3823e138c2288ce2a2e3081c2d683f30ea21722889c3ad1df5211e3e787730092211c04984172225438687081a0a2df010c1c9516d83aa01927b5cf6b1bcd45ae0708910a2d30864041514d86d645328b3c53b0a962bdc24d5165840a020a8b1c3fd22c3033c215515f8a8a17a28abc0b908113e2633884149ed73dac7c4820519b93e267c491571ed613fc06e915f07ee00e43f58dbd1e3a0754033515f83fe13fc06e83f70fd61fc478e8e1300ce09440ba810d01193e261e891589ed70f2c6ed83d11a923dac66e8f8922bb029462e4f8980763e2485dc0dd2093019c78e87eb1cfd3e260ef81d51bfa36f41d38f88a0631b7c2f4501f88c2141485d4f6b9ed631741e58ddb07523bec8188dfd203e41246ff515b823a3bbe7778084a0930ed429185490b9236f44198031209140c61e690310796376c1e88d4900b20f247b58c5d07520e7c2138421074200dc03d8577140a00a405d814701463aec77d4f6b805a020c3b48f6aa2b302946a4515798a60f3c62e50319bc20f3c6fc502380ba408a02dc05b2061436e09290daa2ab051c08543f589fa0fd28a9c07301c1454601d838894bb29bc2218a5ca29f022c116514d8a0205d28a5c7ed07dd452611b8256812b08dc04a514780b20f941cf4f9387c63e4a8a2c39f07c2143281dc0152075450e1c990b707e1450601381b2a27f00dc1c4513d8252023284dce51213610aa89dcf17227300f41c4513785fa0c0c1788a98947328e489a895b05c6257a89aca3905ce0bb451d51338aca1854121805908560e9251cc95d14720be45214a49a266294c52082e3149144ce8998a4305de28ea899c2e905f628e2898c3c3018b03140618028a25f1f9c1f8512d8c3e43ca895c53515ed44a602490f4a24f032c01451258ad20e92581c3c107762bfe34386850c35)) (q (ReplayFast.packedGroup 6 0xd8c01f807900da022c8978095171604444c1406f85220a1c1b780790c9618fc133826523aa2924036929f00dd27a685386f093130a44143836f131227a45ac80ad25f22f8c01781d525e601648c38bfa93d34bcc762804d17f644a45c84989a5f24bcc1b18203131227a4762804d17ce44a45c649e986c64be431f8293050e194414a826704ca07ac5a989e903be2fe42a1915101ce13fc06e8d6d11fe242424984149313080c97c92f305260a44143829504ce099450581eb146e27a40eb81d52532150c5538a4d15720bb4045898893d3099c13289e8946f080c1338265015a026451b89e993d2022c4fb4a378406099c132826b03aa062451d8a9901160b340818b5094174be4979807905260a44143804d2102090c0f68a0b0a4601b47804a0b840628dc11b8b9f03ae28344f485db141528de1338265146e2a0c5468a7f0116177c17692eca25308dc89452f98076088c97852f785de442297ac5230a56444c5cf4ec580f23b12979c07900763d625e6c29305220a1c14a8bcc90a7214c8f8c7e717b93b160198f7490a71dcc7628852a1330a4414a826704d6040c84c91f0a5e309a4132854f03693dd6134826b1ee94bbe09292e8a58f013496352ed93220bbc4bd406fa58e244c02680aa80db01b40378f58a5d7089404652e988ce47c27dec08b026919f602c83e500f619f41d0888f0ace3ef2875c541201d3b0610d90eb1d824172973c6991035445e02c83e500f619f48c29220801b003488b478d8f1a019a400c82b10021724240852308160e1a7f8c11f1fe14b96067885ea5c7003488752e1874e208296fc501125d146e28d8570a5474a8c24d52dd85d207ea96dc11b25b31dc4042512b8a8244aa7a1cf430109467610d919ca08308c482052d78a46425296ac7ef223947b688791ec87db13e41f652d3828e028a859c46d028e42ca968c6bd090d47ce8f991c2a59f1b742f4525588c24952903c179246e442411882cb240e028a966c147220141de236814702093fc636484869073145c2df47d38b4e0f542f9883710723b8c3e98ff120ed1efe3df82d2a597406495252c98af60e3a963c0371eb14a868f9901a907f16bc41f9040a3e71f4c8f950e5879e42b400090e48ddb1924376521588362c62407c0c7085d1d463a8905c901b082485c40f5883604f490a845b02220026406880f0f021f4c00480f48417082c9504bcd97a22f3415152c58586206a961c3cf079a34aa885c4e92215124624885e6a583043c6d452bf8b721c4295ecf0b0661480608e92008dcf1b5c3734ea589f23a9295dc11d1bbd4ace9598dc2a5730bec4b652b7905229ba2eac5d5093503de08e811b1ac903ce07980f7001e0edc0fe52b5823a37ba948c01b200e4a42429c13b10a645ca189c313021540461e583ee8013002480850ffa1fe072c15151fba3f6327c2758ca4a567140c6e752b1827a3532957cb93172a194a031c3cb00c54ab61e084a0a5570f3c6c752a9888625aa953c6c5090d4a9637485e6a4e71064939470d858e038a0a4c1490e193b561a886168d2f3b5434b866b09414a8e370812aa5430b34884800f01e54a7e24c86f2a53b11cc1e3529b80a60e8a94ccb6716ca0a8a94bc05b084e0e9294ac6850c254a4e228847ea5230c5c084528f876e11fa946cee303f13fae041876f0ece1e843b98feb20ed19f602c839e8be319f433f85f0a51701fc057528989d248e2943c2cd05790c561a583150d614a160c08028a5030f3c94045918b221892941c3cd1d650cce16586bd06651836302860d0b414a062d385f2901320242e74fcf882e04dc7e7527fa23e42dc808527d847216bc0bc8f5aa45315642c04479a10611e493151f38fd6447a671c34d06e130261a6824484db05dc1364a33822247cc604922889c7138c671811f146549ee76b879b24a51ed62d383d50f6949e62d383d50fb549de3a48372a4eb0d4438a4f51824a119c0468f51094149ce3ef87e4a4e31ae416e526f8ada0e92936c11123e70b348f952478462491a7a3c3630de23d1c0b94f5183fe3d4284bd097031549ae10b9084a4d3060429052678c42143a932c5a51d0d498e2d682070b9549861b19252a4bf08e4909425982ca25520fac1f504b14976166811112f5428e23090a2a4b7093c0b95259842e1b2492bc5a70b954956282849a9e47085c364811f1e45494e11c820304ad208e4118854a4a3035c40f8826a49f0ca40d95071853241c2926cef120f102d605a8028a4970dac2818172a493099413481b2a48f08047cb52458ab24832921c3f124833db412a523f852e054a91ec203210907960f281e105451d5611982350ea948ee2918ecca473106c90a49f384a209344f946f1842e1bc2914c13d245148de2d682091f2d48d63f7883d241948ce73f92318fd23cd476643b988ae0ee2223c40b088d484e1019212a45f1424580520d8b5e4832916c2571e8f04dc7a3522b80e6248a914c1111f69489e0a692258482217a901c3e52405488e7a08ecc8f63085c3d85221911e00a2766c2071d99487e22b921e900705d440184868beb08e42fa40619e3a018290fc1130901487600f812501321bd290dc241029a3ada0f1c457217e445c3f341af83c606ba90cc0b50215485e09284670941485609e845b09650ee608883b8a4270d8c08882cd04ae0af43d25211824a) (ReplayFast.packedGroup 6 0xd2c16c41c38f8209ea0dfc1c3037d0d1635283450dfa219c103906ca1db16f41e350b58fee11227d6c6c11f591d463a890e8a12f13fc49745d5a18a17548a8507b912643c281ec6931d7a199c2f0501187a2427c1f94fc38ee647c2775cee3210608e4773c01120f12f9e09f907a837f06fc01445198a3200a259cc6b30e1d2b9678b913b0ca619e40da4add80f60fac7734ad789f242d485f4aa58cb641cc8368850832700bc3d387a90f263c7484b418d832600140c64a9994e6477463b4a7383ae075465040f587a603d2004c4e908b604f41e980092471283e31c8a0e927714640c244bd897a417a493cf831e6a2f9a28fc1850c9a191c28f929c923b24ec48e8435124d10ce5728ad708662b72515ca73145615e45164a738afe15f459c439b911e00a41cd80d1085d039e02f80e694d70a5c14481ea94cb16bc7754a41a11e40f251dc119059a252a429c3d110a5272684785d7078d270e843877d202126fe2da90ec937b044c7e144a98ea245ea184ce5521dd0c0e1208eb6821310041ff810886031344269846b225d0bf617e830106120c0c554430185fa294c1838a3a85fb0bf418082f914810bce13282b905450bc617882eb060a0c0c4c042f185e225c41848aa285e30bcc1788978894f2aac55284af1391129618282f315310bde17b8a65137e12bc53942f785ee26f425289c285ef129c2548a6a85cb0b9417f82f71545438e01b90e2a60b40bc3be911ea60700dc1d4805300ed467e8cf930183aa47760ef8db8a33f32140eb8c7095d71c84575409980fa02628c3c07d23b940361bc900c909b0f744264bc78402467a5dac53d176919963328bc6a09f033c8c340cb8196413a899c3e3226549262e08916a09701f482542cf84be0b3a25ac3d9096909de92482769ec7081c7b152ff8d660f1a97ec4f51ddd221601b854903d20e1c00d88851ec14bee33a841487db0f2c1f688589d93012438383e70c2e184411885551d9124a61e889288f6b0de43da52f587e64bc62058fc0a58f15248e9529f875a3e2a8b6c02f22d943ae0ef90ba8a6b14d4875529980762a325dac1810ad22ed293ec3fd203149760ea90baa4a300b48564b0f805e424c58745538c9a154a927c2230bc53bae2ac82391dd5479e4498242a337184444987c6a22b169c88a463b8c9a18ec20a507b87ba41ea7e9cb0b1fa5461e25e8fd28be715642d383d50be544d692781b0a25f181487ac35b0e21338e10882191c892bae38c871f15d5182615f8ce28a3718240e6851aa1c7474c1d480530c8635b2494c4e507de42dc49450b18a464542853d15123aa177c2505015a2a2178420590148f2300143c8509987ce186c30a87070c553fae10c82371fd52a0e2f18a830bc1024627f8090a0d7089489e43ed8ee60fb27ddd0c5078d3ede7a682569f47051c26a4f9980f2244c7abcfa321dd3c6627c90bf0fd23e0c79a8f229cd3089436f912c9adb474c7bd91c097f7048c8c6451d809a479a0e4c1c90a3a15ca5fcc13b210d2f9e78c85cc97c7080493e4be18cd641aa5e3c2ab04e52eee33f851124a128e651c9135177625c4172897297770bdc175897a976b16dc2904baf819203f47dd4ba9a0ce474a5d2c4611f6e39a43e64b9f8efa0fda5cdcded023a336225fc4bf09760f1a5c9c54f007a06c25c8c6dd22592e3620280cb01752e2e10291a4970f438c8b740ef8ed245a400380ee843700c410d90af076a42b23adc05907ca0e820d6c1d50eb502261498287035a02242a281f096b343a43f490ad1dc609a60028ed6811309a41328223204e02240da475b80821d6c58741ad84d2099401c822303592d46874877d1ead2d2e03d826904d6466a55cc5b521dd2a9e20a9150951b150c1d3838495071b7c1134a7f9dae08e4526c79b04a9282e03d92c690b71fa43f387690ee6216a036c06d141602aa51bc3e908c20f1a505c06d00f64b1c05749b9811e02aa4c4cf991d6d260e2da896e8ee31dc4810496f8a8617820b0c40d0f95053e01e822125e10266133826b020602647ac406f89f245c2036c293050e09a413292f3007601b4037821f036a06b42a4806b03e101be5d7806d02c2053c1128bcd25e60134762803f00de2e4c1e88237012a1d96761923680df4bcc026803f0c9e01bc97a464f87960ee691190b082c32ebc97980ad00b22d2c0ea802f230e2eea0a7c16100da4bcc01f803b227a2ebc0a780ad00b22f1c5a58bbb03aa00bc1e58765217d053e03691d502464bcc1498291052a01340a7824317522e1c09d8237137105861008bae81bf077c8c3406f846e43d2036cbb500da0d8c4c48291050e0dbc01d92f3015a026402c806900de085c1dc82290116058410b8363050e09a414a826501be057426d83f30fde3d3484281cf0366192e291917082c3099c13289c912860bb44e7415d82ba05840ac898682bb23fc0ae889e8773192c31f8287052a099c13291d5149226ec37984971496037c0b088c680df0d8c325863f04ce0994101806f0116292452186f3059a4bbc5f0406f84ce09ac081925d17c101b61b1898905220a1c1b792f30526099c132804d048601b45d28203046e01bc5418a7f05da022c4b7406da5e60134762898905220a1c1b7803f0c9e192c31f8651042e01a4037806d011642648978095255e2e2c5cd8379077101b697792f3009a)))) (q (q (q (ReplayFast.packedGroup 6 0x55c05780ab037249d4122851c837318144c4415782ae0d4439b83751e620a340dc8713098e22520dcc6030bf61c2c8bc815282af0d4439b81b90e2102f60dd80bd06a21cdc1ba828d1da6207c18881bd0d660a140ab8153013e45e2142c0bd0e1606e20dec7130982132c0de88f3087223c20dec43d088a2b0a0ddc3510e6e02f41ba82c31da6207c18888f903761c4c26084cb159210ec56241bb86a21cdc05e83751e621ad444a81b98d661ad41a8873706ea3cc493a84cd078d02f640f832506220b841a8873706e202f40dc81bb15422754567887f04ba0aac8dc87af050a191c35a86b3056a2a240de8acd0aea0a2c79942b58e6e181493a904d048d0a168978711151217fc56681bd8cfe06f20ddc2c31e6506e639b881f06220d4476980bd11f21a6c47740bd86a21cdc76982b50e2217fc8978713103e0c94191831105c20dc41ba82a5057e132405e8f2f08f902f633d81bb13ea271c4b88aa314fa2a7c54e80bd0caa06e41a3857d050a1c9431888570d1d06ee32d825d0cf609c43d781bb140226cc4f881bd837a4c320ddc65b04e21ebc12e867b0376274c54381b9261906ee32d82710f5e097433d868b0cc606ec9868445150913262ff85eb11ca227447d887111b223d445b81b90afa11f447982850e4a18bc83988230ab911f62fd84be856b207c18883510e6e0dc423e82ad056a239223ec3510e6e11f4797850f0a1a1c2c3d5862688fb1acc35a869d0c8e207c192832306220b841a8873706e220941ba828b057e15d4264828508fa25fa142c445050a23d2264c3510e6e207c18888250d66191c35a8375051615d415f89d109922b1a412c87b088a21c223ec69d0d16207c192832306220b841a8873706e2198c2648285088a2272142c445116e239447d857d0cb61c9423e82850d1d132635986b50cf6207c192831105c20d4439b8371153a27fc4798acb04ba06ec8dc843d0f5e2b0c9868a850c0a49d426483c6903f1cdc1b947b993c605644cf45758bfe43dc8e785748cc727544e88445115109ce0dd867f104e20943dc80bd018223a4413881f1e1e06243318272914f209c40f8f0f128e229c4e684451395251e331818904de0bb44a28947088a225a1b8c2b7063a0dc20e6c611039a185a953c54f0bc549ee08f8cce9fd707240144ec38b6a187430844fb89f64a9a316c365040649ea299c623259d07e610c82371fd616b4002800103f23b0c04a452f8a5e18b42995331827e42a2997c207040a080467d532d85de256a53cc037070529de53b8a78a65716d41f58b1315ee2b72994d12b15b94c9e11085e8a597088496553259efe408279dcf3b20410f0e8e084110826474c02983a9006e0eec1e18465073a3dd43218652a647086485653219d7a47241c4531f9e7645a298ec037075a444c1c185370a8e104457b86e7093d3be611b8ef8a0df104457b906e873b1a24343839c966f08448564b35a18a25ba576c6f90e4f2cd459b872715d94c6e2b49268a63300f498bceb90a9214e41c4931595ee3caa989c6df0c4617a253dc28d0512055a53bca7714a61c645284a778e421c7453b4a7994f629543938a78a623423c4df52bf88c214145d2849aa3d30edc2e344e188a21b04270516194d628d241fc201107d3e3e3578f8e8bdf0a5c14481f0898b13148b041a1837a17bc0d050c189be114486051b188da04128a5c4df08a2452a8b2c07921c542be2d390ae8f7b1ef48d8515589b612a2893d1e921d142de20184c308e542c60749150942b10841d2482f94b220bc50a405d80ba15b41d050658ab220fe11c883e8fa7156411c87d2906f0fac41b4a4d8ce221361ff841489670f2c20d84e509651ff65268bc6808b08ec41588331e8201143fe83950fde213412b872322f53ece2788f3c9ef303140714821875a2082508c5ad0f6120de24a848f09323e1a3f6c4131ef109a6102826922c91f8e1f3861f1f651cbe39790f08d2b0b0c34a47b786a21f1a3d5cab9257e12fa12cc259118506fe01b81bf1ec11a9e1968f1481a30344893465187fa426a31fd0270a9e3f8c8628499239917b620590b0876b106c1db83b509ca18fc40884b10bda447c85b838e8c7f1fb488f45f38b5e0f543f1426b88164bf2133c26704d611b48aa45f18ca218fc20a44ad94221eac38e87270e522cd219fc7692219025e2f99065106d01161e785a710561ff42f88833072a1dcc11d884d1dbe025c12b82af067e003425680450d4e1eda5cbc5111017207c4058530835b00bc0d68b96982301b46084f379d9a3cdc04a530f80da2efa7cbcee31f2d427e1e8909f07e11d9611b87651fb94c361a380bd0f6529062a58a40a617130c3e353098b2e0dd414b81eca60f0d341ba4953840a254a94ec3510e251916322841482ff00d40bf4a718d8213ec538526f840238fa91cc7490c55338e6718d21042633da1e2c3c5005147c61e180289e27119c23180ba83c300cc89e417f83c205fa4d2c0330119268e78989a3023a33aa4d1c1131e25255e6f9811719bd254e1008cf68f5b459410287ac92a325444ab89a492a3268c4a8857912a5268e2be857f134526be392871b135d4776233849aa0db08dc9094b3d869e054a4d8c71f13612cee02e83e324dd05fe0bf81b095c72b8c6e149a9a5360e7c1f18a0492af26a42bd8956945728ac59e8b3a8d4b) (ReplayFast.packedGroup 6 0xf2c85f87e70ee602947ee8d448f931f241d78f0112263dbc426c54b10991f2603c84f90b6a0f2c30e90bf0fd23e0c01d8543219225bc80a8389044a1af42278451081626fc56b811f1b8d1e3e27d8f9b0f1e13fc84080a51b0a1f6474f902d1c4a2e7c5fc478f80f201b43c78c2103de2a641d7803b068e13fc2848a128f1f16d430e896f0a86432435e915103fe08943c791cb18a91e3e63b8e2f01ba13fc1b1878f1c0a40b42848e43237e106c56d8fa912411e3e0888fd902ea1f243c744fb9f2213e427d8fa7210236e46988fb59e7e0fda7d3cf91079633348e590bf1e7e30e227dc4fb210236e41e590bf0fd23b8c5e38fa3a10237f227dc3cb217e1fa477184fb1b72472c5e38cae89f713ec1e590bf0fd23b8c42e8bc718b913ee01d85430712102c62683cb217e1fa47c184f9243e1fac3fb8f1d0fce1f3c06e916f00ce11342aa81cf0d16168431184fb25d6048c6cd44fb9b5e36fc08f84fa9f37347c67b908124ba30c27c8cf7d210236e45628ea89efb13fc6da83f70fd63c748c48c549edf2b740564f65814a34e27aeccf7158a348a416c36310593b961f38b1318c73b941e349818d7a2b5a42ec98123c51b2e08f811318c51a867c1811308ae42ac24186a10eb22174365820124153cfe3f48ee3178d3cce37485e09e6316b475f4f2d89ca3cf2787c6af08e53c2641283829e073cd41f5807b21063b34931844f0a461af41c48ed58fda3e1a764c7070a1111de10983cb06f22f1c5f187a11de21fbc41583f308ee495a710c049232d0c4e236831323612fb610182390b5e3fca50ec61d15ba44ac50e445b8392186a007c237001d050609280b9205503ee209854722a1003e166845b028240743ba87811dc6003c07d4ba58472001483c4b378446153c4fa4b2984062c763f487e71dc61dcc76b800b1dbd2c6e2788fc117b921fe2da861f10fd265e52c808b132d003e00781f6962f102c8a54acf95ba1734231846520ce4252566d08322212b2e2f685ce95931aec16e4a2d8ab2075c51647d3840e1f4a563c2390b4e43a492487e91e6a3b8c96e9256958b449c5e34ac38c463fb2551ceb907d601ec1c283830a7e20dc3f6906e8b9b16d456e861d07d601e455c85cd225615842f08fed20f63b0a550c68725292a7e1d78f98953b40d426c4a898e0e1302543d05100ad2a16231841122ad29f623090d6944b144440590e0943b089c86e4a01a106114c79a908324c63b3422a86c7177527d68a8840b23aa179c08692d08b9b16d41f5807b26523fea0c8c5cd25ee06424eccf9106ca3dba4e2c223200a43241d747fd8472075410087fc936f06c400d81810cf2194a13fc67904fd0cae19591b691473df477d416393b226dc12789c482bb05740b1815f02b6228a4f8c07d08e241f21c6c6750719278e1d389e18eb627562b1867c93a72c6c3908b1c816b02d466949d18efa2f9a4e6cf9b01550d6e1ad90fe93971f1c97f8712938f0f2c8a149b586f2114471049b3995e075c63e49a98752451a4c0c7eb1e3a4622022c5a7008a1722158c6550561218e097812d01160cc234fc13f22410ac6158868f10c61a7a4bfc28d1f4d256e03a81f0928f0d8c6d74325864a0dca47dc06d17d90aa61548dc291f3048c97548f585160a5c1b74291840e336a143c287052123c62288be286530ca48a748ef851e47aa474c28f05360dba472c6830d0a1d3246cc28d053a07c245bce51019e1352454c3c11e7d21c614a8870914f047493d45f386f217ca31fd2f90c7d129602989a885ff0bfc252489d87a64a22442c7171d4911f6333847c898b100c262405d87c60172420d119108121fe1eb8ec890f708249034871851a4a5a42bc3ad110920962828ba4904700c48ce481f86f249e2404c59d23910ae62bd8db884ff0ae413f47b9869a3b523dbc34d04851d2e1a6874b260d0a4614883748f57017c057473b85360dd2385c28b1e051bb615a82bf260e186a34dc6690bc1082e3c08ee3041503ce16680f28cc7198c65846958cf20a02331c1df03ae31fa318c68705360a7c3428f5c8c5f0f2c59b44418882110c51245fb87d201ec0d3c46b21d906660cc81a7005116561468f2c85f74bb417182fb130115f64ad92b912bd039614a828701c915d631e86ec81270f4c024813f012640cc7da455d89d203d227bc8590efa43a2266c28b04fa4602264c11b023e3352260c1cd1de6184225dc039006a02ba23ec73b0d29111623485f6887711ac2fb4439842a373a1b8c2970ae6224a1a3d31107090c8e4898f010816148c4048484863b0e9c7c942c39e6a3e0c27b86c1251e3d9215ac2bf1e650aae1a68fae854b3c24220844514c102d61068de4809f01f402780b4850b11b41f48fa284e708347dc9168837b162c77a41bb85163f820dcc2b7063a0dba0abc461093d016e02d83a4808301041e8919680af015c05140bd8e6e207c0dc8079044a189c05e889509761eda05ec737103e06e4112835106e20c8c05e81570c56189c2fd85ff0bd601e41ba82c3057e0a9476981bb0b2a06f444a87b721de0a1427a8272850b0a14744850104e50a1627f8273850a0aac15a8273143a230421e8a24856b2ca4495843d162d0aae4f088a713690a163dc892c83771cdc313807906a206ec0ded30b112906ee39b835106ea0b0c769890c83730d4439b83750516)) (q (ReplayFast.packedGroup 6 0x1f646fb87d9158a37d246dca3700da236c5bd89a31d5e364476e8b67814a32b24d1ca3700da268c6a2806d014a2d9c56749a380be3b744d18d8a96f728dc03688db23962b146a380a518b62b160368533210202b246dcdb909fe2b145bd88db210230825bdc41b007603748e187d50ff2112420583890a8636ea562ce490a66356a51bcac5146e1d945bd4b8384263f2a5bdc049079636e404780ad2226148c79b4a37958a28dc03c90ef0b4a2dd67a98fdc958b2b145ba807921de16941f38461079601b427f83ef0fd23cd45bd80ad17022e8c10991710b96148c35e8ed522a12e06325911296f701e48778ac516ea472c1e584ff07de1fa479a803b0b4a02941098b7b0b92104c5bec52307112dee03c90ef0b4a01b410985c90a4645442088b4f06112dd66dc806d16ea00ec5bd80a5075a2e3c7cc4b7b87960de461f8b5716ef13fc5b483f696eb0f2c1bc806d00be00ec05684ff07de1fa45d88f0296d33c0c3f44ac580f22ae40368a37158a36446128f9915db02941d74ac580da472c5628079157202941d68ba71f312b1603c8ab918b528de03c84a30ef927a63b98fdc937f16d47f649a398462b3a46dcc7b187e2d5c2e6477d9b762ae46db45338b6a18742e683eb16250d9e1b3853309ee14cc562853311b618d64df88348a6714cc3b28dbc8a6736f48e5915918b90d9e03783670a6613dc6ff453380de0d9c27b85328c5b1df473f45338a663e8c62e453380be274a1b3c1eb06ce472c2998ac51b2d14ce0528c5a86cf36ec0f5c63506ce14cc8e5862d00f201b44d181eb075e311c5b39095122608e42ed853b0a96104454880a1201d07ae36e806d03d5268e36e8caf03d7188c0f5896e8abb13b451945338a6607844f4453380da472c01d906b234202b44d18533194e32142ae8c6c934701e42308505203e13ec1f48f670822290484a462d814a2b144d14367a39618b41b341eb8bae42540f591508c5b18b40528d4914033cfc41a462d844a05e4316436786ce239601d906a86cf472c036837313d2239427f850d06ce28042a18c589403475401d91511f7e126459c90c50d062da45768b6286cf32d464383670402292a4f4c033014a46844d190811aa2497c6b349a3a102364a472c06d015a13ec62c462d98ba313c3168c5e8ba705e431641eb8a86174c0f544fb92c20fa423084fa8c6b36e431a86230dba01b429982250a8645444b790c511d22392299c5430a6518d631a88da92c301e451b48db9a72029462646359b7201b431a850d0a86236c0ff8dbd1b7e3e143f78f4d0472476a46dc03b20d645448ea91a11f7e123c2ea8be517ee15745eb463580be01e403684610c6a08941b98961078e0fa46af8d61048e03741b5823901c2236a4b0c06d0ba6175c8a881eba18a0a3c14f81eb214918d631a83bd0d8300ec2a18fbf23a918d62308079078e13ee2a191d522a2431424a8f6688ef1b048d690be80df11dc27d806f137111de27d806f079625844d184f908ee36e45be8b7b13d111de27d806f196e2eb41d689a309f2258427d806f08ee28041d684f907960fcc3f387e91e320de41038b7719c62dd431a8451103d2dde27c83cb07e61fbc41e87e91e3201341bc83e908da051c28e823120e2333431a84a9250233a429185550dee45fc32884d888ef13e41d684771403081c500447796ee13e41e583f30fd23c641bc84770c6b2e045c1863496ef0f2c1bc8cfd03c633825bacb7716ea18d2671ccfd20b233e24f4cf1913d12eb64d1896109f601bc27c83cb1e32333442e8b43168a27a24d1c4fb00de347c4d18c3119c60eb47ae84ff140308ac52b926714b1268e8e58cf692c313ec0378cc51a5e268c69a89611a4233ec8e58c37075a13e4115932f02f228041f58d2109f20f2c2368147131208c485f8a570fd2143c771870703ee136416580cb021528062848a5692c3348467d91cb186e33b49978113075a08ac09689609347348467d84f91f6901be6998bad134628040374f7d814a3512500c4f907963c641f987e90fce1f3c500406f879636e4889852300dd3dbe27c90109a672eb47888d329ea7080411b8f970ee93c467e18fdc9a67268c698c0a51a8d30860528d5c975b2eb484f8dee975b268c5d2c0a51a8127a61e5837907e618d43f449d3811e02b24d1cf7d134627a44e94b9f88da03a431d85bf078d27a64f48c4c969b1b247c649e987963c6427c83f313d21fa2500cee304260de40bc910904be18d4340c67f0d020e3a4f4c3cb06f22d245a686359dc63cd410981790b5a3b3493192372106442485585270a5a1afc11a84530c69274e7be8c5b1347472c4d191e30fd63c743f387cf22de1fa41e5837913a603740338bad140107f612f81fc93a7478c4dfc7e91dc62e9486949a3a39636ea42cc859047627a222cc3cb06f2420c22c8ee31e6a084c1e5837922e2498c2d6908321c2149c29686a31ea5260611c90788b6716cc3ed47c9821a102c4c0478f87ce1abc77244fb89f61e3c3e480af210236e44d18cc30fb2214c693902d19d5268e8408b7f079642fc3f387fb0f9e1fbc7a687e91f0613e42da806d07d62b7422789a31a4e142444e841b096233ac1c786f708e211bc2aa861b20ce10a430882311df644fc30f88090402095c4e98d3293472b74227807b21024c44816913f13463c423e4c7c92102) (ReplayFast.packedGroup 6 0x1ec61f38a888f1f046458d46c187ce069c3c786ef0ac241fa31ac4f109f50b0e79a8fb11eee0b0a27dc6c9251e1ec20d3c3e7034d10b623583c68523468c01c81e3015a10b4148921d234207fc27d86351b9a0d8c8f989171bf21a2e11885a387d24b4a148c29109f7317487487ef1e9a029a148c6351b9a36ac0888dcd06c60a4441a442d9b9637fc1fdd261077b3db473f41e39d72468c2a4803900da18fc11181e305420a3c14d829f23421b0427d827d048a054c1de90fd01450fb669d8ac71a910a463f88e130fde3d3427f817501ba31749298c4e83d3092c545400d80de00341f6842d08ba33640558549075a45fc205908103d201347b080d523c61fac3fb84f9089a0a4434583fb0b46188466f47dda10208b442b445d80de00341f680ae885b01bc00683ed19a90fee3f88e130fde3d348ed924b026e08c44c443ed87f60fb47b783fb07da0f2c1bc90bf0fd210b494f85ad21563c640528d6717f63542216c3cb217e17ac22e837907961fa42d690ab030e3c642168b43190911761e590bf0bd6061c216854922a2102c1e590bf0fd23e0c27c8ff1103e0f2c85f87e91f0613e490f8c4a885b1fa42d68f351d9a498c10386c70fce1f3c3f48ee3144a45ba1fdc3ed213e0fb42f5842d1b0a02941fd442da53e17ac1fdc3cb06f20fc43f48f352106498c76686a30cba0fec22e8c55170e2f145dd90ba87f716b41e58379040e0fc43f48f352106498c76686a318aa0f2c1f887e70f9e1fa47718b871692441c87084a307f610b43ee49c382ee00a21f6cb4d1e220fb44e18ea696cf03a435349c380924c1474f902d10fe3894755813b0a06270a3e4c5b5204e153c7f187c923992d365a68d450f0a351a5a6cb4d09f20f2c5b38dfb15ba409c7f1844f021a4bd25b3c785253e316c2a49151081613e41e590bf0fd23e0c90f87f11c261e148c78dcb231a048c6d44b4d969a361c3c28d84969b02941f689c51d4d0fb63c28dee801b01bc0068b4d03c60fb2562cac516c717b47f843ed9a8a2d8c1f68dfc96c713dc7544b4d969a32dc1f68cdc969b348c27b8cbe83c74a7c05640159a6e49845fd8d3a801b01bc1bc8015001a078c27c8cdd22f61f9c82c8cd683c701bc00a8cd5001b0f2c1bc8b4d09f22d8c5b38b7b03c645ec3f38b8108a2003493f4b819e32371c5fd80a518d52dee5a68b6322ba2d9e1e5837923c61f9c3e78b6703c6470c78c8dc717f636925b3d1e30fce1f3c8e18df896c72d3427c8b6716c62dec4238eaf07ee114480687e896f70f2c1bc929f217e1fa43f78f831e9a2dec65483b521812d8e5b38b4d16c6211c75a4b63a53e2d8c6594b67969a0de402f91e30fce2d9c5c08d7f20b23aba5c0d1e30fce1f3c3f78f4d0fd23e0c5bd91c31bed2dee27c85492272102c90f9027021a452c6d2812316db49846e34b67a3c61f9c3e7805f16ce35fc75a4b6796c6470c7594b638a9244e42059027021a452c6fc44ab8472420c2558ce8969b37b45a4929f18a92d26021927f1bd52d163f78f4d24c10056037801519b201bc00a8aed8a92444c057430187fa26da00ac01506022bb45a280a519412d1618083cb014a3c641e58379195e32140f18b4397f631b2576c3cb06f2017c41a87e91f063cd46f684f9212a148c5628dfd1b92078c5fd8da6958b1b248f48b4c86030f2c2a4929f2272102c27f83ef0fd23e0c1808c55243e3fc4625881f97f6313a180c3cb09fe0fbc3f48ee31f06102c2e083e900f6434c0028301243e03a431d85bf078e113c236881f1b550c064c08df0802b0054180884716cd0c0600a805f01ba0ebc802862522d5005600a83cb0a924a7c7c5913918b6102c1f4806d0446409c0868c5515ae1af48e6915f23de16e4311859f0a1e006c7b388a90cf249f200ac4ff07d201ec2a49139081600546f791e30fd23e0c90f8b9f1b5100562a49139081613fc1119027021a0fdc06e84ff07d20f2c3f387eb0fe21f3c78e87f71c26441c8b78067089a05bc20b8555039e1a2c09b80150b42028c311850f0601211e5769004814f31749308c4e80df0f2c036806f06ce268c27f80a707de1fa43f38f350ee62b146dc8b7f239630d45a18cc30fb22fe46938ceb08c20f9c423807d1db61fb42d28b83227d2d0e01b8b7f07960de47814ac586ce02ac27f83cb00de0d9c4d180a707de1f9c3fd87cf00da01ec1f58b4916c62e048e584ff07960fbc3f387cf0fd217ac6198b43168a2b125b1cb6d19f2470c44e8c2d19c200dc1d6911308ce0e0c2a38f2a96930fac03d84ff07960fbc3f48f350b8211841e385a5199a2d248898523265e17225a4d1cb1855029e66c806d1692029c8e58cdb210230aa053ccfb2102029a5a4ca0119b528de1158a6c94030fac2da861d15ba2c4c5004a1d986e30a403d8ab8940328748958f3293470d9c6668a0119b9236e311850c86cf01bc1b38a3711b611643b287d91b6d116646d8a370bd60f2c4d184ff07de1fa43f387cf08b202945a48d8b17422e745624b4989fe0eb448991bf1a86106c57d850d0c422bf222cc8db1346472c51b8c59187a13fc1e583ef0fce1f3c3f491cb00da2d8c20d838f0cfe17ac5a4845896c703ec1f5803b00f20f2c1bc8b632106113c1e38e550822192c1c44ac5883611641c749a3946e3d9427f83cb07de1f9c3e78c4d238636da46dca3711b6))) (q (q (ReplayFast.packedGroup 6 0x169409291d503fe00ec97783f10fd23cd47a885c9262a148c343828f05361a14780909504fa412c16c8027241e06cc04e859f0c2509c66e5836307d60fdc3f78f4d04ae08c475b8145209602e45e88e54802b000c07a846700f2049405683eb078e16ec8ea9129071611641148577212a3dec00a4263a3e630f207cc57703be26ca075c1ff007641ac2bb9095075e176c2ef882f132e2ab458481df03ae0c1c63840a79d72468c977846700f2029a05fc77b046e3eda053d0391eae050200ad05b23a1000e00a800322522e9200ac2630aee005400185c507f1005600a909f00062e9200ac07f071603e40064003817e029c1fc800301d60f2c27c83ef0fde3d347888d310f92029400a40db8172042a053c0bf07f2098c0018bfb079642fc3f78f4d014e439c06d8dcb0f923732053cc5b0f92029a06dc3cb217e1fbc7a6836303be080c12d40bf87f202fc41a87e91f063cd4138800317f6427c35040bf871601fc22e88350fd23e0c79a827107f2000c5fd80eb106a1fac78e87e70f9e1fa47718f350796313c5db8bb3220e037c0ef800500ce41e405f80db040e498c8848755046a1ef220ec45109be21b488e43f9a2520fe46a080a507f2156c13143f9883a0fe413191290cb634c405280f5007623e41e590bf0fde3d340eb91991a75196e20e83f904c603d41e590bf0fde1fac7a68f1d1db2316c01d88f903ae4664627441da252098c1fc8f65079642fc3f7883d083a196c9228c7c8cb7439c6de441d879603d485f87ef1e9a1fa47c184f900da34e46dd8bb1083a2b742da846f08e2419c91e89f5044a36ba1fcc263031a098c894865a877b1f9c7c243679e6234e2136c5ad0413082475f40f5879603d41f887ef1e9a0ef41368367031a366c8d18d9d24d6077c33d436784da2eac01d806d077a01e403f838b00de0fe46d38c4b05221524021838924fe3d5c6d2426d879603d41f887e70ee61fbc7a687e90f8a3b8c79a83bd17f20d9c0c6865b234603e413686a1814a34ea32dcf6501f106361e583f10fce1f3c3f787571e9a1fa43c98213031910760ef891686cf00ec3e28ee31e6a01b41c5807f07960de403791a306ce107469d8dc917723c0c148441d871601fc037826d807609b21b3d29f1ef90c2e0ef926a84db0d8c9358111039e085c76682cd0a464424136830a81eb0e2c1de841d00be0d9c0f180f50aee077c84a85230cb6078c6d48dff03c62f448d18dcb00da2a7c2ae8df681eb017c1de91a31b9600ec036838b00f236a46fd8bd1052215241c484ff01ea3d5c6fb43678716107403f90eb06cd107620e867b989602948948d36883b0ef420e81e318b639fc3f3877317f234c20f1d1a30076409c7f1854f044618fc24a84991f7e1a0c34288e90bd216d43a781e30c51107620e867b1a62316a33dc38b00fe0d9c1de803b20d60ab403680a507960e2c6268b4f040241945678c5c855b34e41568d3a892316d42488adc8aaf15645f643bd877a000c2ab867b014a427c6a7467b906a1f9c3b98bf9077a000c5d2462d8dbe18a22abc3bd00fe0e2c00680031b4637bc0528d4100922fe498287770ee637ac6f887e710fe155a2e2c38b1afe37ba1dec07f071600341de80f98aee0e2c07c455b98aa42f46da43bd80060ef403f838b001a156c05645b1a0261d8a2adc5770716211c6f743bd800636d403f838b001a000c1de8c551bde299476c8df11e3a39a43f585579f0a37ca1dec07f071600342bb8003153201b409791d504520ef484a440d87963882025c67722a1000e001804b1e221ffc41a87e91f060f2c1bc84572156169420690831a610fe694f8da68007098c2bb804b07960e2c0018c4b21ce36ac3e48da901f34b5c327400384c620d43f48f8300960f2c1bc84572156169420684f9243e044c241865f106a1fac78e87e70f9e1fa43c083cb06f2420c2d88c5b179e037c0ef8b87220e000c033855b07f203e405f80db059d10368138fe30a9e04342058fd72399098e03f838b0019012e03f838b1e2201b400685c50ffe01fc1c5800d079642fc3f48f8309f2487c20591510a463d941e590bf0fce1f3c3f787571e9a1fa43c9804b04260f2c85f87e91f0613e490f811308ae120c32f878104c61fbc3ab8f4d06f2075c8cc85850b0219ec2ab840d0d4117162e28d9b10ba312a2e2c3cb217e1fac78e87ef1e9a1fa43c08f8309f20de422b81132156487c241840b22a2148c3168a25189a36ec06f81df0b8a000c033825b02be45ca512c3cb217e1f9c3e787ef0eae3d343f4879310ba012c1098c5a8c5b0f2c85f87ef0eae1fa47c184f9243e102c8a885230c5a439c914891783ae3132316c3cb217e1fa47c184f9243e102c8a8852302261fac78e878100f2245c5d88c4d1b7a037c9888003208618b248bc3cb217e1f9c3e787ef0eae3d343f487930402012a3ffc0a51a6d18b662b91891b6d10763168bf8877b148c03c83bd0839196e3eb8efc883b48f47178c8302f2010c774802f0402424a1dec5230f523d3478e87ff0fde48a41fb84ed077a010c7748bf31c8e4c4472143bd96c2328c9888c9e86770ef48cc42ad83ae46647a687ef106909c627c8ac4831b14ac025c3cb03ae42142c0818d0b0a096c12a867f0ab6097432d82ad04e20cec3d787b3009610741c84857960201d4511481f875e20ba00ac0151a91) (ReplayFast.packedGroup 6 0xd9e30f89be861f3ae401e838924d2430a138c4df252507d678e830e831f10447f1418d88c23eea00cc019228103e62dc842c81bf16bc2fa402b8c46457a00bc017005603e2053c4030851018e0fa825a802f018c85e8016807f11542d94017800626e40318017079613c41f787ef1e9a037c05387570fd20634036802b00060de401f80ab03ae111c56e807b205a0f9c2da851d01ea2c0c26383810c3633c42aa868d0b0500fe0538063002e0f2c27883ef0fde3d340eb80df08ea063401580030a1200fc100825b06d634b430f8856807f018c00b83cb09e20fbc3f78f4d03ae037c3f387fb0056000c228927f096600fc09b836704623adc65b40df802e0f2c27883ef0fce1dcc7ee80030056005c1e584f107de1fa4771818f01be0fa403d80a7002e0f2c27883ef0fd23b8c0c6806d0056000c1bc8271170a0e04677846d028e0f1c28e85a5248d0e067c190ab243e169420583c7211e44fa138c0170796098e2788f3f07dd037e06f8017079613c41f787e91dc600ac0018bc71a55037e00b802b00060ed466e40a78056029a00bc18d0056018c2bb80030716037c61883af04c609c461c838118662ae443f801718764c843468888870324a413142718eee018a131c0df0716018c2bb83af0056000c0c68c31168e17040368c2904c62b7450e846508c630cc21484e508362bec24490670701098e03d80df0716018c2bb83af0056000c0c68c31168e01b461c8559254230cc1f48461078e16dc862856f0702174458240df81be018c0eb82010819037e0c680df04e201ec001802b00c613fc1fb87ef1e9a075c13185791a3a254c12a825b04620dac07a8d248af316d48778cd684c7018c0eb82710b6a0fac03d800309fe0fdc1e3844f0fde3d3413181371312111e118836784020952138c4ff07ee1fa4771802b00062f1c66e40df80c60e2c27f83f70fde3d340158003197e075c8cc8cb90dd23cfc663820101be096c660836b257e3322131c4e509663c9c1fb418f978e331a0c6c18f031a018a0c7c0030056336a06fc3cb09ca49fc20d83f7001600043f487e70fd61e4c3e787f7031e0e3c2918579088e44fa015c063005600b406f425f87960de441a820d0b5a1fa43f390ad0fb63cd477180ef0f9e001400087f30b9244241c983910d4614a4292825f0cfe49ca015c02b055a20d2015d1290056098c1e58835040a42b43f4800500023b8c76b927f1b6a17046de8d3900f61df2015c263106a1fa43b4802b06ce3912015c64f04c634e4015827118f500ae13183cb00c6000c99790ad1a7220d43f387cf00020e4420b927f00561fa4327822b0aee0de432d8a7d0c562964039932111a210f453a465b80f601347ac8e4917ee3c0a327c00304564cbc03185770c4a098c031857707960e2c41a90ad14b21fa40028001075e01d47718ed7138e27bc726857b0c9d18be08e8ad68b8b187c818455b86ba0c0a2abc003196d11760018cda80df1b3c3a6406380de098c03780631b7a116687487e907f31da4771826887eb000c66e43b5876a0f2c27883ef0fce0de48de42918cf210520f5c037075a0a42031c06f00c607aa1f6c4f107de0ab63f4876917150a461f5807b07060e1420985372629018e13183eb00f6000c6dc82ad0522018c01b8a0b075a444c1c185470a6e2ec498a406384e2018c63d427187960de41389323106a2d4c5ab802b16d10ab600183cb055a420427f83ef0fd21da41b38e45265e46921b3c219234a36d2156cc4d00c700b403182051ee507ae037912907960e2c1b381eb1a7200c481082110ed21fa415683f526460fb46c58d951b221b7495f43ed806e42041d68d991e1236320f5c2631b7230fc016827100c635740f58f7286cf0f2c69c80311062408410887690fd20d9c1f68fb31b090fb61e5908126463cf42788d8686cf0f2c85f8c44855b0f2c796429180da2802138c3cb005a4c8a131c0310c5d07ae0ff90c881f3000c66640f58b6a1f8a037c38b00dd03ae1e5821925b1029e0018c2a802b0fac22e8aa28007005400180f5024a0e2c8ea80a7014a03ac81380f90aee425431285230346193c1d78f5518b503e600180f5024a03ac813838b014e029400a83cb0522425429183b91bf503ae00180a701ea029409291d50076005403f838b134615dc84a80f920d6152c14080ea81f300541c5807f0006029c4d1857701ea029484a812523aa07fc31280f92236207a07cc38b000603d405380a5002a01fc4d18577212a148c09291d503fe20d43f48f3520ba03e440f40a7800603d4092803b002a44a41c580a7204e41ac15681ea814f000c07a812523aa07fc00a9129079602b405391a3253e098c6c88d970aae372a131c38b002a44a41f640a78716000c07a812523aa07fc03f83cb1346029c6ae90651b2d029e0c68d38802b44a400180f5024a005405282632346409c94f82711712029c6a142719a8a13b41fb87e70f9e1fbc7a683cb1a8e34ec935864f08364b22131c38b00060054052803b22521164131906b0559098e1c591290006005422c80a5000603d409291d503fe20d43f48f3506ce351a00ad129000603d400a902d08ce2b741318d42802b000c07a812523aa07fc977846700f20f2c1c580ad243a0fac1e3801523463ae41fc84ff04e1117698b83ae87f33ae48d1846700f20fac1e385bb0b7a)) (q (ReplayFast.packedGroup 6 0x42e4291826b227d095e72084f504ad111e2da844715b918be2da83eb15ba282c58984c10d6a423c834847284af04748d2876f0eda3d347d0836b04ae411c0b845f588be000c69f85f50c3e170404c8003040a1744317865b9c7618b4744462f87d616d403d83c7089e187c3178e4103ae05e43ca8523227e102c327c11d25f918be6d9862d80620dac0eb87ac8beb170404c80030bea34fa222cd7b08ae11122fac61f0b6a000c03d83eb078e3f8c8e4844f0a1e08142fa8e8906d614043468a6f15d2188e11083728beb13d47f1840b25763bba2e8c2050006201c62945c7851e1a0c60f8b03260e081453b44c78c0a131c28e45c5846e08048ca45b3a11247c22c1c4730a3e15e620380288ad7005c7e48fe28aaf01cc40d4525897e272a05fc73121e1025605f809489ef479c30a44b387221f1a23cc46f085a45441e5cf890bc1026604c83ca88bb0afc9844445a05a3532216c07d20d20f1a04cc0990006379212fd30108f23262080c41b15b503ae0d981c914550266075841900060e2c22e825f0202000c6f18add014a07bc00185b508f2026404dc44522a102661c5809b07d616d458980031b8600ec56e854b0bbe1304140835701160264154842c813302648344479a602075c63a44778d5e1bba04dc3eb0b6a2c4c56e91d50bc604bc834829325e63bcc04d861482032b7405280031b8616d41c5861f0202176c84a410180763f348ea828106e604bc23881010dde292212fc22304be271222fc0031bc5117611280a5071627140f7845d26020ebc4f5445d8006314a22ac51f0052101c05d4453a05a1c4c0a28303003e040a223c54f1fc6111652685e0885b25644a582ef129110660018cd287eb0fac03d860513960d744e6439395ba17ec22240eb81d60e4a1e5c0031a7d0e4e00182011b6503ae075805f015a017c001838b072627146f2439383fe0fac03d803d16e6345c5b8854f1fc616d47e683c70406179c1ff8dc30d5e09dc32988d90bde0604290856b05e606d21c8c2971de6224a137c5b5204e187c89686cf1cd22c4c2f185f708de04ba12fc1f9014a345a0fcc03d1fc616d47e6844681ef080c6e140eb800634fc0018c5301af029466940178b6a0884953400d8a9e0fd2001c0d70006208400b4003801a03dc1e58e7f03f203ac006810f023a03dc10c8017030e0f2c3f487e70ed21f3c041800124fe1a041c983910832000c2d68f3504320f2c1bc87db0b92172c288865d0d46117c3ef88190fca14c48728bd28007003407b82190fd21da4041800100da03ac001927f1e6a043c08e8017006a0f2c1bc923b0712104412f8bc916ee350a12fc0171d72097c184903900f634da12fc00d04be2f2a001c00d023a000c5cd927f04bd03ae07b80eb001903de07b800d079604161028b5881ef44a4082806d01ee37fa082c06d01ee00341e58455020a10b46e54105802e00341c58453236a3ae40368d4717a20fac960826f0209115603680f7001a0f2c95a8def040a435404240f7a2520f2c00b800d01ee153c7f1845508ba10b46e6445d831e3ae42a78bd525951156006801700060f2c2da83290b6a115456e80aa88ab119c246888108a903de07b845c84c309847ed445d801a114c08e8df088a700341e5820525b103de00b800d0796114c2da8fe30816153c22e80f708aa1af4317842d1ac911762da8fe3006a2b741ff845c88ab11542f3445da40210547e6845583fe4b62229c017001a0f2c2da854f0442179c35e8fe3006a3f34205862f1a82111e20a83ff15b910b610a92da84c318b489b400d84c213dc001801715da000c66c800d0fa60982006c003196e000c66d8261000602bc840842d002e003403680030796111c27683f70fce1f3c80d8cd8888f42040c7854f1d72349c5bc855925962fb46e3442d802e3f8c03d800d00da000c1e5846107d20f1c27f90c507ee2dfc3f7883d24890fd6374932684c30fd48948260876b01ec01e801484c3000c65b83eb00f6098410383cb106a1fa479a800d002e3ae401e800306f20ed4206c44f15990ed603683c70b4a16ec1da85c8820b119c09383c70b76395498a80b90812417c082426184c211721f7c073126d0ed6291838916d64c521b4c3e708c229f428286e10d123e1a137c07b07ce11840a381271ed21bd405c830884c344a41e583f10fd21e040018017001a09842da806d19ae155c56e846508c6119c137926d16d6333c2fb832984424a92137c003199509862308add196d00368948003196e000c66a800d00be035e00180ae807f16d430f8610801b00fc1c5800d079642fc3f7883d0006491466e403f802e00f41f783cb217e1fa4001837918560ed41c5800d079642fc3f48f8309f2000c01f840b243e336c1e590bf0fd201341f58ee300f6000c1bc838b210616b4103844f08ee332c66f81470e0e147426c82310196270c83c403f879642fc3f48f8309f20de40018017030e336c79a8f23081a128c2f587e70f9e1a043f78f4d1dc600fc84185ad22e2081c931845304c211dc0fe852506d211ec3ac80d70f5e219c13786fb19be1c1c558899b0652298a206cf3508f10fbe2da83eb079642fc3f48f8300f6005c001803d078e3f8c227840b07fe475c20a88a704423f321daccd719b6114484142618d8e14a42e341fd84c207f21b4c1dd06d2096a1c0c2210b89) (ReplayFast.packedGroup 6 0x12c21cec0af01230244207802d1ba20244207839c855b0ab473f439d805a36c404880a501220e74207c40f00f60f0c812440f80f613ba1cec02d081e3342108cd57042238f2048c09101563b1403c803308be0f8c1d4839d068d117e2da80791d0e212c02991c107520ffc22f886089df0f8c2da91c123a621341e34091a1020242253c2370d3d0cee28184ed1ce904ee601885317b102460168091027638c46b58e5f046e0cec70684a71a0600cc734906b1cc6396c1b585010cd9129e0168e5f03ae3be219dc1d7005a044477c8d02827700b419d84a71aaa380427f83f7027608dc89187e6894f024401684a71ae213fc0eb820107ee1fa43f787691e9a40849058cbb1cd235da253c02d094e375a19dc091005a044419d8cf31aaa13fc1fb8205046e216a19dc02d0222080419d8cbb081f13fc992433b87a2044401684a71a1200c48564111806623e2048c02d1ba200b4273840f01223554716906d1c010246016833b005a139c20784a71ca638441b18111046e0242253c4ff07ee1fbc7a684a689cf08041018e2c881f00b42da8edb081e139c6aa8e2d1c6a0d8c11b813f2351139e01685b51db6103c273833b9ac635c40eb833a89cf16d476d802d1bae00b46ea81d7046e4cc2253c1d70831100e2c1847308062cea248d11f1ce9117e02e84299e0a4c0c0f6828d08551066100919285b716d458983c726220b6a207c3cd07a235ba186c237059a0c32138c7e91f0609c2186c20302320c3494387c287970b344f343bb819a0a8a16dc46907960e220b0c40f02c1095e11091e483eb1abc78a40d7877640a42f0409988ce2b72049c0311b6500b600185b5005a035c03c90270f0a088c01c810d0132468489e90ef1722370c97c81f517be386c711841909de024c6a641f5805a035c97c8785013200e4111913d17220dcc001882d0b6a01e487791a103ea370c34482a1051e0a6c31b86410d0a30340a9827d05b604f425389bb05d6273a0fac02d01ae409c3c280990072088c89e8b9106e6000c4168dc30b6a01e487791a103ea095c20ccadd22ee124212bcd7b02a203dc09e89ba83eb023c0a8813b040626ea06bc257083100b606b802c81e7069c7868fd081af095c00180f303ea119c8168add1aae035c22f41f5800636cc2da825701e610a420c807921de000c1c5845f15ba11944728dc309ce0b740ea81f51816386c29982cd03de0ebc4fe41f584ae106447281f488bf000c6218edd1af507d61c580030852095c07984191a7e07d45ef8bdb159d07d61c580030852095c07984191a7e370c273802f177e2f0c93685cd0f0607d422f44e796be2d74567442981e6095c00185b5085201e401990ef20d6370c0528d4d1af611162748a328853000c1c585b5197a2dcc5b8807b07d62b7450090ef08c6119468a8d1320ce10a489f836708361fb48e484e71a3503ce222808f01e602b2108c20309e503ce12b8003083200cc8358dc301e604fc84387791022080c2798b75076e3b82079c00304ae1064019906b1b8616d403c90ef1c7a386c1078211027604443ba87811dc603ca279c00f1c05095e03f80ab04ae00b403f80030b6a01ec56e90ef08ce11942e38035241214e42798dc315c60b74416837321023f8c990850d091a123c4c3899112f6263c39289848b8f000c12b802d15ba119c2da807b21de42042e385d115ba119423384630006106c27490571c3a2f7c5ed906706ce18b471145d195ba119423185b500f643bc0018e8b1816303483383670c5a3a422e3ce3d2216380a2bcd003140114e61b3861f0a7a153499544f395ba1194231807f0b6a1ba41108329172217942fb83f50b8d095e0018c53106200b4001838b04ae35fc6d9425780fe000c2da861d219225bc37482270b6a18744b786d30dc6063c29c808397862efc329402d89e602640168003219242040ff8c531ee627a43b3402d89e6026430e85b5000634fc03d83eb0af2314c021802d219225bc1e381ff01061dac78e825722da36ca2e2c1a71dc913ce27980990af210643c280031b6601946294579a1020262279c419013218742da80031a7e2b74242c54322a20ffc2a1896f1f12454206bc0d71a7d11de1e3896f04af29347f142118092000c8178bf91c35045e2da8fcd0bc6179c30f8476813302640018dde8133117c08b80990422095a222d02d04d7000c3ec8de084af000c6d9421183ae01241eb85c4822f026404785b5200a153c7f18117204e088c8e692a70c3e02b403a80e90d4e006a08bc0990006106408b8dc302423f9a08bc099083200f47f1854f0b6a08847e685e7040a10541ff804907ae000c7f38237021a045c8ca8da1039e4a4204cc5c100060e2c04c807f0bea08446be84471b7240843b5876d1e3a3bb412b8c9904be327212bcadd089e3a0c2da826b227e178c2f0840b044e1af436f847f09e63a5a108c5f50b82026403f85b50006095c6bc84451aae00c410881d72042201c3b78c430f2e12146ab90b90a462a0a242cd83207a1a345838075145d11162da854f1fc6005c95385e10816370c0ff86bd024202143b68eed1f02111424242578b8202642e8838b0006170404c85f5088e081456e844f07d601fc2da826b0bc6178411386df04ae196a135ca0b009a00dc56e807b0a7618bc420857884af013408e91a50ede1e5c12b803103ae))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc3f78f4d0fd2048c4a78db7221e05940314041807e00b40208db081371aec16c404180da0e740c4902d0082040c0e54041873a0624036803f012210b40208c7718e230fc8168c6101360c3463f4041807e36d401f842d073a06240208079204a01b423481a707c616d43188452808301e48128469034e40b422783e300da16d40ff863101364c048339151081601044ec8d610f1e3822020c0411aa510b601f839d00da06248168079204a024456482db06e610b463f8c7718e231843628365059a080c55e8a430bba2aea216c06d03120b6c1ce8079204a40b45649203012207bc23481a707c600fc216845380f200ec8338116885b0dcc21693011c5e3814166836313f50b6e1ce807907c6187c01d82da885b07fc98084f9072f20b47b841898312024401f8c4c83130e7403681890307040c0c181ca820701e48128059020617320c4c39d00f20f8c01f806d0b6a00ec0c48117072e2fcc2168e051c8615747174397812202b41ce818900f20f8c01d8117204a01b404885b500b2480c21681ef09f2100c35a86af0a120e642c14189812200fc0ff81891c5e2a647218347879a0fc43f78f4d210906260ff803f09f2251c9808f70807f0d1c1ce806d007e08940c480f307ce39a4048802d0b6a114c7368a730a060e5a229c4f900f20f1c234806d1e8a1fa47c189f5177a29021cbc36b04023dc21a3c06d007e09c40c440f38b6a01e41f383c708d2187458980f284e30e742da807907ce0f1c23481a7044a024401d8fcd015a480c8338aa683130244016818918a202440c48c5501220e7401f8e6900f240940fb81ef031247ec11285b5007647547e6810d0a1603843498c57229631640eb84411181062601682711ba60e7401f822521920e7401f8e6903110cae28584f9142509c61ce803f1cd201e4048902503ee07bc285827121d637b2138ce6900f240940fb844f044a16d413842c980b200ec47c807908aa4092138c1d509f24754086803b1f9a284c8a9869311820fdc3f48f83088212020c4c0910a1606220fbc3e30b6a18742b2919a831313e411281ef260208044f6403f812200fc056411984e2447201fc39d15ba06248168ac908d201e40d3802d007e01b427380910b6a07dc6458b5b1902319416681190592187478685e10d821b6464a836506e62aea164c1ef191e075c22941f783ee00b401f84e703aa0e5c6e941f7873a00ec0c4806d15ba00fc03c8091005a16d45fe834706560eba0c4c39d07d600fc048802d0b6a06246458c8d16b632040fb806d085a0b22229c94b0116279a195c61d09090626016803f09ce0754195836303120e5e1b184f91ee10cae0168dc08593047c58b915083ef157463241899cca13b47b8403f807e0e740c484f3012200ec81681cb00f2409422783e300da16d43188ac92622045c0ff82c914e6320c6348c4502f208dc16684190f3607da164c0790076045c0ff9151081607bc164832b03ae0b9c4ec861f18de1e3c624432b988e1e3c63642c99882114c7b68bdc8137187c27b403f81220e7403c9025031240b402c85cd03de480c23481a709e60f8c03685b500764c441a39151022e00fc329809b072e19ac33c80e10c3e0e941b982c90ad900fe0ff832b00f2409481680590b9a0f8c2da8569224a130c25c86110c3600fc2ee880904620dcc045852103ae25442d984ad194916ce4ec811318dd14869098c6c865701e4812902d2406113c0368c830d9613e4988915125e239fa173c9ef1406022c4aa82ed05ce0bd44fc8a0d14620adc19541cb80f240941f185b5124a18740e541898312147a229cc41233e10620c1c079204a11bc23883e30b6a18742b28b1323363c342f086d903063ff20c4c39d00b213cc03c902507c602440c485cd03de00ec20186390d6a1abc28484ff08a60e6454c919f06e61a4c29087270d8a2bac599452183ae32c2229c50909fe14841ccc5b50c3e1c247074189873a480c03c902507c601b404885b508de142427f810303de00ec23c842d0c3e045c0c485211532047c8cf410380f24094237847124060f8c2da89250c3a1594786824121ba178476182d90116114c03c90250116187c2da85df0db2040a1cbc3e307320e5c2618b8d0b66186a28fc091015913de1f185b5162601e48128469034e03d43838611039a15a41218653069a1b6434d874c89e7024427980ac88ab0f8c02e88610a3e034422a41cb8aca17340e584f689e702441ce8079204a13cc02c85cd03de480c1f1806d0b6a00ec2e89227262211a48a882db082a038430f86790cd60dcc164856d074a21c42618b8d21fe186a2b6d22724060f8c2b68601150d17461ce803b00b213cc03c90250806174485885db025e47522e8c39d00f2409427980590076100c1f186af0d6a18e42e685b5039a178428f8455051a44c4068914706fe1424973440387c6100a2e6c3e30aca3b0c1d286b5216d171e2f18891240906262ed91511e92141c20a86790116253c4ce818912ed160e980852186e61482279c09109e618740f7861f073a01e4812846d0a160dcc9808ea50a4320b450444f3873a01b423cc3e30b6a2c4c03c84792049060e1f185690a42060c27b410387c62c4c23886ef1ffa1c242b485210d621854013809d020513be7fe9024899716d430e8b13078e45d4895836688bf132c1d2440f882e) (q (ReplayFast.packedGroup 6 0x16e0688430803b00fc00e812f261e0f8c2b28ec30d5618742da8893162615145da805b10e21c1c0d785a12012199c81d8a150ca5016e30e83e30b6a15944498ec3162615144928bb521e202fc39787330c1a02440f381af084a016a097c01d0c3a260a044c2230155007616d803f003a0224057401d803a00fc5da83e30b6a0bbc0978f2f1ff104be01f801d0b6a04bc17cd1cd015d04be01f82ef176a153457b812e85e31ee407942ef85360f8c2da829f2406090c57f412fa04a2b7409742eb94ba233a0e5c13f256104be03c80aa803b0b6c00e40f781c6206a054cae714da0944511401d807e04bc17583810a1e02a401f812f04422ed42da82eb0bc6179c98786e50daa007407b8652803b0f8c210846909a23a1c267801d03950bae05480af007e4be4056920307250b96234843a83570afc12b419d84ea06740d583ba8207153c8e640a9820600fc09782210b6a0b8c2f386d505ca16d47438add00f202a2081c03f025e08845da85b500fa409407b846f08e24c3c7fe85f702050b9623983ff1fc50b8e2a7803e84df26844d5872b1319093646c842a83b3255c6d6412f807e0b9481381d9205a04ba0ecc2e5007e0764762902700f2409401c8223176a0f8c2da826f025e0dcc28582f908e215342e391cd03ea01d48c18f490c0209320ecc03f03b215341729027176a4be4056920305e204ba0ecc2e500f2409401f8223204e0f8c2da91cd0bc61af4357861f03ea3c542f78eff21fa1ac40ec82e2849b093452b42e38b6a178c30f8373021a04bc76d850b06560b8c10182ee85c70b8c7a5872b0e3e295455582eb157d0b8e1018a51148e0b8c51f432b9b86371c20e8dc4861b0f8c0298183006a01dc430819701a2079217fca391b850bee3a98ec90e990be61f18053030601f47ba82f085eb1a643a642f180fa13ba0fac5dd03ea006a0fbc29503ed0bbe5228a3d05c6292a126cad1049a2a3a174cb8d00510b9e44f872d131d0b261648ac115360bd455742e5815e0b6e7f4803e859326644be82ef12e90a5617d897112f20ba44b9429386ba272a138c89b2552258a108c9af136226b20fbcdc31b9e13f40c441d987c617fc98583a483970f8c2ff845e835b051418141898e4e2bac599871d15d1060e34491f881ef0f8c901863081e70734121861681cb0ff41d240918ea61c0c7f7406585e225b4996895c80c72cc4596872115cd01060208a4905fe2aa41758abc80830d7c1728a48807f00fc0168dd1073a01e42da83e3204a010455c846300ca18742b28ec31126018c2654065873a010403c902508ca16d48c38065044a04a437492a501220b7c048828906963c2c19c4091866e0cd415b8f0a80cb00fc0488c53007e370c1ce80410b6a461c03c8ab901ca0844072803f00c903961ce803b007e370c048804104be07bc03c902508c611942da918724062d2c8338ac906ce45444168373106e104c14089f680cb019469f4041873a01e481283e3012216d4020861d0aca3b0c44980f7044a39a47e881f7261614942a080f308d23e4c20a80e50b32206a07bc39d008201e481280f70b9a01640e540f78c3a0f8c2da8565112601e4812846d08de060c031c295052644ca020c091007e314c04880ad00c60e740208e69007e024412f81ef00f2409402c92f304e20b24285819306fe03847a48ebd1182110450c406380820e7401d88f8808300fc6d9839d0082018c01f809104be07bc03c902507c62b2407b81a708d216d4318839d007e370c0d6845300ca062207bc39d00f240940318ac90122010401f825f03de064c2918dc303b203dc0bc8203161d03de6e18d4d01ee0f2a0ecc1ff031205e45874193a1622e648a84189811635e451d8d4c8083018c02c839d25e600fc048825f03de010416d812f05520622020c39d00760e7402c8079204a0f8c20185090d6a1abc1cc8040831320b41b9894c80c7147c1ce8079204a11b401f809104be07bc02c92f308f2187c2878041905a0dcc7a48a08807f0e7401f88e50a3e0244016839d007e0104036806303122b3c2ae8bfc831300fc04c804100da0e74048802d17b22b3a031c39d007e02440208079157201b40168c05159d01061ce8079007e2ae403685b507c6409423180410c3a07dc589853506cd01061ce803f11ca147c0208091189a01041ce8079204a16d401f918724060164048806d03de118c2328ab9260200ec833838906ce1434209848d23920dcc57b85e1224a131441d885f095a08c46e792131c1101061ce803f11ca0e7401f8091008207bc62c8079157216d48c381d7204a2b24627820f05ce187c1a38c6b19560b341b2837313f501061ce803f11ca147c1ce8079204a16d401f91871592480c02c809100da07bc2318465157200ec833838906ce143441b8413091a47241b9808d15ee0a042f081ff0ad24494262883b10be08c402081d912a212b46e789f705f2064c12a404183aa37d42768396807f00b401f8db1073a0104734822500da01e4812806301e607da031c51f007e0244626803f1b6a01b4020827100c5040e37285e680c70e740208e690a1600fc27c809103de0164980832b00c613e411289ed14460fdc3f787570fd23e0c6dc8079204a0b842da85eb007627d420185230bb20dfc35a86bb0b0a289c50c8a2913fe196438c834480c70fdc3f58f1d00ce) (ReplayFast.packedGroup 6 0x26e1f280590df20f3427587e7013612d43fd82310aaa217c25b83a481370f9402c84eb07b21be43f787e7096a20f43fd85551a320e941db840e80d7354c4788d6480c70a94175403f9b8e47dc705402d80c600b43958723167d00b60318af90e3e2bd200ec09b05ae01f41e3400f805a0074007803f0c3a02fc03583eb0b6a01ec58984770a6615e2097d29f0fb904862318140822f4c044d9411584024192084c6890719040e39082b081eb0f84438402588d20092079c03d15c9035e1e085d48153003c84c4091801e402a044c5ad04e5014602881be80b70a7c02d406b807e003c3c280aa80b70a6c1218aa0804b02dc211400f805a007405f8089001e1b7430f803f088e00fc007861f05c616d492780aa802f371c8a58dc2801f00b400e80bf011200fc02d800f204e0c9c1b9400f80b600b400e80bf011200fc2da8fe3007a153c007807b07d62b74357848d0ad63f2404885dd064206d40e486ec801f00fc802854f007a016c016801d017e022400780170dd22ae478f80f50049005e01f83e70a9e00f402d802d003a02fc04480170bba035c054817f00d5003e01f90050a9e00f47f1802d003a02fc044805b08fa16d407986d30dd2126494e8f1f01ea006c2ee800f05e103d638580eb857e256a007c3c903ce03ac0078e5f25b23422079c02d003a00fc2a7805b017e022400b85dd015205fc1b985dd200a153c0d5832112b6006a054c54f007a3c7c00d81b5057e02a446c85ef2089005e2b580170c8e1aac3858573035d02462ee801b064207d2035c06b06420ad416d406b8bba1824768875f1e2a0b6a012c0250365016e035802d003a02fc044803f00b601ec2fd8ab90ad617740fc405b807e01ac8168fe3200a472401e805b005a007405f8089012235fc3748ab909263c1c07985dd00ea035a079c8831c2e373c166887c812300fc03583e7005a0074802803d00b602fc04480f30bba035c03a809081e716d42b586470d560dc407940d787ce16d400d81b10ce618c4012818101f2318a054c28f053e07c2035c03f00d6007480280751afd01ae02d802d003a02fc044803f0b6a01ac2ee801b1fc62e4c0e480d701522d9c81340d78da61ba4477830e815300fc016801d017e022403585dd1726009402d803d0036210c054811703ce048430185071e924ada054c02d003a00fc05f808900d617745c980251fc6016c00d88430ce616d419683170a0e3d2420a83ff021222541e386070152259c537882903b102a64f981e9141101ae02d802d003a02fc044803f0b6a3f8c00b806b00f60fac56e86af091a15aa035d2a703fe493c19c8fe323924a9c0ff8671007a02a42468499092609bc44183c7001e47ac14490f100c64acc0358dd6801f493c00c80eb01ae003c72940a98dde141c7a486ab00c501ae1b28aef15ea15fc506405b8b6a00b400e80bf0112176401f853d0a9a016c2e2807b0205016e016801d017e02242ec803f0976045409780a9058a065c0558079204e01ac03a8071034a03d402d8497121902a600e802d017e02242ec8115007e177c09d81330156409c24b81551cc60cec054415581524acc1b28203149d04ee2ec85df0dd204ce2858f49015104be00e802d017e02242ec80ad022b16d41f58add0966130207ac50b1e922c0205fc06d17fd022600e803f005a16d404483e7025e045430f80f50e0e1ee411884c1039a18448e68367070217a40e4857303fe191c16c8a35037206cc09a8035075e0b2405f4115825e00fc2da8133007e02440978089022a01341c9921b051e0dd2099c6230bcd04be04483e7003a16d4097861f0e0e13042f0412f811200fc2da809105c64734097815500f6013455c921b0a1e04cc77f902d0bce17ec56e82df0442067c26381310efe07da099c08902aa01ec55c8091009a486c01f85b505c6473401a801d005a40b42f385fb15ba0b7c11084691fc6472409d813282ab00fc2da82e3239a02aa099c1991fd61dfc099829512a2394a09dc291003104be2da82e30bc1045604480ab205a00fc2a6853d07ce007401685b500f22ae41e381a708d20b94957813b1801040e05585b500f21712048c01d075e401401f40898b6a024430f80890bc102669429054811300fc08180350132024430f801d0b6a14f42a6819b011201ec1f5804d0a722b740148b13022a1302044c03f0112026208ac6b51ffa101c2394103813200fc11180ae813344b4048c01d007e00b40488035020602648d18223234204bc081803f0132088c8d18373022a4acc17c836504060caa08ac103007e026411185b5239a468c2a6853d06e6143487982f902a90266081803f012200d417782210156026456e83451fc64c8424485b50bc20074016837307ea0454097ce631cea373c2ae8e16822b0624959812f0256045410843458a7a15342ed932a8673398c6878d77046e216c248400f822a341c65d800f19c9045608a8d9e8657294c3928a5082ab05540c4868515ee225217cc5b51d7a179a081c03f0b6a040c00e803f005a16d417182ef044202ac2858f4906e63f8c2f083f52392062409042ef85c616d42f342db8b6a06d4792845a83cf080c1028cfe835f1edc30941219a1e10e4090405b880a016a097cd0709d6340a090ce631cda343c73a8dcf02420f3496c40bf9ca633fc77b8c80812300fc2da82e305f1))) (q (q (ReplayFast.packedGroup 6 0x37920a8c41b12462c8c2218b0c81b318f42a94095845621e2028c05101b202540c4815101c2058c0ca91a31b86085c1b188d1120a022c44388a511d60c1c1768939062a23da0a8c0d922a20624028809502a200ec05692031696065475c91a30a7e370c57b821706c603840b188d1120a022c1b984a10e8212720cac1ef04be03840b188c28313030402880d9012a1424274819504f6325c0c481d8832b07bc12f8a2282a30ebc07081631221025606c8051018206540529165012a474c05283a900a600ec03c82a502a2066c0d180292606223c7bc929b10c206ea04ac50909d207640ff821f0312370c6bc83db012906560ca80d8812b02546bc4195814a06520a8d1a1039605444e041959ba209ac69f4189843e022c6e1811f13410366057805101b2072405591c108220ea477d8675078601ec505920320fa062202ec3a900a629b444580ab1352062478283fd111e017498181950851072606c83a9018206de28484e91601036605780510182036466991bf1bc6374401b83d308362bf41bf8075163e287c2bf857b16460e3c59080470fa207243b481b3012645a206cc0ab01b2334a0d4c7d72035036606084e9036e00dc1c1838900a2030406c8b1100e624bc2218437165a2c643348699051a10ba06cc50d1bc6374410c804d00f600dc1c183890a46106c15a81871d720b5c16d8a670352068c0398ab3143e248c12e866503ba074c22180d917821ebc59187b30e8e0d8456f42db901e10bc14680d10d32066c53a844311a10b5e52f8b0d0336488215ac09322d20a56911876e836f03040db8509237e0a5426e82b5242a340a15ad1bf052a102c10c82b0836f014406085091bbe137466982b508a200dc6f181b722fe2c9c03a8a230afe15ec5968b2b008e07240d941b78a4622340db908c856b374404991690ece16b48e34291865e0bfa028c05105220ad41d38f010a6e00ec164c0ad25c20e9c33e42b580a2030415a85492272102c6298dd12386106c3ea87f905750b1e1b184e2858b114426e86c908fd0aee06e84e908910ad602880c118a636cc76e8dd085631144327429180a202ba0b1c0dd18a50146060829105620ad41d68037253e212c0528f0100a2408c94d858d260601e409f824712763de453d82c102c501461d6891300a63c0494f8050856b014c42580a5075a4a7c6ab8d8107b20ad494d8555107d0ad64898f0100a301e401b888f1e0a00a4028893a85630a440528d3f1ba20a4494f87651b650a960ff821703c2370a14ac50905290a7e1d6829f26064704782929b0b12444a14fc59b22250a464108290852b396c2749214852302ac1d68037052a0e0c06081ab237e0eb401b8383009a09fc1488a0b08223bec2a385370a4611d42bb82a5160e0ac4428881314b208bc170829f1a06346c5b9841b0dc2194c5598b250d3a46ca14fc09322d21dbc7a085c90b9e16ac14f86cc856341cc55642a5875a00dc026807b1df614dc2cd8077058e038c7bc829d03090a7e3308655156d09fe15d827f00ed0a5614880c10a1213a451b42918426086467a427b81ba038449741f5954608420cfc411262a395498d4183a0c60e6a060c0c11bed02561b185ad046e0254378800b251a1e9a060cde10306067c0fa80c084e73c04489875b0a2a3dea0fac1f509fe09cc1fb87ef1e9a09ec8d18dc70616315a13dc3f70fde3d3428481d90116087c4d08dc7023e0c2c64f427383de09cc27f803b07ee1fbc7a6926b1446371c284913d025207fc12d80e104b109ce0ef81d718f109be78b80530cea21844f8824380a63c145c681a5260507d60fa91d30a4648ca0fac00309fe02948088d6e8183060c6f0819f03ea329c00184ff01ba42ec0ea8e7f0fd21fac3f88f351dc61fdc7098ecd24c6148c32e91510816113422491bb109e215412488190a6218cc289841f20f2030492d41f5814a427c6c54183815e37840cf818303ea08460558189875200dc03d89a907ca06243ad41f58006341c40a81051ce5060e0f480ab07c6014c1d483a10ad2060c01b806d03f22a8c0fa41f9806e228a0fbcf0522fd07c61d3856507c63f4c18e41e9800637520d7c03b074e2d2c7808913228e14dc074810880af41c402b419f9bee37840fb81e9035e067c056824310964a7c889852303f208440f8424383fe085c0f08dc68423084c84f81f98ea2363a0fbc1af1bc2000c738909f1add07a60d780ad1bc206bc0f483ab03eb142427f8b0083e3392c5fa804483d3000c7328e711ede35ba0d7c19f1bc206bc01d80a503d20f9402c83a725c227541d041e980da000c6028c8d217639fc0ea87ef1c6a3d348d183b51b8e498473941d9840e29b20d7cde1033e029400181af039a39c20d7c1af039b0f941d380590742158c970803b0cf906be00181ae837f148c10984a8835f32341038e6509f2142453690bb011607544d08e35023e46346e3419f9bee37840cf80ab035e02bc41081ab000606fa0d5c3ad006e06aa0dfc8151c6a1dc468341af80da21240018c0503d602ba0cfc0af0156378401b819f075a06ae96389e0833f000c7328d07033313e410c8f7f2349065e1238a92831346141cd41558de6281c74d414186c6085c5088833072a452209dc54f04f504ce11c820507f23e72011c12508ce269401180ad0dea051404f904a817f2ce438786b5078d) (ReplayFast.packedGroup 6 0x3f84196c12506590e5694c81ef2602142427f80e101ba230213eca05123615c40d981b1051619e4110827c864f0e24845802885e7003c02c83e5240601ec03680f9015e00ec94c83950c7e3f8c8029027044603ae19388d90bde070442f85a3175e0b7c9428f29123603ac17983a510c610847c443279fc6153c1f2807b01f201649018326872b02bc94c81d2872746845c64345868a00ec4f1438f80061ff46d8438da4c2393a1c0cb511a790dc6001800f1bb50d9e916816c82af13c40ab435b8d0a0d6a05fc625002a1c5c99080bf0a1a0dcc016434b868e141484b434786e620b4482434592c200ec02c807b074e3c04489875b228e14dc20890630212109c01486ad0d72007c05d409b8136005219dd20307ca016475c803d00f63f8c0c790c5201e0f1c94280579e260a3414c80c900ad0ce60018c9082af139464f404b8502104c025401f9226049490881572146433c827801f22890cb642f829d247d0cae1e79282864f2e4c4db8a05142909663448258864313b468e430f9cfa44ea0e5c5ad03960c3a04dc09b1f090c7678b8276838317bc0e042fb8d220bea18bc11f189d007616c86b900390c566ba800f1ae507c61d38f010a6e244c03c831d03e2069c084430fa17e434497187e886171c5c17fc621002902a6118855501510be626f845102e50bc61d48053253619448e042ef8b2e474a135c3cd04d506a60eb81a884f71da413d42eb805219340c242e98006374a172c62b001e18a2171c1d70f31085610a879d01090b6e36b86e702121a1c94d42d7800634f2164c39f230a0ba2162c2971fc10aee0018e6a8573000c68642b58006376a152c03721020ea48e091d300a6152c20a83fd02c60efc1cf429f9dea15bc31d838884f700c430c426f853a10a2135c3d12555097679a8f830d922b2c16242598d0e0e8a108c3bf0a2a3d7a0fac08b14d907663f38773094d045e276811683773cdc415800b2499045e4e883f68183000476f4095843e462a028c00303ae39fc3f78f4d014a10646b940199a161dc471b401580320054028805d8006376200cc015179a030402880950076045c02983a9014a3bec8e08019253e212c0dd84e5053e09fc580849523aa08a4249841105c2091c0fa805d0aee309c70c823703b107d62bb8ba71b2e386411c81d98d3a2a0454a8aa5152d06ee1d484ed245d00661d48efb238219d4029803b00f207648b2864323460064092808b0486133494d88610ae1006603c803b23820ea40b18efb014a014c8ea819b034600640149303111e3de40dd929a83b301e401d91c10752058c97d8efa822f025401d8117002a076402841dda30e16ec1f1846700f2468c75c907d262a04820eccc5b023343ac6fd405d84762a4200ac0510182046400a805d014a000c27681d8836f18dc3224119802a030402883cd09ca192c8e94019a382474c1d4805b04dd005602e80510182006408c81b70006314427683cd0c96447c3f587f70fde3d3427691510816038400a90bb01ba0aec0e781d510ea429488f87ef107a1fa4001806d00760f3405684ab1e0638e200ac06d007601e48d181dd040e000c0fa908524c2073c85280151bb507d60018dc083bb000c0ecd0111a79074e98090ba8233006402e80510182074c0ec80030232322c92e8e32823313b41e6864b22a2102c284888d02322c9a0ecc54922a2102c00184e50a12223459381191916139413d41198232170c8f641d38182014402e8019036d072e00391ec836f13b41e6864b212905ce97a915082b340446b8401980ba00ec00c8117874e3c0429b82c88033081c0ac805d0032030402884e5079a045c11491d514da12543259150822f0304028805d0032056427283cd07e61fbc41e87e91dc602b41f29203036e01b403c812902e6198c8b886e10a4645440e587ed022e2f1c15c920c83972234206849e82e70304028805d003213941e683f30fde3d340f781730373038446141b78182014402e801909ca07bc1e6930107e61fbc3f58f4d1e3a019c0b9c20701aa27bc12d808b04b10566056805d0032014406081cd03de13fc284888d14462a642d691ec803302b402e8019018201442728207079a0fcc3f78f4d0fe2384c8b8852322a2102c3f48f350076468c1f28b4b24064b840ac81b701c206e41b186f124c208c442f813702e6037462e41b9879a0fcc3f587f70fde20f43f48c4f079a43ac06e82bb1cb221d4255415987e61fa479a888d14da022c0ac41b79d7201e43f691510a4614fc2e48af724c9056684190cd24c50066028805d09fe0f940608509079a081c4468a6d043e022c4d09171159a148c22780e1125e05640b289e51ee22b9c0e7897f167a0d3c0dc801920950176028805d012a06560018cd0812b02ac057807b032a02bc02880c101564b1c1d4806d006e480c0fa83a9036d017602880c1079a000c02e809509da072679d8db0812b02ac10c805d012a02bc0cac1ab21c501760288003015e03041e6805d09da4c7c00093051a7a447c3f48219079a13b498f80071e72000c0368dd3032a447c3f487691dc6000c1348dda832b3b8c3b4803701123c0c1188aa080bb02ac05792c707520864028806d006e030403d89a924061d6c272821107362a8c284805c8313451c7e7885e82c7014c20083fd094a00a202eca6d00ba066c8bf405180a2)) (q (ReplayFast.packedGroup 6 0x16497980570096480c04a81dd23460f8c002803909fe39fc06e87e90fde1f9c3f88f351e9a384c7a38079007216b4766852322a23d5c3f680e110e600fa04ac095000a00e427f8e7f0fd23e0c79a8ecd0a4645442058dc909f637b204ac039040e00e42d68094817f02fc46b4095809603848c6810d043e001401c85c109fe39fc06e87e90fde1fc446880951e6a3d34709862b0e6a14243a185cb06ce235c25180bf8206234a02bc05721d601a600180051bad015e05683e500ae01e400280390b8200ec02591a300d202fa06fc75b05923aec2d1406981c2468c00280dd00721704312834a80af42ec002804b00ae061c001803903be05cc754405780ae0e5c7a24057830e000c01c81df1e8a1fa43f78f351dc620f40bd80051bf9012e0e98005800a02ba005cf4914d90016056800b07d601e4001803b1092012c002806d177a4c5a002c0050006002c424805707ee1fa47c1804b0a9244e420581e91ba6001400180390b82138412680148097002c42483eb00d203ec036800300f200142bb80391cfe13fc85d80dd0fd207540e88f351c6a2fa41e6917124c6148c32e915100961fb498a80e10ac224b2034c005000600e485d81d51c6a38cc1e681ca8017002c2bb81e700d1002e00281cd102a05f41f887f11c261fbc41e87e91dc63cd47c185492272102c0018039030e001440a85770016000c7398e6b01be26f45fd8e1482fb00140e6857702f90016057800503b602b40f3d2e100762d2c1a241db800a076c01d81f1074e17c41c141db800a00e42e0803b074e0e142a38537070601e41f080e9082a16fc1ff83c682e70f3c27f83f70fd21fbc79a8ee3107a002a06fc0391cd618d472b400581be00140b9857700d301a40bec003007239fc85d87e90fde075479a8ee3107a38e40bdc3cf001501a62bb8003007217040c391a300d20fc43f487ef1e6a3b8c41e82b500173b34931865d130248340bd804a800b001400181e6800b05cc2bb81870a9244e420580030072081c0be91f51cd60fc48938ed701ba1fac002800b1fe905f601c8207000600ec25184f91e8a1fa43f58f831e6a3b8c16187f7158a487c9318ecd2176037435f86c703b61124226868f109e21543dd8249103214c4319817d083e442414182d282e702b4057817300da000c03d826300764974036800300722fa473f8f570fd20e2479a923a84c72ef41da424d8c4237720b9c00301be374c0b981ff23aa04347a290bb0fe209448c8417389f200ec00180391e8a42ec06e87e903aa3e0c79a82c3158a37743108db101c23704082c21f11a1037e945819480af00e42e0888505fe3d22025cb970abd00e602580390672000c0258105200a0ebc00780390096324c8fe810500ae409c5ad863f191643a43f7883d01be1bdc3f48f83021a153c17c8c8d1fc6102c11184f102e6121c22b86bd18ca00ac056850f0509041601c804b18e6012c01c8105191e075c00781b91925041601c804b00ae00ec5ad800f192601b42a19151020a322c83590c519022b0c2e98c94820b00e4025800f192647f41314057801e00e40258c9323fa041461740398006012c6ec80570072000c02581e303cf49746d8411986e623fa02bc04b06e2012c08c8d7f00ad04661e780390006012c036854300ae063c75c80eb259640640f38ac324a233fc68784fd07ee0d9411c91a681d70f3c0828b6e8073012c1b880eb0096046401c8d7f0446000c2a2824d1cca13941fb82390b5e1fbc7a6883d1a3239b4989838c849b1514813810d079e000c17c8dd48073046401c804b1afd00e6001804b1ba604640758003009601b41c08545204e04341118039079e01e400783e909f203e485f87e91f063b1c7f18b3708160f0424386bd0056457c287859f11523d9c180411980960e3a075c04b06e2012c00180d788b2334202bc00308b21ff4679404b815a012c08c8c5a809702bc02c83e5023201b4007803b253203ac19d804b222e015c1d2888f064e1044215907125c9012e007920307ca03ac19d803b20d6012c94c805900f603e4230896101ae431426d850522a2429c1b98523148227247ff812507ee108416e87ef074a01043ab8555190a467c2c040eb801e00ec94c805907ca480c179854f1fc6409c111824d200a3f8c02c83e5240601ec07c80ea85e7003c62e929905e613c41fb87e91dc62f1c62642f398ee2a640dcc179040229fa08cc119015901ae6e3806b1ad10466036920300b20bcc057811903721f841ca91a303ba372c1cc84ff07ee03743f58f1d00ce37dc0ef8a331c550e660578119037201b4901839500f6468c75c80590fc20c2406e80e1084229f41728346872b01641cc81b9815e046417981b925c2468c6e580dd072a077c824439587f63ad20dcc0af02320bcc0368345260207bc31281b882330bcc1ca92e102310e561ca80ae87331f840e943979f8a1faa0dcc0dd03710e560d781d2865b49041fb42f380b20f94901806d001e0bcc057803b25320cb431f854f1fc6088c126d0b10c7609f41d283fd049a26da196c00f00764a6488b805907ca480c03d839500ae0e944478327218a10441e3842b098a41c405143278076016403d802907ca480c8a8832720020cb449d4057a40600ec02c83e500f6418c014839722a2431402b83c6872f00ec94c911707ca480c03d90011d76) (ReplayFast.packedGroup 6 0x40e00283cf2226148c00c80c1818233cc1098750811b0014036803f006e0ea402983c32382474c12c8413082202344108f170c4a037c05591a3003e005438b83730d26143401681f30e2a0b1494d401f80f20f8435782c9078e1ae400f40df80f60f9406f9116811b001401f91c123a601b4035817b0156045c20883a900a6096470c803704fe055c6e58229011a126424a817d09fe040c5368ab5060a2cba0abc005007e47048e9806d00d605ec05584110752014c12c8e190a6e04a416d931d02fa040c0ab850c82fb01e41e18053075200dc1f08f5f073e0f1c83186b9078a007c5c6417ba3a60f0c02983a9006e01ec1f289a90eb606ac1e3842720c647642b383c526062e34071879f0b45045e01f800500da0ea4029825923a6148c0358117027e029401b8229234205ec69b925f1a7505ee1e78038827f00140f0812903fe455498e4117800a474c8e084110752014c12c806d1c32148c1e18037015601ec1f289a90eb606ac1e39063040e1acc1e284a9171a136c14241118a5608f46b840ef904636c2060cec11b61026e8c2909d094901ae8e990e3042235b202bc12705aa0cda01fc03f00d60aec0018057013602a60528004813700fc03584591a0901ae001806b000605ec02b803f000a0294668408187ee1fbc41e83cf0472483410391710af60cb202bc03f00ae0ba2035c03f1bb5015e02b806b007e020404d800309f2358c5a283f681370f3c00190bf01022ca46e0408185ae0f3c85f87e70ee6026c0ca80c10101026e0018853000a04446cf406b89f200fc001806b1aea404473d406b800600fc6ec83cf000613e401f917b0b4e1fa47c18f3501562b147b78d6300d635c41048d5517f6352c22b8eea80d7000c002929f222606fc6aa4057856a00fe0028037075202a401f9081222e00fc00290811fd202a403591ff00ae3a8c6c48ea91c8e04fc0eb8237040242a202bc03f000a42047f480a900d6015c08b8d8502e6356202bc00521023a7c0b98e42807f01ac054803f1d5a3a840778057013503be054806b007e3ab47508d8701562f9c0818773077a0052035c0a9000a0ea401b806b01de02a401f832b07d905ce0eb81b881df02a400283a9006e05cc035d081222e00148e0840b1fd202a4055806b04d6001484084f9006e0fcc3f487ef1f063d3490f80ef2296392c7588e2903ae23e48cc8dc681df043408f92eb1b9901ae27c80052382102c054826b07e61fa47c1921f07523bec01b80ab01de05f47f4806b0bb64754086914b0fde3d343f48ee3031223e45b64189978e381a035c247111a2a4c0c4810d023e4bac11d806a8313121c4d086bd0116477a0bec0a90a1105ce054803f000a05cc69a8eb3014a447c0ec8d9682e702a401f800502e6029402b809b1a5105ce12380a9007e13e40558103002a1c5c2858a930476351a077c3a912263c040298f5f073e476407740a9807e0014025817301523ab422c8d20815300fc0b98dff015205ee1e783ec815305cc002804b09fe0f847af8555007e34d41e780a882e70a94002406985163de201fc03f00d202aa0abc717002901a6034803f04d6170400283a91e02148c0818015110a45c2081c0050752244c78080530c4a0bbc2c38f611e0a4a6a02bc00507521d6c4d480530c4a164402b40ef9e0a3d8202bc58703ee3d8201fc005014a01a401f92c3033247fa01fc00507520294034803f043200141d48069014a00fc22c8069000a0ea401b80a5007e3ce475184ed1e76015c9639116807f1d6c2aa803f1a460c84054d23522f500fe3ad855509f20fcc3f7883d241a0fcc3f387fb0fd23b8c69585ad23da00fc0c440699ed6001402580ab09fe16b4103800500960f847af855500a60fcc3f487ef0ed23cd4771883d0b96483466e931f01de0214044800704621f6c2d1847b1c4d015e67e8f391c8d012e1d4805307c20e7c2108f0125f6244a01fc2311dcd00169458004802f135426984690095001600b8003000a314201cc23703763b3200bc0ad00ae00fc05780390206005c27f806907ee1fa479a923b1d720164979920307ca01ec0cf915080d30fdc3f48f35000a00e41368c4c802f1424002815707ee1fa479a81030072081c766826d0a4614a48a8840b00d202a462a8a11062e005a054d15107ca016403d918d17f607d40c98e870bfa17e442f8095a2c60e92034cf350072498c1038ee30b5a07f40028c7718f22d5412e86bf012900fe02b80af2406016403d80390b824bcc08180691eae4544291803f09b648c41fb403f80f6480c02c92f31eae454423083e51f0e12743378129007d01a60028c550072040c27f83f70fd23cd4766852322a2102c7c187ef1e9a1d5c0348005158a3134627921f000a2fec62540698aee00e4109852b03ae01a42c082550b4a02a2081c00518ba00e407dd0e90fde20f43f48f35079e081c7668239241a15ec9214069841200e202bc057074e01a204ac4511dc63cd41e68039040e3b34841852300220df41bd82f920f244243e58113046a1efa034c00518b1015e9018005007217048a38057109245f45b28c3504e600ec78089131546148c0848ca11d9a17ec7a092d5194d015e057800500723c042918057195e0f3c1dc405783ce06ba025c46b061d001605790eb00d20014056403f87c611841848f87084229f42ba4005a1d6)))) (q (q (q (ReplayFast.packedGroup 6 0xce05685eb006609b48d1815703fa03ec31f885903c509b62f580330eee08ec8d181fd01d618fc0ed86f121421e9208ac3d5022909ae044817303d509a614e8571161503d607a82a28007000c148425f8006097a049c0030125020e0018082816b000c05a426380063f5212ec0030551096600192ba849b000c5714249800649ba123c0030761090e00183de847b000c74c423780063a5210dc003182508460018bde8413000c60c41fd8006370a0fcc0031a2d07de0018c1a83eb000c5f541f380062fba0f8c0031a3507ae0018de283d3000c60e41e7800630320f1c0031d2507860018c9a83bb000c71f41db800639820ecc0031d19074e0018de4839b000c68841cb80063a120e4c0031d0506fe0018e808377000c68941b980063a420d5c003178106960018de08347000c6f3419f800637a20ccc003178506560018e8e8327000c74e418f800636820c4c0031c3d060e0018e0282fb000c633417b800632620b1c0031d1505860018e9682b3000c60741578006305209fc0031cb9045e0018dd08223000c6444103800638c207dc0031cbd03be0018d0281d7000c60040c78006398a060c0031c7902e60018e408157000c63a408d800638ea044c0031b6502060018cf480db000c5f8405d80063452029c00316e501160018d3e8067014c019807923a60ea4022853f0346069448d8393253500fe0018c52803f000c6ef40198006334a002c4670009001e4c9807311410016092849e8007000c156805c8007001c0028019001e000c00f806d007d007e001801e80db029466d405d800e00140368019001e020403f805d015601ac6f74081800e00140368019001e000c00f803f00ba02940358d2080bb001c02e403f800e0234002806d0032003c2f58cc501360c5200fc0070032003c002803f003e0294685403f800e023400c85eb01020c52003c0c10172086404480050032003c0368007007e01ac03d83e31ebe014c1d48861006e13fc284839b14ae066c8e940c18032001c002803f01120f8c7af803700a60ea4430807b0305022604481990171022605c84ff000a01b40038053003200fc007806b07ee1fa43b48ee3221a368c34580888173001400c800f00da001c01f806b0172142427f807b07c63d7c2b4805307522184425803707ee2c043f491051e6a217c067842b02c6030205cc007000a014c1d4825900da02e400c8861084e00fc90d81e52606035427f841707ee1fa43f58f350fee112420580c1a47645fa05cc0050032001c425803f014a3364002803f014a39fc3f48f3504da3332035c053075209644258037154601aa054c16110d100fe00280c1000f001407580a90332000c0368019000e374c5de81ea800f02a40cc80031ba600fc00180c7177a006407580a91d720fac03d8219000601b473f87e90ed244348b48085000e04346cf84671baa0f1c1e68e55017241d2063c4ff003203ac1f580a9000611840638f6907ee051c3f4833f17b1031e075807b01520864002806d00323e7c063403f8152066400180ef007e399a077c4ff0152000c07d80ef079a072207dc0eb00f602a410c8003000a01b400c8e7f0fd21da479a902117d2031a077c0031c6a086c73740a9832a02a4075c003011a34f206bc3eb028e2a7485940c7a1de3d5c2d28fcb227d0236002808d011e030600c806d010202ac04dc3e31ebe15a402983a910c2212c01b80791e02244c0848163034e3c148d5830c811b427c02e4081803200141f18f5f0ad2212c1d4800f03f1017600c800f00b90146680893b018900fe001821b1c65007e425806a803300640288019000600fc00f8dda807f026c001807f000a006401f808d0101026e04d8019007e03048d1801f0571030604d8157000a00640018d0d1cf613fc05290111ae9026e060809b003f00fc002882100da00dc1d48053078647048e9804501be096420881a323b202ac78b91a1253601e400f82428183001400c803f018201fc0408003011b031c6ed408180fe001400c800301020232060c0050182000c06b80a50032352400280c12226148c00c83d1007237fa06bc005003200fc68680c782f602aa060c005003201ac0018e571cf639e471c8363042e075c27f8f7080a3014415a4045a382474c981853f008902062bb8019000a01ac040409b80320ad2046c06b1cf1020673d8d0d043638e200cc003003101a680b8281082644fa00cc01900a200fc03481e301ad01a6002803f0032420402880690102029427f84e707ee2c7469e408180da001401b906b01023ae42a7818f01d64b2a040c005006e41ac840806988b233cc0b98d0880a301b40029081007e00dc1d48053078647048e98fe901be0964208853b175202ac00f80452606476494d826f05e101161d48037013601144a080c7051615c4178404580a64a6c1cf8fe1077e01a200cc08d00ba006402280051042023405284ff01020562022c08d000a006441090e90fd21da4771826901f6342200cc08d007e001400c8045018239dc0288e36818300fc0468019008a0444077808d007e00640028045022203040528102822300140f081ff014a1d44081d1270222427c6aa40459bb200148898523008a03be3a880c18426085c7164045800a444c29180a500da078409f81ff168201145ca4019811a0f3c00c810301de0304679852b1a11) (ReplayFast.packedGroup 6 0x93c471893701a7176c31286050bd6243c48f40bf817e034c21b8435118a094446940d381a610f453082511435034e45e8251119502fe05f80d30886285c1288a5a81a728841288a68817f22fc12888cc815716b40bc8190808b00cc02240a9810e02761e9841b09ba11443b3876d0ff6471c77682a9096216a42d58f811f5a120c1a480a90df9026e019800f00210256089801e80430084831909a80df2c2c13480d125c2418a033c1cb043202940e640598c9211ac01e88b7099d00f623592fe8057419c382806e802f189400a4011808a007c01e80a50346005c015803d00b2074c01b82070b4e006408e808504723b2c3b78767076602247a087a1039e172476b90fb0a4600440bb82cb237a44d496681a480b300f405281a3002e00ac01e81d3025a13d403d8207006e044c00c818f221a016411c80e508ae1dbc7d28089076609d42f987a1039e045c76b930302ee3de201ec02b015e00f45fd81a301121ff401f403d8346005c0e982070056005c08980e104da02bc01d84f500ce087c01e4067919e2344161850f0a1218943a487350e86128c2bb80bf118d01661098457221a42bc777876f0ece102c7a087b520ba148c8bf83a9075a03ea01ec4f5007a0784055817d0b4e05cc5e3845702f63bc43d188010be6044201ec03d01ba13d403385a70ffa060c081845700b208e41bc804307aa1d741a08f5a80cf07740c481c103b500f606e84f5007a1ff40fa81f30306115c02c82390eba1e243d387f5055e21148a68c1702de09546dc8361027207441d387b312260c8c8a3884f08161b1c20b82b3089501667c18f35243e17b482e403d83ba075403340178136046427a802b00f60384136809507d203e40578225007647540868017013a153c8028fe3075e102c0db863b00b200f413e8137074a05bc20b90b50f15027612f81ef116a080404440178056038413684f5012a02bc112807b07d203e42a18ec7035e4c4c8a8850f036e233c1008089029e005c470824b125e167c460401787d241c404e90f5002d025601584f504da038428480af044a00ec0ba80d30a9e40147f18261075e06dc074863b00b200f413e809482eb0894136850909ea038446791d50246170417085770a8606bc989892b22a203a431d91bf0e1e248449a8175030e14bc40b881d0f7621940bf88e10496068449788c1038a24b20bfc353013a1d2c47988b111fe0d0c35482d1095e0dac37f4175807e045c0448edd0349034e12f81ef1181026e0d1928b21020a9401b8a0b009a00ac03d809b07d203e408a82210a9e40147f1817f00e601d40db831d200e095c1ff83fd20a21364069835b0a39026e08e81eb022a3f8c2058175013604fa0bac805022d026e1029053171500ae015820d003202940fe826d03a60d8c08f84f5042e026c4b440ad815a463a033c78d00ce04dc3ae885f1dc64102015c20d005604660528018822b068c0448117022a07aa015c23b09ea07f41b180e104da046408f80af02ea088c8028fe3075e102c01586bd10050466287811882eb13d40fe811f06c605d43c58f1d007e06fc033423b87ca01640fe811f04da02bc070836309ea05d43c587f7007606bc11d854f1fc6102c31d827d1f5508ee0fe820304be07bc45a8fbd113108360fe8247041a07f410280850ede3d0415c81a2841b07f403f8135048e083405784f506c6068c08b8037210207ac14f85591316269c93b899e841b0a9494541c188ae0de41ea8be2837f075404440e584720834099808506be1dbc3b38f41057a0ccc88a403d807a3f8c2a7822100b20f94546885f0382440c072827682d70eb426b414988da05220b2c21704b5044e089818e8283087c0fe412989820e444e540d5a4e22b241e3407d80fa119c1e3404982ba225c024894280733c3c1e340338072003c01940ad81361e22024c0d502d6012a019c0330092068a04dcf830d922d8c493408f81f6075c081405b86221a92025c8b113ae05944a24049811e26e40df805b003e02b40e980790136045c1eb80490096063c22b8f6280973b6c2d28b750282012a02dc08f015a1184987819900f23d5c8a890ef0b763e640e9808f01360eb408b805b02521adc0c782cd03f906fe0d289b9011e02b403c809b0fb2045a0d3c4e909ea06fa02dc07921de16ec0d392ef047609ac7ab82e500b5012e025808884d7141441290da8243119c1e385bb0546048472a41298252468c82d84a08477454409290db242e141482d918d19cd078e45988ad086a22ba04dc09b1096438a0aac6af02a9065e0bc80888073068c019c9b900fe023c019823b015900ce0cb89b913a600e401981e280972fec0fe4033811e4594019804a832f26e403f819713a608ee84081e3011e09ac15241978bd6023c11d80390c4a005438b85010a1a065a01cc03913a5078e0f181ea8587233c46a850f0e7a234215dc559132904461d38110857349640e94155807a0552035ca0b00d50ad617e857c855b003c18542a987a6424202bc6d700ad026e762809a84cb11bc8ab40999eb202620cec26503390a8e209931485230f4c4da428387aa2fb2140c3e9150d09ce01e8aa284df1abc37541b5a3923af489c41b183623f940da421d843a021a135c01904d602b2136c0dd007d09ae1358039a102074c889852307ba00e2135c26b006601120f1c777022d)) (q (ReplayFast.packedGroup 6 0x14344e5802c801b0a7403d893b0199000e006800f0e2e001c150829d05320a3401b8383075a44fc0228a0b009a01ec00180a50dc247441b4801500d2023c507932f04560b7c03983310e921d14031408f87d60a8414e8299051a01ec75c853f15ee0f1c2fe85bd1caa3adc05b90cb013101a61f5807b0cee3c2c29f819d15ee3f7c75b4003800e0a64022800d07d600740078717227e011c00185fd0c1600540a58f9480070114003828d05320dbc1f5800f0542282c03d83c700fa1194231913b014a08bc034812b0005011e022828d05320dbc007804d00f63adc0528143019208b409581c30005003638b800705420a7401b8383075a44fc0228a0b00f6011c28280171fc61b7429d854b15ee12840c280cd01a2013c052800d0255011e38b800705420a7414c828d006e0e0c1d6913f008a282c05f8017005741c41404007806e0e0c1d691c1227e0114505804d008e0a6c0158007011e1c5c05a8017017f1b748b340b5a38200dc1c183ad227e0a5c779804d07d606b4120855b014a186c1e092a321b1023e01b8383075a4c8402280072382013489f8047005610bc14480f6800f01140268037227e4704023802b000e1432015c29700f60fa490d846123c205341e384d90a2e032c72880290c9224ec7f185be800f011401591c1006e0e0c1d6913f008e0a5c77982890e2e1b841b6850523a2001c1ac835d06aa03e4047801707d6186c956810d022e0694004818e8143076c0ec80090311023e1448fe30bb64af2003d1c10a0a10bc01586e1008e0db438b804505c20a2414b803707060eb489f804d0606005c7f1854b03da1a64071800706ee044c047841b034900ae0238289052e00dc1c183ad238244fc022804d014202d4282842f01fa0c0c00b8fe30a9607b434c80ff06be00ac2ed80be80571b7414d8a0b227e14ec2a58af709420a2401b8383075a1a640158a85020103fe144803707060eb489f80b50a0a0284022804d01fa0c0c00b854b0d320a5c7f181ed0dba470477980ff021e0d3405280a3044e477a087c505026e023c1bb40ff806e0e0c1d680a1016a141407e8289227e01140268303002e152c34c82971fc607b48e0874906ee046404740fd816a141405081fd238200dc1c183ad227e0a5c7798289008a05141a7835906ba0d5407c873d01fa005c1f580a50c3604ac95640fd8e7a04ec09c40f9802a1b742a582f4816b02840fe8045105a14340a680f8814300dc1c183ad0169011e01b8383075a028402380b58e2e0dcc41682e526422b6457a807308862412023c0a103fa470489f8045141601ec05a8047021e10bc0a9846704ca044407e8fe30dba14ec2a58069094203fc09c813f0bae027c1e3413fa3be0104474900e8273176c3a4804081fb01140268467014a043c0fe803707060eb489f807b002e00541f592390e7a007411684a1008203f43e08068822301140268467006e44fc03d91dd093a1b4436d80fd0a32020a087c14708c2141424e8101814a04aa023c0b5238244fc022807b008e0fa423087cd0a0a407c02c8839078d011e05a80a103fa00dc1c183ad238244fc2178047027e0d8c27481390222043c080413983fa47040228363006e0e0c1d680eb227e282c7f186dd0a76152c047810315ee083c250810d008a029412d80ef04f61e9a023d1c1085e02d40508139008d02fe03980be82730d8c0fe4047806e0e0c1d691c1227e011450580470222003c7f186dd0a76152c0de8119026e23a47d7874706de0afc57b84a1014a043409c814f0836065451680c0829f2c842ac8151032904e67f1800f046e36e4765805c826f04dc20d8ade826f058c0ca855915e104667f1803707060eb43a4874300ea01cc1bb81130836058c0eb80c082272b8447e844315a504461d68045009a01ec00b801507d63adc05292390e8617f403e83c700e6093424582e6808f07f4022810f020213a40b18557008e19a434c828b1de602942198559032a003c1f58015003a08b439c8040821f3ebc962836e82032b5456d8435086e2ba449e88fe816b02840fe91c106e620b406380b501f210bc28681b909d2040207cc0450a3a029411881f10236085205ac03707060eb48e0932105ca0284416837315b22bd421a843f15be12f457340a1814202d40cf86e123a249540a940b5816a00dc1c183ad0d1a07aa05ad1c1006e0e0c1d6871726420b9458a871705ca140459684bd164610dc1f740a1806e0e0c1d6913f23820114505804d00f602841f484610a3a02941e38517007a032c01481c7048a061400783690bfa066c0da819f03d61a3405a8a7481a70064087818e807b0fa403d8461078e437c26c85050c1600f438840a1806e0e0c1d6913f23820114505804d00f610bc05080d30aad0396016801681a71a0c99086690dc2126c789851915ed02868e0842f001b470428686e123a2003426d80a1031e069409e81710f0e1fec44e81168143143437091d1031e0114052810f0031003601b83830a1a1b8438b82e1075a470489f80070e860054006800f0229001e23a80070142057c4ef844313b5028603a8073017e24740f188bf122a197c19e824f11be034c915400780ea01cc05f8475008a01ec07280f903c622f40ad824f000e237448c848b0142176c7ef862481f310f40af89dc81cb02fc21b8435123a078c462865f067a) (ReplayFast.packedGroup 6 0x10540448679003100360cc800d001e0004205801f031e074c27a84570432456a006c045001e01ac505807b00023d5c03f80d3002a02143b387fb031e045c44e81a480130a8c2dd807c800f001c001800925d2004403f803f008a0134000800b03fa00dc208800d0332068c099836b033e1b84851801710420eb48898e19045609fc02b400d800e000c00492e9007e000400581fd210206640d181eb218a05cc044854f0651002601f8011000e0114505807f01a6000c03d80010332068c0c7800d075a0ea40f58009022d00360d1803700fe034c022804d1df6148c00681d32102037c77a81eb0576045a003c007001607f40018127021a00fc022807b0002282c1d683a90332045c0d181eb031e002600481a507d206343e981d2800f00fc77d803f00020044086800b03fa000c0938495000e01140268037200a420402340078006011403d804d000200dc2088efb000e0f944d480250c8601bc5c68821004200a2006c2190019001e02282050a46000400184130822282c03f807b0062208429f80070ca6003405083e900b100c610280930112021c765876f244608f2008c011007d00662d681fb20f20b2c0bb921903ca06ca00ac2190141002e01f803105c201140268015011200d40058019025e009401981d3022e068c3e981ea80670004022819907d600d4904807b04e60a8c1bf8181045a06c2012c04d00d6474c1d480de80330224022804d05c204bc7f48025003207aa012c00f0345006608b8559050500561018045014a00641708045014a04d4012803305c20d8c264895f06e61c5c04d80150e920142019c045014a026c170822c804b011405284c9004a1dbc7a6836305c204d40188089009e00d40008045009a257c443803900660dfc00d404f8006003c116403387d2013401c8077055600cc7d7403987d2073c15f825300720dba018c031007e000c007804505c2061c114804f0a120294264820f026a01460d38966809f002c00180510a1e01140078001030e0b84264822f009e013490d83eb05c20dbc3a082b7003a04d4032405180060114026921b001e01ec1f5800105c201441b9836f1f5e1c1c15b82bf050a4c0c12e80a500b208b40988a0721f20192028c003001e0004170804fa35e003c000818705c21a540058135041e08bc15a4031807e01140528030807b13a40d24031808a083c00080190062074c0268037141642042088413001e0b840c382270032046c01e809106fe011e06f81148063046c018821d0ede3d043cb87a1008e00c405540478a4614ac88981ea807b003c80c81e91d96014a01cc23100670534051402b8066090a008c01900170294022400380660042000c045014a00dc5be80011fc6000c022800b039a019c0e58ecd10663e94012c259010900362d68f42801700047f181d3040e006414a91a4800f01140f49203041203ac0298157043208e404b4001806e0e0c001800b000e01141d683a9001a051c000400d8066011400183ad0016004400780a5265e08ac1d4803700e60034145802b00c612f401c400d8066011400180070022003c052932f04560ea401b804d00f60034012403980722334534844314b500e601c88cb087a298201cc437086a234a012c0d3025a25944b18437086a226c386896a800300cc008800f0bd60114284842f014a08ac9978025000207d40f9808d02060304040811d013a2e2a000c5ad00020b8c0e4821b02b203ec02e8163023a02a2000c001006207340778291037500960ed81d9034e4182005c0330006004401b800b0711003606582eb1ca1002e02280a5001e08ac997804d1d6e08fc0038003006e01ec49d802914f20eb41d480730196036400585fd0c0a003476d80ba801b142417b81a48017003c005804507d601ec81b83c109821ec425f8ebd00c5002e00a87170a16002a003c033001a011405280030022003c003822b265e009414e8037227e24ec02780d3025a09c2006c045000e0a3401b800d006e166c03a8386801b00341d6802b8d3219a41c4402580e601c4006c2a1053a0a641468a0b006e01ec0288386800f00cc0018011000e011450582a1004a00dc1c485fb1e2d001e02283eb02d63f8c150829d051a000c505803700f647041c48ef30aa2142434c8007078240fc053800d0e2e0054015873f0e6e186c01c803d0336031440d403d808a25fc146816b006e0e242a8869900061424052812d008a013403d83370f82030c40d40398d760d4a015c16b238200dc1c4804514163f8c2a880030a120a3434c800707820034150903f07d60a64026807b00563d3c3a78eb7014a3c6c066812d008e066c19a402b94160a8481f83c1006e0e247f18299009a01ec357815500720b7c20380290f82066c19780a50259003602283eb00f60b940944007808a0fac1508299051a013403d83c71caa02dc20480cf1d6e17f430780150e2e0dd40164003808a282c01b807b227e47041c183ad000e0a3414c82a100060b949908375001a3ae47f1853f15ee00ac1f583c71caa0094034402b851a011414c837505ca00ac38a850d01c900ae150829d05320a34015400d851a011414c8375006e4c84172829d0542148c505800d00560b9438a850d005a031c0b081b9017206a40c9400d851a011414c8375053a00dc026807b001e0fac0068eb71276034401e8069802a))) (q (q (ReplayFast.packedGroup 5 0x1fb200cc3eb0089004601787a70f521e4c03040098012004449f87291215004638d87231211003e7978010801b0d341a887b90b760032004c93512661c7447f40019e5e01141f4846d028e3da4133800f0012000400c80af0076485c908831923410066022814707d2262490e80a2801f0114236814707d2035c010803b001e212406590770216048c00e8357053209040a48e7d0a1e244c3108018801f011401080a508da035c0a383e9001e028c42f8055075e39f4489400f9e5e011423683e9205a00841e385bb0bf6051c7b48267048200940ff91d5024607f400e8217001e042c124802701e500960228021014a09b40228f2f08da008430782850a1e0fa41e385fd0a3608fc12080a5028e03842fd80d71ed2099c468891101160ebc880842101ea41f418c805b05f500860228025205a051c4c4802103f208c4103805d000e077c2d88fc6804b01fc011c0af00be001a010c04508da035c0108be1000202ba010c045028e262423680d71092032c83b810b00460084142850f0c421d34189813480470c6c7fb4021808a3cbc23681470c1e262200cc6130b160e2200ac04902ba012c0b381691155003e0a380da801b15cc309400b80be0382002c02105c2011403c800f00060054987800b014a04940118467005217742ed90a7004a258400288db2129002e007800300420034016848f0932125400582230a9e18fc89b82111ece11140f3400b8042003c00b800a802b003c0018015001a0064111802d0932123c0228079261e00940078199166a045200cc00f0006005401684130822003424c802105c201e42f485e50a76150c2a7901724e2006409f402d801e000c022803b00420b8403c915100020e0c7f1853b0a96150c80b83af07ca480c5a580d515ee0f1c7ff85d700820dcc4bf88f51812407c59e885e801b011405280e10042409c005826d04c6003200ac045001e000c01082e100f20494011846725de429c01280150a8600a41e385e112c22b0c04f86d309260c94790810705b20a2434b802d033d00a60078003024a119c8538413082216e42db8082804b0f949018fba802b003c0018045014a0494813825f03de03841d78014804300ec0fe8225227a026a00cc1f711f605cc608401781121ff40d1401584da22ea008c67104dd003604481d51132001c02f80e105c209e48b08a6b06c6001c06e82e1113e239c18382ed12121ac44764007807e011403d80010022001c1f58a0b001a00540cc8008802b0114026800d035a003c01b8a0b07d60004205863b01d206dc12c801f03a613d410c808522b60ac43b7844f034a1e840a380d70b460ff4084823110f6) (ReplayFast.packedGroup 4 0x2c00483730452231a004c007007600241c4852300220222004c007001615dc2f5803b003a231c482808b113e002423a8029070a24042ce858f0b3e241c48188b90cae209c28881d510150026003800b0032143c0078095001200540008032803b001c005802100820a1c00e850f25bd0106147930715410076003800b003a4b7a014c5230a6e004447d806d00520232010c0190076001c9878041070a148c29b845d0b260044010806d064a02f4014804880834c3c00c859d0b3e008419280bd0092010400e828f0e750106003800b00810126003800b0a1e0106280893312621c6449a4021800e002c01d913d116a143c00781d514e2023200dc19f008a011c00380490032012c02082e51f161524863800b0b3e008410f918d118e0c7c00d402183fa0dcc01086c31211012e06e80068093011402380070c4e0374020c0070092087c52788d10b2a0102024c00700160d1a023c36b033d011610381d280830b04073403f80be0eba01cc05f03dd00de10b8036806b075401a401183aa0042018c0190061003614b800c8053006401440278032009a00ec019003900de27a811f015900d6017916d1d9e2032008c2130022096a019cf2f052500c67978120805b489402240299e5e0a8a013cf2f26310096424804480433cbc7c7401d9e5e)) (q (ReplayFast.packedGroup 3 0x7ac006801f0a120b1c0a088ce801f001c0448197001e001c0ea802f035600040c7801103d6009408b83790086301c3ae8761006a1e4c77180131f42149c296818b246e442405980b101e208cc07682cf054e05b2008d1c5000d003e15691c503d5003600381df261e066475c91a303fa00c41b1816504c6063c3d3813d0415000e00380dd001a011400381a3001e077c0f592e10006045c8d1804303fa49843d387a91dc63c743c88980801f08e412a87a70f523b8c78e8af31301003600b80068013001c00d804b002e006400d8047000e002417293010072230c5068ed3001a0d3c01640098036067c0228047000e) (ReplayFast.packedGroup 2 0x1c3d58001000a008a000c1d3008a0024001804b0bd61c5c0038199261e003c005800d09460004383818f002207ac3108027003e00dc08281fc8023001c00585ad0aee077c422875d0ec63d3412a825b046a0d8c0fe821f234621bc46488d7003e00fc38090ab071600ac435400d800e002c0d282ad007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27457 : (runProg 6 (evenMask 217) (s27457,get4 s27457 0) p27457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h24 h36 h38 h44 h56 h72 h74 h80 h85 h98 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5358,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u121 Z2100 121),(R Z6572 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2839,Z7311,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4526,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1358 u74 74),(R Z5517 u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2351 u38 38),Z6830,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7803 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z654,Z5006,Z654,Z654⟩,⟨Z1516,(R (R Z5770 u36 36) u56 56),Z1516,Z1516⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6986,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3236⟩,⟨⟨(R u65 Z866 65),Z5136,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6093,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7150 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,Z5394,Z1139,Z1139⟩,⟨Z2207,Z6660,Z2207,Z2207⟩,⟨Z2890,(R Z7375 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u72 Z336 72),Z4912,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1392 91),Z5595,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2380 u102 102),Z6870,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3110 57),Z7834,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z691,Z5029,Z691,Z691⟩,⟨Z1539,(R Z5828 u56 56),Z1539,Z1539⟩,⟨(R Z2537 u97 97),Z7024,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3271⟩,⟨⟨Z921,(R Z5174 u56 56),Z921,Z921⟩,⟨(R Z1814 u97 97),Z6155,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2695,(R (R (R Z7180 u10 10) u74 74) u104 104),Z2695,Z2695⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1194,Z5441,Z1194,Z1194⟩,⟨(R u44 Z2236 44),Z6737,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2935 121),(R Z7545 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4945,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),(R Z5670 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,Z6896,Z2418,Z2418⟩,Z3172⟩,⟨⟨Z739,Z5058,Z739,Z739⟩,⟨(R u27 Z1564 27),Z5918,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2578,(R (R Z7047 u10 10) u74 74),Z2578,Z2578⟩,Z3306⟩,⟨⟨(R u91 Z967 91),(R Z5218 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1901 101),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,(R (R Z7239 u10 10) u74 74),Z2753,Z2753⟩,Z3596⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3875,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5478,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2304 101),Z6765,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),(R Z7773 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4972,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1500,Z5729,Z1500,Z1500⟩,⟨Z2438,Z6918,Z2438,Z2438⟩,Z3200⟩,⟨⟨(R u16 Z784 16),(R Z5092 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z6008,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2621,Z7094,Z2621,Z2621⟩,Z3355⟩,⟨⟨Z1018,Z5292,Z1018,Z1018⟩,⟨(R u101 Z1995 101),Z6282,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2800 u102 102),(R (R (R Z7267 u10 10) u74 74) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1102 21),Z5366,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2112 u97 97),Z6598,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2845,Z7319,Z2845,Z2845⟩⟩,⟨⟨(R u72 Z284 72),(R Z4578 u36 36),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1379 91),Z5529,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,(R Z6848 u104 104),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7807 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z5010,Z669,Z669⟩,⟨Z1520,(R (R Z5784 u36 36) u56 56),Z1520,Z1520⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7005,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3246⟩,⟨⟨Z898,Z5142,Z898,Z898⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6104 u10 10) u74 74),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2675,Z7161,Z2675,Z2675⟩,Z3470⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3799,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5402,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z6713,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7390,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4925,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u27 Z1396 27),Z5606,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,Z6875,Z2392,Z2392⟩,⟨(R u57 Z3118 57),Z7838,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z717,Z5035,Z717,Z717⟩,⟨Z1543,Z5840,Z1543,Z1543⟩,⟨Z2552,Z7028,Z2552,Z2552⟩,Z3280⟩,⟨⟨Z927,Z5184,Z927,Z927⟩,⟨(R u98 Z1848 98),(R (R Z6170 u10 10) u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u37 Z2706 37),(R (R Z7185 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5452,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6747,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2940 121),Z7558,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4956 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z5690,Z1446,Z1446⟩,⟨Z2425,Z6900,Z2425,Z2425⟩,Z3178⟩,⟨⟨Z766,Z5075,Z766,Z766⟩,⟨(R u27 Z1572 27),(R (R Z5961 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u98 Z2583 98),(R (R Z7051 u10 10) u74 74),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3310⟩,⟨⟨(R u91 Z977 91),Z5236,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,(R (R Z6216 u10 10) u74 74),Z1958,Z1958⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7244 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3883,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5485,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),Z6773,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),Z7784,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4983,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1504,Z5735,Z1504,Z1504⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6926,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3204⟩,⟨⟨(R u16 Z793 16),(R Z5098 u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z6028,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2632,Z7126,Z2632,Z2632⟩,Z3373⟩,⟨⟨Z1031,Z5316,Z1031,Z1031⟩,⟨(R u101 Z1999 101),Z6368,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2805 u102 102),(R (R (R Z7271 u10 10) u74 74) u104 104),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 Z1107 24),Z5372,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z2148 98),(R Z6614 u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2853,Z7366,Z2853,Z2853⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4666,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),(R (R Z5547 u36 36) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2365,Z6853,Z2365,Z2365⟩,⟨Z3091,(R Z7811 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z5017 u36 36) u56 56),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1528,(R Z5798 u56 56),Z1528,Z1528⟩,⟨(R u57 Z2490 57),(R Z7010 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3259⟩,⟨⟨Z908,Z5146,Z908,Z908⟩,⟨(R Z1787 u36 36),Z6126,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2680,Z7167,Z2680,Z2680⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R Z5413 u56 56),Z1148,Z1148⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨(R u57 Z2925 57),(R Z7531 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4930,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1401 27),Z5624,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,Z6880,Z2403,Z2403⟩,⟨(R u121 Z3138 121),Z7844,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z721 u80 80),Z5039,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1548,(R Z5849 u56 56),Z1548,Z1548⟩,⟨(R Z2565 u34 34),Z7032,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3293⟩,⟨⟨Z932,Z5192,Z932,Z932⟩,⟨(R u37 Z1878 37),(R (R Z6180 u10 10) u74 74),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7206 u10 10) u74 74),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1212 24),Z5461,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z2278 37),(R (R Z6755 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),Z7700,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4962 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1467 21),(R Z5710 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2430,(R (R Z6908 u10 10) u74 74),Z2430,Z2430⟩,Z3187⟩,⟨⟨(R Z772 u80 80),Z5082,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1586 91),Z5966,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2587 98),Z7064,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3314⟩,⟨⟨(R u24 Z995 24),Z5251,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1962 37),(R (R Z6224 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2780,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2780,Z2780⟩,Z3644⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4074,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1330 u10 10),Z5492,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2322 101),Z6795,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),Z7788,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z630,Z4994,Z630,Z630⟩,⟨Z1508,(R Z5743 u56 56),Z1508,Z1508⟩,⟨(R u44 Z2446 44),Z6931,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3208⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5115,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1654 u88 88),(R Z6070 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2642,Z7141,Z2642,Z2642⟩,Z3380⟩,⟨⟨(R Z1040 u88 88),Z5328,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6372 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R (R Z7281 u10 10) u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1111 24),Z5383,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2172 44),(R Z6620 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2857,(R Z7371 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u72 Z331 72),Z4905,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1388 91),Z5587,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,(R Z6859 u104 104),Z2374,Z2374⟩,⟨(R Z3102 u108 108),(R Z7815 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z681,(R Z5025 u56 56),Z681,Z681⟩,⟨Z1535,(R Z5819 u56 56),Z1535,Z1535⟩,⟨(R u121 Z2523 121),(R Z7014 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3265⟩,⟨⟨Z914,(R Z5155 u36 36),Z914,Z914⟩,⟨Z1800,(R Z6140 u104 104),Z1800,Z1800⟩,⟨Z2687,Z7171,Z2687,Z2687⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5431,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u44 Z2229 44),Z6729,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2931 121),Z7537,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4941,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1422 91),Z5657,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2409,Z6890,Z2409,Z2409⟩,(R u121 Z3149 121)⟩,⟨⟨(R u16 Z725 16),(R Z5052 u56 56),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1552,(R Z5853 u56 56),Z1552,Z1552⟩,⟨Z2571,(R (R Z7039 u10 10) u74 74),Z2571,Z2571⟩,Z3301⟩,⟨⟨(R u27 Z941 27),Z5208,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6192 u10 10) u74 74),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),(R (R Z7211 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z5469 u36 36) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u37 Z2287 37),(R (R Z6760 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2949 57),Z7728,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4967,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R Z1495 u85 85),(R Z5721 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,(R (R Z6913 u10 10) u74 74),Z2434,Z2434⟩,Z3195⟩,⟨⟨(R u16 Z778 16),Z5086,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1596 91),Z5986,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,Z7089,Z2600,Z2600⟩,Z3341⟩,⟨⟨Z1005,(R Z5264 u56 56),Z1005,Z1005⟩,⟨(R u37 Z1972 37),Z6260,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2790,(R (R Z7262 u10 10) u74 74),Z2790,Z2790⟩,Z3651⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4354 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1354 u74 74),Z5507,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2335,Z6801,Z2335,Z2335⟩,⟨(R u121 Z2982 121),Z7792,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4999,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1512,(R Z5749 u56 56),Z1512,Z1512⟩,⟨(R u16 Z2450 16),Z6954,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3219⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5125,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6084,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,(R Z7146 u104 104),Z2649,Z2649⟩,Z3386⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z5348 u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2067 57),Z6386,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2833,(R (R Z7285 u10 10) u74 74),Z2833,Z2833⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R Z5359 u56 56),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u121 Z2102 121),Z6580,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2840,(R Z7312 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4538 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1372 27),Z5521,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2353 u38 38),Z6833,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7804 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z5007,Z665,Z665⟩,⟨Z1517,(R Z5771 u36 36),Z1517,Z1517⟩,⟨(R u16 Z2455 16),(R Z7001 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3239⟩,⟨⟨(R u65 Z872 65),(R Z5138 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6095,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7151 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R Z5399 u56 56),Z1140,Z1140⟩,⟨Z2209,Z6676,Z2209,Z2209⟩,⟨Z2896,(R Z7376 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z352,Z4914,Z352,Z352⟩,⟨(R u91 Z1393 91),Z5596,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z6872,Z2382,Z2382⟩,⟨(R u57 Z3111 57),Z7835,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z705,(R Z5032 u56 56),Z705,Z705⟩,⟨Z1540,(R Z5832 u56 56),Z1540,Z1540⟩,⟨Z2541,Z7025,Z2541,Z2541⟩,Z3274⟩,⟨⟨Z922,Z5178,Z922,Z922⟩,⟨(R Z1815 u97 97),Z6156,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2699,(R (R Z7182 u10 10) u74 74),Z2699,Z2699⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5443,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2239 44),(R Z6740 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2936 121),Z7552,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4948 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z5680,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,Z6897,Z2420,Z2420⟩,Z3173⟩,⟨⟨Z761,Z5062,Z761,Z761⟩,⟨(R u27 Z1565 27),Z5953,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2579 98),(R (R Z7048 u10 10) u74 74),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3307⟩,⟨⟨(R u91 Z970 91),Z5221,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1902 101),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2758,(R (R (R Z7240 u10 10) u74 74) u104 104),Z2758,Z2758⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3880,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5480,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2307 101),Z6768,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),(R Z7775 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4976,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1501,Z5730,Z1501,Z1501⟩,⟨(R u16 Z2439 16),Z6921,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3201⟩,⟨⟨(R u16 Z787 16),Z5093,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z6012,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2623,Z7119,Z2623,Z2623⟩,Z3357⟩,⟨⟨Z1019,Z5293,Z1019,Z1019⟩,⟨(R u101 Z1996 101),Z6358,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2802 u102 102),(R (R (R Z7268 u10 10) u74 74) u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1104 21),Z5367,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2117,(R Z6610 u104 104),Z2117,Z2117⟩,⟨Z2847,Z7349,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z287 72),(R Z4658 u56 56),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1380 91),Z5535,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2359,Z6850,Z2359,Z2359⟩,⟨Z3052,(R Z7808 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z670,Z5011,Z670,Z670⟩,⟨Z1521,Z5789,Z1521,Z1521⟩,⟨(R (R Z2485 u80 80) u104 104),Z7006,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3251⟩,⟨⟨Z904,Z5143,Z904,Z904⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨Z2676,Z7163,Z2676,Z2676⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5404 u56 56),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R (R Z6714 u10 10) u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7392,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4926,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1397 27),Z5607,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2394,Z6877,Z2394,Z2394⟩,⟨(R u121 Z3132 121),Z7839,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5036,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1544,(R Z5843 u56 56),Z1544,Z1544⟩,⟨Z2554,Z7029,Z2554,Z2554⟩,Z3283⟩,⟨⟨Z929,(R Z5187 u56 56),Z929,Z929⟩,⟨Z1854,(R (R Z6172 u10 10) u74 74),Z1854,Z1854⟩,⟨(R u37 Z2708 37),(R (R Z7186 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1202 24),Z5457,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2246 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2941 121),Z7559,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4957,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z5691,Z1447,Z1447⟩,⟨Z2427,(R (R Z6901 u10 10) u74 74),Z2427,Z2427⟩,Z3180⟩,⟨⟨Z768,Z5076,Z768,Z768⟩,⟨(R u91 Z1580 91),(R (R Z5962 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2584 98),Z7059,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3311⟩,⟨⟨(R u91 Z979 91),Z5240,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),(R (R Z6220 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7245 u10 10) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3884,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5487,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),Z6774,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),Z7785,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,(R Z4987 u56 56),Z618,Z618⟩,⟨Z1505,Z5736,Z1505,Z1505⟩,⟨Z2443,Z6928,Z2443,Z2443⟩,Z3205⟩,⟨⟨(R u16 Z796 16),Z5099,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R Z6036 u10 10) u74 74),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2633,(R Z7137 u104 104),Z2633,Z2633⟩,Z3375⟩,⟨⟨(R Z1036 u88 88),(R Z5317 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z2000 101),(R Z6369 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,(R (R Z7278 u10 10) u74 74),Z2806,Z2806⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 Z1108 24),(R Z5375 u36 36),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z2160 98),(R Z6615 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2854,Z7367,Z2854,Z2854⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4710 u56 56),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1384 91),(R Z5568 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,Z6854,Z2367,Z2367⟩,⟨(R Z3099 u108 108),(R Z7812 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 Z675 16),(R Z5018 u36 36),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1529,Z5799,Z1529,Z1529⟩,⟨(R u57 Z2497 57),(R Z7011 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3260⟩,⟨⟨Z909,(R Z5148 u36 36),Z909,Z909⟩,⟨(R Z1788 u36 36),Z6134,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,Z7168,Z2684,Z2684⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5415,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u44 Z2224 44),Z6726,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2926 57),Z7533,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4934,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1403 27),(R Z5628 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,Z6881,Z2404,Z2404⟩,⟨(R u121 Z3142 121),Z7846,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z722 u74 74),Z5040,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1549,Z5850,Z1549,Z1549⟩,⟨(R Z2567 u34 34),Z7033,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3294⟩,⟨⟨Z933,Z5196,Z933,Z933⟩,⟨(R u37 Z1879 37),(R (R Z6189 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5462,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u37 Z2281 37),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2945 121),Z7701,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z560,Z4963,Z560,Z560⟩,⟨Z1470,Z5717,Z1470,Z1470⟩,⟨Z2431,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2431,Z2431⟩,Z3192⟩,⟨⟨(R Z773 u80 80),Z5083,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1590 91),Z5974,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2589,Z7084,Z2589,Z2589⟩,Z3316⟩,⟨⟨(R u24 Z996 24),Z5253,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u37 Z1969 37),(R (R Z6225 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2783,(R (R Z7259 u10 10) u74 74),Z2783,Z2783⟩,Z3645⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4095,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1331 u10 10),Z5493,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2325,Z6797,Z2325,Z2325⟩,⟨(R u121 Z2979 121),Z7789,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4995,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1509,Z5745,Z1509,Z1509⟩,⟨(R u44 Z2447 44),Z6950,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3209⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5116,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6072 u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2644,Z7142,Z2644,Z2644⟩,Z3382⟩,⟨⟨(R Z1041 u88 88),Z5333,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6380,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2829 u56 56),(R (R Z7282 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5387,Z1114,Z1114⟩,⟨(R u44 Z2175 44),(R Z6622 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2858,(R Z7372 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u72 Z332 72),Z4906,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1389 91),(R Z5588 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2376 u102 102),(R Z6860 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3103 u108 108),(R Z7816 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 Z685 16),Z5026,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1536,Z5820,Z1536,Z1536⟩,⟨(R u121 Z2525 121),(R Z7015 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3267⟩,⟨⟨Z916,Z5164,Z916,Z916⟩,⟨Z1811,Z6146,Z1811,Z1811⟩,⟨Z2688,(R (R Z7174 u10 10) u74 74),Z2688,Z2688⟩,Z3517⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3823,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u24 Z1158 24),Z5432,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2230 44),Z6730,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2932 121),(R Z7540 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4942 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1423 91),(R Z5659 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,Z6892,Z2411,Z2411⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 Z726 16),Z5054,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1558 27),(R Z5857 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2573 98),(R (R Z7042 u10 10) u74 74),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3303⟩,⟨⟨(R u27 Z945 27),Z5211,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1895 101),(R (R Z6198 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2738 101),(R (R Z7212 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5473,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u37 Z2291 37),(R (R Z6761 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),(R Z7770 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4968,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1496,Z5725,Z1496,Z1496⟩,⟨Z2435,(R (R Z6914 u10 10) u74 74),Z2435,Z2435⟩,Z3196⟩,⟨⟨(R u16 Z780 16),Z5089,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1597 91),Z5996,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2604,Z7090,Z2604,Z2604⟩,Z3351⟩,⟨⟨(R u24 Z1006 24),Z5277,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1973 37),(R Z6262 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2792,(R (R Z7263 u10 10) u74 74),Z2792,Z2792⟩,Z3661⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4486,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1355,Z5508,Z1355,Z1355⟩,⟨Z2339,Z6803,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7794,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),Z5000,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1513,(R Z5761 u36 36),Z1513,Z1513⟩,⟨(R u16 Z2451 16),Z6956,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3232⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5127,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6085,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2651,(R Z7147 u104 104),Z2651,Z2651⟩,Z3388⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5352,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z6498,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2834,(R (R Z7287 u10 10) u74 74),Z2834,Z2834⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5364,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u121 Z2106 121),Z6584,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2841,Z7314,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4542,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z5525,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2354 u38 38),Z6835,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7805 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,(R Z5008 u56 56),Z666,Z666⟩,⟨Z1518,(R (R Z5779 u36 36) u56 56),Z1518,Z1518⟩,⟨Z2464,Z7003,Z2464,Z2464⟩,Z3241⟩,⟨⟨(R Z878 u85 85),Z5140,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6096,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7159,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1141,Z5400,Z1141,Z1141⟩,⟨Z2211,Z6692,Z2211,Z2211⟩,⟨(R (R Z2908 u88 88) u104 104),Z7384,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4917 u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1394,Z5600,Z1394,Z1394⟩,⟨Z2388,Z6873,Z2388,Z2388⟩,⟨(R u57 Z3112 57),Z7836,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z706,Z5033,Z706,Z706⟩,⟨Z1541,(R Z5833 u56 56),Z1541,Z1541⟩,⟨Z2542,Z7026,Z2542,Z2542⟩,Z3276⟩,⟨⟨Z925,Z5180,Z925,Z925⟩,⟨(R Z1817 u97 97),Z6158,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2700,(R (R Z7183 u10 10) u74 74),Z2700,Z2700⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5447,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2242 44),Z6742,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2937 121),Z7554,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4949,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z5684,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,Z6898,Z2421,Z2421⟩,Z3174⟩,⟨⟨Z764,Z5066,Z764,Z764⟩,⟨(R u27 Z1566 27),Z5955,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2580,(R (R Z7049 u10 10) u74 74),Z2580,Z2580⟩,Z3308⟩,⟨⟨(R u91 Z971 91),(R Z5231 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1903 101),(R (R Z6209 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2762,(R (R Z7242 u10 10) u74 74),Z2762,Z2762⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3881,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5481,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),Z6770,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),Z7782,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4979,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1502,Z5733,Z1502,Z1502⟩,⟨(R u44 Z2440 44),Z6923,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3202⟩,⟨⟨(R u16 Z789 16),Z5094,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u24 Z1621 24),Z6014,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2626,Z7122,Z2626,Z2626⟩,Z3359⟩,⟨⟨Z1029,(R Z5294 u56 56),Z1029,Z1029⟩,⟨(R u101 Z1997 101),Z6360,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2803 u102 102),(R (R (R Z7269 u10 10) u74 74) u104 104),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1105 21),(R Z5369 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2118 44),(R Z6612 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2850,(R Z7362 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z298 u102 102),(R Z4659 u56 56),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1381 91),Z5536,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2361,Z6851,Z2361,Z2361⟩,⟨(R u44 Z3069 44),(R Z7809 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z671,(R Z5013 u36 36),Z671,Z671⟩,⟨Z1524,(R Z5792 u56 56),Z1524,Z1524⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7007,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3257⟩,⟨⟨Z905,(R Z5144 u56 56),Z905,Z905⟩,⟨Z1782,Z6114,Z1782,Z1782⟩,⟨Z2677,Z7164,Z2677,Z2677⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5408 u56 56),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z6717,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2916 57),Z7513,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4928,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1398 27),(R (R Z5613 u36 36) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2398,Z6878,Z2398,Z2398⟩,⟨(R u121 Z3136 121),Z7840,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5037,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1545,(R Z5847 u56 56),Z1545,Z1545⟩,⟨Z2559,Z7030,Z2559,Z2559⟩,(R Z3288 u56 56)⟩,⟨⟨Z930,Z5190,Z930,Z930⟩,⟨(R u98 Z1860 98),(R (R Z6177 u10 10) u74 74),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7187 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1203 24),Z5458,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6750 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2942 121),Z7564,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4958,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),Z5699,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2428,(R (R Z6903 u10 10) u74 74),Z2428,Z2428⟩,Z3181⟩,⟨⟨Z770,Z5077,Z770,Z770⟩,⟨(R u91 Z1584 91),(R (R Z5963 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,(R Z7060 u104 104),Z2585,Z2585⟩,Z3312⟩,⟨⟨(R u91 Z980 91),Z5244,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),(R (R Z6222 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2778 u38 38),(R (R Z7246 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3888,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1307,(R Z5490 u56 56),Z1307,Z1307⟩,⟨(R u101 Z2317 101),Z6775,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),Z7786,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z624,Z4991,Z624,Z624⟩,⟨Z1506,Z5737,Z1506,Z1506⟩,⟨(R u16 Z2444 16),Z6929,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3206⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5100,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1636,Z6048,Z1636,Z1636⟩,⟨Z2639,Z7139,Z2639,Z2639⟩,Z3376⟩,⟨⟨(R Z1037 u88 88),Z5320,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6370 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2817,(R (R Z7279 u10 10) u74 74),Z2817,Z2817⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1109 24),(R (R Z5378 u36 36) u56 56),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6616 u104 104),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2855,Z7368,Z2855,Z2855⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4722,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),(R Z5581 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,Z6855,Z2368,Z2368⟩,⟨Z3100,(R Z7813 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z679,Z5021,Z679,Z679⟩,⟨Z1530,(R Z5811 u56 56),Z1530,Z1530⟩,⟨(R u121 Z2516 121),(R Z7012 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3262⟩,⟨⟨Z910,(R Z5152 u36 36),Z910,Z910⟩,⟨(R Z1789 u36 36),Z6136,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2685,Z7169,Z2685,Z2685⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5417,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u44 Z2226 44),Z6727,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2929 57),Z7534,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4937,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1404 27),(R Z5634 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,Z6883,Z2406,Z2406⟩,⟨(R u121 Z3143 121),Z7849,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5041,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1550,Z5851,Z1550,Z1550⟩,⟨Z2568,Z7034,Z2568,Z2568⟩,Z3298⟩,⟨⟨Z934,Z5201,Z934,Z934⟩,⟨(R u37 Z1880 37),(R (R Z6190 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R (R Z7209 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5463,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u37 Z2284 37),(R (R Z6758 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2947 57),Z7702,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,Z4964,Z565,Z565⟩,⟨Z1483,Z5718,Z1483,Z1483⟩,⟨Z2432,(R (R Z6911 u10 10) u74 74),Z2432,Z2432⟩,Z3193⟩,⟨⟨(R Z774 u80 80),(R Z5084 u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1591 91),Z5975,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z7086,Z2594,Z2594⟩,Z3319⟩,⟨⟨(R u24 Z1001 24),Z5255,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1970 37),(R (R Z6228 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,(R (R Z7260 u10 10) u74 74),Z2784,Z2784⟩,Z3647⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4107 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1344,(R Z5503 u56 56),Z1344,Z1344⟩,⟨Z2329,(R Z6798 u104 104),Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z7790,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4997,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1510,(R Z5747 u56 56),Z1510,Z1510⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6951 u104 104),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3210⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5117 u36 36),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6081,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2646,Z7143,Z2646,Z2646⟩,Z3384⟩,⟨⟨(R u21 Z1046 21),Z5340,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6381,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2830 u56 56),(R (R Z7283 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,Z5390,Z1115,Z1115⟩,⟨(R u44 Z2179 44),(R Z6624 u104 104),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2886,(R Z7373 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u72 Z334 72),Z4909,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1390 91),Z5591,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2377 u102 102),(R Z6862 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3105,(R Z7817 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z686 16),Z5027,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1537,Z5822,Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z7022,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3268⟩,⟨⟨Z918,Z5172,Z918,Z918⟩,⟨(R Z1812 u97 97),Z6153,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2690,(R (R Z7177 u10 10) u74 74),Z2690,Z2690⟩,Z3519⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3824,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 Z1164 21),Z5436,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2233 44),(R (R Z6731 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2933 121),(R Z7541 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4943,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z5661,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,(R Z6893 u104 104),Z2415,Z2415⟩,Z3158⟩,⟨⟨(R u16 Z728 16),Z5055,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1559 27),(R Z5863 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,(R (R Z7044 u10 10) u74 74),Z2574,Z2574⟩,Z3304⟩,⟨⟨(R u27 Z954 27),Z5214,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),(R (R Z6200 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2740 101),(R (R Z7213 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5474,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2294 37),(R (R Z6762 u10 10) u74 74),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2951 57),(R Z7771 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4970,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R Z1498 u85 85),Z5727,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2436 44),(R (R Z6915 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3198⟩,⟨⟨(R u16 Z781 16),Z5090,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1598 91),(R Z5998 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,Z7092,Z2616,Z2616⟩,Z3352⟩,⟨⟨(R u24 Z1007 24),Z5282,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u37 Z1974 37),(R Z6263 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2794,(R (R Z7264 u10 10) u74 74),Z2794,Z2794⟩,Z3663⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4498 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1356 u74 74),Z5509,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2345,Z6804,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7795,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z645,Z5004,Z645,Z645⟩,⟨Z1514,(R (R Z5764 u36 36) u56 56),Z1514,Z1514⟩,⟨(R u44 Z2452 44),Z6957,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3233⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5128 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6087,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2656,(R Z7148 u104 104),Z2656,Z2656⟩,Z3390⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5353 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z6500,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2836,(R (R Z7288 u10 10) u74 74),Z2836,Z2836⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5365,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u121 Z2109 121),Z6590,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2842,Z7315,Z2842,Z2842⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4546,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1378 91),Z5527,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2355 u38 38),Z6837,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7806 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z5009,Z668,Z668⟩,⟨Z1519,(R (R Z5783 u36 36) u56 56),Z1519,Z1519⟩,⟨(R (R Z2482 u104 104) u108 108),Z7004,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3245⟩,⟨⟨Z883,Z5141,Z883,Z883⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6102 u10 10) u74 74),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2674,Z7160,Z2674,Z2674⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5401,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2214,Z6704,Z2214,Z2214⟩,⟨(R (R Z2909 u88 88) u104 104),Z7386,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4924,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u27 Z1395 27),Z5602,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,Z6874,Z2389,Z2389⟩,⟨(R u57 Z3117 57),Z7837,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z707,Z5034,Z707,Z707⟩,⟨Z1542,(R Z5839 u56 56),Z1542,Z1542⟩,⟨Z2548,Z7027,Z2548,Z2548⟩,Z3277⟩,⟨⟨Z926,(R Z5183 u56 56),Z926,Z926⟩,⟨(R u98 Z1847 98),Z6160,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u37 Z2703 37),(R (R Z7184 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3837,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5451,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6744,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2939 121),Z7555,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4955,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z5688,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,Z6899,Z2424,Z2424⟩,Z3175⟩,⟨⟨Z765,Z5070,Z765,Z765⟩,⟨(R u27 Z1570 27),Z5956,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u98 Z2581 98),(R (R Z7050 u10 10) u74 74),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3309⟩,⟨⟨(R u91 Z973 91),Z5235,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z6210 u10 10) u74 74),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7243 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3882,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5484 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6771 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),Z7783,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4980,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1503,(R Z5734 u56 56),Z1503,Z1503⟩,⟨(R u44 Z2441 44),(R Z6924 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3203⟩,⟨⟨(R u16 Z790 16),Z5095,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1622 16),Z6016,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2630,Z7124,Z2630,Z2630⟩,Z3372⟩,⟨⟨Z1030,Z5315,Z1030,Z1030⟩,⟨(R u101 Z1998 101),Z6366,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2804 u102 102),(R (R (R Z7270 u10 10) u74 74) u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1106 24),Z5370,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2129 44),(R Z6613 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2852,Z7364,Z2852,Z2852⟩⟩,⟨⟨Z300,Z4662,Z300,Z300⟩,⟨(R u91 Z1382 91),(R Z5544 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2362,Z6852,Z2362,Z2362⟩,⟨Z3074,(R Z7810 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z673 16),(R Z5014 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1526,Z5793,Z1526,Z1526⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7008,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3258⟩,⟨⟨Z906,Z5145,Z906,Z906⟩,⟨(R Z1786 u36 36),Z6116,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2679,Z7165,Z2679,Z2679⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3814,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),(R Z5412 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2221 u108 108),Z6722,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2923 57),Z7516,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4929,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1399 27),(R Z5615 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,Z6879,Z2401,Z2401⟩,⟨(R u121 Z3137 121),Z7843,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5038 u56 56),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1547,(R Z5848 u56 56),Z1547,Z1547⟩,⟨(R Z2564 u34 34),Z7031,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3291⟩,⟨⟨Z931,Z5191,Z931,Z931⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6178 u10 10) u74 74),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7204 u10 10) u74 74),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1206 24),(R Z5460 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2276,(R (R Z6753 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 Z2943 121),Z7699,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4959,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1461 21),Z5705,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2429,(R (R Z6906 u10 10) u74 74),Z2429,Z2429⟩,Z3186⟩,⟨⟨(R Z771 u80 80),Z5081,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1585 91),(R (R Z5964 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2586 98),Z7062,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3313⟩,⟨⟨Z989,Z5247,Z989,Z989⟩,⟨(R u37 Z1961 37),(R (R Z6223 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7247 u10 10) u74 74),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4063,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1329,Z5491,Z1329,Z1329⟩,⟨(R u101 Z2320 101),Z6778,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),Z7787,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z628,(R Z4992 u36 36),Z628,Z628⟩,⟨Z1507,(R Z5739 u56 56),Z1507,Z1507⟩,⟨(R u16 Z2445 16),Z6930,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3207⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5104,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6068,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2641,Z7140,Z2641,Z2641⟩,Z3378⟩,⟨⟨(R Z1038 u88 88),(R Z5323 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6371 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2824,(R (R Z7280 u10 10) u74 74),Z2824,Z2824⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1110 24),Z5382,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2170,(R Z6618 u104 104),Z2170,Z2170⟩,⟨Z2856,Z7369,Z2856,Z2856⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4904,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R Z5582 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,(R Z6857 u104 104),Z2371,Z2371⟩,⟨(R Z3101 u108 108),(R Z7814 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z680,Z5022,Z680,Z680⟩,⟨Z1533,Z5817,Z1533,Z1533⟩,⟨(R u121 Z2519 121),(R Z7013 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3264⟩,⟨⟨Z913,(R (R Z5153 u36 36) u56 56),Z913,Z913⟩,⟨Z1799,(R Z6138 u104 104),Z1799,Z1799⟩,⟨Z2686,Z7170,Z2686,Z2686⟩,Z3495⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3820,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5420,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u44 Z2227 44),Z6728,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2930 121),Z7536,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4940,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1421 91),(R Z5647 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2407,(R (R Z6884 u10 10) u74 74),Z2407,Z2407⟩,(R u121 Z3144 121)⟩,⟨⟨Z724,(R Z5051 u56 56),Z724,Z724⟩,⟨Z1551,Z5852,Z1551,Z1551⟩,⟨(R u98 Z2570 98),(R (R Z7037 u10 10) u74 74),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3299⟩,⟨⟨Z935,(R Z5204 u56 56),Z935,Z935⟩,⟨(R u37 Z1885 37),(R (R Z6191 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),(R (R Z7210 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5466 u36 36),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u37 Z2285 37),(R (R Z6759 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),Z7703,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4965,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1494 u85 85),Z5720,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2433,(R (R Z6912 u10 10) u74 74),Z2433,Z2433⟩,Z3194⟩,⟨⟨(R Z775 u80 80),Z5085,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1592 91),Z5976,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2597,(R Z7087 u104 104),Z2597,Z2597⟩,Z3326⟩,⟨⟨(R u24 Z1002 24),Z5261,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1971 37),Z6240,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2786,(R (R Z7261 u10 10) u74 74),Z2786,Z2786⟩,Z3649⟩⟩,⟨⟨⟨Z191,Z4287,Z191,Z191⟩,⟨Z1351,Z5506,Z1351,Z1351⟩,⟨Z2332,Z6800,Z2332,Z2332⟩,⟨(R u121 Z2981 121),Z7791,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4998 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1511,(R Z5748 u56 56),Z1511,Z1511⟩,⟨Z2449,Z6953,Z2449,Z2449⟩,Z3211⟩,⟨⟨Z830,Z5120,Z830,Z830⟩,⟨(R (R Z1658 u80 80) u88 88),Z6083,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2647,Z7144,Z2647,Z2647⟩,Z3385⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5341,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6384,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),(R (R Z7284 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,(R Z5393 u56 56),Z1138,Z1138⟩,⟨Z2196,(R Z6628 u104 104),Z2196,Z2196⟩,⟨Z2887,(R Z7374 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u72 Z335 72),Z4910,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1391 91),Z5593,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2379 u102 102),Z6869,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3106 57),Z7833,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z687 16),Z5028,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1538,(R Z5824 u56 56),Z1538,Z1538⟩,⟨(R u121 Z2532 121),Z7023,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3270⟩,⟨⟨Z920,Z5173,Z920,Z920⟩,⟨(R Z1813 u97 97),Z6154,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2692,(R (R Z7179 u10 10) u74 74),Z2692,Z2692⟩,Z3522⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1193,Z5440,Z1193,Z1193⟩,⟨(R u44 Z2235 44),Z6734,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2934 121),(R Z7543 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4944,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z5662,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,Z6895,Z2416,Z2416⟩,Z3166⟩,⟨⟨(R u16 Z733 16),Z5056,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1560 27),(R Z5870 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2577 98),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3305⟩,⟨⟨(R u91 Z964 91),Z5215,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1897 101),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2748 u85 85),(R (R Z7214 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5477 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2299,(R (R Z6763 u10 10) u74 74),Z2299,Z2299⟩,⟨(R u57 Z2952 57),(R Z7772 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4971,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R Z1499 u85 85),(R Z5728 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2437,(R (R Z6916 u10 10) u74 74),Z2437,Z2437⟩,Z3199⟩,⟨⟨(R u16 Z783 16),Z5091,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1606,(R Z6000 u104 104),Z1606,Z1606⟩,⟨Z2618,Z7093,Z2618,Z2618⟩,Z3353⟩,⟨⟨(R u24 Z1008 24),Z5289,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1983,(R Z6264 u104 104),Z1983,Z1983⟩,⟨Z2797,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2797,Z2797⟩,Z3666⟩⟩,⟨⟨⟨Z247,Z4502,Z247,Z247⟩,⟨(R Z1357 u74 74),Z5510,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2350 u38 38),Z6805,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7796,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z5005,Z647,Z647⟩,⟨Z1515,(R Z5765 u36 36),Z1515,Z1515⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6983,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3234⟩,⟨⟨(R u65 Z859 65),Z5133,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z1752 98),Z6088,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2662,(R Z7149 u104 104),Z2662,Z2662⟩,Z3441⟩,⟨⟨Z1095,Z5356,Z1095,Z1095⟩,⟨(R u121 Z2096 121),(R Z6570 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2837,(R (R Z7290 u10 10) u74 74),Z2837,Z2837⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27457 ok27457)
