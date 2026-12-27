import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s20641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822194189957278826520) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 87971265249306) (lf 1384489) (lf 1384489)) (lf 134155184283858) (lf 140204578824415)) (node (node (lf 1216014782356905990) (lf 9150539916047970631720) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 532525) (lf 120959567364166) (lf 532525) (lf 532525)) (lf 139652943757470) (lf 3227925)) (node (node (lf 1286173) (lf 12013830180) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 8121032805) (lf 3277149)) (node (node (lf 10625756950164884652056) (lf 9445669789237164769288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 141300197728441) (lf 16980582645) (lf 102265856147496))) (node (node (node (lf 1089541) (lf 7822176177757792567324) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 8560226083593100328986) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6510272597) (lf 70927023611969)) (node (node (lf 5704687641) (lf 8265096202707324796972) (lf 5704687641) (lf 5704687641)) (node (lf 846777897163571364) (lf 140752253354076) (lf 846777897163571364) (lf 846777897163571364)) (lf 53332555735073) (lf 3260709)) (node (node (lf 51131384602653) (lf 16577790056) (lf 51131384602653) (lf 51131384602653)) (lf 68723570810925) (lf 909419) (lf 3473779)) (node (node (lf 1008894837821505688) (lf 8191075021639542636556) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 126458200129735) (lf 2023639) (lf 138550008840236))) (node (node (node (lf 11208302727) (lf 6862999529118679597084) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 140748226822176) (lf 7315234829) (lf 7315234829)) (lf 6376087579) (lf 141304358772929)) (node (node (lf 14429642887) (lf 8265105220901695832128) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 9445669823322025230406) (lf 2023591) (lf 2023591)) (lf 9445746397716005126304) (lf 3522871)) (node (node (lf 8117414157133615939724) (lf 1071971072536854608) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 7449976937) (lf 3539327)) (node (node (lf 88253503491431971867082756) (lf 7674737324360576057356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 876635) (lf 17114833147) (lf 116561118134336))) (node (node (node (lf 110512261243017) (lf 9298275991627431346204) (lf 110512261243017) (lf 110512261243017)) (node (lf 385039) (lf 129753378816036) (lf 385039) (lf 385039)) (lf 69825498701911) (lf 3260681)) (node (node (lf 1269787) (lf 16577036300) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 8781695128555888640080) (lf 12416524441) (lf 12416524441)) (lf 1892455) (lf 3244363)) (node (node (lf 105014166282383) (lf 8707583853505326350344) (lf 105014166282383) (lf 105014166282383)) (lf 12953575583) (lf 2007267) (lf 13423050780)) (node (node (lf 8412526040113757855906) (lf 103363622961166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6375989263) (lf 141304224653501) (lf 123159664394326)))) (node (node (node (node (lf 286727) (lf 900818891721572376) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 8117414153830718210074) (lf 57727112224777) (lf 57727112224777)) (lf 16376365269) (lf 9445881521099733975230)) (node (node (lf 11678113926) (lf 6862999537914772619308) (lf 11678113926) (lf 11678113926)) (node (lf 483379) (lf 130855172161606) (lf 483379) (lf 483379)) (lf 70925010329693) (lf 3195163)) (node (node (lf 51129505521691) (lf 13289021510) (lf 51129505521691) (lf 51129505521691)) (lf 33539064504349) (lf 136904835915977) (lf 3211615)) (node (node (lf 10625756967207516209176) (lf 8117206980551277395980) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1153027620231151800) (lf 16980549861) (lf 123156577386536))) (node (node (node (lf 106501) (lf 9150341751067296202780) (lf 106501) (lf 106501)) (node (lf 1342130966965370924) (lf 8560280126788628873242) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 6510272537) (lf 8658067553)) (node (node (lf 10182981059645284696068) (lf 9371909854331165917228) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1515699) (lf 140752387571806) (lf 1515699) (lf 1515699)) (lf 8657838113) (lf 3260715)) (node (node (lf 51131384569869) (lf 16577839214) (lf 51131384569869) (lf 51131384569869)) (lf 95509714830349899516968988) (lf 8389501029) (lf 3408249)) (node (node (lf 1008911880453062808) (lf 103363488743436) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 128107132035271) (lf 141303956283625) (lf 102266661453876))) (node (node (node (lf 13355835527) (lf 9297996768450533867548) (lf 13355835527) (lf 13355835527)) (node (lf 4094009357) (lf 8191291205416773091360) (lf 4094009357) (lf 4094009357)) (lf 68725987057693) (lf 1157564759124410592)) (node (node (lf 2214797321) (lf 1135030264822464608) (lf 2214797321) (lf 2214797321)) (node (lf 4362543157) (lf 8781650087062056714310) (lf 4362543157) (lf 4362543157)) (lf 106993846205060452603936802) (lf 3277117)) (node (node (lf 18144022454287) (lf 1044957171353976926) (lf 18144022454287) (lf 18144022454287)) (lf 9298023808194401697964) (lf 909393) (lf 94568200896536)) (node (node (lf 99517145063587) (lf 8781587004781436207116) (lf 99517145063587) (lf 99517145063587)) (lf 1712269) (lf 2072701) (lf 138551351017536))) (node (node (node (lf 7379454317793297612932) (lf 7895981169550786134046) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458745999) (lf 8191291207615796346916) (lf 131404458745999) (lf 131404458745999)) (lf 52232641437727) (lf 3195149)) (node (node (lf 10404369013426501156891) (lf 1062947927880466446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1531963) (lf 9445804936808404729936) (lf 1531963) (lf 1531963)) (lf 128108608643271) (lf 3178833)) (node (node (lf 122606218076311) (lf 114358336749576) (lf 122606218076311) (lf 122606218076311)) (lf 17114325179) (lf 2023635) (lf 125354795368476)) (node (node (lf 8412526040113757855876) (lf 120955809267726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 184724396580942) (lf 9445872513900345000124) (lf 136354475212896)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150539907251877609496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402121) (lf 120956614574106) (lf 128104447402121) (lf 128104447402121)) (lf 122609976631447) (lf 8658083965)) (node (node (lf 188435) (lf 9297996777246626889772) (lf 188435) (lf 188435)) (node (lf 1466515) (lf 127557308317776) (lf 1466515) (lf 1466515)) (lf 6510338081) (lf 3326235)) (node (node (lf 33537051025421) (lf 16577593424) (lf 33537051025421) (lf 33537051025421)) (lf 68723570860061) (lf 136904835899561) (lf 3391845)) (node (node (lf 106113677910169) (lf 7674539165976971395084) (lf 106113677910169) (lf 106113677910169)) (lf 581699) (lf 16443416757) (lf 98967589650476))) (node (node (node (lf 11074084997) (lf 900814493943431196) (lf 11074084997) (lf 11074084997)) (node (lf 499757) (lf 8117414157129253093408) (lf 499757) (lf 499757)) (lf 8120868889) (lf 8658034753)) (node (node (lf 10268893331) (lf 9297996781644673400884) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 130857722298476) (lf 2023609) (lf 2023609)) (lf 141302345490641) (lf 3211569)) (node (node (lf 103914386186381) (lf 1112503470458011718) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021045) (lf 16980484269) (lf 3219847)) (node (node (lf 811043) (lf 108861046964236) (lf 811043) (lf 811043)) (lf 114362699792520) (lf 1153058410315284664) (lf 138550545711156))) (node (node (node (lf 9740061028098481635332) (lf 1117002669220626460) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 8191345248612301635616) (lf 103915460010125) (lf 103915460010125)) (lf 12839492374438441861148) (lf 1157564758855778496)) (node (node (lf 3825475609) (lf 9150548947436481200212) (lf 3825475609) (lf 3825475609)) (node (lf 8120639529) (lf 8191345275000580702288) (lf 8120639529) (lf 8120639529)) (lf 13134604257418583777378) (lf 3547567)) (node (node (lf 86441664369572614550765582) (lf 6936606350433440595976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9298023808193998979228) (lf 893009) (lf 116558433779736)) (node (node (lf 99517413531813) (lf 8707854071681992327180) (lf 99517413531813) (lf 99517413531813)) (lf 5436465223) (lf 68727329235005) (lf 15302459492))) (node (node (node (lf 147336437276676) (lf 9150539910550412492830) (lf 147336437276676) (lf 147336437276676)) (node (lf 130854635823246) (lf 120958896275516) (lf 130854635823246) (lf 130854635823246)) (lf 105784551419033653416149022) (lf 3326221)) (node (node (lf 102815008792731) (lf 1112511164086730778) (lf 102815008792731) (lf 102815008792731)) (lf 138001528627387) (lf 131407143526599) (lf 3342673)) (node (node (lf 122608365592719) (lf 129751499767816) (lf 122608365592719) (lf 122608365592719)) (lf 1581121) (lf 1728691) (lf 94568603549726)) (node (node (lf 11342766243) (lf 130851414065166) (lf 11342766243) (lf 11342766243)) (lf 14295916691) (lf 2089087) (lf 138555109113976)))) (node (node (node (node (lf 1204359) (lf 6346391615862070296604) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 7674737332057157451802) (lf 128105521160329) (lf 128105521160329)) (lf 1108007568553951382) (lf 70927023808609)) (node (node (lf 14161207443) (lf 954873083708735532) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 122060555403356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510321745) (lf 3211553)) (node (node (lf 4093911069) (lf 16577708126) (lf 4093911069) (lf 4093911069)) (lf 35738221912093) (lf 1117020816129196200) (lf 3342701)) (node (node (lf 123705863938201) (lf 6936696424625011425292) (lf 123705863938201) (lf 123705863938201)) (lf 12027736546106338197510) (lf 974951) (lf 116559775957036))) (node (node (node (lf 4764803079) (lf 9297933718055750565916) (lf 4764803079) (lf 4764803079)) (node (lf 3020201997) (lf 122056528871456) (lf 3020201997) (lf 3020201997)) (lf 1549304248956256280) (lf 141304359002337)) (node (node (lf 10671546515) (lf 9298023806540972556346) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 8191291226307494019142) (lf 1564839) (lf 1564839)) (lf 141302345375905) (lf 3424565)) (node (node (lf 121508719763613) (lf 1153030368271532102) (lf 121508719763613) (lf 121508719763613)) (lf 106115557138589) (lf 17047609574) (lf 3441021)) (node (node (lf 55528894275619) (lf 127552744914956) (lf 55528894275619) (lf 55528894275619)) (lf 745551) (lf 8389615723) (lf 123157785346106))) (node (node (node (lf 92919001325703) (lf 9371954881531346681884) (lf 92919001325703) (lf 92919001325703)) (node (lf 129753983254668) (lf 114360215797796) (lf 129753983254668) (lf 129753983254668)) (lf 139103053717661) (lf 3547567)) (node (node (lf 101165808427158) (lf 1153019920025387016) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622837) (lf 8560289163674697580624) (lf 16711622837) (lf 16711622837)) (lf 130307766132901) (lf 3260743)) (node (node (lf 105014166282395) (lf 84671522357256) (lf 105014166282395) (lf 105014166282395)) (lf 4228341791) (lf 1056849) (lf 94568469331996)) (node (node (lf 99517413499013) (lf 8117261024846317568014) (lf 99517413499013) (lf 99517413499013)) (lf 6375989319) (lf 141304224768237) (lf 123159530176596))) (node (node (node (lf 11611119757) (lf 1026930677478359080) (lf 11611119757) (lf 11611119757)) (node (lf 385065) (lf 140750105870396) (lf 385065) (lf 385065)) (lf 139653010940118) (lf 3260687)) (node (node (lf 86871888846994) (lf 936836688792412192) (lf 86871888846994) (lf 86871888846994)) (lf 1126004373065261234) (lf 1908841) (lf 3277145)) (node (node (lf 1318945) (lf 8707754990291166740488) (lf 1318945) (lf 1318945)) (lf 96718788228421268288241696) (lf 8121131109) (lf 138549069316126)) (node (node (lf 11745419427) (lf 8707800029585975410702) (lf 11745419427) (lf 11745419427)) (lf 6241820755) (lf 141304358985951) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 155653) (lf 7895981166252251250712) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 7674566195271317061658) (lf 2751782949) (lf 2751782949)) (lf 14765695186) (lf 140204578824383)) (node (node (lf 1216014783430647814) (lf 8265105207707556298792) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 532521) (lf 122059079008326) (lf 532521) (lf 532521)) (lf 1843297) (lf 3277077)) (node (node (lf 2214830107) (lf 990890335318802468) (lf 2214830107) (lf 2214830107)) (lf 35738222026781) (lf 7047258153) (lf 3293533)) (node (node (lf 87046201075363972919820312) (lf 8560280116893024223240) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 141300197728417) (lf 16712114405) (lf 105564391079976))) (node (node (node (lf 872488965) (lf 8264898035527627112476) (lf 872488965) (lf 872488965)) (node (lf 1044936279962452104) (lf 8707800036183045177370) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 8120885333) (lf 8658067577)) (node (node (lf 10182836931263069306884) (lf 9150539918246993887276) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1098981675520925874) (lf 127558247841886) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 70925010313249) (lf 3309861)) (node (node (lf 4093878285) (lf 15839158380) (lf 4093878285) (lf 4093878285)) (lf 68723570810909) (lf 876643) (lf 3539315)) (node (node (lf 8265006124671624773784) (lf 90169349013516) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 117661167575174) (lf 2039929) (lf 139649520484396))) (node (node (node (lf 13355786375) (lf 7084360458003596869660) (lf 13355786375) (lf 13355786375)) (node (lf 4094009381) (lf 7674737335355692335136) (lf 4094009381) (lf 4094009381)) (lf 1810525) (lf 141304224751841)) (node (node (lf 7895918115861830975622) (lf 9298276011418640646208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 8707854103567829532742) (lf 2023575) (lf 2023575)) (lf 1153045214430625952) (lf 3359035)) (node (node (lf 990895282651873420) (lf 1112519963803762768) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100905971869) (lf 909421) (lf 1144000075715338268)) (node (node (lf 88255274378863047984037892) (lf 9445624755439914237964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1486246157188972610) (lf 16980598971) (lf 117660629778496))) (node (node (node (lf 756688309476966532) (lf 7822176178857304195102) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 909359) (lf 130852890460196) (lf 909359) (lf 909359)) (lf 53332690001951) (lf 3293449)) (node (node (lf 32437673631771) (lf 990890333708189708) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 9445777915210640457808) (lf 16711622825) (lf 16711622825)) (lf 61029942616135) (lf 3260747)) (node (node (lf 122606352326799) (lf 90169080578056) (lf 122606352326799) (lf 122606352326799)) (lf 17114341567) (lf 2007251) (lf 116558702215196)) (node (node (lf 8412490009117514285188) (lf 8117414147233648443406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7449731087) (lf 141304224522429) (lf 139652339056726)))) (node (node (node (node (lf 286739) (lf 8265006119719660945432) (lf 286739) (lf 286739)) (node (lf 7046766601) (lf 8560136011600552755226) (lf 7046766601) (lf 7046766601)) (lf 1761367) (lf 9445881518900173848766)) (node (node (lf 11678236815) (lf 7084360466799689891884) (lf 11678236815) (lf 11678236815)) (node (lf 1482931) (lf 140750776959046) (lf 1482931) (lf 1482931)) (lf 53332690051105) (lf 3244315)) (node (node (lf 1946378253) (lf 13288529990) (lf 1946378253) (lf 1946378253)) (lf 68723570860085) (lf 136904835915945) (lf 3277151)) (node (node (lf 88521357631641) (lf 5903651734897633214476) (lf 88521357631641) (lf 88521357631641)) (lf 1153027620231151776) (lf 16980549813) (lf 125355600674856))) (node (node (node (lf 2483134469) (lf 6641602571436743295004) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966965354530) (lf 8707854079378573721626) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 8120885273) (lf 8658067521)) (node (node (lf 10182981059645553131524) (lf 9150593961442522431532) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1564857) (lf 129757942218856) (lf 1564857) (lf 1564857)) (lf 70925010214945) (lf 3309867)) (node (node (lf 88521223397517) (lf 17181335680) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187765) (lf 13429788191944845590572) (lf 3424633)) (node (node (lf 1335331) (lf 7305757406889440149516) (lf 1335331) (lf 1335331)) (lf 114912455614601) (lf 141303956185273) (lf 105565196386356))) (node (node (node (lf 13355901063) (lf 7822284264148849655836) (lf 13355901063) (lf 13355901063)) (node (lf 7315365933) (lf 8707800039481580060704) (lf 7315365933) (lf 7315365933)) (lf 68725718556701) (lf 1157564759124410560)) (node (node (lf 270361) (lf 1144037464077221984) (lf 270361) (lf 270361)) (node (lf 8120639541) (lf 8707908146763358076998) (lf 8120639541) (lf 8120639541)) (lf 15504023779) (lf 3309885)) (node (node (lf 52229017165851) (lf 1153057309192093790) (lf 52229017165851) (lf 52229017165851)) (lf 9298023808194401697948) (lf 7315726417) (lf 98966247473176)) (node (node (lf 125905424130211) (lf 9445669791436188024844) (lf 125905424130211) (lf 125905424130211)) (lf 1941725) (lf 70926889492573) (lf 139650862661696))) (node (node (node (lf 900812294652502150) (lf 8264916051025648255006) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 104465350049934) (lf 8707854084876131860516) (lf 104465350049934) (lf 104465350049934)) (lf 69825364418591) (lf 3244301)) (node (node (lf 10404369013426366930962) (lf 12013748250) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4094124059) (lf 8560289170271767347292) (lf 4094124059) (lf 4094124059)) (lf 131407277777095) (lf 3211601)) (node (node (lf 105014032031887) (lf 120955406614536) (lf 105014032031887) (lf 105014032031887)) (lf 12819226783) (lf 2056403) (lf 136349911810076)) (node (node (lf 2751782947) (lf 122055320911886) (lf 2751782947) (lf 2751782947)) (lf 15101206729) (lf 9445872513899808129212) (lf 138553498501216)))) (node (node (node (node (lf 1106053) (lf 8265105198911463276568) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 127553684439066) (lf 101716168319113) (lf 101716168319113)) (lf 118211661586583) (lf 70927023841377)) (node (node (lf 221203) (lf 900825490133614636) (lf 221203) (lf 221203)) (node (lf 1482805) (lf 129756331606096) (lf 1482805) (lf 1482805)) (lf 70925010329681) (lf 3440927)) (node (node (lf 51129237069837) (lf 14765416540) (lf 51129237069837) (lf 51129237069837)) (lf 35738221977645) (lf 136904835670185) (lf 3457381)) (node (node (lf 123705863954585) (lf 8117261023746805940236) (lf 123705863954585) (lf 123705863954585)) (lf 811075) (lf 9298276040562678857908) (lf 102266124582956))) (node (node (node (lf 11074117765) (lf 7822194192156302082076) (lf 11074117765) (lf 11074117765)) (node (lf 368653) (lf 108862389141536) (lf 368653) (lf 368653)) (lf 8120967193) (lf 70926620958785)) (node (node (lf 10671562903) (lf 9298023803242437673012) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 140753327095916) (lf 1564851) (lf 1564851)) (lf 123710025113761) (lf 3309873)) (node (node (lf 121506572230797) (lf 999907980940656710) (lf 121506572230797) (lf 121506572230797)) (lf 103916399599773) (lf 138554371768492) (lf 3375485)) (node (node (lf 11208532131) (lf 114358605185036) (lf 11208532131) (lf 11208532131)) (lf 127556839325832) (lf 1121531563521933496) (lf 105565599039546))) (node (node (node (lf 1188963496369373188) (lf 8265096193911231774748) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 9445723845626832846880) (lf 130304812884133) (lf 130304812884133)) (lf 12839492372788973043740) (lf 1157563659344150720)) (node (node (lf 88520954929289) (lf 9150593983432754987092) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 8707854109065387671632) (lf 12953526453) (lf 12953526453)) (lf 107598678076773038304280612) (lf 3162439)) (node (node (lf 86441664369572064459407374) (lf 76974940848136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4362592315) (lf 8657903697) (lf 117657945423896)) (node (node (lf 95119098552453) (lf 9445723834631716569100) (lf 95119098552453) (lf 95119098552453)) (lf 6376005711) (lf 68726792364093) (lf 16644636792))) (node (node (node (lf 147337511018500) (lf 8412724190796216795166) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176664227982) (lf 122058407919676) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 140202833862871) (lf 3162383)) (node (node (lf 102814874558611) (lf 806234503990509600) (lf 102814874558611) (lf 102814874558611)) (lf 138001394393243) (lf 131407143297191) (lf 3178841)) (node (node (lf 8191210140627843104918) (lf 130851011411976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362575905) (lf 9224480056518695862450) (lf 117658348077086)) (node (node (lf 11745435815) (lf 140747018862606) (lf 11745435815) (lf 11745435815)) (lf 14430134419) (lf 115457138711704186634747966) (lf 139654620758136)))) (node (node (node (node (lf 1335431) (lf 6346436651858344083484) (lf 1335431) (lf 1335431)) (node (lf 828755251310133384) (lf 8707755000186771390490) (lf 828755251310133384) (lf 828755251310133384)) (lf 1108003719927611542) (lf 70927023808577)) (node (node (lf 14161240211) (lf 1008916279237279788) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 127558113624156) (lf 103916265447589) (lf 103916265447589)) (lf 8657838173) (lf 3244321)) (node (node (lf 6241394717) (lf 15570108467) (lf 6241394717) (lf 6241394717)) (lf 68723839311917) (lf 1117020815994978472) (lf 3285391)) (node (node (lf 123708011454621) (lf 87970325725196) (lf 123708011454621) (lf 123708011454621)) (lf 12027736550504384708614) (lf 2040055) (lf 123156845821996))) (node (node (node (lf 4764852231) (lf 9371720694350722990108) (lf 4764852231) (lf 4764852231)) (node (lf 7315234853) (lf 127554087092256) (lf 7315234853) (lf 7315234853)) (lf 6376104027) (lf 141304359002305)) (node (node (lf 14429642899) (lf 9150539925943575281722) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 8560226107782356140102) (lf 1564823) (lf 1564823)) (lf 1153045214564942032) (lf 3522869)) (node (node (lf 121508719730829) (lf 999913478498795600) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472885) (lf 16040902830) (lf 3539325)) (node (node (lf 29140078370853) (lf 129751768203276) (lf 29140078370853) (lf 29140078370853)) (lf 876623) (lf 8389615675) (lf 136351925076026))) (node (node (node (lf 110511187370119) (lf 8486529180390187106332) (lf 110511187370119) (lf 110511187370119)) (node (lf 129754989961356) (lf 120957285662756) (lf 129754989961356) (lf 129754989961356)) (lf 16980353181) (lf 3178761)) (node (node (lf 101165338640520) (lf 9395658764) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526441) (lf 8707863116264642429008) (lf 12953526441) (lf 12953526441)) (lf 134706081079461) (lf 3342663)) (node (node (lf 122606352326811) (lf 7674539163777948139528) (lf 122606352326811) (lf 122606352326811)) (lf 8523341883) (lf 111830139851395718072385586) (lf 98966515908636)) (node (node (lf 125906229502117) (lf 8559982882616152113166) (lf 125906229502117) (lf 125906229502117)) (lf 7449731143) (lf 139105067180221) (lf 136353669906516))) (node (node (node (lf 94568470126724) (lf 1117002670025932840) (lf 94568470126724) (lf 94568470126724)) (node (lf 532527) (lf 8707755018878469062716) (lf 532527) (lf 532527)) (lf 123160269340830) (lf 3326223)) (node (node (lf 102265185861787) (lf 936836691409895456) (lf 102265185861787) (lf 102265185861787)) (lf 1126004372998078618) (lf 66527500755045) (lf 3178845)) (node (node (lf 35736342732825) (lf 8117504215927661133832) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421857) (lf 8121131061) (lf 139648580960286)) (node (node (lf 11745419399) (lf 8560280120191559106574) (lf 11745419399) (lf 11745419399)) (lf 6241820755) (lf 141304358887647) (lf 7895963151853741735960))))) (node (node (node (node (node (lf 286725) (lf 8264916047727113371672) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 8117288053041151606810) (lf 2751766537) (lf 2751766537)) (lf 16376307922) (lf 140203773386943)) (node (node (lf 1216014783430770703) (lf 9150548923247225389096) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369129474180087848) (lf 127556637229126) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 6510338141) (lf 3326229)) (node (node (lf 18143888236557) (lf 12617932860) (lf 18143888236557) (lf 18143888236557)) (lf 68723839311931) (lf 66527500738601) (lf 3342685)) (node (node (lf 10625756967207516225564) (lf 6936615359831718608908) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 141300197695649) (lf 16712114389) (lf 13423149096))) (node (node (node (lf 73733) (lf 8412471988117571960860) (lf 73733) (lf 73733)) (node (lf 1342104577880981538) (lf 8781587012478017601562) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 5839167513) (lf 70926889590881)) (node (node (lf 10182981046451145162756) (lf 8265105209906579554348) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1098979476296319140) (lf 129757271130206) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8657838161) (lf 3162411)) (node (node (lf 6241361933) (lf 16577822828) (lf 6241361933) (lf 6241361933)) (lf 68723570745373) (lf 1007723) (lf 3252619)) (node (node (lf 1008911880453079196) (lf 8117306059743079727116) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 126457260597382) (lf 8658034793) (lf 116559910174766))) (node (node (node (lf 10134610055) (lf 900818891990007836) (lf 10134610055) (lf 10134610055)) (node (lf 3020201997) (lf 8707755003485306273824) (lf 3020201997) (lf 3020201997)) (lf 68725987057749) (lf 141304224751809)) (node (node (lf 1253401) (lf 1026943873765376096) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 9445723866517553774662) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6913040483) (lf 3522875)) (node (node (lf 990895282853224588) (lf 999920075568562268) (lf 990895282853224588) (lf 990895282853224588)) (lf 139100905906333) (lf 909417) (lf 85772107743256)) (node (node (lf 88255274414894044026257412) (lf 8117504218126684389388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1810641) (lf 17114816699) (lf 123158187999296))) (node (node (node (lf 900803497552822404) (lf 8264898036627138740254) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468943) (lf 140748495257636) (lf 7449468943) (lf 7449468943)) (lf 53332689936415) (lf 3326217)) (node (node (lf 10404224882845128286226) (lf 1112510063635562508) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622809) (lf 8781713142954398154832) (lf 16711622809) (lf 16711622809)) (lf 108203214782563847118798886) (lf 3293515)) (node (node (lf 122608365609119) (lf 103363220307976) (lf 122608365609119) (lf 122608365609119)) (lf 12819325103) (lf 2007219) (lf 117658213859356)) (node (node (lf 8412526037914533249156) (lf 108861181181966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1712209) (lf 139104664527037) (lf 125359358771296)))) (node (node (node (node (lf 548883) (lf 7896161310237346398232) (lf 548883) (lf 548883)) (node (lf 92919941079177) (lf 108861986488346) (lf 92919941079177) (lf 92919941079177)) (lf 6376054855) (lf 2105473)) (node (node (lf 95668115988614) (lf 9297969755648862617644) (lf 95668115988614) (lf 95668115988614)) (node (lf 1532083) (lf 120960238452816) (lf 1532083) (lf 1532083)) (lf 6510338129) (lf 3277083)) (node (node (lf 4093878299) (lf 16577511494) (lf 4093878299) (lf 4093878299)) (lf 33539064438813) (lf 128108608430249) (lf 3318163)) (node (node (lf 106113677910173) (lf 6936669403027247153164) (lf 106113677910173) (lf 106113677910173)) (lf 1153027620231119008) (lf 16443547861) (lf 136350717116456))) (node (node (node (lf 303109) (lf 6862963500321660567580) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 90170691190816) (lf 1417261) (lf 1417261)) (lf 8120967253) (lf 70926889394241)) (node (node (lf 10182981059645553180676) (lf 9371954890327439704108) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1515687) (lf 130857453863016) (lf 1515687) (lf 1515687)) (lf 141302345490653) (lf 3326251)) (node (node (lf 103914654638235) (lf 17181892736) (lf 103914654638235) (lf 103914654638235)) (lf 106115557187741) (lf 16980484325) (lf 3449251)) (node (node (lf 303139) (lf 8117414146134136815628) (lf 303139) (lf 303139)) (lf 128106595147913) (lf 1153058410315284712) (lf 13423247412))) (node (node (node (lf 13356032135) (lf 9298023790048298139676) (lf 13356032135) (lf 13356032135)) (node (lf 7315234829) (lf 8781587015776552484896) (lf 7315234829) (lf 7315234829)) (lf 12839492374438441861204) (lf 9482770506747171569856)) (node (node (lf 204809) (lf 1117018065336205412) (lf 204809) (lf 204809)) (node (lf 8120705081) (lf 8781713137456840015942) (lf 8120705081) (lf 8120705081)) (lf 126459139874978) (lf 3350935)) (node (node (lf 52229017165839) (lf 1153049059969204328) (lf 52229017165839) (lf 52229017165839)) (lf 9298023808194401632412) (lf 893033) (lf 105563317338136)) (node (node (lf 99517413499043) (lf 8191345237617185357836) (lf 99517413499043) (lf 99517413499043)) (lf 1810573) (lf 70926889492541) (lf 14228717652))) (node (node (node (lf 900812294652502148) (lf 9371720695450234617886) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130854635823270) (lf 108864268189756) (lf 130854635823270) (lf 130854635823270)) (lf 69825364353055) (lf 3260685)) (node (node (lf 10404369013426501148690) (lf 16577151002) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 94905178124558541550665754) (lf 9445732885811436437596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131407277777063) (lf 3244369)) (node (node (lf 122606218076303) (lf 122054918258696) (lf 122606218076303) (lf 122606218076303)) (lf 17114325167) (lf 2056371) (lf 138548935098396)) (node (node (lf 2751782919) (lf 127552879132686) (lf 2751782919) (lf 2751782919)) (lf 15034097864) (lf 9335178535360133824700) (lf 139653010145376)))) (node (node (node (node (lf 1204357) (lf 9150548914451132366872) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 129752707727386) (lf 128105521160357) (lf 128105521160357)) (lf 122609976533143) (lf 70927023841345)) (node (node (lf 1812127763) (lf 7896071249239915102252) (lf 1812127763) (lf 1812127763)) (node (lf 4094074917) (lf 130855843250256) (lf 4094074917) (lf 4094074917)) (lf 53332689952801) (lf 3522847)) (node (node (lf 51131384569883) (lf 16577691740) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977629) (lf 1117020816129425608) (lf 3408231)) (node (node (lf 123708011454623) (lf 8559982881516640485388) (lf 123708011454623) (lf 123708011454623)) (lf 12027736550504854511682) (lf 991351) (lf 105564659515436))) (node (node (node (lf 1105927) (lf 7895981168451274506268) (lf 1105927) (lf 1105927)) (node (lf 892973) (lf 114359947362336) (lf 892973) (lf 892973)) (lf 1549291054145634328) (lf 8657838145)) (node (node (lf 10268893319) (lf 954873084245606452) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 140753461313646) (lf 1466535) (lf 1466535)) (lf 141302345490593) (lf 3375413)) (node (node (lf 121508719730843) (lf 1062958375723958342) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021021) (lf 1957999) (lf 3391869)) (node (node (lf 15235063971) (lf 120955675049996) (lf 15235063971) (lf 15235063971)) (lf 127557309112456) (lf 1153058410315186360) (lf 13423296570))) (node (node (node (lf 1188972292462395396) (lf 9150593952646429409308) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 9445732852826087604256) (lf 130303739076749) (lf 130303739076749)) (lf 12839492374438441811996) (lf 3162371)) (node (node (lf 101715631349897) (lf 9150593984532266614870) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 8781641085360360095824) (lf 12416622761) (lf 12416622761)) (lf 128108474425509) (lf 3211591)) (node (node (lf 88521357615255) (lf 8117197971152999383048) (lf 88521357615255) (lf 88521357615255)) (lf 4362592287) (lf 1056873) (lf 123155503644696)) (node (node (lf 125906229469349) (lf 9445777877827245113356) (lf 125906229469349) (lf 125906229469349)) (lf 7449747535) (lf 114852675792889672658419772) (lf 16913072252))) (node (node (node (lf 147337511141389) (lf 7822257249148155150376) (lf 147337511141389) (lf 147337511141389)) (node (lf 4362461229) (lf 127555966140476) (lf 4362461229) (lf 4362461229)) (lf 140202833862815) (lf 3211535)) (node (node (lf 102815008776339) (lf 12013797408) (lf 102815008776339) (lf 102815008776339)) (lf 138001528610971) (lf 9076843046387410583718) (lf 3211609)) (node (node (lf 8191210140627843072142) (lf 140746616209416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8657575997) (lf 2007157) (lf 123155906297886)) (node (node (lf 11342766215) (lf 7674737325460087685134) (lf 11342766215) (lf 11342766215)) (lf 117661972979858) (lf 115457138711704186634616894) (lf 139654889193596)))) (node (node (node (node (lf 1335443) (lf 6420223628153316507676) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 8117504225823265783834) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1108007568553853078) (lf 8658083937)) (node (node (lf 945853788618670227) (lf 1144024268058640428) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702591025317) (lf 129757136912476) (lf 134702591025317) (lf 134702591025317)) (lf 6510321697) (lf 3277089)) (node (node (lf 33537319477261) (lf 15570722920) (lf 33537319477261) (lf 33537319477261)) (lf 68723839311901) (lf 7449976939) (lf 3482023)) (node (node (lf 123708011454617) (lf 7674566187574735667212) (lf 123708011454617) (lf 123708011454617)) (lf 127008023060679) (lf 2089207) (lf 125355869110316))) (node (node (node (lf 9597689991) (lf 7084333436405832597532) (lf 9597689991) (lf 9597689991)) (node (lf 4094009357) (lf 129753110380576) (lf 4094009357) (lf 4094009357)) (lf 8255152219) (lf 141304358969569)) (node (node (lf 10671546503) (lf 1008916280579457088) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 8707800060372300988486) (lf 2023615) (lf 2023615)) (lf 1013431976714698912) (lf 3359031)) (node (node (lf 990879889489084556) (lf 1112511167710609488) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115557073053) (lf 17047609518) (lf 3359103)) (node (node (lf 55528894308389) (lf 130851279847436) (lf 55528894308389) (lf 55528894308389)) (lf 745539) (lf 8523833403) (lf 138550948364346))) (node (node (node (lf 92919001325701) (lf 9150611967044938924060) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763625100) (lf 122056797306916) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1135030266232471708) (lf 3211529)) (node (node (lf 828750302635278472) (lf 12013633548) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526425) (lf 8781650092559614853200) (lf 12953526425) (lf 12953526425)) (lf 1099008067021611234) (lf 3162443)) (node (node (lf 88521357582479) (lf 87970057289736) (lf 88521357582479) (lf 88521357582479)) (lf 12953575611) (lf 2023669) (lf 102265050841116)) (node (node (lf 125906229436549) (lf 87970459942926) (lf 125906229436549) (lf 125906229436549)) (lf 5302181903) (lf 141304224719085) (lf 138552693194836))) (node (node (node (lf 1171471) (lf 7896161319033439420456) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 8560280145480326545468) (lf 4362444841) (lf 4362444841)) (lf 139653010940062) (lf 3178773)) (node (node (lf 102265051635858) (lf 1112503467907874848) (lf 102265051635858) (lf 102265051635858)) (lf 1548349) (lf 57731273498665) (lf 3195229)) (node (node (lf 53328528777241) (lf 8707800026287440527368) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744801) (lf 8389566549) (lf 94569274638376)) (node (node (lf 15503581351) (lf 9445723835731228196878) (lf 15503581351) (lf 15503581351)) (lf 7852499029) (lf 141304358887615) (lf 8264898033328603856920))))) (node (node (node (node (node (lf 155655) (lf 9150359763266782461976) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 90170288537626) (lf 7046766629) (lf 7046766629)) (lf 134155184283858) (lf 9445881521099734106302)) (node (node (lf 10604372102) (lf 9150593959243499175976) (lf 10604372102) (lf 10604372102)) (node (lf 434227) (lf 129755660517446) (lf 434227) (lf 434227)) (lf 53332690051153) (lf 3162395)) (node (node (lf 33537319477275) (lf 13288128563) (lf 33537319477275) (lf 33537319477275)) (lf 33539064504365) (lf 8121032745) (lf 3162463)) (node (node (lf 10625756967207516225560) (lf 78074720927756) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 869299194305118368) (lf 16712114357) (lf 116559507521576))) (node (node (node (lf 2483101701) (lf 8486258964412544385052) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966160048162) (lf 9445669799132769419290) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 8120967255) (lf 70926889590849)) (node (node (lf 10182981059645553180690) (lf 9150548925446248644652) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 93696104730989123072213014) (lf 130856782774366) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510223393) (lf 3195179)) (node (node (lf 6241624093) (lf 15973376110) (lf 6241624093) (lf 6241624093)) (lf 95509714830349899919622172) (lf 1941613) (lf 3375481)) (node (node (lf 1008911880453079192) (lf 8707601870102859120652) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 126458200121478) (lf 113643749955258445950943288) (lf 123156980039726))) (node (node (node (lf 11208351879) (lf 7084387479601361141788) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 8117504229121800667168) (lf 7315234853) (lf 7315234853)) (lf 53332555767837) (lf 141303956119745)) (node (node (lf 2214797335) (lf 1117015866312949856) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 8707863110767084290118) (lf 1515577) (lf 1515577)) (lf 7181475939) (lf 3178813)) (node (node (lf 1302559) (lf 1044956071842349148) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 1056879) (lf 92369177608216)) (node (node (lf 95119098552483) (lf 8191291194421656813580) (lf 95119098552483) (lf 95119098552483)) (lf 1941713) (lf 139654890217658) (lf 136352327729216))) (node (node (node (lf 900812293645844612) (lf 7084324430306089467934) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 7674737337554715590692) (lf 131403384938639) (lf 131403384938639)) (lf 69825498701855) (lf 3178765)) (node (node (lf 10404368998033204142098) (lf 12013649934) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9150449853405299277976) (lf 9445795929609149972560) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 131407277777123) (lf 3342667)) (node (node (lf 87421577519247) (lf 108860778528776) (lf 87421577519247) (lf 87421577519247)) (lf 12819325087) (lf 2056439) (lf 123155772080156)) (node (node (lf 8412526040113556504708) (lf 114358739402766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6510223439) (lf 9445872513900345131228) (lf 126458870415456)))) (node (node (node (node (lf 548899) (lf 8265096191712208519192) (lf 548899) (lf 548899)) (node (lf 128104447402149) (lf 114359544709146) (lf 128104447402149) (lf 128104447402149)) (lf 122609976631495) (lf 70927023841401)) (node (node (lf 1204243) (lf 7084387488397454164012) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 122059750096976) (lf 1466531) (lf 1466531)) (lf 8657838175) (lf 3293467)) (node (node (lf 6241361947) (lf 13960110160) (lf 6241361947) (lf 6241361947)) (lf 68723570860077) (lf 136904835899593) (lf 3309923)) (node (node (lf 123705863954589) (lf 84671790792716) (lf 123705863954589) (lf 123705863954589)) (lf 1153027620096901280) (lf 16443547829) (lf 95669054717996))) (node (node (node (lf 9463472261) (lf 7084324429206577840156) (lf 9463472261) (lf 9463472261)) (node (lf 368677) (lf 103364830920736) (lf 368677) (lf 368677)) (lf 6510256153) (lf 8658034785)) (node (node (lf 2080579607) (lf 7084387492795500675124) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 140753058660456) (lf 1515671) (lf 1515671)) (lf 123710025212065) (lf 3178801)) (node (node (lf 121506840682651) (lf 936857586157355078) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472891) (lf 15906676909) (lf 3187075)) (node (node (lf 319523) (lf 8560136003903971360780) (lf 319523) (lf 319523)) (lf 128107132035209) (lf 9445854497302812360888) (lf 116560312827956))) (node (node (node (lf 1122313) (lf 1026930676673052700) (lf 1122313) (lf 1122313)) (node (lf 33538124849165) (lf 9445669802431304302624) (lf 33538124849165) (lf 33538124849165)) (lf 12839366271999406669852) (lf 1157564759124213952)) (node (node (lf 2214797321) (lf 8265105231896812109908) (lf 2214797321) (lf 2214797321)) (node (lf 3825541145) (lf 9445795924111591833670) (lf 3825541145) (lf 3825541145)) (lf 1876069) (lf 3522881)) (node (node (lf 52228882915343) (lf 5239505895649074839560) (lf 52228882915343) (lf 52228882915343)) (lf 9298010295745849426076) (lf 1056877) (lf 13423018008)) (node (node (lf 125906229436579) (lf 8560280119092047478796) (lf 125906229436579) (lf 125906229436579)) (lf 1941645) (lf 70926889361469) (lf 15034024032))) (node (node (node (lf 1155085) (lf 8265096195010743402526) (lf 1155085) (lf 1155085)) (node (lf 130853629116558) (lf 114361826410556) (lf 130853629116558) (lf 130853629116558)) (lf 105785658228184424664186958) (lf 3293453)) (node (node (lf 87421711769747) (lf 936847139119169562) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 9445777921807710224476) (lf 105016045559963) (lf 105016045559963)) (lf 128108608413863) (lf 3293521)) (node (node (lf 122606218043535) (lf 127552476479496) (lf 122606218043535) (lf 122606218043535)) (lf 17114325151) (lf 1859795) (lf 139648446742556)) (node (node (lf 6912598055) (lf 129751902421006) (lf 6912598055) (lf 6912598055)) (lf 14430150867) (lf 9445872510601273245884) (lf 136354743648356)))) (node (node (node (node (lf 1335429) (lf 9150593950447406153752) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 140747824168986) (lf 128104447385737) (lf 128104447385737)) (lf 1108007568553951430) (lf 8658083961)) (node (node (lf 10403111059) (lf 9298023798844391161900) (lf 10403111059) (lf 10403111059)) (node (lf 7852171301) (lf 140751448047696) (lf 7852171301) (lf 7852171301)) (lf 70925010329633) (lf 3178785)) (node (node (lf 2214830093) (lf 14899634270) (lf 2214830093) (lf 2214830093)) (lf 68723839311925) (lf 1117020816129425576) (lf 3309933)) (node (node (lf 106113677893785) (lf 9445426597056309575692) (lf 106113677893785) (lf 106113677893785)) (lf 12027664488512300269574) (lf 1040503) (lf 13423181868))) (node (node (node (lf 1006706695) (lf 8264916049926136627228) (lf 1006706695) (lf 1006706695)) (node (lf 4094009381) (lf 120957017227296) (lf 4094009381) (lf 4094009381)) (lf 12691900407449786155032) (lf 141304359002361)) (node (node (lf 14429659287) (lf 1008916279774150708) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 8117504250012521594950) (lf 1466519) (lf 1466519)) (lf 141302345474209) (lf 3391797)) (node (node (lf 103914654638221) (lf 1112518863621029958) (lf 103914654638221) (lf 103914654638221)) (lf 106115557138605) (lf 140203773452463) (lf 3416479)) (node (node (lf 1351717) (lf 122055186694156) (lf 1351717) (lf 1351717)) (lf 647235) (lf 8523849851) (lf 116560715481146))) (node (node (node (lf 1188972293469052932) (lf 9298167905236374257692) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 129754989961380) (lf 108862657576996) (lf 129754989961380) (lf 129754989961380)) (lf 15101305045) (lf 3318163)) (node (node (lf 87971199107208) (lf 12013600776) (lf 87971199107208) (lf 87971199107208)) (node (lf 12416622745) (lf 9445723872015111913552) (lf 12416622745) (lf 12416622745)) (lf 130307497681061) (lf 3227975)) (node (node (lf 88521357615247) (lf 78074452492296) (lf 88521357615247) (lf 88521357615247)) (lf 8523358271) (lf 860241) (lf 92369446043676)) (node (node (lf 125905424130181) (lf 7674539167076483022862) (lf 125905424130181) (lf 125905424130181)) (lf 5436465167) (lf 114852675792889672658288700) (lf 17047289982))) (node (node (node (lf 1206988891270258692) (lf 1008916278968844328) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 385069) (lf 129754989428796) (lf 385069) (lf 385069)) (lf 140202699579551) (lf 3244303)) (node (node (lf 837756402579759250) (lf 16577200160) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221082) (lf 9076870067985174806694) (lf 3227993)) (node (node (lf 8191210140077751713934) (lf 7674737322161552801800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8657575969) (lf 8389599349) (lf 136350046027806)) (node (node (lf 15503532199) (lf 8560226076996030562318) (lf 15503532199) (lf 15503532199)) (lf 1744981) (lf 141304358985967) (lf 7822122132363240767512)))) (node (node (node (node (lf 89070240841860) (lf 7084306414808068325404) (lf 89070240841860) (lf 89070240841860)) (node (lf 1044928033423917192) (lf 8191291202118238208026) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9076798001593970114710) (lf 8658083905)) (node (node (lf 3557007385) (lf 7896161321232462676012) (lf 3557007385) (lf 3557007385)) (node (lf 134702859460773) (lf 130856648556636) (lf 134702859460773) (lf 134702859460773)) (lf 70925010313297) (lf 3326241)) (node (node (lf 51129505521677) (lf 15570231400) (lf 51129505521677) (lf 51129505521677)) (lf 33538661785629) (lf 893035) (lf 3424627)) (node (node (lf 864779649745649816) (lf 8117288045344570212364) (lf 864779649745649816) (lf 864779649745649816)) (lf 127008023044231) (lf 2023655) (lf 136350985551916))) (node (node (node (lf 10134560903) (lf 7822203199355556839452) (lf 10134560903) (lf 10134560903)) (node (lf 7315365933) (lf 130852622024736) (lf 7315365933) (lf 7315365933)) (lf 6241869851) (lf 141304358969537)) (node (node (lf 14429708439) (lf 8265096213702441074752) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 8781587036667273412678) (lf 1368215) (lf 1368215)) (lf 1153045214564941984) (lf 3424567)) (node (node (lf 990895282853224602) (lf 1062963873282097232) (lf 990895282853224602) (lf 990895282853224602)) (lf 139101174472877) (lf 139654017630382) (lf 3383707)) (node (node (lf 55528894341157) (lf 140746884644876) (lf 55528894341157) (lf 55528894341157)) (lf 876611) (lf 8255266875) (lf 13423345728))) (node (node (node (lf 110511187370117) (lf 9150620974244193681436) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 127554355527716) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 3227913)) (node (node (lf 101165808427144) (lf 9396215820) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711688377) (lf 9445732879214366670928) (lf 16711688377) (lf 16711688377)) (lf 1099008066820260004) (lf 3195211)) (node (node (lf 122606352326807) (lf 7674566185375712411656) (lf 122606352326807) (lf 122606352326807)) (lf 12953575599) (lf 2056437) (lf 105563585773596)) (node (node (lf 6641602578041397330052) (lf 90169483231246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7449862223) (lf 141304224653533) (lf 139652204838996))) (node (node (node (lf 1215997190170861574) (lf 8265096200508301541416) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 368681) (lf 114362497499206) (lf 368681) (lf 368681)) (lf 1144037465621446814) (lf 3195157)) (node (node (lf 102265185853586) (lf 1062947929088426016) (lf 102265185853586) (lf 102265185853586)) (lf 35738222026805) (lf 66527500754985) (lf 3244381)) (node (node (lf 10625612834976808796184) (lf 8781587002582412951560) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557171361) (lf 8389566517) (lf 95668786282536)) (node (node (lf 8486285992611741450374) (lf 6936696432321592819738) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 761941) (lf 141304358756543) (lf 900814493674995736))))))
set_option maxRecDepth 524288 in
private def p20641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27fe4ff8105023e28224ffca31022627fa62ac65d18a71cc43344c51807200946204c4f94e2172c53c4c4d86ee29e24ecc127021a2762625c42f08a5312607c8c478032021a5c8c023172131161ff80a4988717f4134853c987f0d8461f81749883033c029498b9316047408381211325262e6208129022a262a620c99f0222281220dc5a10ac6106a30cc7cb0f8a18643e34c3f855e0e1a61ec005044d30e6270839a986f2f044774ad398722b4c2e78c3698770bac5114c398b9a174c5ec8ad6986f2f645734c35834a068416e83888d0f1a1c60d4c33896a17ec3274c31844e00140294c2f98560864616c2dd00c530ae2d5864a98530bac60cc3b91831306e60d80ea984f0bac4ad4c2585d6289a611c2eb1439308600d81e2983f026c04b841a9837002c1154bdf85d20bac501816d1835060e065868717be060a60ec1071321306e09980fa98330c9c0748af90d8d305e1e88a92982b0f442e68a969827051c12f868d97661a345d3871b0d512eae1ed83d1149a2e940a3816d1756280a608c3d907a2271c5cd8a48981f0f645474c0d87b60f4454a4bfd8bf62ff2605c71b0cc130261ff844e980f033c02b4c05820a052c2488b049807032c01280a49803032c0c44bff975a1baa5fec64f0c920b7c1c3817108f92fee16e8bf9870e0aec06d4bf78cba19fe398867e8cbf1c9432f805697eb03140d34bf385760e1a5f8c66d175e06225f7c0cb01492fb6327864905be0e1a340c7250d012fae0f9826c97d3082c5f3c0cd00af009402b42f9851a0be25f2c0c917662f8e0bf8be18d0e2f7e397869697bb0b94162469f8d9a1a7a5c4c6990e621a245c44b478b422d1a5edc03500a52f660b18bcc97af2af42e98ab697ab0dcc0c24bd3974e0bac3548b8b01d12f465bf82c50b56194a5e7cba50716096c3ca4ac995922afc1ef8ab895930f541e98ac8979b12d45c24bcb8c0a11f25e4c5fb0a792f1e2e182f8978b04ac07c4bc385ba0e1a5e0c2eb174e1a9619386a50e5e1b1a5d3c3bb174d2ef638d870117792efe5df8157021a28625dfc101079a021c55b8019022a03e450c4bbd87fe114a5ddc25f044d2ee6521810714312ede1748228976b1b343384bab87722eaa5d9c3b90bdd2ec601e8088975f1c6c34e4bad8e621bf25d5c2eb012603b25d4c5a108352e9e1758228974b17ec5d1c4ad08f92e86118823514f52e7e0908450973b00f40434b9b823a01d25ccc02300e52e5e2d0859d09012e562d0859d08f12e4e275853a972301c433386690e5e1cc4343865d01ce001c02a4b8f852607925c6c02300a92e2e38d868c97130bac0744b878932129c51b4b858bf611f25c1c26b0a7d2e06275853896ff0df41c282c496fb0a44147801e96f712642538a5096f30bac3c94b77894a2a825bac70d0d652dce2fd864896e3058c23d4b6f8de21c141f483b9089d2db65b68b6f091a12645764b6f96da2b5c2428ade96db123c252849b15a12dae014811700e12da60ae816105892d9e17080dc96cb02ec20c4b2b8b3a0da459546098b3a18225b1c2e304412d8614582d705450bde14682f68ce719cc397865a96bf01cc33487310cba014a373c6e707852d7603983e916b719c436686f085ef0d9c17b4b5986c60e222d8c59b0b61205e2cd88168e7b1c9432f47278e4e1cf2583c59b160d2d5e1728b0696ab02cc06c42ed8512038c1764b5385120bb25a8c2ab01b12d3e220814f01cd2d3615d838c8bdf024c07345858b0a17ba5a5c0e716932be433348178a26205a5a3c3ef08351cfe36b87250ced1b3e36786d10e751ae639686b88d871cfc3614b4586d609aa5a1c35f16852ca62cd82e316512d0e0f9826a968315642a7854715c92cfe2cd8b28967b0db429d46bb824e264a32cc6590d752cee145833b05a6162c15147278e7e1c9a395c72d0e552ce614582d305451ade35b8728966f043c4c54b3583022cce3348b318e621a62597c58b0bd12cb62cd858705b216ba35bc7370d6d2cae2e28608965316042d74b278ada0b12592c58f054909c6146827095eb0a342ce85c50ae50a9614582a484e3171457a426f84de0ae41384b238162036a590c807085a2002440c0b701b507fe0d981fe8d071c6c34145ef87de1012150c28b054117ae2f7855f0bd5160e2cd858310250e3e14682f681bf166c44040d781be0abc06b438b871e0aac1c54b1f85c2088258ec2db04422c6e15c83888b6b0b7c2da48878b36205e17185b488130b6c17081a68807100c2b18408902b157c2b5840084470a4405c81f6843f087c156822290270b8c2d948119026204440a8421102d221617285b491030b942d94427884e221444384211101109e2138883084621fa213c427085a21f2409c80d1026108c407480d884e10b44064b198b0616b258bc0bf08ee0dbc20c856b0c111ac633487310d612c5639786a4962719b4588c71b0e010826013820900a9195e32b86aa8d471c343514b0f8e621a9a586c26501052bde57b86a69617081401c8054961314841318226960f16042d846d385ba0e3235ec72f0da51ad615386b50e7e1af2582c0c903012c0e352872f0ccd2c0601d808295ff020c1dd822695fb1cbc3394afb81a60b1257cc72f0d0d2bde398867483ef167c0fb82c495eb0da417d41d78396075c00f4af38b3a14dc27bc1fd09ed2bc60e381d3003d) (ReplayFast.packedGroup 6 0x9a400c8045058a0ca45df8bc507aa095c50c432984b61dc43d0846508da1e6c31c87a2864f0edc118893b127a0f9c0a3815716d2287c19383cd15a20454194827b0d190c9e1ea8a1f0462271c12d8111064e0ca21f3cadb0a9a2b6449e893b076e08c4045808704be09a400c804516fe0b141f383cd178a2b4450f83d5022a095e5e082eb05061e043c9821504ad0f9e49d825b0f421e545e3832785061e4c3be82ff05aa1e420f4c215058907860f4801703c106f60dc813f030606142e48327096e0edc1f383d9157a24bc498854d037a2aea1f3c3b7127624f456d854d15b206f60de816102ba2f421dbc04704ce02220dec08b010e099c134804517a106e609f81830372303c0de43299852287a0dec183064e08c41dd83b91572290c55e8ab709160dcc09084510e061bf438687310e2e1acc36586990a560ca40de814717a906f614984cf0116021c12f801300360a1410081bd03ca299a193cbd707b22b442e98ada837304fc0c18c0f037204fc0c18231079a0f9a0dcc13f030608c4043801908b20edc1ec8a4906e60c9c0dc813301f111660438045027e060c0c2808b04d2099c12f8231076e0f6449d893d14920b141b983cd0776304412d866f0f2a1c3416986ab12b61e42193c3bb0772287c08382eb064e1b24363871b0e5e1aa4343441f801603aa0dcc3d914920dcc56d82310776271c608808b023a19bc12f870d04b61c5c35986ab0d96089c2958285065206ac0dc84cf04020a4c0f08a68876f0f341db43e794862ae40a389c11736047433487310d3212445ea43d598860e3a1dbc13f0306290c1b98931125e2ae40c28231077627040458b9b04be099c134866f04b61c3435986ab050a08a45d3822704020ba450c81ab035a03fc53380150136025c0ef841f058a0b4c44a846910cd061656483d907b62b720c1c3d107a61544563413f827e058c0c18abf07a20f6c57481850bd62b4c04582690462021c00c87a104b62f141c787bd184a153c61d4185827e058c0c18abf07a2022c1ed8ae904d208c41e684af04b630d422d87a1027e060c55f83d1079a096c2578231184e2b9c3cd4183827e058c0438045008e022c0c1818517b212d41ea83db12822b944a1854d15c211f425a8b7f034e17fc2fc82c517a2102417285ed0ac2162427b8516830b12d40b18087008a011c01a8b9d174a0f345d1847b172e0f542ff840b07b625fc4a08ae51392008c1628b7f049615340398409034e2b8433882e517a21b342e483b6830704fc1e88bd907a904fe09f8abf07a2316408c813f157e06141e883db15d231641b9838b030617ac3e44183846231641b98183028e05b45134185827e2afc60a8c1683070f345e7413f88b20f9c09f81011892317209fc3e7046211641dc869d028e05b409f84830d4e0dcc0c1818511f9060e1b983b90e020bac0c180e88e0328742e98a228d4f317c380413f88b20f9c35382310d3a051c0b68bfd0b921c041b988fd093a04fc3b348fd943a308c60c4701877223f4501827b17a51a7635385fb07ce11645c28483173a08c4380837312ee25f434e497797ae2adc5a089768e032e741188a4318be1c0249bc1410eb11a9e1f3845907aa0f6c56a8a4d15ca04841b9824b0ba62894353474b84320b12353cad515ca174c526837302422e7461c43e788b20ee41e8855107ce155c5d083d51586291456585fb02420dcc353814702da2f545c48a1a8d4f048449a89370776022c0438b9d04be099c134804512f20b145a080cf0b5617240c4864b0d320b7416987310e961a9c4adc30b045111664bd8bb9174a05b422c83cd12b6047460e495b933a0444501445992f62ee41188ba5028e12b45fe85c902da17ec566817118022eac47e84790b4205bc22c82570066256c01e8bb104be099c61b82c50426018c16e82e50ca1256e1188be512b600e4064802518ae05fa5d5c3bb04f60dcc5ef8bab0452195c3474c01871e096c60084598eb21e543cd8459070e0b743cc842f0e9130061b9879305d6280a5dccc0d15991b0615386d10d812b364bd84ad07aa2e941188bfd028e05b42e48bb9159925ee25683d10aa20f9c1ea8ba502e205b41c78a1b05d61ee20c2c1850e32114247ecc2914051c0638083d10d3a23f2344c7310d111a761dc869d08a2300437e469d87a225ec63080cf04f2062402b8c0b0d3923f61dc88fd148e1144381870d0d960c9c17482eb140603fc60f84808e030f441dd83b9050609ec1b98a4712be114401c87030e021c3438d86ab0cc230f402a497d87a208c462f83730a7a097c1e883bb18c2174c618897c98c30f441dd897b186300e406781890d321a74398871b0d4e19846184c5f9496174c5234c5d98ba04540908a0298bb291c0838a1c98b70b6c1c34c578d3a302c0294c3992fe2d061dc849d18712cc60c4871996621bf21dbc3bb076e1c6436d8b409873114437e80cf0e621a640c44c27957e153c1e88a96968314ac2678c390a2d289e1188a270a9e315a513ca27184a3062573c62915cd2ba65a08ae897cb0dcc60c8be5184d28960a3816d18522892600c7310d32300262cca4b0a9e293a62bcc2914452b3e018821703d12b365218a1906e630a255fcabf157a15645674abf8a9e154456043d5957e2af41ea8acc957f150c2a88abe989305b462449ff93fe26644c681091359)) (q (ReplayFast.packedGroup 6 0xe92408c10d14dd1666408859910f610a421288d290f7234421788d48b3310c42cc842b119d21e643c85030a0e233243cc87b0a0221e2635c3ff18d531b60a3847a98d704945338c699626113a633c6eb18c53196241845c98c712641f443d5820a0f52630c40d090a233a62fc12f01f131760ad847a8e5f10fc397472187fe1c8262cc157010d315e0ab8b9c98ab147c1154a6987d2162653486ea872f00e41cb45138a2616220fcc01f16fa07e41624c3d8026006c0f34c3b84d205840454c3984c608a261bc3ad00861b7a618c04901110de630a835706f130a61a18b60984f17043044327823e0c9c5ff4c25895a1cc25adcb5b17fd2ed65da8b6e9847008c60fc11f00e130360118c0c983b0f442538183182f2ff41f44c1585d203f2608c03900d911361e18b110899303e2cd8516971f058c04340a9971e02a2606c0731817314c60586eb07d1302e01c8c0a97eb2fd40294c0b8cce19ac35e873d00a610a41cb467b8cf61bc2600c14708f92ffe25083e897fb0ca437841c3835a070a5f2c69d0dd92f7e5ff845497af10fc3324bd382c611f2565c02515952f3e16b80d8978f2bf45df4bc1881a11c20b7c16f010d2efe01d83dd010119a634e86689773147c3324bab8bf614e25d1c51f046a089a5d0c51f044d2b4e07e8ad301f12c361f18b0c9737172c2518454971b0b2c2ca4b89857e09b25c2c0a5000e014a580c09316012e060b68b9c95b705342458ada96f3024c6224b7180a20a4c10081de8e9702fc20e421184221d2a5b2c6850e092d5e133826905892d3e2128180969705bc0b882c496830fcc5d448678916219a58cc41107e92c5e0e7801e9603052c22080e689c70f6c2714149887e05240738be103012bfe00d81e495f731540c14ae987fe2fba573c41307e92b860a6849115b72b6c33cc181175e19e256fc04d05892b6e1f08ada95bb024c0524adb829a020256ac36705f12b4e1b386c8959b035c064874495971cf46204ac984c206b457f4ac780e22b0e341866c8d171a043454abf848a01ca512c58714491cde01887369577161c151408587c2053c0424ab982c62e7238ac3b716d22e72303c2610e2a181a1ccc39904be138429d4a7b84c2181c33a8a6998a6299e119870e949b10341cb4a45846614845cc8a27976a1b9a512c2d90b61287e00e81e292f70914102897b0371286e16c82a294070e6439f86069393091410289c1973231545c647158cea314c359c23300e5134e38a86b309a525f61b286c88bdf042c2f742578072008c092825692f731545cc49798d9a199a4bbc5dd0ae51b4633786670cae2bf4368495b805606b403b894396062c224a0c6cb0cea314c03a493d8cce01da2f4c6370bd124c60438045058923f6335873d17cd22561f78418910b16445b048678876113a409c0d515f5203620a80c28e4310ec3904781976a01c23b8c5fb17011cde10b80628e6b195c11347318bf611e2397c093021e039a396c2c5017b02e405e801e8e4b06b411347238ade137a1d0c4eb07411c86242844e8e3f010c00f471d846a098437c867501051be6587851f04c21be433246ff8d4e1bfa38bc717044d1c6e1f380628e2f1ab437344d5836a1352389c56b17511c460d9801e8e1f049403a470d87fe1152271c4e307311c2e01b80528e0f008c0384701881a1b7237ec44108d11be600782268def093437b44e784822e6226ac4d509ce133237bc02900e51b9613080848dc7147c130822886d317141b482f88dc3053c5a7800701011b7e27583a48dbb00ec1cb46d78092021a368c0830012089a366cafd0d97098430345f5806e169e130808288d300a4234459988662032272c59909c916562ca85a68b2f165c2fa45f38b2e17ca1cac39107290e6e1c8839a87330e441cc4299850e0a621cbc391072d1b261468bc68d8b1b4436246958da21a52343c72d0d0d0a9e39682a68d5b1b3435646918d9a1a42342c6cd0d0919ee366867a8ccb1cc433246c78e3a1c4a35fc7370e691ace39b871089931c3426446ab8e361be2353c7250ded1a7639286d68c171cbc30540118e5e0042346c72f0e0d156e391855a8d0f1c7c2ad46718e42156a264c70f09910f0e37183c28cd31b841e146658dbe0f0a32ac6e50785182e36e83c2854f1afc15340118caa0042303c3dd160117e62cd8b568bd70fcc5b245b58b3a2c5a2d9c59b110916be2cd8b188b5b166c2da45898b36204a17dc28d05f5160e2ce86068ac3166c2d9452b8b3616ba288c59b0b5913de2ce860a813b0a4404e42a385160a8a27ac59f09e9105e2d084168833168420c441d8b421072267c5110b0511b638d870a88d3042c0498b4b00ed116e0668023006e014c22d865c88cb12bc5b8445b8e6219a422c43e7807e0f9a22cc24100e50f9e02082c487ab090403a406d804a01b2194c6cd0cc90c9e3758c5300e1095e03886690e621974036c0cd00a501ae035801300d906f62e98450837300e45c64185819e12740c441838072310209fc13f14de0f442a88a7a827f04fc0c18185157e0f6456d854f15bd061609f8183030a08c40dc81bd064e0f6412b814702ae28641948bbf05d61a3413d8c18865304fc0c18185037206f419383d904ae055c50c83d50462096c5bc4257827e060c0c281b9037a0c9c1ec8abd0a9a2aec498892f076e08c4045808704be) (q (ReplayFast.packedGroup 6 0x28826b4c3d91a451c9e1bb81888be71c9c2f94d67870219426b2c2d3058932de0198cb69ac700245d04d61819a043c0524c3985d630e26afc5370a2d357632b8ba29ab708bc5354d599752120265bc251196d08462d0859d08fd05861d286d709de05840ae8211102601aa62fc15718bd355e44282a30b1611726aac03101aa34726a9c35f07111c662e987189663122c0de812116612f8e0a58be31601182e28e83db0c1534ce1b980cb1a65354627983a689cb18042e344d3803a079a262c4c509a6139269cc38705ba3282083c373020e34e4217817e9a9f06cc0f24d4d81b2018a6a5c4030b312e2615d8b8889bb15bc26e4d49862e0b2a04bc097003d351e145828f03c931b60018c6c9a8b08bc3924d43857e0ab406c4d418426083416249ff801227fa69fc0b3058908ee28f823b0e490f0e21f8115078534f61b2826c9a7700740ef4d39820e2f52623c16d188e03fa69bc43f1a6d1c660c4871908a934de084844e83d3083c0f44d35812e03fa699c119031107fe27681fe9a6304d422e4d2f807a00c45be4a058216045c0928a04962f077458b4a1f802a287a696c28b051e079a0b7c04502dd34ae21f811308a134a62ce85a102c61202693c59f0b4201241d34a5582ae03ea518c125024628c224fc487093e2952692c59f074d219e08f8866872f0f6c1cb4d238882182a690c291051a03f2576c49509562bb268fc16d010d347610980629a37169421c4d198b160a8a670c163011532ce14d81e092632da44984cb18b4202fc1624c7b869203c41a84c0f8b3e303a1bcc61506f1052608481488df308d437c495b822632c2184cc7b0611223e1e88bfe901b042c447457b8466256a165c2cb0af51c0625a8ce081d7003c07544c987ba1c02025c04b10190e4e1c984c88dc708d43714597806232ca1adc35b0b2d31ce25b8c729a2f056c5e64d158c8617e246ac2d711a930a62c58c288bd716842f54d138a4208aa688c7f30f96189c3fa4d0f894e3202238c43b08e12cf659e85389a1b00bc03d4d0b8192028a684c12d05de056407b4d0782b604b407c4d05800e1a6433f80a49a07124420683d908e134063758cfc99ff32ec1624cfd87ae318a366c6cd0dd133ee26087ce99f30f4c24383e899130f4c6444b0182062c0267bc0c915bb040c56e4c678eaa10ac3f04c0d87a230325dac39108760f643054ac9807227fa526c0390cce1af44ff48d38932299c09283ff176919766298c6680ab08141178037004e197402a408187c2020232ec65b15fa19745878ac88d6f091403b445788ae100a2bdc57b0d6e234a388c04d0e2127fe1ec8a4c8d9f13741e584068b6f02dc06c43798b6e1b3c1bc45d78b76175a4c5c98b13fd33d62bc850505a30b442ca4cf386ca09aa367c6cf0ba915ee2bd82988c8b191416f8b0699e3160428844f786da13da677c3650a79107e58a8af9045208941e0841e99db0db46134cb1887e32c45a480748b2f16f42cb4ceb85aa163c0ea82a48dbf0ea436f4ce78b0e339a674c0930155339e16c856087330f741cc4ce5805608e45ae4941846625025acc2df0c7e2d625fcc2dd032e2fe2671c11700e933862ff816508f9337e3e985b3110e01aa19ec33d07152f0621d8bc099bb047c03a4cdb805e32da66cc1ad16112fa6335873d17d1025604a80af01cd335e024801e99ab0a6c10a81de99a703241028050978b055c04380191789334606b8804960b046c5824c398a4230e2667c2e101b60afc10d4ccd953a1cbc50a42a185ae0a82652c0c91949332e065818099930ffc3d2443587fe10d2663c40d0fc133162c38b60998726ec11e8a769843004c6104cc180860e9255fc6eb18a62afa565cacb0dd932fe0158abe997b10fc23443bf846626ea075c3bd001a0efc07582eb0d1e195c11540eb85d604540754cbb812e055407c4cb985aa0a8265bc13700f532d602486de996708340d981de9963044c0734caf89b6135c2b946c1831e1b5a144c28906b21b0236ec2d701b519561ee86dc873300ec57e86bd0732020a1e1c51f047e0bac1e186551716195c656c0eb00163152636c43f0212039a0dec121091610ec0de46dd8d7a2bf401d86dd0102102c6364c9986ee3262655c4d90a651e0622887810e0932a62078ca781360fd2652c20500ad328e0b186d69943033c3a44c9f8bc214ca634cc6900e92b7e0258ade993b05b407f4c9b816611ea455c295048620aa450c8ab0862228264cc4a90311325e01b806c992b01241d14c938ed61d8c2118764982f305c0294aff80262bfa648c03716bf008c5af4c8f8ed610b43b34ad581fa2b5407c4c8d894e0fa2645c01d03c9322624a83e8990f032c3a84c8587ba1b72641c7450eb602843b14c8187ae0fa232fc65f0cd5093e127807698ff0dbc27b4c7d8832166263dc319063e0c34457482d905a0c2441582ff105d0c2641683030612222a5c6c3d3091a0fa2447c09300522e34075488989d614ec135804908320e9a416c82d11120c544474c7982720d32448cc79112e223417f889098f331e4447830b111531e61828317111131de05a80b1003d31d61eb808298e704e42f1845c8dc32be457e83e10dc131c605d801e98df15342ab8a92971b2e2c336807691ab164415248d38af62e3232cc6590e7523463618732919f167c2ce8538919b00dc02a487b8096) (ReplayFast.packedGroup 6 0xb54162430f86420c3c457486990d22294435846b115921a6454886908c221b2454c46308ce22a2458c30106360c4c4584b0b804e2c2a604c2050416297a0ffc20f03fd2d061c88d68893f128424f44d7845e33620dac4d7036906c629181b0817702ec5a0493f91ae24fa5c2c025170922f645e88c897cb12746344439819610e25d5c49918112d260118c0b0e0d2bee01d85fb140714f429c825f09c2280a484c3d7121110d6242843495b70edc61d89308c17051c0a7847d14e513c61c8860a899b314c68041b5836a13c42664acf87a2305a535cb3d04d526361d7869c8a531e84294879c8e7f1cfc555855515651cfe2a7854d155d15be39f8c8489eb2ea42b784f4929b26e42a689ba929317c42374947802a006403340178036005c0334945848a0934535494191d609b249cc3ff136924d61af836b034d24ce68886170c3e18444614571856e15c420c49278922332a372c11b15b51b6e53381251b510ca633a86e480db00e456486db065201b2491c43b091a31aa48ec0290bde2d246ba4909891a0fa45f284c88a3309341308518920b347c0b68c47008e34f4045490182da11f2423c49d18d511660118afb08b1210e0118076908300f404645658c4e3522200c5710aca1002416c11312810c264168309108e21041808842908f0c4c1838846816b02cc05a808691ff26b4087898c91e7186c3f648eb81120dac04348e98062078c16a8d4107ce025a393c11300e1128e251872691cf0fcc05d809c810300dc04047838f0609ec3bf46ad84663372348c6910d5a306a46ec0490749235e49188d7079e237246bc8d7124523660a38b9c91af0f2c6e947ab800a2c2233dc5b10a2d15b633d85a6851f0a3c1488cd68567375c04141338f6a1eb417f87be80bb37842ac892b02661eac02e8dd10ada0acc221855711ae23d446c8b9311d62424473810512810ace15982b7011614f42fd81728adb1524493405d8a92249c2ab813300ba0f4c1e8853d0bf625245c9893280bb15b462986eb11ea2ffc474405980ba016400f48e98ada314c375813311ea0fa424a8bc9128915b646b87ab11d201d465f810111e6094c2b6413382660f2c48948d98796251a099c8e911ea04cc46c88ff0dd6314c66e88dc91b323d425084430aae156415a82b304da0f941e888d9123a0ad4159826d12120ad41598571056e240246cc2a9056e253449c8c3701ba130c6e688d891ff2ffc47a47ab91ea24141b988ff05660aa41c385310f5523fe47f8904920313ac5d5888891ff23d447482b305520e1c1b9879491d308cc46bc13311b917b612984d9159d04ce09983cf0aa223fa099c3cf0266235c6ed85ed0aa224d22f6c5ed0aa223a246bc02f007a2df22f6cdd90d9504ce46b8133120204cc15482b50436081447a82a9056e03746ee456d85660aa4146828b068e0d3c2f0838c82670acc1548de3070e15b42b2828d079e23d448283730f661eac2f6813305d623aa6f1c03305160a3c12881df03ce0ad4154822109b237862a889229bbf2e2c3974ddd819e1d1a3d5c28d05160c2e3d587b306161f220e2c1ad005a07126edc02f0e3d376657e86e91a1d2f1e5e386669baf2bf43748c629bab17242284dd391a6244a38fc28f05221c7a099c1331a412b2e1e8803915962ffa643c3ff190d2136426830b108d374609a8d209b9f1d743ad82ff0ebd373606487549b97194c32785ab0bfe0b126e4c58f0ae5371e08d89b4988b002c6224dc5828e0bfc0bf4dc380560c9a6e0c11d191b323403a4237846e1c926dfc3b1106136f60b6808a9aaf0b5c6ab4dbb82da02325afc039019a2d7a6dcc16d08f536de60580729b6b05b407c4669872210ec3348ac8971b100c1ff8750957f00ac55f8b8c9913314c3758c889b671c5c12f8bb09b6304943878da99b5219b2127c02b049d36be37e8a129b5b32f45094dab805a046414a80a2838b0a540e24c8d98a632326d4cb110e4128260858a089b4f0d4463d813c9aef017c6bb4da5816605ca6d1c0ff01f204b417c4b03960608ea576c4a115d92c9e2518ad08acf159c5934839862e20e241ac8371032118c41a4da185ba0362481c0ff028523ce479811f120503a63af861f0edd039607280e900160f0411544a5894a346a6cfc49b1a3535f60f08a1f1af907ee0ac82ef1ad907e60fc81fb058936761748d129b370ec428d4c0b87a2302a3a7c7d308621d3a45ec62b117932363758c8c9b330eb41d145698ad210026cbc3630a79365625883ec9b270bec1a44d9185860ac406c4d8f81fa026c2b94d65851635926c6c1ad18a9362e1cb86bd0ccd07fe02381fe8c3717c430c861b0c421fa26c4c1290222287243dc4eb074221ec29c8b3d083215ac3044d8788e614e26c2c58f16c1360e00c83a29b032b7c20a83a69aff048c53e4d7d866203f26bdc4b307d935e62cd859d0ca135de5be88129ac706a405981a4927b0c5c3c846d18da201ca34ec4b907d91466039866f0cce195c57e85188cef19dc34e84c88a33358c04144df8d920da432744cb8a36146426584de883f0bac1c9c111083e24f203fc25f028e01fa0d8c1b1072535d608580709ae70a4c0ef4b4f88422d3a054c00b035602a26b8c25f174134c62f18d309adf0bac20f4715807a355438a4d6d825e03ea0d1c383025a068a197c35d065e1b226b5cad90dfa)))) (q (q (ReplayFast.packedGroup 6 0x1b72413c2530a65042e42a810b104d215e3f587e90c4e1f12085c8570216209242dc3831865215e1e5881090ab0f1440848278216283a412c551142920460858125142105d615782ab02e91f8e16982db03c90ae615c82ab04411f7617d834a8f7b009c60e47b7881e0e9a279c2810ebd05ce4758172874b013427983a48f5712645ae477b98ee03623bcc2330f561aca3bbc5db0ae51dd625e8bc909851dce3ab86b585061d7a143c28706aa1ad4362473b8c6e309a399c19116a91cae16f852a8e530dac39646dd86d634fa362c57f062e0a62361c63b06760e222c3c58714351afe07882f6854b161c16c82a48183030463846698a3a19a2312c0cd0ea1052604981488c1f14043e945d7887e31aa146c28d052232722c8c7270cd61a042c7c09317e103de07b843b127515de57e86e919f115d61d78d7a888f12bc5e9442d891611c2213c0311a8d101617f82ca87e3149c1f3c8d7121d043612f8c7481ef0a34148843f193a23ba071c7b105fe1ef202fc7e90fd6183c3f640418dba282402f810d06720cac19d82d7179e06441bd8383164a33ac0ee80e301ee016c02040f788ba163c20283f1162d038e20180e305160b5c086832b06722f3c0c8837b00be2c940e781dd088e282407b8ceb084d03de2d083e7003e03ec47340e3821a0cdc5048447085901061458067128e01041f380f710be038a216c27f085915a64dd81171479118e231885710a9118e231862910c10bb611982ec8abb0d8c304450586c618fc1c644ff88c2371c4cd444b940a0a844c98103133d08464c7810f1369017e36e810d066e017c46a859104220b5c145831101b20dec2b48812862300c418842a182362cda02fc2a1046a043402f83370f2d0a86225805f04220a840868337179e06743cb8339067613fc65b84451ab513fe22289d088c3049408b8a3685a300a4168444b9412111c0868337046610b2223c587021a0b5c223405f821a0b5c02f8587088f112c2d8405f85ae036c0868bcf06f606440ce8461066e0ce4195833b00c2017c2238a1f03c603dc42f80e31ac9111e0868337179e336c0ce821105420ce419d842d088a25142234461821a0b5c225c38301b1111e4e88247134910b63cd879f085a1e62108ca090dba043419c833b08ba235419b803104220c4610681e28423043419c833b06560a2c42f8bcf03220dec40983831ada038e108859b0b421184478894b01c60c42222c44708891126087810b13a5038e224844b01c61d9c231c6250ed9112e3de86250f7111263ba86250ef10c463b587bb01c61dda176c22f13490b460928a67158602b2150c10d06760cdc299410d85ae043416882a1041a036a168cb3b05ae2aec16882ed18361eec16b810d05720e1c0ce8c1b085a1ee2176c2d105ae043415c8387033a13fc1c4860d03221124225857d062216ec2ae87390e661cac36182a30b1e0bb4231842d10ca33d4439446385ae043415c838703221dda176c35905d9112616b810d05720e1c0ce87eb08c60b4644287dd05ae043415c8387033a22143ec84ff05ae043415c83890c1a0e1c0c88c1b110a1124168887111760d6407183110b762d4c362873b054615d42ae42d189fe112416b810d05720e2430683870322306c44285770a0a141c30684490aee0b4439486bf0f6e157618885d68a0b218c43a835901c60c442dd886d0bad13fe662810d05ae0ae41c38197033a22142ae876689fb13fc27e885c89ff13fc41284fb104d13fe27f850510b515763b98762821b0434442855d071606740cb8763144a323a3b9c42d0ed5157616b828b0aba0af45bf80d8821b0b5c47f810c8c1712345bd410d979e04042ae83611a02217c60d888506fa2cec22380fb0202355c35d83cf0792022c0864447820231a4223410d8c1604344ec89e28c17204450e410d821a1544515410d88fa043453c8a730c16124c3ba446b824e29ba231c42d0fe1118623584630ef611843b9446388c6119c3f1455d85ae1572680c2d706be15762ae8d6499b3021c135441f847a107a504c2d711fd26be0268d5090af188c42b4995932a26bc08a89ce91ff067406c41e38366078a35dc6bb11fe049450448ff8d7623fa66bc111025228a2661c9af024a29f2235c7ed0fc211ac3ba4c858b3616743244c4f89b2146a2e6c5cd189e29da2e6c5cf0b9a2a7242cc8570c52184442c485790c218bc42b485f8b3a0d8c6b2482986be167c0fe8d648abb157415146bb8246043435d44fd90be13f44144c69889611243ec4c4b808e021a611c02316b9306e16b835d0546157c17c4445888e1d9c2228762888f1db43ee84470fd5305e2a88c0b8a862a520faccc3049609344d441f183ea07c25f8c02507fe35825efc3b918d52b8621f8c4b1a551aae0a68ae11a0a249a21ac6ab08692e1659e8c26940700ec1ee8a02959f308c08f8bf083e307c400f45958af214042ca49838e9617ac07f45df896e177c22e48d189422f7c5ff45ff8bfe0dac23e48af8dae021c022841c915b009c02848a9840e08144c1470997721c22382c51f0cd30f6433440dd809e0372348c6910e09225e611866b0d021cf4064811707fe2e12446c039159d222e134808c863b19ac39e868117090c5618a831d064a0c7c459431d862a225c191888a862b0c6418e8315111922962dd85d510db23445a9486b8516) (ReplayFast.packedGroup 6 0x296c24c83d1095e258a01dc0c700760f444ef802b048a15445ae89ef09320f2c4f4422587a231a2063c03b0a0a031c4c389a3044a14944da42258a0a0f4424c83e90dd21bb4346873d1616254c55c8b9d136e051c5e041c5835a00ac11287250b7e0f042918781089e15f41fd86870ce21ce436385d509a207122dcc40b129112be011823316b90ff6530897b12e100ee01d86ef0f7a12bc3658d0f0dd6314c65f83fc895f1b3425786550ab2199c65f85b88d9b24243668a5c8f7b1ef4377c03b0a0a149201dc7db0dde00ec03e83d114b632fc3338afd13b2020a3edc8d30ddd1ef61e88518899b133465f46ef8a0a2fcc4da46cd92f232fa2f6c9530a0b0f342a881b10a0a154403785ed178a0f3c4f7854918722ac2342c09b01fd1996302853c8bdb155c02e45b9957629922adc0991a81141628283cf104914161e884519836318a150c5591565080e55c8a9880bb156c3658505018e16e410189b900ba33f44d3805d87a22ffc2a889bb11e2017410b84a107ca114412985ed17c6327c1a18d7d09820a842b2c82304fe20da228c4a107ca051404b8403097a24e4429405d930e085c60784d500ba07fc22882530bda2f8c50f829f0536176c2b98bf116ae10444c944518de21a7c25084508ab71b2c28283d117fe031c36582030dda1cf462889528a0b031c4da82038aa21b2c10181b107a21b345ff420384060f3c4f742038d9606c42ad81b707a20f3c1018b9d007a1cdc5aa850508060b9408d83ff072a1f6c46885650f8116e62a885b9191d17461298c9e8b7315241e78ab081530014054455b879e2aaa0d8c3cf1539031e06381b10a4b1544263c3cb1375114669989a887fb0f2c53041b1879a031e2a880c7137615440d84399835a147c6d941b187322fcc1cc81b114c22aac36584a107a201741fc855913de2acc5d8825f17fe1bac3748bad161e1a341fe83c11a890ff64928b9d028e0edc01e802f1a062a945c08b4b0bf6285461781091ba90fe62a48ab08733154454e439589420ffc0658b6f0d0a000a0d8c55103610a262e98b9e83631b2c0d88203959625c20d8ca5b0d961ef44b540d18a4a1992063c6cb193a33141e7888f07a22ffc378869f0dd21a3435e86ef16ea1bac5878bad0942268c1cc8987046e26dc0d8812104862f541b98189018e034410142378876103423783950be2138429c41b187a22ffc3748399130e06c45c0898e83630f445ff88db11be1bac5d686ef0942149c1c88109087e2f5c69b855908a20fe41fe89bf0b7217542fd87390a721a1c27084c70361080e0a388db11be022c12f8237050a06b41e085250a46080c1128451089e0a242e883f90ab533161e789b4993b0f3c647c5491379298e2a48a6298ef152454f4c4d86e63132638c55913e5223e4a9888f13452ff62ac8aa0911f223c5fe8b0a8b13162467e4c69891a2d7261cc9a719f9180e30185c6983b17ec25e46cb8aa21b2a5f8c05d1696022a529c49f14a52f8e1298caa97070264657493780ea314c3758b828ef3314c58787788d9728f41e58be3146e234c4cd4677931624da042c261010903b633b86ca810b0bac220814f010a19d43448b0f17e203b260dc6eb175a26625f9c6cb15fa1ba467e4bf1801608925f1c3cf0aa228f25e7c23501d50f0e21d848708a103ae07583c2970b2e1429c4a69890e29a25c1c3d118c52dee11a8a3c96a72b2451c488d804a12644464b4d804608cc6db488d819a22325a1cbfd19f12cee0a3816d0e5e2802191c5d912ed02b62b08652814f15843244003815a000c053431f86460c7c3d04b3786da07e2592c029021601da590c3830ca5135e26b8a2c963707cc29d46c5855e2fca32cc57f0d8a19642ea4afb968614f22f4c5c10b0217a257bc15b0d7522961258a3c8da70674369435386a62292574c2af057e0882518c36519b10ade15b8a3095ab08c461c46c386c61b0a187c31b061d1cce17288808a0b0b74399426785be14120ffc26703fd23a614588e8958735e46e54abb87ba2bea02dc05b1aed28c61578d8094570f945b64a1d82362ba250dc0251a151b3e0818be28b1b16343674a0986660da22f3c5810b82179a1dfc235077d20461af8d968dcf1a7c3734211902208424f1ca6f05d6283a4ecc26113d10dd61ba8377145d27461568b1a8d8b0b2436249ad846626c246ac26311a9167e1ee851889e310fc27842c185fe29e215ec59f057a0b042ce8b82934f0e6437449a5839a076400f499f855e2d32426c0431b3121264c8810f138920e642682ff062e2122415c82b107220ba4ccc43f021e2eaa4c9c40307e9252e096815b01f5251e56a89458522026c657493b82aa34d247fc097028a1dca478c4d9137123be55488bb8db62a8204bc8bb0232025a46ac26113e11d3e3a787cc8f1f1df413c878e8e3b0f8421d871c90ab0b8442a478386e20a0c3c148bb9462025c093899e88672c8421784331145025e04b8117023626b204bca31133100fe01f8096910b0b741af86dd058a02dc240436186c20d7c045405985c231dc02c80da90eb0b6c1c441bf8a0206fc16541bb8a0e06ec165433785a60cdc1c3487395be0e9a438c10b10db266c081898e90cb0b4c19b838890c7167c0fe82c490c314e40fe853c8a33093413085190a3e0014000822715ee169a42ec235046608bc4d3485583e6)) (q (ReplayFast.packedGroup 6 0x10e42168327038a093c5468a59186e2a4410382450056047c03b866f0aaa2a5c33586a70d461284547816d0bf612040e1849d07fe032c2058501086d12861228db0887307144d9442d838a296412781c51366091451a8c5715722e740a385f0864f152c0e2c1c5064e30dc2664327818e295c0e2c3cf085a0c9c0e28c37197e19b4588855714260f2c4cc8a9a82e705cc043442d8a4a0c9e19381c5018e0f2c54080c70d9626c465f866d1622047c506843f17550c9e0e2824f018e08bc4d88b9d028e2ae450686fd15050716216824f0796031c293832702da022c12f8439186e155c4dc8a9b1236247c65f82450942047c0e244398796149c540822f1362242c48384a1023e33742ab81c58cde19b43518657162215640e24327885a0f2c21c8c370aae26e45518327153510e61e580c713622a0c1938a80885b093c62b86ca849f0f2c1e785890b9e30dc548858914b216244d98a8d13ce093c0158c1f0cde19ac5ba86a7085a2a3c24e8245040e155454b8bc90bf6097c142837106e629bc2f0864b0b4610e2216c66d16222ebc333868d023e05341f0842d10cd093e2c4824f146916261e78588864f00ac1e983268b9f152c1e780c714ae031c12783cb13ca1b2c06383d71502370c4d8454b818e29fa266c55714bd10b65a7842c810b02144f2424f879e093a042ca6d141a0214541424f8796093a0a7c9f715b228840a78d6a849f16242668c371522152c2c489b3151a093c10e86ac849f16244f385890d1626cc5378a59151a2a5c094849b0b9e093c3368b110e191a2e2c4868a8d5b1b6c547468b936629bc52c8a8d005604a412786670cda2c443458a0f0dc2107c547825f17911a2e68b8721151d16261e585888d0f155c5574589899a162461b855713d919c64d782c48cbb10c43ec45898cba133461b85890aae2a6a32ec4cd0a4b30dc29244cd8796133232ac557150913360638a7f018e26c44f28a57099a2a020fec4b5179217ec29c81fd126a09aa2f8ca0f0dfa2a3a2f6c383097508762f0885a83e307c410e45d584a632ca1e1cb13078515f62208202887b04544c843d1975e249a1a9c11315c10a5e5748b6684070bac40640c78796031a070c1651795031e01d8a8d07a2031a01cc03b0071031e063857d14ce19ac39e803b182225a201cc969146a00e466940c78afa299c3338af90076279c063843d141d031e533866d16222ebc33586810cde195c01481250a4e00ec0708c57146a031c12283ff0196127450e856904060b44251818908aa002c1e0829706a608aa063cc57146a299c3368b11175e0494293823307fe032c24e856905a2128c0c48d33018e11522dfc489139515f601d83cf136515be1b4853c88e30f64206848508e10f461e78a7b07a115a608f8be48a97155454b45238c72309a282c5f11405131e535853a895f1a2c39744a78f1614043c644a5880624e43b1443d91b21cba1e8c03b136508de2fd84b108f901761e489ba807701745a68237007615444b8403b879608dc02e803b07a229c44b5824918190f4602e8125094a00ec11b805d12d6259412489368077154421e803b07a22a7412985571536136464f8bfc887b10f4252cb4900b910f611b803b12e2094c2ab855912de136464f8974846f15442a4823687fb35bc33343d1824a01721cac1251afd0a864a08088846f08dc1ca8ab107a227bc4848aa5094e0a821e8c9250076235c02e850507a21c5436588d7124a1c541df856919190e561e58237846e2ac454e805d007614141e8839514f627ba1cac92511ae1c543658bff0dd6314c1df8cdc846f235c1ca823700ba0ff453d8a9e87fb0e5446b823717e615645508abb07f908de02e83d1087a27c454f82370d962ae45348aa6846f01741e88236887b00ec26c821700ba0f44607843d0d961c544f48233094a2784094865d00e9129601d84d904a6327c638443d80ba0f4421e823704663704538443d8076136402e83d104a6327c11b8bfc872b0e542ab8aaa872b0f2c1ca855717e62a6a1cac3950d9610f4227c557155910f646b803b0aae248438a89ec872b155c02e83d1153608de5ad86ac80bb154422783cb00b903460a38d0280bb141402e89b4818f10f432c405d8a0a031c0bc805d01a2152c4dd40d18a4e031c0bc805d07a22ffc378869f0dda1a9c37584a1007606dc282839109fe24e406880cb1a660e5446884a50cb20622063c5510a0a131c11b8505018e242425789cd157615644e944af97e608de2828237111a26d211bc0c70076141436583d10a4612641f486e90d7a1a3411b84af0bd908de24c83d1046d14962ab89b88a47239447189890e2a2552268c015191510e61ff843881a310f406844af930e2ae44db44a7974a30940a3840b0ade2efa227c505137500ee2ab803a87fb242454c422586de222a036c06d136d080e14a8123000500ee2a4803b040615441e58ab08407080c1128245005600ec1e887ab153d0fee2ec864a844b00ec53142038076031e2828c8e8077031c1e8803b07f600ac122820307fa08942a88b5d094e1b2c55c83cb15490ff61e5855107f9080e06383fb048a25ec015803b07a2113c1128b5d0932080c5c3444f87a21eac4b543fb818e00ec1fd83cb089d0fee1e88a5b09320fa437586e918a61af434683fb046e297455c86ad0d95113e2a88a6087f7) (q (ReplayFast.packedGroup 6 0x17640e980310086018c032820d0806088c14784c7073a084c68c8031119e06d4298871f03ce15cc00e83f4844706842ec810d03a600c402180630426346421685dd00ca144c04b8145044618ec1af8386844718340db87690ebe1dac3ad875d0a0210120e9c1a10c1a04340db81d304460ae424382a90286140c0d381570a620fc42d182ad05c60b542638c3d05fe0c2424c87d305961eb2281c2b90c721b0418544878c760e1443082208553088c0e981a1035218e4321886105510c2630787d08553088415482b9119e2ba443585d90c1a04340da842d0f7a1aec29883090fb5088e11181a085ff0e740e242238a620ed43c2827f0f2d07f635d847e83a706842ec860d021a06dc04b814507e21da40e982b90b460b8c16a82db0ed61d6c3af850105960bfc216875c83a71d5c13f85310eb10686467810d0a6608b40e980310086018c0328213041a1c7c57881c703a2121c14784c7044607f40d381a106fa16e401f814283fb0434109820d098e088c0fe84830a06067c080814301e6038c37745038c822bea111c36b0445121e08681d1038e00c438f820d0426025c0a284870a06144c2af842d0a6e316c31f835f86be14f229bc60d021a06dc29385ba8a07194c32485fd18b5121e4678775097a1ca42fd855283a7043429988cf090e14dc35f81d103a62ba415c86e102861e0c15a85028f072d8c14846e18a4e06a41f385b88d7f0ed43c181430a6e121c08688cf074a0a442c38aff0d7e06341be863f0d4d1afe46784870a6e050c1d282910b0e069c35f86e08523194c324818d06d203fc69a829116fd1e0e29b8487119e149c0d481a106fa0e141f383b508ef0e9423b4537821a14cc1da83a50a6e071c0e881d304422d8c3f1864b06d21b8637080e30aae29ba29bc487076a0e9425a810d0a6608b44128101031e066c36084c70f0214dc2c3863d15fe038c518853c8a6f0ed432585370f061efa412c3b5119e11fc35d83951a4232ec43c8b7f0c7a067c29e836b02ae09aa1cac3951985208e32786530bfa2f72269c01509a5207e0868531103b287c07f48098a620782342c1b5084e15cc2168684872b0e5409389ce8fdf1c7c3de47db876a2114418884f037e21423dec8cf0bba17642168d8e8f7735041d18bcb0bd518d6317863511851eae38887a981fe0da4216853d05ea09aa356c0430b4200c465d856f09a235041b586ad01f515be07c80fd0e222d142b7478b997603e42dc84d084f31e2c13d8279103d1e2e40e828310791e0624186ee871f0da4677838e8ddf29bc53983d30dde0fa239cc9d515de234c5714735916e22d421788088e431eec3f883050f8d1c361188a788ddf1bac629807513511ba602584ba82d705ac44545a18b423492370c0e314e90fee1fd89770c950a3e14787148d9b1f1c30b87ca8d8f0dac07f86ad85ea10b2353ccd90a791a2e4d285328a070ab40d985a303c9129e25385070a061fba339c3b712610c2e430826b0a79038e18580e3060a0c5c3d446598ca617dc4bb4651932a335c505811314f910f621e8a6e8be30b141da83a48b472ba42d182208b9f0df46a98d968b771d6c3ae876d0ebe20e42dd86588b7f0dac302855286d70dbc1b5853c8b73233c43a838516fe168e0fb8b1a8b13156453c443d9b1210f44e24577938a16fc4e3456d8bf612d432845538a720e7424044a18246049c4e9430f8942224418788b3060e22e22a5c9bf1552248c550452593c23204266c6eb0dd2314c57e8c75000200dc038895089430dc4458889089331e5c3d68321060e1f5436487b4890f025c0a2847f876a1d82040c10107a6051c1f486eb0dd2314c57e87070102261223bccb108eb2b7c1d1443995da294a041c261006e0f84466867301050f5e01b83d70ada33e221bc3b1026504361e7810c885b0da467782f88777310c5f6432782ca181423f42ed809a131a0e1c4c7057e10644d7410d821a070c52c42b386de309a0e1c10d136604340e1823912d20814015896911fa01ca127c66b0e7a2332086c3cb0219087e2b9840f038b0ed41d1410d821a296c08688d3134504360e1821f12d6043455f810d038a00dc4e441c58aae070c127810d043e27a454c8c3104be0bb45cc866f16ea07142418b77005617ec29c890109d628a4454841f050a29f41b885e10c9d071615981c513f613ac29c85fb0ab227f20e2c1c518610ace5758b93038b097c0e2421f91a6043210dc6230fd10826089843f1721071601581ad04722e645ae81c50cdd04364da821b0876121c1e98327049e04340248cf90dd21a3410f84eb041214e210fccf90dda1cf46048be684371264127810d064e086c65189b6843708140e186d7076e012410d87850f120ed425e84eb08ea14e210dc1c3043e086c17084eb0a720e9c23b89a1097a3732104c5b9074d07161dd8734821b093c193898707ae00dc0e289b7021a26e45c9825f0565043601b82090aa6196c4df8afd021a2f220e2c03707ae07144dc8b9304be15dc04143278386254a127c24f018e2a02127c327049e12640e1842d018e32fc3378657048a08140158b5d138215641dd800915062a2c5dd8bc8849f093c193442d818e259a193c0c71361093e24383d319c907165a1820883870f3c1e581c514b210e4122802b085a070c0bc81c5089601dc3358681141e024c50e8a8c8387) (ReplayFast.packedGroup 6 0x43401884db051e355415180f301a601640a1818b03321c7c297827500c21eec0eb405981e6034c086803100860a5c0e5806107e20e8c02c83f301d2027214bc0f3021a136c0218d5505461684297859707e2005440986c7052d03ce08680431aaa00c42d08063041a072c1f882b5028600fc0eb852d058a25140798602856b00c40cf836b017a3502154c10d01ea00c40588097028a0aa43b9821303961dea154c145012e010c086803100c6100c1f881d701d2239c64940e98396010c2d080e884eb00543d541a18c1629ba034c0430b4200c403483a3039603046a0419780620e1c5e18d1c831b194c60e864a81eb043405884db01ea065c0d0881107e205140a18b3903fa063400a86d703be03fa0ecc413018506860cb80f5119e043405881430a5a068413a8587055203cc4a284e50b8e17dc39081d90e1a188c31887c883b3076411142a9816209d408681dd01ea050c0a28b1700920aa40ad87aa855304340588275162e012426d82a305560ab42c381a101ea050c296814503be233c07f818f05222db41544275834202c407a81430a5a065c18780f101e61b5c36381df86d20c2a0d0c0b101ea14b40a282b5186629cc0d08a6f028a040424186c10f0214941da82750f7d068653783b5091a1f3a07ac0b10a5a04340cb80b109b603d459c83f103fa06840ef831f0f620c943c841df8eb61d64190876c834329bc16b8190802b005469d41918eb209fc3ab40f5816214b405881df1b0a04340ee81d50b0e065c46782c103220bdc04b819f0d76068407a856e858302c40ef810d03aa161c0cb88cf0582064608682b50322192c2fb894683bf065c058852d03be29bc16582d78aae0e52165c4f30eb10b0616082cb06320c343d942cb8f260c0c3ca42c18eba1d64180875e832329bc0c8877283fb0ae416d85a283bf0c5417c875f06261d6a0d0c4db02ae29542968cbb01f20da417a8015003a077c2c381d5167224cc32581a10e1a206c141882e83bf077c17182db1266192c0d0870d105629e20cbc52f016106462ab865081d3084c018803f060902c60c88043021a00c405880e90b0e0b0468c82a30a66157c0e881fd085a018c25381450332065c39c8857056a18bc39042c18062084c16b806283fb161c021803103a2018c2538b61072a1ce42c581fd08c606743b940e98322010c2d0810d006202c4074853303ce0074160814502860a3c18487aa858304340f0853316522b4c35d838f0eb21da43ad876b0eba14041838a7481d304340c8803101620b0410981c7059603a40a18531007e0ad417a80e285970e2c2e7887481d30d7435d838f0ebe0b2c318862b01d21dac2f4876c86bb04340e382130062010c2d0803f0e3e0c166a082f506d603ea165ca790942373a160c10d032200c402180b100c616cc253835f0e7106460c883f10572168c15682cb01620b040a2814306121b5c1828408865f1b34318861f0fe50c6e3a4879f08621e62182c26b0a7a148c2e084731b460ed46c142c183220ae416586c903220fc415c85a305aa02c44438b1d060a1aec3af876b0eb61d7431882c0860b064408683f10572168c16a82cb0a62134c56942f98f2a24f43d042f78ebe1db418d8758859706441f882b90b460b5417082e3055a02c458e82b501c60da417c853d126615ac2af826b0942101c024808705ee03c464142b58b1229ba154c7b90f8a0c143f542238a962a5a0ecc7950c4e1e820d0c4a114f1064605881a1044607645fc8191033a0b742e78c3483b3088c08682b50596088c05881a1056a062c36b8143021a14cc1da82a905ae076459187aa85eb10b42e282f510c2159a15ac223016216cc25383950ee5088e05881a1021a088c15a8143031a0d74197881e86bb2744299835d10ca0b4c2e7435d89a22bfc07f842d0b8a0d7435342b5844602c42d684a7072a11fa111c0b1034204341118143056a0c244048b2f0a62170c40e435f8ab22a42184c36b02b6055c61382ff90c22d1429e42b58446050c05881a1021a0ed4154858710f22abc49983690f6a29d43ea83050f7d0aa61d284d115fe0e8c15486d70f510aa60ab8b450b6a14f2111c0b10342067c0d484bb15ee11fa0d0c38b11fd02c608688cf034202c4018804304460b841068061074602dc2db82a90e3e2dfa154c0b10342043411182e100c2010c1d185b7016e330415485dd0bb2037c2b6842d0bd615c40fb836b1206043401881b50fde1aec3b042a98a6630cc2f58af0844702c408680310342233c21381fd01a6088c5bf80411a9d088e0d0810d016207f44678223028606640c582a90bba17643424223821a02c40d081fd084e06d411187bd052d088e0218427119e30cc11185870d16192c2f585fd135e204a111c031119e0a3c21386ad052d07f604b81450ee6074e3628da0816306840588b1f05c20ae415a85a2816306840e988cf044606441be83850dae0fc456f80b10c760c2a058c10d03a60df40c88bf903fa1a2c058804083fb04341f8878b03f9088e08681a103a6088c0a1819903160aa4165cc2910110aa6329864f0b0e17f42fb84d11b45088e08681a1044617745b08808852f1aec3b942238a4e06840e988cf18660f9c14b8223076a00642f583a2852f194c6b188230e6626ba111c19301f207f20e9c097028a2fec14b87728343233c08681a10bba))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc4d740f184260a6c1bf80d505cd038605380d30a5a043426d805901c2042c2b080f110222dcc1c641cb882a06ce04c899281e3043429683cf09b6094c0da81b303aa03c20d9c0430062064603180d9082a326a085c10d00b2029c06980e10062010c29683cf09b6094c0da8213053630b4078c3510692100c6d3813d08fa32a457a40e18062010c5be85a1043a03840ec85af0c0232bc20789af08f6204c0e7815f1a820b141bf82e681a701640c880d30bda12f2069c10d09b6042c053856103222044018804316fa14b42d080d3071a192407885f70365034e02c8191079e072a020c0d30082165c40941cb8706072c2aa835e82170644086805907020f3c085855504e9064608680a70062010c5be852d09b616840c88561043e12ec32580f10bee17f40d9c403003a06cc6578ae7058909d63438a96843f043426d81910ac214b43298b6d10ae0f3c0e5ca970aae1ce20c8c0a7008604340c88d550979064608680a70a5a00c426d819101be194a0c8c10d014e0164129852d05360d2415583cf008616840188b2b06160a3c6d386d6821723c4079ca9b0db62a8a053c1cb021a06d402c825303220fc405380f30216077646785330bca1dda085c253081e26bc110810a83970644086805904a60a6c61e82b107e2029c0da85330bca176c10f419181e6029c29683f1119e0644408827503ba072a13ac05901e60dfc1c084c28323233c1f8852d01e6029c0c881dd0396088e1b5860509010776467810d08e6103c111853d195e0d9427241918a5a029c086805904a60aac14d81dd0bf6064463d86d706150646086805904a60a6c296819106a20f3c09e41dd8322130c07941c5838a18ac31887f0838b1f1c31187c883230164296810d04a60a6c1a8834909b603cc05381b5043a04b40cc818f0b5e0ed41738403032212041d18af500320fd20c8c47311ce14e41cf81d682d30b6c2ea40f3879e0774086805904a603cc1f880a7172a06d429985e50bb615cc20789af08f60dac0e285a3058a05a40c841c5814e2e54086805907e203cc12985330bca06d42ed8573081e0712111c4150be107f6596888703c10776086805901e60fc40538b9504a606d429985e50bb615cc20789af08f60c9c0af82c5038b0a6c61e81c481e7043402c83cf07e2029c5ca82530a5a088c079881103fa07744d7847b08f2073c3008015132632ba0c8c44b027a06420eec10d00b20fc40fe80a704a6103c65784e5065a0bcc225819081e7043402c825301e5073e14d81cf03ba1cb2079c3b501e5088e086805907e2029c5ca81d90c0a1804657840f135e11ec0af82c506fe016408680a707e207643028b950c0232bc20789af08f6057c162829b18ba14b41298d9283ef18a431a41d990c211f429e8bd31689072e1da8474837f112c3b341bb8c32186c47986330fe503a624b8489148d02b6255849f09262942053c10d00b2094c05385db0a5a1784056833b0aba078443082db044102b6086805904a6029c2f080ad184e0db415c80e8815b029c02c85e1097602b2085ca1f08ae0fd2056c059014e04341e783f10bc214b4129810b167e02b40f083431afa2db40cdc8f301621592085c059014e04341e785e10a5a17545948b6d11e6088a07ac8b7118e06fc44d40c19a1233fa058c4490216265a056c2b915d208840fb81f30a7d029e1e7810d00b2094c0da88cf0a66136c053828b053607540e781dd015a0cac19c881115be007c06080f10aba1cac2b5858d097602c2074c0e90f1d02c622280b1152e155c57740c1919e21842e38b83058902b6086805904a614cc05381dd039e0a6c14588cf079e02b406080f18bee17f46578adf003e02641f9867081830f3c0538b2d0976088c5b68856815b02b4673864a815b2cb405640a787e2029c15c85a305c60b841da84030e9d02b63258274814f04341f8805904a614cc46781b5002a03040568811014e03c41c085f7195e0ed456f83a508ee0b1406b81d881e3099c260838d133e157416e856b0b1a31f2053c0ad079e0304086805904a614cc26d80f1097a0e04129853309b6029a078c4c10e5603d411140ad879e0304086805904a600541f8853309b6233c1a88349027a0bbc07882f30dae32bc1858b2b033612f4056419b8dae0ab4263840307ea0e74079c7bf05021e5a060c10d00b2094c00a83cf07e214cc26d82fd01e60dec1bf83830a5606ec595834f0336088c058c0c114562a440e580b08377233c43082c50376065436986e883770ed40dd40f581ea03020ddcadf0746100c5b688810e6a21dc465889b118e232430881ba81e70ed402c810d04a60d4409683490a66136c17e852701e609c40bc864b0ac20b1c3ea87d70f7e1eb42bf837881e70e9402c810d04a60d241e78b2b01e614f213ac933044503ce129834906ca0d4407986c104d503ce12980f30a65086e3e2861f0fd9072e119857681eb18bc30e87f281e72db42d78857044503a613f82770efd030610d87ea81631e7c283877c80b30f3c02c405b88722a5a02cc0b1021a136c07a803101be010c2d08059167220440cb80c101a6016c1f88d4080b700c402180670086168402d852f0b2d030608680430062168403181cb07e2350401f81430d76100c0608c9280b302c408684db01ea00c406f80590551037e06f8043099e018a02cc0430b42) (ReplayFast.packedGroup 6 0x2d14070864308f9038600e80c701e900860b280b1014e031c00e80e1151606643008021038a2cbc1b4843714d9066629c850b065d03860b2810d014e007426c80e11b360086063801d0bd20da4512802081eb161c01040e1818e007407a80b1003a0c2c15582bb0446106c2d840b187960594063801d14da038405880e3821a007407181d1086d038e08680a7041e031c00e8165079e012c263850d0f2d038607180e102ca176421640b18162043405384d9003a366a070c0c7003a02c407040e3818e007408680a702ca29b405884d919560714545864b06d2038c0e88d9a832b329c2b940b18796031c00e80b102ca17a40ca85d914da10b42c38436832b2db454584bb043502c6053801d018e05941e58a6d032a16ac0c980b0832b28945b68a8b0976038c595821a8327077c1c782bb05e9064608680a7079e00740638cab079617a429c850900961e5a0b2c10d014e031c00e84d509b2149c078825317c60f2c2e888cf03ba05940c780a7003a0ec40868c4f079e149c06380f1080606440f48605065e2b0456288d31385064604c8b18831f2894583821503c1059608680a709b217441e580c7003a0594070ca8b097603820b2c0a7021a2f8c26c85d1170a142c053810d09b2094c2e883cb17c60f3c0f08a1f06860cc407e818f02ca130402d81be831f0acc17f4165833e34540d241558b0e0792074c811119e1c5407440e196da03820a7cc2706de042e1b6808a814f031c00e80a681eb0cbc54540f191ae24ba074c38b02d20e3206fc6cb148502de0b18d588163161c07140ad9022233c1c28672814f195453f4081807a021c4758031055e0b0c05a80bd038e1c6a030c8cf0e2901364d881291501012e1188233135500860718a6c803b0434293801d00420f9c27585390b822cf446784d9036a012c15b85fb03d2145c512858115fe1edc2b9404b89d62cf429c88cf09b22e4c0da8c270a461cec31d8d5f0cb208540f4841310e5008629383e7003a043426c83cb09d614e45f18369167a233c1e78021056e17ec0f48517144a2d642688aff074e16d407f86bb02861dca010c01d021a13641e58cab045a2e4c275853917c60da459e88cf04be0f3c61b81b5009617dc02c84c7055a083c02689af0a2e17ac5ac863d0e221a2c01080e3110229bc53983d3091a2d7447f8a7307a60fa40d381a902020204266894e80b313ac02481ff074e17ac57885170b5616a416284130ae5012e2758b3d0c1215ac2af81c309d62cf402481ff074e22242f582af15e219ea020c811061500761e5810d00b2029c02085d1003a012c03081690159018608685d1098600c41298d2d008616840da80610c0a03a40588573081e11e2058c253053e17941a4836708f9018608685d109860184109803104a634b418880430b4206d416285330bca176c0e5857280c3043401880430baa0642025c10d00b201042e8801d00b61304053804b01620aec05b87e901e20184633841907de037a078c10d00b201042e8801d00b633ea05bc0b105560aec00e80a7008604340188d4c8163012c08680590082174400e805b0982029c01882531a5a0c4402185a1036a149c29a80b11a8202dc29985e50bb606cc2b940b7808600c40db80b7017e01941ce8cd90fce1fa43f287a703de13ec2bc84c48163043402c80410ba2007402d84c1014e00c41298d2d0622010c2d085d503c2287c16283cf00c602cc299834301f206fa025c10d00b2094c02085d103f9007608680a70062016412980411a5a0c442e880430b4206d400e840303fa03c405880f510260b140af804b0132077207ac60502ca03a42b9840f090103a62ed82f109c9007600e810d014e010402c825306f617442d680430b42043418880311a5a204c2018b6d0976037e3f4865d0ea9007608680590082174425d801c81630a7c2f28592803b043402c80a70086168402080b1003a17445b680de803b094c096801d039223a4177815901f50076096803104a634b40f38347003a0bbc07c81551a81037e06f80b1021a029c018804301d2072400f88e7074601846a540e9821a016402085d104a6029c07480df016200c402185a1051e0c4417e84030216018407a410b8086069c0328b450b320e742da853e81eb03d446240e981be03863e286310fd1037e08680b100b201042e8888681a708cc4df40b1821a029c01880430b42016412980411a5a0c44058837b01a50306450880481630434020805904a6287c2ea80a7006234b418880430b4202c409680c081630434053804100b200c420185d116da12ec12981e1165a0a7c50f80430b420a3c66d8d2d036a037c07085db068615cc59e819b07ea0e741b6887904f202c42ac88490466053a070c10d0082209c02c40df814e043402c82530082010c08680310b420c4469680d39026018a056c8110719016e02d80ad01d22c9c52440698ad6205463e4041821a136c05380430b4200c402c852d16fa034c07080410eea130c2fd886101be15840c68811110a01a42a98b4b1689037e06980a701c2043402c852d0062010c5be80410986136c1c080df0319010626d80430b4200c412981b502162044020819500ca018c2a981d71a8218045c1410b80861684018810b03aa075c1a483510332063c03285530b7e156c57a410b80861684018806700c616fc0c988130aa6)) (q (ReplayFast.packedGroup 6 0x8d44b48a35151a122c25e80cf01ca29bc1288cd080732f145078cb714de092c08a80eb027e30c460986d6804f02c403d8969151a05a40538a59031a08140688a350a3e009c53f8c17009213ac1d3840b019e015c21a8660804f25a40138bb50cb600e2068c247178a283c28f870514fe30c436b825f028e1c946ef86a8816301ec4b48a8d014e037c4f3407b82d2029c546843b0162063c51a819113ce01ec53781bd0df61a342a68c17152230dc5ce80d114fd01ee01e802f04a201ec0988b9d176205cc507814704be02f439781ab1aba1a3a0c8ca8d146a10ec1f08190831f24440c789e702ca302a0c7ccb714de174c21d83e10a9a305c5488c3714fe0e4424283ff031d02c6058818d186e305a058ca59048e2a3421d8a7f07220f640ca80b113cd06561ec839108760e620c8c14d0df20ca20c7c51f089905a62a88168831b15345484175936602b44f34169814e26cc0afc6db1519056606680cb12c1053e3a588ae82670324367410d895e163a07ac6530c9e339c2fb87dc81e32adc0758a1881d312dc2f18b2080830564177804081cb0dcc59840df806e1c72063c43b0ad1030e52684e6818305d45aa40b18a3e06b41308716815b0f8428c40a7954a15445474099893a332a040cbe909cd01865ef851880b7044411e82eb083e01dc12f866f0cce210432b8af9028e0392026c5470ab2005c54a404b88660302020c12d01f5007601d8a8a802f043400e80a7018e13641e780170796008402080b10ba2012c5ec804d0d9214c46238676809b031c00e80a7021a136429380f1002e00840588bd90ba217ec29c8bc90082233c1dd804d0d8a191c4148c5b15fe313c0cb83b0809b17ec0ff8c2b02de0b12020c2690cc90086053810d09b2008440880410ba2016c026838705b60b4c404405b814e043400b84d9008217440108811079632ac026838718b60cdc16f8aff097a016c1dd404d8082007429380c701e2005c05680208083029c00b80211022043400e8527018e03c426c80e900820e2416d82df0329010600e80c7014e043426c8021079e094c5f1833b170a078428689ad0f2d008605380170796043426c802100821744030803d042e01342f4805a80c3007429380c701e2008402080a7002e233c08684d90ba2310c1e583cf009a14c4291804b00c2037c3cd879506e60682030c5e903fe1354030821503d22da4022808d07622bcc28a40618bd2308402dcd5f011101360108531014e043400e80c7079e136402085d1009600842ec842d0c1a14d4026879f0f2a1e8c3c9879d059a16541ab85bd0be501360538041021a13642e881908083008400b801d018e0104545814f065d010601080a7170a007406383cb079e1424020804b0bd22a2c298889d0c3e224a020c0a70042043426c8253031d008608680a7002e007429380c701e2233c1e581ff19560084621804100c206342d58081058901060538021021a007402686530762313c10a8040809b029c00b8021188604346558be309aa007429380c701e2233c0ff85ab0b520ec453682c5008a010432784df0bee15cc04c89a50265010600b801d0a4e031c07888cf07962b6c25e4021821a005c0538be30082007429380c701e20f2c010803d00c2016c06f84c1189a0894304856b0abe20545458417117e230442b85b105ca10944054021803a031c1e58a8b07620082020c01d018e01044998a8a8083029c29c8509003a031c1e58a8b00432db425d88bc802f029c026801710220434063801d0a4e03c426c80410bf6030c5ac838905b60b4c16e8c4f15fe0082061c5fb119e204426a84d904a62f8c0b481dd01ea0e340f08c3d03d2104404c815f08f60674061404d802e01340cc863b00810666026801700820d8c61341958762313a0c9c16316750596697871482ab0f340d840f585a61b0a071cc8517a103861648286810b18342e6404d802e043405384d9018e00745f18cab045a010440888cf16b20da4026864101c2085c28b84ed010a038c26880fd01fe0a4461f40e38062073401f885e81c3005c08680a719560104063801d0a4e03c45f18811119e0da411680e118b607a449d808481c30434053801d09b2005c5f1804116b2366a026cb5910ca0e2443a8aff05ba146c010c7370761005e1e580a7021a13640108217181e13541e78527018e007407880b10ba2012c00b85fb179221841858cf3009a15b432583fb01c214c433b404d9792043405384d90ba2303c26a8527018e007407885a901c6139402680e10ae5038e32185fe809b043405384d90ba20f3c619898b02821dca00bc0c7003a043405383cf09b202c42e8804b009a0434053802109b202c42e880e306d217dc2fe8217002e145c2768c0f09aa0f3c29380c7003a03c40c6881301ea260c49d82c508060b9c14e819481eb012c04240e3818e0074053810d09b2005c1e780b10ba2012c325804d8b92013200bc0a7021a136401082170162174460784d50a4e031c00e80f10b52005c28485390bfa17dc2b9853b04d60afc20e8587080613441fa404d94fe2a044d88a6d150601341e18074802f029c08684d90162174401082170062005c0aa40e181361b1a058c0c7003a2a2c2ac8a7e80430f2c0538021021a00741d884d90a3608540b280c70326038c53640218162029c01085fb10c22f240b285ab0326) (q (ReplayFast.packedGroup 6 0x2c2021c0170085075e1d983ec80a7174c1a9805283ab150c4b841d1878e005a0e7c37304860a120e6c5450259072e2548d1a8153032c054415f82be07241e481388393057c4da41c593360f240aa406d80da26c201dc03b13c503de01d80f6838700ec53741bf807623e20dec03b11f506d601d899c836700ec52541b180762b5a0d2c03b15a1068e01d8a48834300ec4b4419f80762a4a0cec03b151d066e01d8a96833300ec4f341978076243a0cac03b1221064601d8a94831f00ec4bf418d8076293a0bbc03b148d05d601d8a0e82d300ec4c041658076257a0b0c03b14b1057e1e2813e82ab00ec51a413f879a04aa09cc03b151904b601d8a90825700ec4d94115807629fa07ac4d90ba10016002800b143900ee2a8803b022a2a1c08a803b07ca005c07a41238ed610ac3a2411d873a1cc208ac115079e047408ac54915620f942ac8c6f022a2acc3b88aaa823b0f942a48017137a0f2c4698c76822b0f942ac80268223167459b407b8a3e01ea084c0d70e9103e60ad8d6c8163341c058407b821210fc11f807a81e3314c3448c6d183d038e0b686d681a3035c0658744816f2f5c36a40b182c6021c00c816f188e368c1b4856b016d01ee03d8288813734dc5b28adc80f70bac348405981f203ec04d8015143e0bcc6e440438c1a009a010c217143d0076010804d00390086010855900390086549854f003b008402c801d0a92154403d80171569008601080b100b2149c46b80f10086005c06840438086168425a80e281e301640588017022102c602c80b10aa20162075c37f06f60b1202cc059079e2a5c01084b500b20f340758137070603c454683cd08060ffc3b1810f141d03ae0108059079a2a3455c811508d60ffc5378a9313ce283c2e9843f08a603ac3814115896a04ac0ad80fb06d211f2071c3ad109a045466040599366008402c8ab913ce005c0714115882a103c27484ef16fe0c8c56140e380722a5202cc9b3152e008402c811515ca2ae4071411580b2302a078c15b01d304b40d240599526016401080e9070630cc2f18a8c81d3008455c89e70042093468b80e90cde2c92074c6570042345c07440598042016461b818d152503ae32b80e993c61b8a02ccd17157201644fc8abd105a288a02ccd17049a01641c18c330b9203a42cf8a19087e044c03a8bbd0cd903a655c89e680b309342218d17157229bc21e805913ea286403a866f0cae03c41308ba680b329bc2218d17087a093455c805913ae10fc101405980b2051c5e640e3807227e2010c027079e0082053c02b0d6d008605380270042323c4d980a7804e008429380a711ae038c07480eb022300ec07ac549151103ae01e83ad1a4e0582071c0270796038a074c0a7004e008406840e3804e008407189eb00722a9a071c0a7004e00842a486db153d03462a4844e814f009c1e580a6807309941f1852104661de436886750071029e0af8a8e80b704940918a7080b32f1c03a405797c22c12013c0a7004e110c02b8ab302aa2a4c02c8a3d092a26ec01d8a8707a60efc2a4855715622aac61b8c2312e1016607485e3152600ec5438925127e12dc09c83830c9e038c06885491562016402d40e398e604e425b85e3152600ec543893f197607ec44a85490aae2ac455589af01c503a654989bb14ee07d40748a3d023a322403a40e983ea29dc4dd80e90afa2852074c4b703ea2a4c4dd803b150e0f4c097825b016225c45cc866715fa17d44f78c3102ae29541b4897d10d211742c2864881cb150c5444057804e0f342a8805680b704e425b85e3070606946b1864f06de05da02bc057004e029c54b8969136609345cc866d175e016c51a80e5180a283a072c057014e009c54b805b1366039409a8a3512d2045c56640e5946a25a44d9824d14de0dcc08e825b0eb21e545fc8ca080b705d44b489b3049a2e64333890f1222016c0728a0f01d2147c5a08a7f182e01662f184b70706193c09c85fd0bee0bec07a8c79069613540ed805881d3283c2208969136609345cc866715f219bc32b8a6f0222278c65640e5896e05d4097815714aa317c07489b3049a29bc091825b06d2206441b84671075016e25b817512d226cc1268b990cde195c02d80eb02720392075ca59136609344f18d8c80b725a452c8205096e26cc097815718be016c074c0e903460b94591405b94de097409188ab1972206a02bc551004e0f340538027152e03ac4f3805700b6305c4d9824d146a147c2a68a91186e29fc1c883d9022a283c2208a2707a9045609a811719c61244065866f0cda195c5d789270312051c13d8bb701f5016e4d9824d146a29bc08e80750cda2ebc08a40579222015c0b28c1680af0f344d9824d00b612dc02b405b879a26cc25b8139070606940a381570dfa283a02bc3cd136629640158a6f00ae016c507405794b20f344d9812f02ae015c62f4115892234ca075c0a707c2009c1e68519136503962f183830c9e034612c82710699015e1228a6f04ba048c2f58834804f029c0138a9d15260f4c068897101ca27bc0758a3d18c6033c37686f10e7a1a7c02b828302360612075ca9312e20f4c63186eb18a603ac5e28451142903ae4dd83bf173103965498a9d01a20f5c4b840d1952602c601d8a8700f7155c5558c3707f100e60008b0c804f15440b480a700f62a3405880270072) (ReplayFast.packedGroup 6 0x43c0cf8b9d028e153c0cd872f02ea2e040214037806e0522010c0010041052600083cd004100de08783cf033e065401e802f16fa2e745d883b7028e097c11a8037079a094409c8d0d026205d4397868f0cae15345d08027025a06ac66a8b4a806f00dc090c3cd027100de087801d02aa070c1b983cf033e08d45ce8147024200dc5c08026826f04dc40188a70862227a09bc137100210ac4514137884a108c40341298f1a09f43cf41278f821f1c21187c282231274065802d01370ffc04d410f8002066207dc001002e008207bc00113b903ce06581dc81db00044f440df840a073a056c3911465020e352822880ff03245b88a1a80fb06c40c6407b893a01ea020c56109f900860cc81390082015401083cf025501661998c47027900860c881cd00fe0554423843b00fa067407b819500b2094c0188021042e13640f185d5193e2d2c261884108fa2e24088405982aa047c02c407d82aa047c03780d7019601f40d28905027901fe02a8155079e070c1b98121028a0ffc06584030fee074c425407d81ae1d1406580cd02c9010609c804100fa076c095801d178a04dc65b840302c205d406683ff040a043c3fb8ccf104101f600e807d031e03341ff8125063a299a03ec04103b6008c03e852104c6003c11986b30cde195c11482e91296067203ec0230b2205d202cc57b02c10106020805583b20642020c3cf025604e40c881c303b60924094802300ea19bc33586570d022c240668c44801f08cc01183df08762914359800f1285008626c80208073005c0cf403782ea070c2e9803b18322f3a000c0370886100c000803900fa07940204037800200e401b8a9e808309bc46a87a4806f0f1401c81910003074401b83c9033e00dc1e4800101f601540b0400181f601fc01b83cd027201040e18127049600042a7819b1a2e05d42c780830cf90106000803700fe03ec0cb83cd080604e403e8251015a04dc1e684030272094426a82bd008205d41ff8058815b013c1da823507fe2262041c2611add01660878235106501060ad8cbb008207a402c40278a9e009a03fc0430429018624d85d680a7305462a4037800207fc10f8061015a014c4b8802304362a7401b873f00fa07d43038a86806f008c01b8d17142a1c9c3338afd00fd014e10f80ad00c2037c041805301da139c335873d192e03b62a7897480a7000468b877101da00dc01184e70cd619b439e8b110e162aec506835300a6172442d8a6c8107037c10f80ad03fe000403084b301e6116c04140f381be087c056806101e608d4273866d162219ac39e8023006e000468b8c91029a284c1a980530b92216c53a40f38a9a25ba06fc1ff043e01f406f821b03ea0522076c59f12cd037e056821f043625ac0a68a9a810725bc0418974815b07fc0008061040615d439f408389360872030c06101062a940768a868107018410f80ad0b3e2a0a030c21f03fe000410d806101e6020c4b78aab1546037c54d408381e6020c0798222810725c40418aa4844705344b686db12d503ce1d580f307da000425c8cdf0b4a23ba10fc1ff1376087c11189b11576153c4df4223936226dc20683dd09921b6423683c5136a121421d850508dd087e0ff807d03ea253210ec5cb0b4a1fac67887e884370f140ff420f8ac61c8a101c98d03f901861d480610d3a21ea0ffc0fb0256116c0cf40fb83b6000601c800101f628fa0a6c02309ce082c12740fb81f60f2407d800100fa266c0ff8a3b03ea07440a641ff83fe0f1c07d41ff8002153451e41f589d60bb436f41e79b6228e2041c0230416020a0a6ca3d0b3e28ca07dc1550003000407d83c7029903ee0e880018072000407d80cb03ea03ec000807d03ce00e420181e504c21e920fac4030ea207961ff8a9e823b045c49c40fb878a00e40008190818312c41f685fb0962047429c4061875213ac1d08d8707d9000603083c90002083c54e849d01960ffc08d89bb005231ac53383b90cce19ac57e8681014a001c2d34061833e000606083c9041e100c065800101ae1d4449c83ff049a32444b54001841e13fc060800101f6079424e80cb0a9e01844d889bf03ea07fa0f2c20f01f630dc24e80610a9a26e207dc9b501f605262cf8a8081f730dc2a68a9a8183083c065807d080604e424e811b07fe052410181750386030409887f704c2350c41f8b4519e603ea060c13900c204aa000c20f01822a740008aa4834b12f43aa8491093a0692060c20f03ca0f2403e819d018204e20f2c20f03ca2a644db849d00c1079600081e51369083e1e283cd041e067a10ac54f0335083e10780cb0256045c37b86670cda2be45d78c99033612b46128ba50bf6051c0bf837106e6070c2f1864d0b0a34c40ba8bb30a31083e0ce81e50255080e1b9871880ff12c42fd8bc900fe11f20a6c039032103060a684bd093a100c06583ff101e030443741ff8cf22efa0fdc3ff0236032c0fd41fd8bf612c423e83ed10c21cc41d58539017e13d20fdcd9f0dfe2e6a0fac5fb096230020eecb3500e9057e6e280fe8073077401c815e83bb110c201853500fa09bc0ee400187fe046c06586e50002032c35541ef81962ccc25141e79a8609cc15d8b5083cb045c5b5814d07a219b20f0c0cf093a2b3a0efc13901ae2e320d8c4a9093a06c20eec2651991076e00e81a083b3150c0cf40b181c6)))) (q (q (ReplayFast.packedGroup 6 0xfe1e4802c806b02bc0a84033801e076a016c10f001f00d40b784b3194600cc007816308fa00b423d40359946003c010803508ca00cc007816f005b1c4c0164035801e111c01040338e0233840b18c4b001e09b200ccd8b09cd003e01f8ce109662e3c00c8c3b0162058c1e4825f1a522f640e8800f008a011c01a8ab900660efc028802300a624ac50b8b99083e19ac53c873d01d62fd2029c54f153a018450a4051937e153c4dd403f97b201d40cd400f971e011402483c5079a11940958b47001d00760b48005003a063201cc039006f06841e4897112a60904019896d006e36c44b54033807200fc4b981a1034a0f144b5805112ea2f6401985fb079212c44ae895908fa254c1df80c10e6214e40a3895b12ce102c27080f1000e1b541cd40518072153c4b8403f83aa00e61e381a0806f0f140d0403382da08da016c58302e2042a013c3cb01f5007e02780d6802f0f2408740158ac61372004c3ff01d900160bc80038012008409f823302aa045c00a81a1004600240c8800507ee043c421866f0cd6195c3408c0319ee023c0058175000604e4063819d02da367407f4003802a06840118155022e210c33580c9000a0fdc3408c03000633dc0ba800b011e19b45d7866f0cae00240c880170386344c174815e802f04d46ce80fc802b055400a8161006200240c8800507ee045c01480170a4e00fc00f81c3049201dc2a2866f0cd604b432b868109b2085c29080a9044d007e29383f704a600fc0148117006208cc29080770cde19ac5ba86570d0200dc1138201001606ac055401780aa002600283f70072007c0aa80090256005c1df810f0dee19ac340866f0cae00a408b803d17de002c0498ba102ea097c6dd8026803f00e400283f702aa068400f802d079a04ac120802300e619bc33586570d0200cc0288cf702e901461fb81351806023c005805280670f3408b812a805b100c002401f800a100c1e681a102aa00e40e1823f021e005c12d83730f2a0d8469c4015836e00141fb8155021e06b4117802d002a04ac08b812100ee00e4337866b0cda195c39e8681175e2e8c12f808b028e32940d0803d0196043c56e817f02ea0ddc6dd8042802b0014004c3cd080500160aa80050342007c01280c9002a070c118803302c2081414a807903820024005805117ee36aa03cc0c90d421a8c34186631b56001c4564033801e04ac0e18231000a0684064819d06e60464012803300ae149c00b8255007e06441e685210272122c0c486990d3619fc587873d044e002400581ab00fd015e013819e802b007c00a84bd02aa005409c811b003e0674245800f0256015c0ba81310ecd015e00281a10192003c0958b010296040c099805715f20ddc09c8697033604ec2f18c650301015e2458b010296015a021c0430335007e007812b003e0f3c01dc235033d007e0aa80050342032400f807b0e91007e0aa800503420324007812b00f2007c01d813b03bd01e6087800f025601e4624407b800a035a01dc15502ea040c007812b000a06840aa81c306e605d401d823100f606442908ad504c6305c2a28b150106067c09686af0b92037c0b08255195501ee0e1815502ea00e41e6807b0271007e0aa81750206003c095801f02920e3c01d875c803f05540ba8103001e04ac00280150272007c088816080eb153c2a380390321007e1e78251033e31bc60b854f025a066c3b882351b7d005609f800f821e003c0ce801f02aa00540808105189205d200fc0750322151c0cd8075003e31cc010401f80ea007c007819d000a06840e184b5021e008c051890106d203e40104075801e067403a819b17b2043a03ac54f0071007e007819d04be00fc131819117920852007c45f009a00e400f800e809b149c013400f800a068401c819f03220134007819b00ea04e2051c2fd046605d401d839280eb01d40aa8233000a06840118c730bbe070c080812f00ee0ff40ba407580ea0052006c00d077a039a03ac11f079604e200ac233002900de01c8191033e00fc1428545006e04b201fc039003f098c0c84015803e00140d080390322210c335873d0cde195c0118015161100de26c837706e6066c2e881c2803f00140d088430cd61cf4011810f003e30c40c18114803f00140d088430cd61cf433786570046097c5d08015801231040d04005803a00dc0a681550256056c0028175002e067c12680750cda2ebc33586810cce2be401480931602032c50e819d15ba326409c819b095a2e942fd814702fe041c1b881c30bc6193a002c037021e053400b812b033e093400e815502b601d43368baf0cd61a043378657007a005409c80051ae2054a002c01d000a055200ac037021e053400b812b033e093400e815502b601d43368baf007a032c64c819b02a6097c0878017025600a40cf824d00ea19ac340866f0cae06540cb851f0e4a089c1148161001606ac17480a3052600c401e816b003e00fc5ab8d41002a096c09a85e307020d2a0a9c08d1b76051c493819c800300040a94151800205420edc00113dd076600089da839f00044c341cd800227ca0d8c00113e106960008956833300044f5418f800227920b2c00113d9056e01b812b003a045c0aa40ab9ae602aa0a6c02107960152090c1610af6064201bc3cd004200dc087801702c2067c5d8825f04761aa45c58121002e) (q (ReplayFast.packedGroup 6 0xdd43e2405989360464254848f14a1004e08c800b0282004a01fc05f010a046403480a300b204f4022803f01b2007c15580ab01b500fe08c807500d218340518059078e096425f8341013e00fc039881707d900fe08c80750c1a12fc03980e115fe0224065803f019a02aa070c5af0a1e0fb2051c119013e01a43068013097e2cac1a58a2500e5004e08c8012813f0464034860d068a027c009c0a30896004a04fcced0566022a009c11908061d7c3b18377002501a608c80750c1a01a41a281150232183404f801306ee06ec3af87c50bf205f43a6409f8232100c3ef87c10c421f62034c1190c1a01a425f809f0f961f2430987c4813f027c3fa862d0fd9027e30a86210fd501a608c80590146112c3b7875f0c2a1db202fc08500ea183419e80e1071604b4432833f05be0b7403480f10232100c30684bf10b2017c2548013013d03c608c801700e901a608c8017023204b416e82df133e12fc034855c8157046403a860d097e33b4304855f07da01cc07f8510810b021409987a2810b046403a83c7010a1e54318862b0f3e03e43d04085810a01d4133879f0f2e18bc1f5879a810b046403a81210c1a003c09987a30b3a2cac07880ab01d20f1c61387a1010a0dfc1a4879505aa0b6431381288267184430b861f0f421e7c322879480b30464007805882632fa45cc412f809a266a08cc3c500060f141e58118825b03841c64121878a0482095c3cf009904860958121080204b41f587d8825b244c242849d122e003c47a412b88021f34090c3ff1225027e3d7809f0ea102ee070838501750196023806481ab00c406a40c1818224641c8811b87b2147c5dc87170daa27fa08cc00f00ad01361e481190006003c02641198792067a06ac0d50179045600b84be822302e454e40bd820e018a05cc17908860ffc201801f0c4900ee1df83c9007502ce15780b9016602f403181c703e1025e0a280970eb1043e02280a90589042e16e8772818f001c0634109801e1d140e9875e820300c408080ff00cd036e01e80888073019c42a8038809f013c06d4065809e088201cc0650071019e033803880c7018c01c406b80d600e206ac0d50071041e1098038820b086401c4103841a00e2080c217007103fe1d78038805f00bc01c4031806200e201ec03d0071016602c814480f7166c03d40fd8416301a07cc6370bcd019601e806480cf00f40334063807a018a060c0c1121903de6bc882281e331fc27b808a81630ea40584037846606d2000c037000103b6150800081d7053c000405980b20002074cadb0001039e0b9800081c7064c00040e186c2000206fcc590001035e6dc8000816b02d400040d191ba0002065c8eb000103260b78000818f325400040c19a4e000205dc931000102c665a8000815730ec00040a9876e0002051cc490001026e5b48000811b0234000409184d2000201ec03d0001022e0458000810f021c000408981120002041c157000101fe0ae800080930124000405180a201fc041887e811f023c21084250ea9023e3f0842f0ea5020e212888280a301443fe407f885e10a443e405180a21fe203dc2e50db9011e000804703e60222019c1fd0065003657c800d1a4501e61e2801680e707dc42b4061828e015636b8000808b00040228167010d005e1e4801680a706bc070405188421fea01fc74d05061d1a00bc00f001604f422584a50016000400b800f140200fc01c8b9d028e28dc21f891c807f003c00b8a37002e003c5028a0100462b1c2c740178016005a00dc2810506197c4214017800201bc0078a05027a032c00b8b9d02de1d145aa8da105c21dca00bc00f140a01bc09e80d080170024005401387fe28da005c905000100260e8800b07920efc000800b07920f140e8800f0012096c02c8c48801300040078b810026002408480cf0071004e07180008013000400781d1007e01bc00b8051017636d400583c5028a2dec0b680ff06662e0406b8009172e0a3402983b302de347c5ab8ba90026006c66a820f0e9214a40ac405381ae00e406687fe80a3000400581d102da003c6dc848107d6311c6248a0916f61e5a01fc00b001e00b61e4899a802f36f4000400b801e000a004c33512f9001e1d580388003000403980ec800300fc00780f700f600e4087800b075600fc0398001005a002402880cb039a063c0e581fb0dea1bcc0ed867f0d7a005c0e78029143a001c0e884e30361014608781fd078e014c0ed400b821e00fc1e383ed096201440ed4001821e01e40168055007e117c01480cb00c2076424e83ff14ce0b44635866f0cd619b41e086570d022ebc5888a1d0312060422a808f001602441aa82c9028e0c5c2bf80ff00020ba434986b9045608e414c407b802e225c0e74051805a00fc22f8051039a07ec0b24055821e047c03c402d807e00b408783af00fe00fc00780f7002e073c03d805480ff043c6ca81cc807f01cc01f80ec80f7043c09280798792073a01fc03f033101ce1e2810e80c3127404d405583de299a029c541036101460cc800f01ed00b6016803f802e00fa016c039005a066201fc6db039d00de0ab80e8806712c406081d6805b005c0e7800f112e03da007c02d078e00dc019800f0a9a059201bc00f007e073c0ed84f9005a003c126854f039a26340298051006d014e6ca802c80a305941d48b5f031d) (ReplayFast.packedGroup 6 0x1274067806100b9021644b803680a7150c00d40378036149c0268053006e006c0e4808100ea02bc2a1808480a7006c029807b001e04ac03984590391014e00d803f0186072201fc01b0a4e013200fc6b1007d006e04a801a8023004400f400580a6001201cc011007102ee00880ba818f031c00240c582020012003c007000902d607f8004802f046400b800481671a74002401380262aa2019c0330009000600081268163046450240af81620012056cd95000902ae00880e8814b046410840a38022218a050c01103f1027e08c8460813700040c240978022026a04ac3c70009024e08c8402811f00043e2408d80021e52045c0011181022608c8144810b046454f40838026290203ec119153901ee08c8a9880f3004c545407582322a6a038c11900262a82034c0131259019e08c891480bb00040c3405b80262ad202bc013142d012e00882c4808f004c557403f80020a1201bc119150100d60098a64805b0ea40024023802626fa010c4b10009007625c80048037046400980010022001400e8aab0416006c5598925153a078451e800f097200fc3e28789008e02ea00ec013000a2acc00e8a3d001e12e434e8aa5007e0ea454380eb198d007608c81108037017400240118242001600280110036003c03440118232006c007806f000a05dc01b8125005201dc33586810042004400e8b791401007608c801d0035008608c801b001e01bc00e813c8023046400d800f000a0044500801d80120082008c00100260464037801b001e008c0028037007a05dc092802900ee199c57c80e30cde2dd4046825f050a0b3c0de81bf003a117c049843f101a17bc04a8359006a1a4c34a82a70e8207b40f5835b002200842fd87428047004c08c806f0036003c0118177031a0494005813d019a00b2011c0cd0232045c00d800f00de008c005813d0059008e00081190026008c00d800f022e01c43368baf00fa0622016c0010ebe006c064800f02121d141c080dc8037046407d80568003000400d8004803f00f4065810f00a1006e08c800102f200b409580cf003e13fc00d401f800204ac0168119136a05e4201801f190d00b61e483c7007600b401e808701b6048400081790096364442a825905061df2025c1190096100c01682590635012e016803d010e036c090800102f2012c08c82a5080600ec12c87910f3202843a4404b9a8601ea016c119080600040bc80790202010c022803101b600ec028802d009605ec02d875101b20a0c170878680b7046408e402d823202a40168403008a00f404380cb024200040bc8371028a03bc02982830efa041c0878cb116aa166c09b4053815200c401e8121068a2bc4031806707d603da025c04b0eb1014601e80cb01da2fac6a18062809701e401e808701960484000817906e21dcc57881070bd6043c5aa87650b36048a021c119006200f4043813d0896039c059803b0eb100b6009802d079226fa016c119002600b400b8aa8805b046400988ba8007004c0694001802600b4001800100de034c013c11900262a840078db11551000608c802d00de000c013800f06e20f1c25c8001007a021c06f81470086062c01d840300960164100806300d600c400380ff01d6013c04782070fb2296c2428a5c8097046401e80df0286100c043818b09720484007805f00a2011c04d82e300960d14329405180d6014400380ea808704640018027000200f404380df01b612e41e3802d00de0484007837103520844021806f0ece1d5c01f8855049a017a021c1190006000401e80df005a01bc1b882110d6900fe08c8aa5090a2a72000c1190006009c25c802d06e200fc0418001034e016c021403f8232000c01384b9078e00b4037837104221c1c3338af90086069c0a38ccd02320dc40018027097200b403782110086069c0a3800f049a00fc08c8003004e00b403783710972084402181a7028e003c14180530a9a013a029c11900de0844383866b0e7a1a741d481b904122832027c24d1b5e2a8a021c003005a1c1c335873d00460314021818b17b6021a021c0b500861d5c170804e80870dc435a402d804e0f2400981190006009c4da89bf005a012402a80df028e263c34e810d000d00b60098119004e000c4d889bf0972003c4db89b501d6100c49c8c60804f000c08c8013001e010c01040038232000c01681a302ee009c0268037036a1c3c3338af901c619b4588866b0d0219bc32b8029024a06cc0de814d0012022c500825f07fe10fc049846904762e842298ce9014a02bc029402d804e00b402681b4805b046436d817680070714009802d000608cc5208b990cde199c32b86bd00ea02240428a331592365451c4085816228fc0428013148203d426b4089811228ea03ac119005a28dc0448a3b075201d2044c233026200b61e38119005a08cc06d825f007a021c0908a3711ee28f40448039006228b4581870e811308cc06d80ff000e28ec0568a330112151451f40898232004c5208a3704be00cc51c843b023502162a18a3c80eb095c5194073823228da001c119145e000c097806f114a096c04b4069825606d2001c3c70005004e03a8013078e00ea02fc119123224546d888e0802701d400983c9078e003c2a78059823226ec5528db1153900fe54c86fd1421004e00983c900e9004e08c805f0c1a00fc00984bf00b2))) (q (ReplayFast.packedGroup 5 0xa4438885d003e01da007c12b014a008c00a8025012a04ac42e800f00b1009604a801b000e04ac00a802310ba003c0128a5d0dfa281a012c019000e2c0c0534023812a008c03e854d00e9008e09580950036001c058801510ba007465e8a00803b001c00d849d01e5005600c801d0042008c00a806711da10fc0608003006615044944015812a04ac0008015002e010a00ac00b00260004095800d012a008c018807f01aa025c05080a30206018c04e80a50316158c00a80408047006c00380211b5a01d2010c0950075007604a803b0036001c04a807d197a2852003c017025626dc04a801b039226ec21d800713620e441ec870908e1001e006800b00260004001809511c2031c00380d1017e106401c80a30ac600c400e81050b56132a00ec0951299000e0058001001a000c011802f00d200e405a8047009a15140e8805a800700040348021006a0314023800301060354055854500b5000e00d801d00de01c424e8ccb0d32314c0018cdc8043006c00e80710056091403b866d175e008404c808280430914013401d801201c408f81130106037c02b401b828e003200cc25f0015004e00480ca801b0024043400b8002036a004c03d000300340048001006e095c03c40098002006c29380128003005c000800d0036006404084e7150a29345514001801602a4016801b0a4e01340068037001203ac000899b11c226c44db801d01761214206808a80030034005802d001203ac00d84e70cce1af401080a9119e02ac05d80930b560002010c00d16a628ca004c0a90036149c026800f001200842fd8b95179203244cd80251402097c048804b083e16ac6b38a2e805b02e401b40198036149c026800d00d9002e005803f0032003400d8037136e26c433489bc8033003400d80e50036139c33386bd1592150c553400b801e04ac010800b01ae0064006801b09ce199c0078037112e28fc50084f114650066006801b006e266c4c789b110da26f421f839107b6026c28e86e68017102c00c800d003600dc042800b136226f44c78391072e0f6c28e80b68033003c006801b147e266c00c8a32801b017402480af001a014c51f400d8036149c024804d005a003c059800c8093006c293804d00aa017451d806100aa012400d800f01be013c4dc405580ba015401b801b0416020401f899b001e00744db84850f12023c16d806480ab006c29380470102004e0268022801b02bc02e8049003600dc009808301be015402d802309ce015c0a3851d07be199c089800c80bb006c02e869918a6139c34d873d0a4e030c02680fd1371030e00d805d0d32314c27380af0256150c4de405d806e) (q (ReplayFast.packedGroup 2 0x40048010802f005c04a8007049a249200bc12b002e017a00ac0150012027c0034015802a04ac04a80170012001c42e801d03cd005609580950012005c003801b10ba01cc03d849101e5004e022800e8013003c00480de801f004c00680030002025400c812b000e003c05a80b3015a36940358201018a) (ReplayFast.packedGroup 1 0x5812b001e003400480030026000400380150062005c0108011017a041c16e8051013e042c04480ef000a0232008c00b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20641 : (runProg 6 (evenMask 217) (s20641,get4 s20641 0) p20641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h56 h72 h74 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4957,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R (R Z7297 u34 34) u98 98),Z989,Z989⟩,(R (R Z2164 u98 98) u108 108),Z3251⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5387,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z7735 u34 34) u98 98),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R (R Z2434 u103 103) u109 109),Z3415⟩,⟨⟨Z671,(R (R Z6362 u34 34) u98 98),Z671,Z671⟩,Z1502,(R u56 Z2658 56),Z3746⟩,⟨⟨(R Z799 u8 8),Z6862,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1645,(R u121 Z2973 121),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z5079,Z35,Z35⟩,⟨(R Z1040 u88 88),Z7373,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u44 Z2224 44),Z3274⟩,⟨⟨(R u10 Z475 10),Z5474,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1354 u74 74),(R (R Z7758 u34 34) u98 98),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2450,Z3493⟩,⟨⟨Z687,(R (R Z6556 u34 34) u98 98),Z687,Z687⟩,Z1518,(R u37 (R u21 Z2716 21) 37),Z3839⟩,⟨⟨(R Z825 u72 72),Z6941,(R Z825 u72 72),(R Z825 u72 72)⟩,(R (R Z1812 u97 97) u103 103),(R u121 (R u91 Z3041 91) 121),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5115,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1105 21),(R (R Z7452 u34 34) u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u37 Z2291 37),Z3300⟩,⟨⟨(R u91 Z558 91),Z5725,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),Z7775,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2485,Z3579⟩,⟨⟨Z721,Z6622,Z721,Z721⟩,Z1543,(R u56 Z2860 56),Z3886⟩,⟨⟨Z904,Z7001,Z904,Z904⟩,(R u37 Z1885 37),(R u121 Z3132 121),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5190,Z187,Z187⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z7528 u34 34) u98 98),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,Z2388,Z3355⟩,⟨⟨Z618,(R (R Z6064 u34 34) u98 98),Z618,Z618⟩,⟨(R u91 Z1428 91),Z7813,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2594,Z3665⟩,⟨⟨Z758,Z6790,Z758,Z758⟩,(R u91 Z1585 91),(R u121 Z2932 121),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z931,(R (R Z7118 u34 34) u98 98),Z931,Z931⟩,(R u37 Z1973 37),Z3199,(R (R Z4876 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4981 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1005,Z7347,Z1005,Z1005⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3260⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5431,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7739 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2438,Z3443⟩,⟨⟨Z675,(R (R Z6534 u34 34) u98 98),Z675,Z675⟩,Z1506,Z2681,Z3752⟩,⟨⟨(R Z803 u8 8),Z6895,(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z1654 u88 88),(R u121 Z2977 121),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5085,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z7384,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u44 Z2230 44),(R u56 Z3278 56)⟩,⟨⟨(R u10 Z483 10),Z5487,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1378 91),(R (R Z7762 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2454 44),Z3522⟩,⟨⟨Z691,(R (R Z6564 u34 34) u98 98),Z691,Z691⟩,Z1526,(R u56 Z2764 56),Z3859⟩,⟨⟨(R Z829 u72 72),(R (R Z6982 u34 34) u98 98),(R Z829 u72 72),(R Z829 u72 72)⟩,Z1850,Z3089,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5136,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1109 24),Z7463,(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z2345,(R Z3311 u120 120)⟩,⟨⟨(R u10 Z576 10),(R Z5772 u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1395 27),Z7789,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2511,Z3602⟩,⟨⟨Z726,Z6674,Z726,Z726⟩,Z1548,(R u56 (R u24 Z2869 24) 56),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z911,Z7014,Z911,Z911⟩,(R u102 (R u101 Z1935 101) 102),Z3158,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5214,Z191,Z191⟩,⟨Z1194,Z7541,Z1194,Z1194⟩,Z2400,Z3373⟩,⟨⟨(R Z642 u5 5),Z6158,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1447,Z7817,Z1447,Z1447⟩,Z2623,Z3689⟩,⟨⟨Z763,(R (R Z6840 u34 34) u98 98),Z763,Z763⟩,(R u91 Z1592 91),(R u121 Z2937 121),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z935,(R (R Z7131 u34 34) u98 98),Z935,Z935⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3207,(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1025,(R (R Z7356 u34 34) u98 98),Z1025,Z1025⟩,Z2209,(R u56 Z3266 56)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5452,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7744 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u44 Z2442 44),Z3449⟩,⟨⟨Z679,(R (R Z6540 u34 34) u98 98),Z679,Z679⟩,Z1510,Z2688,Z3776⟩,⟨⟨Z809,Z6924,Z809,Z809⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2982 121),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5092 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z7438,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,(R u44 Z2239 44),(R u56 Z3282 56)⟩,⟨⟨(R u91 Z541 91),Z5596,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),(R (R Z7766 u34 34) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2469,Z3546⟩,⟨⟨Z705,Z6572,Z705,Z705⟩,Z1533,(R u102 Z2799 102),Z3868⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z6992 u34 34) u98 98),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z1866 u98 98) u108 108),(R Z3101 u108 108),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5154 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1138,Z7474,Z1138,Z1138⟩,(R Z2353 u38 38),(R Z3315 u120 120)⟩,⟨⟨(R u44 Z584 44),Z5793,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u27 Z1403 27),Z7803,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2562 u34 34),Z3620⟩,⟨⟨Z749,Z6720,Z749,Z749⟩,Z1552,(R u56 (R u24 Z2875 24) 56),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z920,Z7024,Z920,Z920⟩,(R u37 Z1959 37),Z3177,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5282,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z7691 u34 34) u98 98),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2404,Z3380⟩,⟨⟨Z647,Z6276,Z647,Z647⟩,Z1477,Z2632,Z3696⟩,⟨⟨Z770,(R (R Z6845 u34 34) u98 98),Z770,Z770⟩,Z1606,(R u121 Z2944 121),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R Z7135 u34 34) u98 98),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u121 Z2100 121),Z3211,(R (R Z4901 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5058,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,Z7362,Z1035,Z1035⟩,(R Z2219 u108 108),Z3270⟩,⟨⟨(R u65 Z447 65),(R Z5464 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,(R (R Z7754 u34 34) u98 98),Z1329,Z1329⟩,(R u44 Z2446 44),Z3470⟩,⟨⟨(R u10 Z683 10),(R (R Z6552 u34 34) u98 98),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1514,(R Z2698 u120 120),Z3817⟩,⟨⟨Z816,Z6935,Z816,Z816⟩,(R Z1788 u36 36),(R u57 (R u27 Z3014 27) 57),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5100,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1101 21),(R (R Z7448 u34 34) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u44 (R Z2249 u36 36) 44),Z3293⟩,⟨⟨(R u91 Z550 91),Z5661,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z7771,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2481,Z3566⟩,⟨⟨Z713,Z6598,Z713,Z713⟩,Z1538,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3876⟩,⟨⟨Z892,(R (R Z6997 u34 34) u98 98),Z892,Z892⟩,(R u37 Z1879 37),(R u57 Z3110 57),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5177,Z175,Z175⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z7523 u34 34) u98 98),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,Z2374,Z3339⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6026,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),Z7808,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2580,Z3647⟩,⟨⟨Z753,(R (R Z6769 u34 34) u98 98),Z753,Z753⟩,(R u27 Z1565 27),(R u56 (R u24 Z2879 24) 56),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z926,Z7062,Z926,Z926⟩,(R u37 Z1969 37),Z3186,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5376 u36 36),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z7696 u34 34) u98 98),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R (R Z2429 u103 103) u109 109),Z3386⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6317,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R Z1495 u85 85),Z2647,Z3729⟩,⟨⟨Z777,Z6853,Z777,Z777⟩,Z1629,(R u57 Z2948 57),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z7149,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 Z2118 44),Z3240,Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4958,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z990 24),Z7299,(R u24 Z990 24),(R u24 Z990 24)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3252⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5390,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z7736 u34 34) u98 98),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,Z2435,Z3417⟩,⟨⟨(R u10 Z672 10),Z6378,(R u10 Z672 10),(R u10 Z672 10)⟩,Z1503,(R u56 Z2660 56),Z3747⟩,⟨⟨Z800,Z6870,Z800,Z800⟩,Z1648,(R u121 Z2974 121),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5081,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),Z7374,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u44 Z2226 44),(R u56 Z3275 56)⟩,⟨⟨(R u10 Z480 10),Z5478,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1356 u74 74),(R (R Z7759 u34 34) u98 98),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2451,Z3495⟩,⟨⟨(R u10 Z688 10),(R (R Z6558 u34 34) u98 98),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1519,(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨⟨Z826,(R (R Z6949 u34 34) u98 98),Z826,Z826⟩,(R (R Z1813 u97 97) u103 103),Z3052,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5116,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1106 24),Z7453,(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2329,Z3302⟩,⟨⟨Z560,Z5750,Z560,Z560⟩,⟨(R u91 Z1392 91),Z7784,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2487 u108 108),Z3589⟩,⟨⟨(R Z722 u74 74),Z6624,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1545,(R u56 (R u24 Z2863 24) 56),Z4187⟩,⟨⟨Z906,Z7008,Z906,Z906⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z3138 121),(R (R Z4851 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5199,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R Z7529 u34 34) u98 98),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,Z2389,Z3357⟩,⟨⟨Z621,Z6078,Z621,Z621⟩,⟨(R u91 Z1429 91),Z7814,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2600,Z3666⟩,⟨⟨Z759,(R (R Z6796 u34 34) u98 98),Z759,Z759⟩,(R u91 Z1586 91),(R u121 Z2933 121),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z932,Z7122,Z932,Z932⟩,(R u37 Z1974 37),Z3200,(R (R Z4882 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5005,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1008 24),Z7349,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2170,Z3262⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5432,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7740 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2439,Z3445⟩,⟨⟨(R u10 Z676 10),(R (R Z6535 u34 34) u98 98),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1507,Z2682,Z3754⟩,⟨⟨Z804,Z6917,Z804,Z804⟩,(R Z1656 u88 88),(R u121 Z2979 121),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5089,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z7385,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u44 Z2233 44),(R u56 Z3279 56)⟩,⟨⟨(R u10 Z484 10),Z5491,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1379 91),(R (R Z7763 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2455,Z3524⟩,⟨⟨Z699,(R (R Z6566 u34 34) u98 98),Z699,Z699⟩,Z1527,(R Z2778 u38 38),Z3860⟩,⟨⟨Z830,Z6983,Z830,Z830⟩,Z1851,Z3096,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5139,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1110 24),Z7465,(R u24 Z1110 24),(R u24 Z1110 24)⟩,Z2348,(R Z3312 u120 120)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5773 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1398 27),Z7791,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2516 121),Z3603⟩,⟨⟨Z728,Z6688,Z728,Z728⟩,Z1549,(R u56 Z2871 56),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z913,Z7015,Z913,Z913⟩,(R u102 (R u101 Z1939 101) 102),Z3172,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5215,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z7554,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2401,Z3375⟩,⟨⟨(R Z643 u5 5),(R (R Z6254 u34 34) u98 98),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1455 21),Z7833,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2626,Z3690⟩,⟨⟨Z764,(R (R Z6842 u34 34) u98 98),Z764,Z764⟩,(R u91 Z1596 91),(R u121 Z2940 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u27 Z938 27),(R (R Z7132 u34 34) u98 98),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u102 Z2048 102),Z3208,(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5029,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R (R Z7358 u34 34) u98 98),Z1029,Z1029⟩,Z2211,Z3267⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5454 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1307,(R (R Z7745 u34 34) u98 98),Z1307,Z1307⟩,Z2443,Z3463⟩,⟨⟨Z680,(R (R Z6546 u34 34) u98 98),Z680,Z680⟩,Z1511,Z2693,Z3780⟩,⟨⟨Z810,Z6926,Z810,Z810⟩,(R u37 (R u1 Z1678 1) 37),Z2998,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5093,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z7444 u34 34) u98 98),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,(R u44 Z2242 44),Z3283⟩,⟨⟨(R u91 Z544 91),Z5606,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R (R Z7767 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2470,Z3550⟩,⟨⟨Z706,Z6582,Z706,Z706⟩,Z1534,(R (R Z2801 u117 117) u120 120),Z3873⟩,⟨⟨(R u65 Z859 65),(R (R Z6993 u34 34) u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z1868 u98 98) u108 108),(R Z3102 u108 108),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5158,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,Z7478,Z1139,Z1139⟩,(R Z2354 u38 38),(R Z3316 u120 120)⟩,⟨⟨Z596,Z5799,Z596,Z596⟩,⟨(R u91 Z1421 91),Z7805,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2563,Z3642⟩,⟨⟨Z750,(R (R Z6721 u34 34) u98 98),Z750,Z750⟩,(R u27 Z1554 27),(R u56 Z2876 56),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨Z921,Z7026,Z921,Z921⟩,(R u37 Z1960 37),Z3178,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5292,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1199 u88 88),(R (R Z7692 u34 34) u98 98),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2414,Z3382⟩,⟨⟨Z650,Z6294,Z650,Z650⟩,Z1483,Z2639,Z3725⟩,⟨⟨Z773,(R (R Z6846 u34 34) u98 98),Z773,Z773⟩,(R u24 Z1620 24),(R u121 Z2945 121),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7136 u34 34) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2106 121),Z3233,(R (R Z4902 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5073,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u88 88),Z7367,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z2220 u108 108),Z3271⟩,⟨⟨(R u65 Z450 65),(R Z5466 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R (R Z7755 u34 34) u98 98),Z1344,Z1344⟩,(R u44 Z2447 44),Z3471⟩,⟨⟨(R u10 Z684 10),(R (R Z6553 u34 34) u98 98),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1515,(R Z2699 u120 120),Z3823⟩,⟨⟨Z819,(R (R Z6936 u34 34) u98 98),Z819,Z819⟩,(R Z1789 u36 36),(R u121 (R u91 Z3029 91) 121),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5101,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1102 21),(R (R Z7449 u34 34) u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u37 Z2278 37),Z3294⟩,⟨⟨(R u91 Z554 91),Z5677,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z7772,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2482 u108 108),Z3570⟩,⟨⟨Z717,Z6610,Z717,Z717⟩,Z1539,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3879⟩,⟨⟨Z894,(R (R Z6998 u34 34) u98 98),Z894,Z894⟩,(R u37 Z1880 37),(R u57 Z3112 57),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5178,Z176,Z176⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z7525 u34 34) u98 98),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R u102 Z2375 102),Z3351⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z6061 u34 34) u98 98),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1425 91),Z7809,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2585,Z3651⟩,⟨⟨Z754,Z6771,Z754,Z754⟩,(R u27 Z1566 27),(R u57 Z2929 57),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z927,Z7064,Z927,Z927⟩,(R u37 Z1970 37),Z3193,(R (R Z4873 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5379 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z7702,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R (R Z2430 u103 103) u109 109),Z3390⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6319,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R Z1499 u85 85),Z2649,Z3742⟩,⟨⟨Z789,Z6857,Z789,Z789⟩,Z1635,(R u57 Z2950 57),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z7159,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u10 Z2124 10),Z3245,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4959,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1001 24),Z7301,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3257⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5394,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z7737 u34 34) u98 98),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,(R u44 Z2436 44),Z3420⟩,⟨⟨Z673,(R (R Z6494 u34 34) u98 98),Z673,Z673⟩,Z1504,Z2662,Z3749⟩,⟨⟨(R Z801 u8 8),Z6890,(R Z801 u8 8),(R Z801 u8 8)⟩,Z1651,(R u121 Z2975 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5082,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z7375,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u44 Z2227 44),Z3276⟩,⟨⟨(R u10 Z481 10),Z5481,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1357 u74 74),(R (R Z7760 u34 34) u98 98),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u44 Z2452 44),Z3517⟩,⟨⟨(R u10 Z689 10),(R (R Z6560 u34 34) u98 98),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1520,(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨⟨(R Z827 u72 72),Z6953,(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R Z1814 u97 97) u103 103),(R u44 Z3069 44),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5117 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),Z7458,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2341,Z3303⟩,⟨⟨Z565,(R Z5768 u36 36),Z565,Z565⟩,⟨(R u91 Z1393 91),Z7786,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2490 57),Z3596⟩,⟨⟨(R Z723 u74 74),Z6654,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1546,(R u56 (R u24 Z2866 24) 56),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z908,Z7010,Z908,Z908⟩,(R u102 (R u101 Z1933 101) 102),(R u121 Z3144 121),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5201,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1158 24),(R (R Z7530 u34 34) u98 98),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2391,Z3359⟩,⟨⟨(R Z639 u5 5),Z6080,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1430 91),Z7815,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2616,Z3668⟩,⟨⟨Z760,(R (R Z6829 u34 34) u98 98),Z760,Z760⟩,(R u91 Z1590 91),(R u121 Z2934 121),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z933,(R (R Z7128 u34 34) u98 98),Z933,Z933⟩,Z2011,Z3202,(R (R Z4883 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5021,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1018,(R (R Z7353 u34 34) u98 98),Z1018,Z1018⟩,(R u44 Z2175 44),Z3264⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5441,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7742 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u44 Z2440 44),Z3446⟩,⟨⟨(R u10 Z677 10),(R (R Z6536 u34 34) u98 98),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1508,Z2683,Z3756⟩,⟨⟨Z806,Z6921,Z806,Z806⟩,(R Z1657 u88 88),(R u121 Z2980 121),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5090,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1095,(R (R Z7401 u34 34) u98 98),Z1095,Z1095⟩,(R u44 Z2235 44),Z3280⟩,⟨⟨(R u10 Z485 10),Z5493,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1380 91),(R (R Z7764 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2464,Z3525⟩,⟨⟨Z700,(R (R Z6568 u34 34) u98 98),Z700,Z700⟩,Z1529,(R u102 Z2796 102),Z3861⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6986,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1854,(R Z3099 u108 108),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1111 24),Z7466,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R Z2350 u38 38),Z3313⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5776 u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1401 27),Z7794,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2537 u97 97) u117 117),Z3613⟩,⟨⟨Z733,Z6698,Z733,Z733⟩,Z1550,(R u56 (R u24 Z2872 24) 56),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z914,Z7022,Z914,Z914⟩,(R u102 (R u101 Z1940 101) 102),Z3173,(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5221,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z7688 u34 34) u98 98),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2402,Z3376⟩,⟨⟨(R Z644 u5 5),(R (R Z6256 u34 34) u98 98),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1470,Z7836,Z1470,Z1470⟩,Z2627,Z3691⟩,⟨⟨Z765,(R (R Z6843 u34 34) u98 98),Z765,Z765⟩,(R u91 Z1597 91),(R u121 Z2941 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u27 Z944 27),(R (R Z7133 u34 34) u98 98),(R u27 Z944 27),(R u27 Z944 27)⟩,(R (R (R Z2062 u72 72) u103 103) u120 120),Z3209,(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5033,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z7359 u34 34) u98 98),Z1030,Z1030⟩,Z2214,Z3268⟩,⟨⟨(R u1 Z417 1),Z5456,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u10 Z1324 10),(R (R Z7746 u34 34) u98 98),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2444,Z3467⟩,⟨⟨Z681,(R (R Z6548 u34 34) u98 98),Z681,Z681⟩,Z1512,(R Z2694 u120 120),Z3786⟩,⟨⟨Z813,Z6928,Z813,Z813⟩,(R Z1786 u36 36),(R u57 (R u27 Z3003 27) 57),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5094,Z88,Z88⟩,⟨(R u24 (R u21 Z1099 21) 24),(R (R Z7445 u34 34) u98 98),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,(R u44 (R Z2245 u36 36) 44),(R u56 Z3284 56)⟩,⟨⟨(R u91 Z546 91),(R Z5608 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),(R (R Z7768 u34 34) u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2471,Z3563⟩,⟨⟨Z707,Z6590,Z707,Z707⟩,Z1536,Z2806,Z3874⟩,⟨⟨(R u65 Z866 65),(R (R Z6995 u34 34) u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R Z1870 u98 98) u108 108),(R Z3103 u108 108),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5175,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,Z7482,Z1140,Z1140⟩,(R Z2355 u38 38),Z3317⟩,⟨⟨Z608,Z5820,Z608,Z608⟩,⟨(R u91 Z1422 91),Z7806,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2571,Z3644⟩,⟨⟨Z751,Z6725,Z751,Z751⟩,(R u27 Z1559 27),(R u56 (R u24 Z2877 24) 56),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z924,Z7033,Z924,Z924⟩,(R u37 Z1961 37),Z3180,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5354,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1203 24),(R (R Z7693 u34 34) u98 98),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2418,Z3384⟩,⟨⟨Z656,(R (R Z6310 u34 34) u98 98),Z656,Z656⟩,Z1489,Z2644,Z3726⟩,⟨⟨Z775,(R (R Z6847 u34 34) u98 98),Z775,Z775⟩,(R u24 Z1621 24),Z2946,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z7137,(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z2112 u97 97) u109 109),Z3234,(R (R Z4903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5074,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),Z7371,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R Z2221 u108 108),(R u56 Z3272 56)⟩,⟨⟨(R Z455 u74 74),(R Z5472 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1348,(R (R Z7756 u34 34) u98 98),Z1348,Z1348⟩,(R u44 Z2448 44),Z3472⟩,⟨⟨Z685,(R (R Z6554 u34 34) u98 98),Z685,Z685⟩,Z1516,(R u37 Z2703 37),Z3830⟩,⟨⟨Z822,Z6938,Z822,Z822⟩,Z1799,(R u121 (R u91 Z3038 91) 121),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1103 21),(R (R Z7450 u34 34) u98 98),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u37 Z2284 37),Z3296⟩,⟨⟨(R u91 Z555 91),(R Z5710 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z7773,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2483 u108 108),Z3572⟩,⟨⟨(R Z719 u74 74),Z6612,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1540,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3880⟩,⟨⟨Z898,(R (R Z6999 u34 34) u98 98),Z898,Z898⟩,(R u37 Z1882 37),(R u57 Z3118 57),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5180,Z181,Z181⟩,⟨(R Z1147 u88 88),(R (R Z7526 u34 34) u98 98),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R Z2378 u109 109),Z3352⟩,⟨⟨(R Z616 u108 108),(R (R Z6062 u34 34) u98 98),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1426 91),Z7810,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2588 u98 98),Z3661⟩,⟨⟨Z755,(R (R Z6783 u34 34) u98 98),Z755,Z755⟩,(R u91 Z1580 91),(R u121 Z2930 121),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z929,(R (R Z7072 u34 34) u98 98),Z929,Z929⟩,(R u37 Z1971 37),Z3195,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z5382,Z300,Z300⟩,⟨(R u24 Z1212 24),Z7719,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R (R Z2432 u103 103) u109 109),Z3412⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6320,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1500,Z2651,Z3743⟩,⟨⟨Z790,Z6860,Z790,Z790⟩,Z1642,(R u57 Z2952 57),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z7162,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2129 44),Z3246,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4963,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1002 24),(R (R Z7310 u34 34) u98 98),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R (R Z2168 u74 74) u98 98),Z3259⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5400,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7738 u34 34) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2437,Z3441⟩,⟨⟨Z674,(R (R Z6533 u34 34) u98 98),Z674,Z674⟩,Z1505,(R u56 Z2665 56),Z3750⟩,⟨⟨(R Z802 u8 8),(R (R Z6891 u34 34) u98 98),(R Z802 u8 8),(R Z802 u8 8)⟩,(R Z1653 u88 88),(R u121 Z2976 121),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5083,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z7376,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u44 Z2229 44),Z3277⟩,⟨⟨(R u10 Z482 10),Z5485,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u27 Z1377 27),(R (R Z7761 u34 34) u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u44 Z2453 44),Z3519⟩,⟨⟨(R u10 Z690 10),(R (R Z6562 u34 34) u98 98),(R u10 Z690 10),(R u10 Z690 10)⟩,Z1524,Z2753,Z3858⟩,⟨⟨(R Z828 u72 72),Z6956,(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z1817 u97 97) u103 103),Z3074,(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5127,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),Z7462,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2342,Z3309⟩,⟨⟨(R u44 Z572 44),(R Z5771 u36 36),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1394,Z7788,Z1394,Z1394⟩,(R u57 Z2493 57),Z3598⟩,⟨⟨Z724,Z6658,Z724,Z724⟩,Z1547,(R u56 (R u24 Z2868 24) 56),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z910,Z7011,Z910,Z910⟩,(R u102 (R u101 Z1934 101) 102),(R (R Z3155 u109 109) u117 117),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5211,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,Z7531,Z1193,Z1193⟩,Z2392,Z3372⟩,⟨⟨(R Z640 u5 5),(R (R Z6130 u34 34) u98 98),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1446,Z7816,Z1446,Z1446⟩,Z2621,Z3670⟩,⟨⟨Z761,(R (R Z6839 u34 34) u98 98),Z761,Z761⟩,(R u91 Z1591 91),(R u121 Z2935 121),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z934,(R (R Z7129 u34 34) u98 98),Z934,Z934⟩,(R u56 Z2019 56),Z3205,(R (R Z4884 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5022,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1019,(R (R Z7354 u34 34) u98 98),Z1019,Z1019⟩,Z2207,Z3265⟩,⟨⟨Z406,Z5443,Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7743 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u44 Z2441 44),Z3447⟩,⟨⟨(R u10 Z678 10),(R (R Z6538 u34 34) u98 98),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1509,Z2687,Z3773⟩,⟨⟨Z807,(R (R Z6922 u34 34) u98 98),Z807,Z807⟩,(R Z1658 u88 88),(R u121 Z2981 121),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R (R Z7434 u34 34) u98 98),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,(R u44 Z2236 44),(R u56 Z3281 56)⟩,⟨⟨(R u27 Z518 27),Z5587,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),(R (R Z7765 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2465,Z3545⟩,⟨⟨Z701,Z6570,Z701,Z701⟩,Z1530,(R u102 Z2798 102),Z3866⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6988,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1863,Z3100,(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5151 u36 36),Z141,Z141⟩,⟨Z1112,Z7467,Z1112,Z1112⟩,(R Z2351 u38 38),(R Z3314 u120 120)⟩,⟨⟨(R u44 Z583 44),Z5789,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1402 27),Z7795,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2541,Z3619⟩,⟨⟨Z739,Z6713,Z739,Z739⟩,Z1551,(R u56 (R u24 Z2874 24) 56),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z918,Z7023,Z918,Z918⟩,(R u102 (R u101 Z1941 101) 102),Z3174,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z247,Z5278,Z247,Z247⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z7689 u34 34) u98 98),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2403,Z3378⟩,⟨⟨Z645,Z6262,Z645,Z645⟩,⟨Z1476,Z7839,Z1476,Z1476⟩,Z2630,Z3694⟩,⟨⟨Z768,(R (R Z6844 u34 34) u98 98),Z768,Z768⟩,(R u91 Z1598 91),(R u121 Z2942 121),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7134 u34 34) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u121 Z2093 121),Z3210,(R (R Z4891 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5039,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z7361 u34 34) u98 98),Z1031,Z1031⟩,(R Z2217 u108 108),(R u56 Z3269 56)⟩,⟨⟨(R u65 Z443 65),Z5462,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u10 Z1327 10),(R (R Z7747 u34 34) u98 98),(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2445,Z3469⟩,⟨⟨(R u10 Z682 10),(R (R Z6550 u34 34) u98 98),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1513,(R Z2695 u120 120),Z3816⟩,⟨⟨Z815,Z6931,Z815,Z815⟩,(R Z1787 u36 36),(R u57 (R u27 Z3012 27) 57),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5095,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1100 21),(R (R Z7447 u34 34) u98 98),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u44 Z2246 44),Z3291⟩,⟨⟨(R u91 Z548 91),(R Z5610 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z7770,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2477,Z3564⟩,⟨⟨Z711,Z6592,Z711,Z711⟩,Z1537,Z2850,Z3875⟩,⟨⟨Z883,(R (R Z6996 u34 34) u98 98),Z883,Z883⟩,(R u37 Z1878 37),(R u57 Z3106 57),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5176,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z7522 u34 34) u98 98),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,(R u102 Z2366 102),Z3326⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5990 u34 34) u98 98),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),Z7807,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2574,Z3645⟩,⟨⟨Z752,(R (R Z6738 u34 34) u98 98),Z752,Z752⟩,(R u27 Z1560 27),(R u56 (R u24 Z2878 24) 56),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z925,Z7060,Z925,Z925⟩,(R u37 Z1962 37),Z3181,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5375 u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z7694 u34 34) u98 98),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,Z2427,Z3385⟩,⟨⟨(R Z665 u69 69),(R (R Z6312 u34 34) u98 98),(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1494 u85 85),Z2646,Z3727⟩,⟨⟨Z776,Z6848,Z776,Z776⟩,(R u24 Z1626 24),(R u57 Z2947 57),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z7148,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2117,Z3239,Z4912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5077,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1038 u88 88),Z7372,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2222,(R u56 Z3273 56)⟩,⟨⟨(R u10 Z471 10),Z5473,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1351,(R (R Z7757 u34 34) u98 98),Z1351,Z1351⟩,Z2449,Z3475⟩,⟨⟨Z686,(R (R Z6555 u34 34) u98 98),Z686,Z686⟩,Z1517,(R u37 (R u21 Z2710 21) 37),Z3837⟩,⟨⟨(R Z824 u72 72),Z6940,(R Z824 u72 72),(R Z824 u72 72)⟩,Z1811,(R u121 (R u91 Z3040 91) 121),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5106,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1104 21),(R (R Z7451 u34 34) u98 98),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u37 Z2285 37),Z3297⟩,⟨⟨(R u91 Z557 91),Z5718,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z7774,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2484 u108 108),Z3575⟩,⟨⟨(R Z720 u74 74),Z6618,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1541,(R (R Z2858 u103 103) u117 117),Z3881⟩,⟨⟨Z901,(R (R Z7000 u34 34) u98 98),Z901,Z901⟩,(R u37 Z1883 37),(R u57 Z3123 57),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z182,Z5184,Z182,Z182⟩,⟨Z1148,(R (R Z7527 u34 34) u98 98),Z1148,Z1148⟩,Z2382,Z3353⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z6063 u34 34) u98 98),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),Z7811,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2592 u98 98),Z3663⟩,⟨⟨Z757,Z6785,Z757,Z757⟩,(R u91 Z1584 91),(R u121 Z2931 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z930,(R (R Z7085 u34 34) u98 98),Z930,Z930⟩,(R u37 Z1972 37),Z3198,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5383,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z7733 u34 34) u98 98),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R Z2433 u103 103),Z3413⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6338,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1501,Z2656,Z3745⟩,⟨⟨(R Z798 u8 8),Z6861,(R Z798 u8 8),(R Z798 u8 8)⟩,Z1644,(R u57 Z2953 57),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z985,Z7296,Z985,Z985⟩,(R u44 (R u10 Z2130 10) 44),Z3247,(R Z4956 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20641 ok20641)
