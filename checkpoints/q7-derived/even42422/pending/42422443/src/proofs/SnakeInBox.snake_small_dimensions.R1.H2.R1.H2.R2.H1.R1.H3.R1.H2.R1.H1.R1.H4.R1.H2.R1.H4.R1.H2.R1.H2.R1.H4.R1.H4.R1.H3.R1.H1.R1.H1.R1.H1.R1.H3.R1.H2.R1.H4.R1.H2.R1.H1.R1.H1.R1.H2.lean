import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 9445624768634053771300) (lf 57349)) (node (lf 8412526040113757855876) (lf 1116998270033264704) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794187) (lf 8486285992607378423848) (lf 1794187) (lf 1794187)) (node (lf 16980484269) (lf 1071965570347876403) (lf 16980484269) (lf 16980484269))) (node (node (lf 1188972293469052932) (lf 3416479) (lf 129757271130206) (lf 1188972293469052932)) (node (lf 130853629116558) (lf 5829873772398985314328) (lf 130853629116558) (lf 130853629116558)) (node (lf 5839167513) (lf 117661167353942) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 891787497708011528) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 1035935127148740636) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 8486511163792654336024) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 1144024269400817728) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104127525053) (lf 8560136003903971360780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52231030431771) (lf 123156846174304) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 9297996768450533867548) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 98415820488718) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260681) (lf 8707754993589701623822) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335429) (lf 3260753) (lf 936857579513495594) (lf 1335429)) (node (lf 2751782921) (lf 138551888470140) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 9371783751342576058408) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 1153049059969204328) (lf 16040911023) (lf 16040911023))) (node (node (lf 147335430619140) (lf 702645109250031640) (lf 8707854103567829532742) (lf 147335430619140)) (node (lf 1466531) (lf 6420178589958019465240) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 6862999539014284247086) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 8560181037701221892104) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 963857191004717086) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 8486213928416270598172) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 1144037464077221984) (lf 1843297) (lf 1843297)) (node (lf 141304358756543) (lf 8117504218126684389388) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8191210140077751713934) (lf 954870335063883822) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575997) (lf 8265096193911231774748) (lf 8657575997) (lf 8657575997)) (node (lf 9076843046387410583718) (lf 98417296883748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 7674584209669826576410) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 122058407919676) (lf 2483101701)) (node (lf 1044928033423917192) (lf 1026938375871692886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107603027) (lf 9371900844932887904296) (lf 6107603027) (lf 6107603027)) (node (lf 130857723298000) (lf 8781280757807751200776) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 11745353871) (lf 1008913529116033048) (lf 8707863116264642429008) (lf 11745353871)) (node (lf 1564857) (lf 1116987275789402136) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 900822192135553076) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 9445777875628221857800) (lf 16980599003) (lf 16980599003))) (node (node (lf 6862900449933387776138) (lf 837761894164414504) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187741) (lf 837764099160358940) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101305041) (lf 9150621013826612281444) (lf 15101305041) (lf 15101305041)) (node (lf 70926889590881) (lf 7674539167076483022862) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1843393) (lf 963877534721294388) (lf 1843393) (lf 1843393)) (node (lf 12027736550504854511682) (lf 9298275991627431346204) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241449) (lf 12617932860) (lf 15638241449) (lf 15638241449)) (node (lf 3326245) (lf 130852219371546) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 127556637229126) (lf 4764917767)) (node (lf 1433647) (lf 1117018061242564708) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1144009974407479342) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 6936669400828223897608) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 8486340027006813945880) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 7896071256936496496698) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419772) (lf 8559982881516640485388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478164998020038606860) (lf 1116999921246863400) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139100905906333) (lf 6862999529118679597084) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604255219359170596) (lf 1062947927477813256) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 17249050849) (lf 990869989521440782) (lf 17249050849) (lf 17249050849))) (node (node (lf 99517145063587) (lf 1026922978950807610) (lf 99517145063587) (lf 99517145063587)) (node (lf 127556839325832) (lf 9371954882630858309662) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846266603) (lf 16577593424) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 891802890870800420) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3522881) (lf 8191345250811324891172) (lf 548869)) (node (lf 6912548903) (lf 1144019867797536832) (lf 6912548903) (lf 6912548903)) (node (lf 15906513101) (lf 6862999535715749363752) (lf 15906513101) (lf 15906513101)) (node (lf 9298226494919463764140) (lf 1044949474772582480) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13490266249) (lf 3383707) (lf 130857453863016) (lf 13490266249)) (node (lf 167130062766120) (lf 6641530511643681980440) (lf 167130062766120) (lf 167130062766120)) (node (lf 8120967253) (lf 136352865026168) (lf 8120967253) (lf 8120967253)) (node (lf 16980549813) (lf 7305757404690416893960) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 1135014318951071772) (lf 10671546503) (lf 10671546503)) (node (lf 33539064422427) (lf 8486529178191163850776) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862875) (lf 8486511185782886891584) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513899808129212) (lf 122055186694156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671579287) (lf 126456924831846) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 7896071240443822080028) (lf 17114341567) (lf 17114341567)) (node (lf 108203214755541699262988326) (lf 9530433550) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244301) (lf 8191291195521168441358) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3277145) (lf 1153030364848504874) (lf 1335431)) (node (lf 31338833158153) (lf 1008922874092453972) (lf 31338833158153) (lf 31338833158153)) (node (lf 184724396580942) (lf 9150449844055423057960) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144045712696983726) (lf 1153052358504087662) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11610988677) (lf 878294296514854936) (lf 8707863110767084290118) (lf 11610988677)) (node (lf 93091568025198314593337380) (lf 8264852997332330070040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 900825490267832366) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 8117504215927661133832) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85231410240267290920763402) (lf 1116999920575774750) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738222026781) (lf 6420223628153316507676) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338129) (lf 1117019164847833190) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106334) (lf 8781587004781436207116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302681) (lf 1035935128356700206) (lf 1302681) (lf 1302681)) (node (lf 12953559225) (lf 8486466129995403804700) (lf 12953559225) (lf 12953559225)) (node (lf 66527500755045) (lf 936847139790258212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244315) (lf 936833390257455130) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 140750105870396) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 1144031962425442390) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698602707) (lf 9150593959243499175976) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 639585916695986184) (lf 958563) (lf 958563))) (node (node (lf 14026924173) (lf 1116999920173121560) (lf 9445777915210640457808) (lf 14026924173)) (node (lf 1564851) (lf 7084360455804573614104) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 9150422829054728552500) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 7674485122781442850828) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618172539877081226) (lf 878307491728326696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021045) (lf 1008900885000749084) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181492323) (lf 806234502379896840) (lf 7181492323) (lf 7181492323)) (node (lf 14167680482238421270592) (lf 9445426598155821203470) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 2886000675) (lf 1026927929504596020) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 9150341752166807830558) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016041) (lf 891816088298897468) (lf 16712016041) (lf 16712016041)) (node (lf 3244331) (lf 8191246166121964421146) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3539315) (lf 120960238452816) (lf 13355786375)) (node (lf 7449468971) (lf 1144039659006836836) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1008905284121002036) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8117261021547782684680) (lf 1728691) (lf 1728691))) (node (node (lf 3557007385) (lf 109961632899100) (lf 3557007385) (lf 3557007385)) (node (lf 8120705081) (lf 963880281621315608) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811278492) (lf 1135017069743407162) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 7674584201973245181964) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121506572230797) (lf 1144021519011135528) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 8264952078723155656732) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 806234502648332300) (lf 130307497681061) (lf 130307497681061)) (node (lf 17248821441) (lf 8781496933888400261134) (lf 17248821441) (lf 17248821441))) (node (node (lf 99517413531813) (lf 1135009370007896122) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 810742502201393192) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 14899634270) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 103365099356196) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 13288128554) (lf 548871)) (node (lf 11342766215) (lf 123158725681248) (lf 11342766215) (lf 11342766215)) (node (lf 1062970472298815628) (lf 9150395800859894513704) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826438291503) (lf 1071971072536854608) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122891) (lf 3539327) (lf 140753461313646) (lf 122891)) (node (lf 20401618984) (lf 7895909108658213191704) (lf 20401618984) (lf 20401618984)) (node (lf 1549304248956272724) (lf 1117009267364134996) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9298276040562678857908) (lf 122054918258696) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 783713205909569566) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9298194924635115274264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 9298276011418640646208) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726687) (lf 140746884644876) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10671546511) (lf 139651064365182) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 9371810766343270563868) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 1062947927880466446) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162383) (lf 8707854072781503954958) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3342685) (lf 1062963868517138474) (lf 1597579)) (node (lf 89464347826474012186542088) (lf 1035944475614822484) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 184724396580942) (lf 1035937876733116456) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248936169) (lf 6936606350433440595976) (lf 17248936169) (lf 17248936169))) (node (node (lf 1171471) (lf 878300893584719896) (lf 8781713137456840015942) (lf 1171471)) (node (lf 846777897163571364) (lf 9297870665461944008728) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569883) (lf 1117002670428586030) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 8781587002582412951560) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590957989897410068490) (lf 1144021518340046878) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570860061) (lf 900812294920142876) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 8265105231896812109908) (lf 8657838173) (lf 8657838173)) (node (lf 9408965512754617893054) (lf 8781641047976964751372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286297) (lf 1135014320159031342) (lf 1286297) (lf 1286297)) (node (lf 1597507) (lf 9150593952646429409308) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 1153019921904435236) (lf 15638257893) (lf 15638257893)) (node (lf 3490077) (lf 8117414153830718210074) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3244397) (lf 8560181066288524214332) (lf 1105927)) (node (lf 130304812884133) (lf 1117015862219309152) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 9150620980841263448104) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 7674485120582419595272) (lf 2056437) (lf 2056437))) (node (node (lf 1155209) (lf 711654512359882780) (lf 9445777921807710224476) (lf 1155209)) (node (lf 1564823) (lf 8486313005409049673752) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 8265006135112823734324) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 8707502790911056789516) (lf 2072701) (lf 2072701))) (node (node (lf 6241361947) (lf 954870334661230632) (lf 6241361947) (lf 6241361947)) (node (lf 106115557138589) (lf 6641611578635998052380) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 12013600776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 7305649321597894688782) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15235063971) (lf 1135014320561684532) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 8264952079822667284510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 1071960077420576828) (lf 1925227) (lf 1925227)) (node (lf 3178801) (lf 8117504225823265783834) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 130855843250256) (lf 13355901063)) (node (lf 7449468943) (lf 1135033563021803622) (lf 7449468943) (lf 7449468943)) (node (lf 122609976533143) (lf 1008908582655885370) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 8781343808202534502408) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836931263069306884) (lf 963856091493089308) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12953526453) (lf 7896161310237346398232) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 9298167921729048674362) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224719069) (lf 936825693676060684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832607389) (lf 107214464712756) (lf 14832607389) (lf 14832607389)) (node (lf 4362592303) (lf 9297969746852769595420) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079461) (lf 12013633548) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 122055320911886) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499013) (lf 109964250579008) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328519692063621130) (lf 1008900885806055464) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 200119438647396) (lf 16577790056) (lf 200119438647396) (lf 200119438647396)) (node (lf 3522871) (lf 122056797306916) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 15570108458) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 126457260564582) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 900822191330246696) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538449985582) (lf 1044957171353976926) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1171595) (lf 107215269134347) (lf 8707800060372300988486) (lf 1171595)) (node (lf 417827) (lf 9150287705672744402968) (lf 417827) (lf 417827)) (node (lf 6376104027) (lf 1135030262943416416) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 140746616209416) (lf 974935) (lf 974935))) (node (node (lf 466969) (lf 864777999202385950) (lf 466969) (lf 466969)) (node (lf 138001394393243) (lf 6862900449926877265948) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008928926708973726) (lf 1117010368754810966) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 115457138711704186634616894) (lf 8560181039900245147660) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966841503) (lf 878304193596047406) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1117002669220626460) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 12013748250) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293455) (lf 9445804900524521013262) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1153043558988234794) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 1144030866671910996) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101206729) (lf 7896161319033439420456) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 8117197971152999383048) (lf 15906709713) (lf 15906709713))) (node (node (lf 9961448981879698046982) (lf 109964250251288) (lf 8707854109065387671632) (lf 9961448981879698046982)) (node (lf 1098981675319574692) (lf 8486258962213521129496) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725987057755) (lf 9150593962542034059310) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523833435) (lf 9445723832432693313544) (lf 8523833435) (lf 8523833435))) (node (node (lf 120409073885339) (lf 810740295393411083) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570810909) (lf 9150341751067296202780) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 9150621011627589025888) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841345) (lf 9445777877827245113356) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1843357) (lf 878304193998700596) (lf 1843357) (lf 1843357)) (node (lf 1630403) (lf 9150611967044938924060) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 127555362160682) (lf 15638257833) (lf 15638257833)) (node (lf 3457315) (lf 120956614574106) (lf 3457315) (lf 3457315)))) (node (node (node (lf 4764803079) (lf 3162479) (lf 8560280145480326545468) (lf 4764803079)) (node (lf 129754989961380) (lf 1144037459983581280) (lf 129754989961380) (lf 129754989961380)) (node (lf 134155184283858) (lf 837765199745728558) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056439) (lf 8781289765007005958152) (lf 2056439) (lf 2056439))) (node (node (lf 114358739894408) (lf 107213927710748) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361316282518) (lf 7822257240352062128152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 9298167918430513791028) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 84671790792716) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4093878285) (lf 1026927928699289640) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472861) (lf 8264925057125391384604) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430971941) (lf 936823497270362120) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249067201) (lf 9445471634152094990350) (lf 17249067201) (lf 17249067201))) (node (node (lf 10773132748219717271556) (lf 109964250529850) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035209) (lf 1144024267119116318) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 16577511494) (lf 7315742763) (lf 7315742763)) (node (lf 3309873) (lf 9445669799132769419290) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 129757136912476) (lf 9740061028098481635332)) (node (lf 131403384938639) (lf 1144050654123114616) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 1116998272247857216) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 90169080578056) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080579607) (lf 1026906486276390940) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 8265105198911463276568) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451415) (lf 1026930679088971840) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224522429) (lf 1152998479011069964) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 17044242358287) (lf 107215270019136) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 8264979100320919928860) (lf 4228341791) (lf 4228341791)) (node (lf 1099005867797004452) (lf 1062947927746248716) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3383707) (lf 140747018862606) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855906) (lf 1008913531800387648) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679499) (lf 6862972514117985091624) (lf 1679499) (lf 1679499)) (node (lf 16980484325) (lf 16577839214) (lf 16980484325) (lf 16980484325)) (node (lf 3506491) (lf 140748495257636) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 8191291207615796346916) (lf 90117)) (node (lf 1368103) (lf 1116999922857476160) (lf 1368103) (lf 1368103)) (node (lf 1925259) (lf 9150368779262130241576) (lf 1925259) (lf 1925259)) (node (lf 15906480301) (lf 1071965570952183878) (lf 15906480301) (lf 15906480301))) (node (node (lf 11342520455) (lf 3473789) (lf 130856782774366) (lf 11342520455)) (node (lf 130854635823246) (lf 6198808653873847435288) (lf 130854635823246) (lf 130854635823246)) (node (lf 8120967255) (lf 123158725492832) (lf 8120967255) (lf 8120967255)) (node (lf 16712114357) (lf 936823494652805128) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 1116978478823964700) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 9150593950447406153752) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 9298113881832055013440) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 108861046964236) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551816850382935736334) (lf 123158389948512) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575611) (lf 9371783744745506291740) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 846775145766289422) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326217) (lf 8781541969884674048014) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3293521) (lf 990900775847247914) (lf 1597573)) (node (lf 3825541157) (lf 139651399639166) (lf 3825541157) (lf 3825541157)) (node (lf 6375989263) (lf 900825489865179176) (lf 6375989263) (lf 6375989263)) (node (lf 17114718383) (lf 1071986465699643500) (lf 17114718383) (lf 17114718383))) (node (node (lf 147336437276682) (lf 878287699444989976) (lf 8781641079862801956934) (lf 147336437276682)) (node (lf 1466515) (lf 6641539518842936737816) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 8486313017503677579310) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 8707754990291166740488) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 1008893187278503966) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 9150296715071022415900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338141) (lf 1035953272043389028) (lf 6510338141) (lf 6510338141)) (node (lf 140204578824415) (lf 8191291194421656813580) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1302685) (lf 1008913530592428078) (lf 1302685) (lf 1302685)) (node (lf 11806492703664705601592) (lf 9150539909450900865052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 11006271524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 8707601877799440515098) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3359079) (lf 127555966140476) (lf 106501)) (node (lf 1044936279962468488) (lf 1035945575126450262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430150867) (lf 8265105207707556298792) (lf 14430150867) (lf 14430150867)) (node (lf 140753462198480) (lf 9445363544462503018504) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 783713206178758790) (lf 1026904287253135384) (lf 8781650092559614853200) (lf 783713206178758790)) (node (lf 1515687) (lf 6862972505321892069400) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 7822257255745224917044) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 5682236762817187397644) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043492070650799079562) (lf 878304193193394216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472891) (lf 864785696924631068) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821469) (lf 98417297514532) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590849) (lf 8117261024846317568014) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008911880251736216) (lf 1008905281906409524) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12027664488512300269574) (lf 9372062967922403770396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899593) (lf 12617441340) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522857) (lf 140747824168986) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 129755660517446) (lf 9597689991)) (node (lf 3154468903) (lf 1117018065000661092) (lf 3154468903) (lf 3154468903)) (node (lf 6376054855) (lf 837768498280611892) (lf 6376054855) (lf 6376054855)) (node (lf 2056371) (lf 84671522357256) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 837755301926486044) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 9150422813661565763608) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344076) (lf 8265006138411358617658) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658288700) (lf 8707556834106585333772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361549) (lf 1134999473395925003) (lf 10537361549) (lf 10537361549)) (node (lf 7084401006900703232156) (lf 7084360458003596869660) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418583777316) (lf 1071955126732570632) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 17249050817) (lf 103363622961166) (lf 17249050817) (lf 17249050817))) (node (node (lf 125905424130211) (lf 1026927929907249210) (lf 125905424130211) (lf 125905424130211)) (node (lf 1044949476249747592) (lf 9150620975343705309214) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943843) (lf 14765416540) (lf 16040943843) (lf 16040943843)) (node (lf 3473717) (lf 999889283538305060) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 8707854084876131860516) (lf 90119)) (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 15906611405) (lf 7084360464600666636328) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1062963868517138483) (lf 1957999) (lf 1957999))) (node (node (lf 110512261243017) (lf 3408255) (lf 140753058660456) (lf 110512261243017)) (node (lf 167130062766120) (lf 6862891440528599253016) (lf 167130062766120) (lf 167130062766120)) (node (lf 6510256153) (lf 138551888281724) (lf 6510256153) (lf 6510256153)) (node (lf 16443547861) (lf 108860778528776) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 1144000076588236828) (lf 14429708439) (lf 14429708439)) (node (lf 34638576050203) (lf 9150611964845915668504) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 9150593972437638709312) (lf 140202833862871) (lf 140202833862871)) (node (lf 9335178535360133824700) (lf 127552744914956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671579279) (lf 136352529481848) (lf 10671579279) (lf 10671579279)) (node (lf 12819325103) (lf 8265006121918684200988) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118569510) (lf 891811142040076302) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260685) (lf 8707800029585975410702) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3342681) (lf 990906273405468714) (lf 1597575)) (node (lf 57727112224777) (lf 1008922877850550356) (lf 57727112224777) (lf 57727112224777)) (node (lf 184724396580942) (lf 9298023796645367906344) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040960233) (lf 5239505895649074839560) (lf 16040960233) (lf 16040960233))) (node (node (lf 11611119757) (lf 107213927677976) (lf 9445732873716808532038) (lf 11611119757)) (node (lf 103916265447589) (lf 8412426949922274918424) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 1008916279371497518) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 8191291192222633558024) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590831888008332066826) (lf 1134993976845107230) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311931) (lf 6641584557038233780252) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838175) (lf 1144040762612105318) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106302) (lf 9445669791436188024844) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15100797081) (lf 1116988374428614702) (lf 15100797081) (lf 15100797081)) (node (lf 17248559293) (lf 9150548916650155622428) (lf 17248559293) (lf 17248559293)) (node (lf 57731273498665) (lf 990890335318802468) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277083) (lf 990876586591207450) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3539303) (lf 7674737350748855124028) (lf 11074084997)) (node (lf 10994736881380318601226) (lf 1026943869671735392) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14430134419) (lf 9298167911833444024360) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 6936615357632695353352) (lf 1007715) (lf 1007715))) (node (node (lf 1171593) (lf 1134990678310223896) (lf 8781713142954398154832) (lf 1171593)) (node (lf 1466535) (lf 7896017195049270280216) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 9297996781644673400884) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 8117206980551277395980) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 109962438205480) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 1026915283510263836) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913024035) (lf 98415417835528) (lf 6913024035) (lf 6913024035)) (node (lf 14167680481138641207360) (lf 738668407033200654) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 6644129827) (lf 1035935128759353396) (lf 6644129827) (lf 6644129827)) (node (lf 127008023044231) (lf 9297915704756752678942) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638012073) (lf 990895284127760444) (lf 15638012073) (lf 15638012073)) (node (lf 3309867) (lf 8707755000186771390490) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 122059750096976) (lf 10134610055)) (node (lf 3154436111) (lf 1144039662764933220) (lf 3154436111) (lf 3154436111)) (node (lf 122609976631495) (lf 1135006073687605300) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 8191047997842755108872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704491033) (lf 109964250284060) (lf 5704491033) (lf 5704491033)) (node (lf 3825541145) (lf 1008916277895102488) (lf 3825541145) (lf 3825541145)) (node (lf 9298154428528259072156) (lf 1144024268998164538) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 8117306059743079727116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730843) (lf 95669055479854) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 8412526031313100505116) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081112293) (lf 98415686270988) (lf 134706081112293) (lf 134706081112293)) (node (lf 9482770506747171569856) (lf 108861181181966) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 95119098552453) (lf 1135014320964337722) (lf 95119098552453) (lf 95119098552453)) (node (lf 876623) (lf 837764099965665320) (lf 876623) (lf 876623)) (node (lf 68726792478821) (lf 14899142750) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424567) (lf 108862657576996) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 13959299114) (lf 286739)) (node (lf 15503532199) (lf 125357748478052) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 9297969753449839362088) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538450182222) (lf 1153035865829670992) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 221195) (lf 3277185) (lf 8117504250012521594950) (lf 221195)) (node (lf 1466419) (lf 8264843990133075312664) (lf 1466419) (lf 1466419)) (node (lf 1549291054145634328) (lf 1026943871886327904) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 991351) (lf 127552476479496) (lf 991351) (lf 991351))) (node (node (lf 204823) (lf 878297595452440606) (lf 204823) (lf 204823)) (node (lf 94905178115550791936065562) (lf 9298275989428408090648) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245099679) (lf 9372081002112122585152) (lf 122610245099679) (lf 122610245099679)) (node (lf 69827243663455) (lf 7674737324360576057356) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 14966579351) (lf 810743599766863918) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 1008916278163537948) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 1071955127135223822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211535) (lf 9445723835731228196878) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3162463) (lf 1153035862406725674) (lf 1335443)) (node (lf 92919941079177) (lf 1117009268907638868) (lf 92919941079177) (lf 92919941079177)) (node (lf 22549364817) (lf 1117002670025932840) (lf 22549364817) (lf 22549364817)) (node (lf 16040927441) (lf 76974940848136) (lf 16040927441) (lf 16040927441))) (node (node (lf 25840603750407) (lf 837753102903230488) (lf 9445795924111591833670) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 6641584554839210524696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 1144024268192858158) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 9445669789237164769288) (lf 2056315) (lf 2056315))) (node (node (lf 102815008792731) (lf 94569275416616) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977629) (lf 8264898035527627112476) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 9150548947436481200212) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105473) (lf 9445723834631716569100) (lf 2105473) (lf 2105473))) (node (node (lf 12953297049) (lf 1144009972192886830) (lf 12953297049) (lf 12953297049)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 128108608659625) (lf 1466410) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359007) (lf 8560136011600552755226) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3260781) (lf 8707755018878469062716) (lf 1006706695)) (node (lf 130303739076749) (lf 1117015865977405536) (lf 130303739076749) (lf 130303739076749)) (node (lf 761941) (lf 9298275998224501112872) (lf 761941) (lf 761941)) (node (lf 2007267) (lf 8190993954647226564616) (lf 2007267) (lf 2007267))) (node (node (lf 14026907785) (lf 756690508633669660) (lf 14026907785) (lf 14026907785)) (node (lf 2023615) (lf 9297969744653746339864) (lf 2023615) (lf 2023615)) (node (lf 139103322218715) (lf 1135017069340753972) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889607277) (lf 8781289767206029213708) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 33537051025421) (lf 963877533915988008) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472885) (lf 6862972507520915324956) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 16577003528) (lf 1876069) (lf 1876069)) (node (lf 17249067257) (lf 7674584203072756809742) (lf 17249067257) (lf 17249067257))) (node (node (lf 1351717) (lf 1144021519816441908) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 8412526032412612132894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 13288128563) (lf 7449976939) (lf 7449976939)) (node (lf 3211569) (lf 8191291202118238208026) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 140751448047696) (lf 13356032135)) (node (lf 25841409253391) (lf 1144040762276560998) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951430) (lf 1135009372222488634) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 9445426594857286320136) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981046451145162756) (lf 963877533110681628) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12416622761) (lf 8265096191712208519192) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 9150611983537613340730) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719037) (lf 990868890009813004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730829) (lf 102266125246522) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592287) (lf 7084387479601361141788) (lf 4362592287) (lf 4362592287)) (node (lf 1099008067021611234) (lf 16577036300) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260675) (lf 127552879132686) (lf 3260675) (lf 3260675))) (node (node (lf 125906229502117) (lf 954870336271843392) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679555) (lf 1026915284315570216) (lf 1679555) (lf 1679555)) (node (lf 16980484331) (lf 15839158380) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 127554355527716) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 15838576682) (lf 1106053)) (node (lf 8486285992611741450374) (lf 136352864755832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 8264979106917989695528) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 1071978769118249054) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269899) (lf 123158389325835) (lf 9445669823322025230406) (lf 1269899)) (node (lf 417811) (lf 9297861658262689251352) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 1135043457082949752) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 7674737322161552801800) (lf 2040055) (lf 2040055))) (node (node (lf 10268893321) (lf 878307491057238046) (lf 10268893321) (lf 10268893321)) (node (lf 855787295844221082) (lf 7895918118056491204636) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621479582) (lf 1144031966519083094) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304358985967) (lf 8707754992490189996044) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122606218076303) (lf 864786795295408174) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592317) (lf 1135017067730141212) (lf 4362592317) (lf 4362592317)) (node (lf 131407143297191) (lf 16577151002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326223) (lf 738675004102967322) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3375461) (lf 108864268189756) (lf 1089541)) (node (lf 128104447385737) (lf 1008923973604081750) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712329) (lf 8265096200508301541416) (lf 1712329) (lf 1712329)) (node (lf 17248919761) (lf 8190984947447971807240) (lf 17248919761) (lf 17248919761))) (node (node (lf 9961593097067773902854) (lf 954870333587488792) (lf 8781641085360360095824) (lf 9961593097067773902854)) (node (lf 516135) (lf 9150341748868272947224) (lf 516135) (lf 516135)) (node (lf 53332555816989) (lf 9298167915131978907694) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523833403) (lf 8560289124092278980616) (lf 8523833403) (lf 8523833403))) (node (node (lf 120407194820755) (lf 810740296400142376) (lf 120407194820755) (lf 120407194820755)) (node (lf 11658900736126696718364) (lf 9297915703657241051164) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15101321437) (lf 9298276029010826690656) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 6051225688587089690638) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15101075613) (lf 878307492533633076) (lf 15101075613) (lf 15101075613)) (node (lf 1728707) (lf 9298185919634883772444) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 129754385449002) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 122056126218266) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3211631) (lf 114362497499206) (lf 1543626759)) (node (lf 129753983254668) (lf 1144037463741677664) (lf 129753983254668) (lf 129753983254668)) (node (lf 16376307922) (lf 109962841129006) (lf 16376307922) (lf 16376307922)) (node (lf 2023635) (lf 9445372551661757775880) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 783712106397941788) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 7896044216647034552344) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 9150620987438333214772) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889361469) (lf 7305604284502109274124) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6241361933) (lf 1035935127954047016) (lf 6241361933) (lf 6241361933)) (node (lf 103915996946589) (lf 8486285986010308657180) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604257418583777378) (lf 990890333439754248) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 17249050873) (lf 9529802766) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348921001831055364) (lf 954870335869190202) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127557309112518) (lf 8486511167091189219358) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449960491) (lf 13959299123) (lf 7449960491) (lf 7449960491)) (node (lf 3326257) (lf 8560280126788628873242) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1188963496369373188) (lf 3219847) (lf 130856648556636) (lf 1188963496369373188)) (node (lf 131404458745999) (lf 1144050657881211000) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798001593970114710) (lf 1135012670757371968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 7674584199774221926408) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838675991) (lf 1026927927893983260) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 9150548914451132366872) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 1035937878343729216) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527069) (lf 103363488743436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52228882915351) (lf 13423181963) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 8412553052910864777244) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 1071955127001006092) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178761) (lf 7674737325460087685134) (lf 3178761) (lf 3178761))) (node (node (lf 8412490009117514285188) (lf 1026926277485690944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 7084333443002902364200) (lf 1794243) (lf 1794243)) (node (lf 15906676941) (lf 17181335680) (lf 15906676941) (lf 15906676941)) (node (lf 3522875) (lf 8117459195324550135844) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 8707800041680603316260) (lf 155653)) (node (lf 2751782947) (lf 1135012668542779456) (lf 2751782947) (lf 2751782947)) (node (lf 1053962173263921290) (lf 9297942731852075089960) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 139104127590573) (lf 990906279244038224) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11342651529) (lf 3539325) (lf 140752387571806) (lf 11342651529)) (node (lf 1071961176664227982) (lf 774704908015468568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272537) (lf 125357748748388) (lf 6510272537) (lf 6510272537)) (node (lf 16980549861) (lf 999873890375516168) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 1116999920441557020) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 9298167903037351002136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424395685918) (lf 9298122889031309770816) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513900345131196) (lf 114358605185036) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960982613777399830) (lf 125355869429860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 900825489059872796) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 9529876494) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178765) (lf 9445624756539425865742) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3342673) (lf 999907975236206634) (lf 1138823)) (node (lf 2751766537) (lf 139651400097918) (lf 2751766537) (lf 2751766537)) (node (lf 7449731087) (lf 7822284270745919422504) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485231) (lf 1112519965682810988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1206980094170578948) (lf 711652313336627224) (lf 9445723866517553774662) (lf 1206980094170578948)) (node (lf 1482805) (lf 6862900447727854010392) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 8264979110216524578862) (lf 14832853203) (lf 14832853203)) (node (lf 8658034793) (lf 8781541966586139164680) (lf 8658034793) (lf 8658034793))) (node (node (lf 50031738724379) (lf 1008913529518686238) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 9297870667660967264284) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 1117018065336205412) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824383) (lf 8560226075896518934540) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12953313437) (lf 1026916381881040942) (lf 12953313437) (lf 12953313437)) (node (lf 12953575613) (lf 8265105201110486532124) (lf 12953575613) (lf 12953575613)) (node (lf 9076870067985174806694) (lf 12013830180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 10335109146) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 129754989428796) (lf 2483134469)) (node (lf 1044936279962452104) (lf 1117010368419266646) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14698586323) (lf 9150548923247225389096) (lf 14698586323) (lf 14698586323)) (node (lf 140753462165712) (lf 5682236760618164142088) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9597722761) (lf 1026927927625547800) (lf 9445732879214366670928) (lf 9597722761)) (node (lf 1515671) (lf 9297942723055982067736) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 8264979113515059462196) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 78074720927756) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043618172539944263818) (lf 864783491727163403) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399665325) (lf 109962706780188) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564942032) (lf 806221308240166920) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889394241) (lf 8707556835206096961550) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1335331) (lf 1008913530995081268) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 9372080982320913285148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 16577429564) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 7674737332057157451802) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3359091) (lf 130855172161606) (lf 10134560903)) (node (lf 4228243499) (lf 1135032459752079460) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 864790096044884020) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 7305604282303086018568) (lf 1859795) (lf 1859795))) (node (node (lf 945853788618670227) (lf 864776899690758172) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362543145) (lf 9297996766251510611992) (lf 4362543145) (lf 4362543145)) (node (lf 8265136760400524181660) (lf 1008916280176803898) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852565098911132447113276) (lf 9445426597056309575692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684861595) (lf 1134999473396146216) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697964) (lf 900818891990007836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307766132963) (lf 1153019920025387016) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249018081) (lf 7305757407988951777294) (lf 17249018081) (lf 17249018081))) (node (node (lf 99517413499043) (lf 1035935129162006586) (lf 99517413499043) (lf 99517413499043)) (node (lf 127557309112456) (lf 9298194927933650157598) (lf 127557309112456) (lf 127557309112456)) (node (lf 16846282987) (lf 16577691740) (lf 16846282987) (lf 16846282987)) (node (lf 3522869) (lf 1062939679261016100) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 12616957994) (lf 155655)) (node (lf 11342766243) (lf 116561655914580) (lf 11342766243) (lf 11342766243)) (node (lf 14832738445) (lf 8264952085320225423400) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324327) (lf 1062963873282097232) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 130857722298476) (lf 7379454317793297612932)) (node (lf 20401471528) (lf 7084252369413516525592) (lf 20401471528) (lf 20401471528)) (node (lf 8120868889) (lf 139651399909502) (lf 8120868889) (lf 8120868889)) (node (lf 16443547829) (lf 114358336749576) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642887) (lf 1144021518205829148) (lf 14429642887) (lf 14429642887)) (node (lf 67623924883483) (lf 9298185917435860516888) (lf 67623924883483) (lf 67623924883483)) (node (lf 123710025162911) (lf 9298167925027583557696) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872510601273245884) (lf 129751768203276) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12819095707) (lf 138550008963196) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 9150449837458353291292) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 936847138313863182) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293453) (lf 8781587005880947834894) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3195229) (lf 999913472794427434) (lf 1204363)) (node (lf 3825541129) (lf 1026937272601968724) (lf 3825541129) (lf 3825541129)) (node (lf 22549241934) (lf 9371810772940340330536) (lf 22549241934) (lf 22549241934)) (node (lf 17248936173) (lf 5682227753418909384712) (lf 17248936173) (lf 17248936173))) (node (node (lf 13758734477) (lf 878297595049787416) (lf 8707908146763358076998) (lf 13758734477)) (node (lf 134702591025317) (lf 8486213926217247342616) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 1026930677881012270) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 8560226073697495678984) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957989897477251082) (lf 1135014319085289502) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064504349) (lf 6862945485923151052828) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 1144050658216755320) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099733975230) (lf 8560280119092047478796) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1581215) (lf 1116999921649516590) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 8412724189696705167388) (lf 17248559289) (lf 17248559289)) (node (lf 66527500754985) (lf 1062947929356861476) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293467) (lf 103364428267546) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 8117459208518689669180) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 1026943873429831776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569875) (lf 9371954888128416448552) (lf 14698569875) (lf 14698569875)) (node (lf 1007667) (lf 78074452492296) (lf 1007667) (lf 1007667))) (node (node (lf 14026924169) (lf 1135014318682636312) (lf 9445795929609149972560) (lf 14026924169)) (node (lf 1466519) (lf 8264952076524132401176) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 7822284277342989189172) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 8190993956846249820172) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378253) (lf 109964250382376) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021037) (lf 1116987276057837596) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504023779) (lf 846775145363636232) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002361) (lf 6936714440123032567822) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 87650737709102135901454371) (lf 1116991672963498036) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 963880284776317062) (lf 6862999530218191224862) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835670185) (lf 1112510066856788028) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326251) (lf 8781541976481743814682) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 127557308317776) (lf 11208351879)) (node (lf 7449468967) (lf 1117019164512288870) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631447) (lf 864793394579767354) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 8559982879317617229832) (lf 2007157) (lf 2007157))) (node (node (lf 5704687641) (lf 954848892238331932) (lf 5704687641) (lf 5704687641)) (node (lf 8120639529) (lf 1117002668952191000) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976408625308) (lf 8412724206189379584058) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180221) (lf 9395585036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684861581) (lf 107214062059566) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808193998979228) (lf 8486313007608072929308) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132901) (lf 135799081615372) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162371) (lf 114358739402766) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063557) (lf 1144021520219095098) (lf 99517145063557) (lf 99517145063557)) (node (lf 647179) (lf 864785697729937448) (lf 647179) (lf 647179)) (node (lf 200118431989860) (lf 16577708126) (lf 200118431989860) (lf 200118431989860)) (node (lf 3473719) (lf 114360215797796) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 14764703786) (lf 548883)) (node (lf 15503515811) (lf 125357748936804) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 9371756729744811786280) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182190) (lf 1044956071842349148) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 352267) (lf 3309953) (lf 8191291226307494019142) (lf 352267)) (node (lf 434227) (lf 8412417942723020161048) (lf 434227) (lf 434227)) (node (lf 1549304248285167640) (lf 1035951071141085280) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1040503) (lf 129751499767816) (lf 1040503) (lf 1040503))) (node (node (lf 3825410057) (lf 810734803673841694) (lf 3825410057) (lf 3825410057)) (node (lf 105016045559963) (lf 6420178592157042720796) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 1144030867007455316) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747998) (lf 8117459182130410602508) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12819095695) (lf 878300895061114926) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 1026930676673052700) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 1153019920428040206) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 8781650056275731136526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3277151) (lf 1062970465587003434) (lf 1597587)) (node (lf 128104447402149) (lf 1135023663659057236) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712333) (lf 1135017068535447592) (lf 1712333) (lf 1712333)) (node (lf 17248936145) (lf 7305541231908302716936) (lf 17248936145) (lf 17248936145))) (node (node (lf 43432789794823) (lf 878304192119652376) (lf 8191345275000580702288) (lf 43432789794823)) (node (lf 1098981675520925874) (lf 6862945483724127797272) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675162) (lf 8265096203806836424750) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 8191345235418162102280) (lf 8523849851) (lf 8523849851))) (node (node (lf 102814874558611) (lf 107213927809064) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723839311925) (lf 8412471988117571960860) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 9150593983432754987092) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841401) (lf 8707863078881247084556) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15100780697) (lf 1144021519413788718) (lf 15100780697) (lf 15100780697)) (node (lf 680003) (lf 9371954881531346681884) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 2023466) (lf 16712016103) (lf 16712016103)) (node (lf 3440927) (lf 108861986488346) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3309933) (lf 8781541995173441486908) (lf 1543577607)) (node (lf 130304812884109) (lf 1135030260728823904) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283858) (lf 9372062974519473537064) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 8559928836122088685576) (lf 2007251) (lf 2007251))) (node (node (lf 1712269) (lf 878294296783290396) (lf 1712269) (lf 1712269)) (node (lf 1368215) (lf 7084387477402337886232) (lf 1368215) (lf 1368215)) (node (lf 123709890977949) (lf 1144024268595511348) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558125) (lf 9445372553860781031436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129237069837) (lf 1008913530189774888) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557073053) (lf 900815593455075356) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430972003) (lf 936823494652878856) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358969537) (lf 8117306060842591354894) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 55528894308389) (lf 864793392365174842) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614601) (lf 9150395795362336374814) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742819) (lf 13289021510) (lf 7315742819) (lf 7315742819)) (node (lf 3244337) (lf 8707800036183045177370) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 122060555403356) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 1135043454868357240) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951382) (lf 109964049088576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 738665108498317320) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981059645553131524) (lf 1008892087766876188) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12416622745) (lf 9150539907251877609496) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 9150620990736868098106) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 1062926485121482764) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282651873420) (lf 107214867365946) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 900822190524940316) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229092) (lf 936847138179645452) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 129751902421006) (lf 3318163) (lf 3318163))) (node (node (lf 125906229436549) (lf 963877535526600768) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794253) (lf 1144008874627416104) (lf 1794253) (lf 1794253)) (node (lf 15906726061) (lf 15973376110) (lf 15906726061) (lf 15906726061)) (node (lf 3391803) (lf 129753378816036) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 15972810794) (lf 1138821)) (node (lf 1384489) (lf 136352865214584) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 9150422822457658785832) (lf 7449731143) (lf 7449731143)) (node (lf 17114718443) (lf 1062977067421630568) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 125357412614155) (lf 8191345269503022563398) (lf 1155085)) (node (lf 1482931) (lf 9371648634557661675544) (lf 1482931) (lf 1482931)) (node (lf 6376087635) (lf 1144050656337707128) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 8117459179931387346952) (lf 2089207) (lf 2089207))) (node (node (lf 12416393353) (lf 109964250300446) (lf 12416393353) (lf 12416393353)) (node (lf 1126004373065261234) (lf 8264852999531353325596) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144037465621446814) (lf 1117015866312949856) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358985951) (lf 8781541968785162420236) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122606218043535) (lf 878307492130979886) (lf 122606218043535) (lf 122606218043535)) (node (lf 8657575999) (lf 1144024266984898588) (lf 8657575999) (lf 8657575999)) (node (lf 9076870068535266394310) (lf 936847139119169562) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195157) (lf 90170288537626) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3391845) (lf 114361826410556) (lf 872488965)) (node (lf 828755251310133384) (lf 1008923977362178134) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843409) (lf 8486457129393218813992) (lf 1843409) (lf 1843409)) (node (lf 17248886993) (lf 8559919828922833928200) (lf 17248886993) (lf 17248886993))) (node (node (lf 9961593105863866925062) (lf 963877532842246168) (lf 9445723872015111913552) (lf 9961593105863866925062)) (node (lf 93696104730989123072213014) (lf 954857689203769368) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605853) (lf 8486529190285791756334) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114833147) (lf 8707863076682223829000) (lf 17114833147) (lf 17114833147))) (node (node (lf 120409073901723) (lf 878300894658461736) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187765) (lf 783720903631814684) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321425) (lf 9372063005305799114848) (lf 15101321425) (lf 15101321425)) (node (lf 70927023808577) (lf 84671925010446) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1581209) (lf 109964250480692) (lf 1581209) (lf 1581209)) (node (lf 1859779) (lf 9150620974244193681436) (lf 1859779) (lf 1859779)) (node (lf 16712016101) (lf 130853897093162) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 127553684439066) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 120959567364166) (lf 2617368583)) (node (lf 129754989961356) (lf 1035953267949748324) (lf 129754989961356) (lf 129754989961356)) (node (lf 134155184283858) (lf 1035923583350390830) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023603) (lf 6051225685288554807304) (lf 2023603) (lf 2023603))) (node (node (lf 221203) (lf 878297595318222876) (lf 221203) (lf 221203)) (node (lf 4362543157) (lf 8264979098121896673304) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218701) (lf 9298276004821570879540) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727329366109) (lf 7674539165976971395084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241624093) (lf 1116985074618007563) (lf 6241624093) (lf 6241624093)) (node (lf 139100905971885) (lf 9150368772665060474908) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 1044933528968298504) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224751841) (lf 891790796242894862) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274414891845003001860) (lf 1008908580441292858) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362699792520) (lf 9150593953745941037086) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040960235) (lf 13960110160) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 9445723842328297963546) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188972292462395396) (lf 3375485) (lf 140752253354076) (lf 1188972292462395396)) (node (lf 104465350049934) (lf 1144052853146370172) (lf 104465350049934) (lf 104465350049934)) (node (lf 6510272597) (lf 1144019870012129344) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 8191093033839028895752) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080563219) (lf 1035913685531148316) (lf 2080563219) (lf 2080563219)) (node (lf 16711688377) (lf 9298122867041077215256) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 1117002671636545600) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527037) (lf 7305757406889440149516) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 34636696870927) (lf 13423370412) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 8486340029205837201436) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611172) (lf 1153019920293822476) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3211529) (lf 8117459183229922230286) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 1026927930309902400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 8264925063722461151272) (lf 1925315) (lf 1925315)) (node (lf 15906676909) (lf 936857586157355078) (lf 15906676909) (lf 15906676909)) (node (lf 3277117) (lf 8707755005684329529380) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 8781587017975575740452) (lf 286725)) (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 14832771277) (lf 9371729708147047514152) (lf 14832771277) (lf 14832771277)) (node (lf 139104127393965) (lf 999913478498795600) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490135177) (lf 3359103) (lf 129757942218856) (lf 13490135177)) (node (lf 4362461225) (lf 6420169582758764707864) (lf 4362461225) (lf 4362461225)) (node (lf 8120885273) (lf 126457260376166) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 103363220307976) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 1134992877333479452) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9371954879332323426328) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 8412724209487914467392) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345000124) (lf 120955675049996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960982613777367054) (lf 125357413204068) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 7822284264148849655836) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 12013649934) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195149) (lf 8117504219226196017166) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3227993) (lf 1062958370958917674) (lf 1204359)) (node (lf 7046766629) (lf 963886881576763476) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 8265006128515753967656) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1153051258992459884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246853) (lf 878288798956634136) (lf 8560289158177139441734) (lf 10537246853)) (node (lf 4094074917) (lf 7822131139562495524888) (lf 4094074917) (lf 4094074917)) (node (lf 16846135515) (lf 9150422825756193669166) (lf 16846135515) (lf 16846135515)) (node (lf 113643749955258445950943288) (lf 9445624753240890982408) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 32437673615379) (lf 1116979578335592478) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738222026805) (lf 774711505353768988) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 1144039663100477540) (lf 70925010329693) (lf 70925010329693)) (node (lf 140203773386943) (lf 8707800028486463782924) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100797085) (lf 1026927929101942830) (lf 15100797085) (lf 15100797085)) (node (lf 17248559295) (lf 8412679153700431380508) (lf 17248559295) (lf 17248559295)) (node (lf 1908841) (lf 16577232932) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 891797393312661530) (lf 3195163) (lf 3195163)))) (node (node (node (lf 303109) (lf 3424615) (lf 130854501072956) (lf 303109)) (node (lf 10994520702000933650442) (lf 1135024766928781398) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916691) (lf 8486511172588747358248) (lf 14295916691) (lf 14295916691)) (node (lf 140753327947984) (lf 6051171642093026263048) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1171597) (lf 1035935126880305176) (lf 8707908152260916215888) (lf 1171597)) (node (lf 2023609) (lf 6862999526919656341528) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 8486340042399976734772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 7305550241306580729868) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618171440365453450) (lf 864783491928686632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399665309) (lf 954857689472204828) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 806222407751811080) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 8781343811501069385742) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 2885984291) (lf 1026919680415924276) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8264898036627138740254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016073) (lf 891816085010481203) (lf 16712016073) (lf 16712016073)) (node (lf 3195179) (lf 8117459189826991996954) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3391859) (lf 140750776959046) (lf 11208302727)) (node (lf 3154468879) (lf 1135032463510175844) (lf 3154468879) (lf 3154468879)) (node (lf 47834326425623) (lf 109963243782196) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 7674539163777948139528) (lf 1859763) (lf 1859763))) (node (node (lf 3556974611) (lf 878307490923020316) (lf 3556974611) (lf 3556974611)) (node (lf 4362543129) (lf 9298023787849274884120) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344028) (lf 1117002671233892410) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 90169349013516) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14832345243) (lf 1135014319756378152) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401697948) (lf 7896017197248293535772) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108474425509) (lf 806222408020246540) (lf 128108474425509) (lf 128108474425509)) (node (lf 17249018049) (lf 8560136005003482988558) (lf 17249018049) (lf 17249018049))) (node (node (lf 125906229436579) (lf 1116999922454822970) (lf 125906229436579) (lf 125906229436579)) (node (lf 647235) (lf 783720904437121064) (lf 647235) (lf 647235)) (node (lf 1126030764565946594) (lf 14898937907) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3359031) (lf 1071946878649974820) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286727) (lf 3227975) (lf 1044938474622779434) (lf 286727)) (node (lf 11745435815) (lf 117661167542358) (lf 11745435815) (lf 11745435815)) (node (lf 15906480269) (lf 8486313014205142695976) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291535) (lf 1062963869255565392) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 106507) (lf 3473791) (lf 140753327095916) (lf 106507)) (node (lf 20401618990) (lf 900805697581842456) (lf 20401618990) (lf 20401618990)) (node (lf 8120967193) (lf 1008922876307046484) (lf 8120967193) (lf 8120967193)) (node (lf 16443416757) (lf 120955406614536) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 878294296917508126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665770) (lf 9150620972045170425880) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862815) (lf 9371954901322555981888) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 130851279847436) (lf 2089087) (lf 2089087))) (node (node (lf 14966579355) (lf 138551552737404) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 9298023790048298139676) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 1044933529370951694) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326221) (lf 9445669792535699652622) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3277149) (lf 1044949469739221034) (lf 1335435)) (node (lf 7046766601) (lf 1026937276360065108) (lf 7046766601) (lf 7046766601)) (node (lf 184724396580942) (lf 1026930677478359080) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040960209) (lf 630578717441228808) (lf 16040960209) (lf 16040960209))) (node (node (lf 7527046286980775231620) (lf 810731505138958360) (lf 9445777909713082318918) (lf 7527046286980775231620)) (node (lf 134702859460773) (lf 9150296712871999160344) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 1035937877135769646) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 8707800026287440527368) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85232590957988797898440714) (lf 1144001176099864606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 7084306414808068325404) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 1144052857240010876) (lf 6510321745) (lf 6510321745)) (node (lf 9445881518900173848766) (lf 8707854071681992327180) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1843359) (lf 1135002772938129454) (lf 1843359) (lf 1843359)) (node (lf 1153027620231151800) (lf 8486511165991677591580) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500738601) (lf 1071955128611618852) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375389) (lf 7305757414586021543962) (lf 3375389) (lf 3375389)))) (node (node (node (lf 90169349832837) (lf 3195245) (lf 8191246184813662093372) (lf 90169349832837)) (node (lf 103915460010125) (lf 1035951072684589152) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 9298185926231953539112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 7305550239107557474312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1712271) (lf 1144021517937393688) (lf 9445732885811436437596) (lf 1712271)) (node (lf 1564839) (lf 8412526029114077249560) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 7896071253637961613364) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9372081034554964132026) (lf 8559928838321111941132) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4093878299) (lf 954855485616971816) (lf 4093878299) (lf 4093878299)) (node (lf 106115557138605) (lf 1135001674567352348) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 9127223304) (lf 15504007331) (lf 15504007331)) (node (lf 17249067261) (lf 90169483231246) (lf 17249067261) (lf 17249067261))) (node (node (lf 11208532131) (lf 1116999922052169780) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 7896017198347805163550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150634525732254580904) (lf 1044938479656304700) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457327) (lf 9445624763136495632410) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 129756331606096) (lf 13355835527)) (node (lf 4228243471) (lf 1135033559263707238) (lf 4228243471) (lf 4228243471)) (node (lf 118211661586583) (lf 109963646435386) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 8707556831907562078216) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704687645) (lf 954870333855924252) (lf 5704687645) (lf 5704687645)) (node (lf 8120639513) (lf 1144024266716463128) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 8486511182484352008250) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 891789696731267084) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832345229) (lf 98967590363188) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 9150395794262824747036) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644005) (lf 9395658764) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195139) (lf 120955809267726) (lf 3195139) (lf 3195139))) (node (node (lf 125906229469349) (lf 109964048818240) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 109962706878504) (lf 876635) (lf 876635)) (node (lf 200119438647402) (lf 15570722920) (lf 200119438647402) (lf 200119438647402)) (node (lf 3506487) (lf 120957285662756) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 14898937898) (lf 548899)) (node (lf 15503581351) (lf 126457260105830) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 7084387486198430908456) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 1071977669606621276) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155211) (lf 13087637515) (lf 8560226107782356140102) (lf 1155211)) (node (lf 483379) (lf 8486204919017992585240) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 1117015864433901664) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 130851011411976) (lf 974951) (lf 974951))) (node (node (lf 204809) (lf 878300893987373086) (lf 204809) (lf 204809)) (node (lf 138001528627387) (lf 6641539521041959993372) (lf 138001528627387) (lf 138001528627387)) (node (lf 1144037465621479638) (lf 1008923977697722454) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 115457138711704186634747966) (lf 8191246158425383026700) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966579343) (lf 837765197531136046) (lf 14966579343) (lf 14966579343)) (node (lf 9371810785588751483038) (lf 1035937875927810076) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 846775146571595802) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260687) (lf 9445732842930482954254) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1153042459476590634) (lf 1597603)) (node (lf 101716168319113) (lf 1135023667417153620) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101206729) (lf 1144024267790204968) (lf 15101206729) (lf 15101206729)) (node (lf 17248919785) (lf 7674476113383164837896) (lf 17248919785) (lf 17248919785))) (node (node (lf 43433863667727) (lf 878307490654584856) (lf 8560280156475442823248) (lf 43433863667727)) (node (lf 1098979476296319140) (lf 8264898033328603856920) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 8486511175887282241582) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8707854069482969071624) (lf 8389615675) (lf 8389615675))) (node (node (lf 120407060603027) (lf 878297596123529256) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311901) (lf 8486258964412544385052) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025212113) (lf 9150593984532266614870) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841377) (lf 9445732841830971326476) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1581213) (lf 837768496066019380) (lf 1581213) (lf 1581213)) (node (lf 811075) (lf 8486529180390187106332) (lf 811075) (lf 811075)) (node (lf 15638257865) (lf 114361222430762) (lf 15638257865) (lf 15638257865)) (node (lf 3490079) (lf 114359544709146) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 9445624781828193304636) (lf 2617319431)) (node (lf 103365704188044) (lf 1135030264486920288) (lf 103365704188044) (lf 103365704188044)) (node (lf 14765695186) (lf 9372080988917983051816) (lf 14765695186) (lf 14765695186)) (node (lf 2007219) (lf 8707502788712033533960) (lf 2007219) (lf 2007219))) (node (node (lf 1712265) (lf 94568470110236) (lf 1712265) (lf 1712265)) (node (lf 2023591) (lf 900822190256504856) (lf 2023591) (lf 2023591)) (node (lf 121510733455517) (lf 8265096207105371308084) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 6936669403027247153164) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569883) (lf 1026913083346157608) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472877) (lf 7895990175650529263644) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328745951333) (lf 936847137911209992) (lf 64328745951333) (lf 64328745951333)) (node (lf 17249067233) (lf 8191093037137563779086) (lf 17249067233) (lf 17249067233))) (node (node (lf 55528088969221) (lf 878307492936286266) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595147913) (lf 9297969747952281223198) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255283307) (lf 13288529990) (lf 8255283307) (lf 8255283307)) (node (lf 3260721) (lf 8781587012478017601562) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3539321) (lf 127558113624156) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 1135043458626453624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108003719927611542) (lf 1008911881190768704) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566549) (lf 6936714436824497684488) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9298113859841822457880) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 1008916280579457088) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 1071933684510441484) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302559) (lf 105564660129856) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 7822257242551085383708) (lf 4228341807) (lf 4228341807)) (node (lf 1062977070778040484) (lf 1044933529236733964) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3547567) (lf 130851414065166) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 1008911878976176192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925325) (lf 6641611585233067819048) (lf 1925325) (lf 1925325)) (node (lf 139104127639725) (lf 15972884590) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440955) (lf 130852890460196) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 17180917802) (lf 1204357)) (node (lf 2751782949) (lf 138551888011388) (lf 2751782949) (lf 2751782949)) (node (lf 5302181903) (lf 9297996775047603634216) (lf 5302181903) (lf 5302181903)) (node (lf 17114718439) (lf 1071984266676387944) (lf 17114718439) (lf 17114718439))) (node (node (lf 1206980094170578948) (lf 702645114081869848) (lf 8560280150977884684358) (lf 1206980094170578948)) (node (lf 1532083) (lf 6198817661073102192664) (lf 1532083) (lf 1532083)) (node (lf 8255168603) (lf 1144052855360962684) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 8191246156226359771144) (lf 2023655) (lf 2023655))) (node (node (lf 101165338640520) (lf 954870333990141982) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150620029082) (lf 8412426952121298173980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530088606) (lf 1135030264822464608) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358887647) (lf 9445624755439914237964) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365592719) (lf 109964250431534) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575929) (lf 7896161312436369653788) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266394278) (lf 1044933530176258074) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227925) (lf 7305649328194964455450) (lf 3227925) (lf 3227925)))) (node (node (node (lf 73733) (lf 3457381) (lf 120958896275516) (lf 73733)) (node (lf 1044936279962468516) (lf 1026938372113596502) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1728595) (lf 9150539916047970631720) (lf 1728595) (lf 1728595)) (node (lf 140753462198504) (lf 8707493781512778776584) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9961593105864873598986) (lf 1008889888743620632) (lf 8560289163674697580624) (lf 9961593105864873598986)) (node (lf 1515699) (lf 1008900884732313624) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 9298194936729743179822) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 9445732839631948070920) (lf 16980599019) (lf 16980599019))) (node (node (lf 120409073868947) (lf 837761893560287243) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557187757) (lf 810742501396086812) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821471) (lf 9372081019704308629600) (lf 17248821471) (lf 17248821471)) (node (lf 70927023611969) (lf 7305604285601620901902) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1843353) (lf 954870335466537012) (lf 1843353) (lf 1843353)) (node (lf 1630279) (lf 9298194926834138529820) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 12616958003) (lf 15638241481) (lf 15638241481)) (node (lf 3309861) (lf 129752707727386) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3309935) (lf 122059079008326) (lf 4764852231)) (node (lf 1062952877763625100) (lf 1035953271707844708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16376365269) (lf 1116988376643207214) (lf 16376365269) (lf 16376365269)) (node (lf 2056419) (lf 693629112224530440) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 810733704162213916) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 8412553050711841521688) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218653) (lf 7822284280641524072506) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 8117261023746805940236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 1116985074618228776) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971869) (lf 9297942725255005323292) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134568226422340206628) (lf 1112516660436992008) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 141304224751809) (lf 936826793187688462) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 95119098552483) (lf 1008913531397734458) (lf 95119098552483) (lf 95119098552483)) (node (lf 1044949476249747592) (lf 9298167906335885885470) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726115) (lf 13959618640) (lf 15906726115) (lf 15906726115)) (node (lf 3391797) (lf 11006197796) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 127558247841886) (lf 9740061028098481635332)) (node (lf 130854635823270) (lf 1144052856904466556) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120885333) (lf 116561655726164) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 9127149576) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838725143) (lf 1035913683047833628) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 8412724187497681911832) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186958) (lf 1135017070146060352) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664395965) (lf 8117414146134136815628) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52228882915343) (lf 116561320181844) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 9150422815860589019164) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 806234502782550030) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 8191246159524894654478) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113556504708) (lf 1035935129564659776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 8412499016312405999656) (lf 1925339) (lf 1925339)) (node (lf 16980484301) (lf 1062958375723958342) (lf 16980484301) (lf 16980484301)) (node (lf 3309885) (lf 8781541981979301953572) (lf 3309885) (lf 3309885)))))))
set_option maxRecDepth 524288 in
private def p32099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89411686a710ea21bc4318881107e21fc2b0864b0dc547968ed80a0a3c31b7c0af83ad8bde43ac05143a7874e0eb416c51dd85460a8401c51dba1d617ba8e9d1cd018546a601e91da84931ccc8eb8413082a10641f683eb07f242047b8905f00de474c2068f0923c2030c130901701963a4401e91dd01421e3441b88550fb21f2c2f785ed051e0a3412582490cea0894116836f0656072c2b083a3235220f28f0c41523a6105c8418631082a475c840840d1e12104c82f84191ee201bc6f683eb0a42109c1fa83f30322032c0d18e9107ca00f405083cd0f1a11d441b844310aa139c36885eea3af475c8f051e38a5e3dba8f0c40b0a5e477e29a907ca3bb00f413091db845e44828ecc8370fb1475e205862d23ab105c297907aa3a710542979074a3a3065c28c4831904a20c421583e90991433e8e891d30a5214bc86751d3a3a242f429190c4a3a314ac29a85312169473e87283cea39b06440ca82d8a397082486a51c98086029487585eca2bf20dc42a515587fe14628a3c61d080929f6083847494f31a741c791548e5b1a743964a09853a0bd415a431b853e0c6a502c17108b1280653c8a01140a1cd45044a018e7a1d0c53e492b8f2221e43bd49199232249e500915f228e294248cc1af123224ac3a18926a38f14ec27451c580a6470e050878710f61df403d481990320fc28e0c0a1085624563c7880110490c6e1c6831a8d5b1a6c35648e38612054c47148a5922a2292581c69b160546fe050878900fa46f6435877ea2fb45f448146b18d360bf42e386b0a2ff1a6c3584887a2fe221a8ddc793237321ec42751018d3644028dbc2d504f946d61819100a36722942478926921723d439b890aa36317248d34311852e048c18851af852e0c428d6c8032357222444351a991022012500d15f1401469e34d83010d554696250817f0255468e43c87a523430374095519f8d0244fa8cec12b21e21e12581c5cd1605466e0859199888611da81bc83310f2206a7c9cf9304ce40da404c809101622128cbc097013210ec04480d88fc321cc3f047f391121fca1c8c39104f946562dc9193842616828c5c385231515962b2866aa2a71a6c8a9519182fe41fa8a9c30122a5463e34d85c50d55463634d9152a2f30a5c1bc81230d260bbc07c9178a317083c13e51898d360c0433e85c90d55461e2e48864a2c71a148b15165812e45928c2c2f922e70e241d74afba2e62bea8bcc18522530af489487b4a2e745cc8bc518382ba3b7a8bec8f50e82241a3f2c38f22f91dde3bb87e4922b03a448a5181853a0d4c1788689056945fe444886ca2fb026c14f86c9064545ee04b825d012e00bc00e85fd03fa095a8bcca090e8e29628bbc80710e321cc4385175813245b215cc29d057145ce39d873d13ed45c62df916f8876191a8b6c623050145ae04d9159853e45628b4c6bd0e09459e14e82f105694596300825ca2c717e438251618fbe21ba8afd15f14aa1d0c4fb515f8e821d1c502515d8d121c1a8adc777101145661c1831a9093218c42448658d361a0c17b86aa8ef31de4432864e8a9b15342d05157900a1f7e44087dea2ab1b2439647e78ef21f9c15e48439112210a2d1c2170c42168a8a9c67d0d55454633182d8a29f043c16c50e3853e438a8a6c29f0d3a1b2433542b3853a0aca15bc29d056d452e04b802f003a07f40fd835d04b929e653a8a790e7228028a4c6b7061f0a5c18750e38d92438a8a3c74514e9451612d834f03f9450e04c8e4f04ce3a02560c5d90bdd0a0e35e872a85030a041678282823f0bfc08f4abd9582122455e411f8206047a8a0c1cf04351e8642e87a0a27f110c22d470d8952050a158c29d05611c2638686510e1144f65978c0b065a305a89dc29f0d860c8289cc2e905c6302a89bc6a10206110c23a5135853e0c6a621c69b226915f634d8c428aef15dc329857ca26b0c0434086aea2671a2c2b9513185fe090a897c2f9048644b616783aea2570bf4358512990e61faa1e7c3b9079d449e34d8b0386021ac257dca7914a21cfc500445f8d42187420284490a221b1c23a82d10e59115e22b865508bd1f3e328866108a9091643187ce84830904161824495eb0c043574af395e62bd457d847d1605311618186b098870c0c3574c3998723114624847d187d30e661c8c4308fe30ea61cc483091230e2579caf115f211fc5794af1890612245784a178cfe1aa24a5c94b0b5a285a892c10b0a2a0e5423a86610e59448e02291218142447e146911d8f0e21ec3e9511b812a092288cc8790f89445e3c5911590ba20ba889c041045601f23bac7750f9544462ee84048f7f20dc3df510f895619aa3e3c87b0f8d443613880bca21702f4876d0ed0f8d442625784048143023c0505107844a441602c807ca207176c1348248a20319f435640bd812202f2406c879101943fe2ec85eca1fb0aa415e87dd11121f9a87dc7c510f21e1287cc05f0179439e1ca86bd21cd43de04a80bd07d6092287ac8790f2143ce08d82d8a1e321e43d250ef8f4e43b643d8792a1d7215441b878c8f7b21ac3de50e98ab217b233bc4bf0cee1b8a873c69d0a1e1d4439650e58d3e084c16c50e3871e0c8a870c38f0d920c7a86fc2ff020611dc08f806901160f3a86ec69d0c4e436e10b85a4a1b302ac12f50d7820611d286ac5470b0d434e0ef81eb0071) (ReplayFast.packedGroup 6 0x37490f812e9d371b441f683e909d2138c0a5816708a2028c74d8fc89c071b441f683e9094614ec27484e30296059c2288e031e263a947e24e0389460fb420c84171c063e047638f831e7e1b640518f850f0a1bcc43c8177245d380e20b83ed07d2380c36c8f1b1f963a960518e9b808603743c2878910f221ac3d2879f1d35380e0cb80cb094613bc1f683e91c064834051803d0f0a1e2443c886b0f4a1e7c7e6920b1d4a3f3a7e6c3ed07d23f34752c0dd1d3704bc19780f49c03380482d841520bd380682d8e0120c53a0600d80291d01380620b84190a76478c1fa87910da21b647008f831f0a1bcc38f81a30326145c8cc84e69c031e4436c84170a76478c27783f507f21b440cb80cb0a324834701803d1c0202840a583370f1a139c41b84430fb20a3c13092190185380e78f86f31e39380620b84ef0f221b640cb920d07f20fb41f580a30f1a20dc42a87d90bda154c700828f0522098410e82250186006c0148e811d4a482c8004e0187da028c3c3887b0efa1e1443c87a50f1e200441281970f221b6427783f90da20e7c195839b1c06030c0288e012416419a740c25d03f5380601e8e01044201f2701c3ed01461e1443c87a50f1e2004412878d106e1f2c3ec819709de0fac130828d04960884700920b2051380620b841907ea0fb41f48e011c0603f47e6843302ce47a23c8cffd0f22414c825922701aa3bf23c8c79101aa3a023e2c22f00f91e461f58ffd213217bc42688790f8a1e449118f7b1d02034474d80532041484e01a8404a0433dec2119095012e0fb41f590212462484412580b91f8a0c1c0bb8163095e05128fcc0b7051d1bce29f86f2a1671c9c28d509da152478484e502787da0fac78f90b323c24292740cffd2446488406b91f910f61f4c9098e81051d3a8e1f683eb1c6a3a8c8f08e9c9d0348dc13390271dde480c74052139ffa488c91080d7246e109490983a10c6a485291bcf811d8e480c72752219e26056491052358d860c72919c3bd0cd53a9675282251ffd48c67bd82672041409e7c08267204d48be3d291a0a45b307c1938c12a4570be41d7521187da0fac9085229a2322132911c0c7244520be2f7885310ba20bc22984cca44f010c8f752259e2e054c7e452239ffa032c06790991e26480c74d5215a42a3a9a858c3ed07d642c478e91e12145484e9098ea4a4430fb41f59099075a3c4a8d1c3ed07d2468c42651fb90021e3a7fec3eb08323ff48fd8f811eca17bc42688790f4a106420a8f7f031e3cfc0a78419082a3dfc0c78f3f02ee0fb41f4812d06123d728fdcffd02ee10540cb818b209e47ec7e4884d10f21e941f683e9243e053c096521f861240928d0c3ed07d2468290ec7d3051d486e3e288790fa120b643d882ca3ff006c014833a9ffb106420b841507d60fa47fe91ff1f063e047bf8f851eca482c38f85ef1efa214c42e882f0a7e146c2578f3f02ae14bc26551ffa3fe414c0658e892406031c77e51ff882e3ff420a83ed07d6032c8ff8ea3241a3a748f080c71c6948660358476a3ff105490c91ff2152480c0638f16a4333ff40639214a3ff14fc06391fea42f1a8423b51ff8132105c8ff921310f61c7c3be851b095e485c78d8fcb007a02843c688370f9642b690c80c300a218c403e822f215948661f683eb04c248448135217a4063c0a90ad0b324063c7a909d0b124063c72908c3090495483e251851aa41b3a7c7528ea72417128c38f85390a3548262998432a40f14ec206816f0946146c27284e90e46481634387049ffb0fac7fe85ef109e21ec40e9200a40700f48f74ffd88323e0482983a1018e02648298f1b23fe21ec3e9828f0522098410e80c3004e006c01480631d4600f411280a11ffa1e3441b87ff0676052c0af815321421c347e5433b86760a9412e81f6a40314d421951ff819647e28fec78f1002209421951fb87d617bc85451f98f0e213c1f585ef1d463c6c8fbc03d014147d621991f3852247c68ec8822a3df0fac8f251ed8d421a7428f51e98a4208b427451e387ea475e350869d0a2d475616586670b3d44a630185ff06d9027e04f87850f0e21e443d87a50efa04ac006807c845b14d4894822d082a105c20c85211ef24244842806f07ea0fe40cb851b0c46030a894c22d082614d48334249807a01f2116c22d0492104c20b84190a420fd47b591e920c91eae42e87aa845b09248ea822d082e10641f683e90a420fd48948f771ec61c7c28d8177031e3cf40a980a30f0a21e43d2812d06123d6a894d1d523ae0924116841707da0fac29083f507f201bc8f1851b01861c7c130908d208e032c74b803d01421e3441b88550fb21f2c2f7828f0656092c80e40fd825a04bc07e9129030d478e0cb8248a3ab092420b84190a420fd48ea840d1d8a47a478751d58492106429083f523aa47a48f146f38e3e146a116c24923ae105c20c8521084e02741168f7723da1042374c6e90de619aa8f6c3f50e3e145c37c83ab02e21dac8cf84e6a3d709f4314422d8a4209241fa822d23d31c7c8f3c1970a3537de113912290572bbc2478d2c892b074c12d422d80de14bc04e832504921ccc8eb841707d6148421383f507f242342088df70df20eac0cb81710a32030c0e184e708c2032c130811108a23a5c01e91a901421e343c78837100221543ec882b0bde17b414684950ce2)) (q (ReplayFast.packedGroup 6 0x21e43d28205025903f605a841d083e104c0138f8d08363e2407e81591d9205f40ae8f8681fb02d420f8413004e3e2c20e8f8d08363e241f583e901fa3b240be8f870dbe20ba0bed20b240d03f61f683eb01fa47847c340fd87da0fac905817d1f1d009e063802681e321cc4234027816a106c209802702ee065c0c58fd31e46054c1f683e901461e1443c87a5025a0c248164027816a03c420d8413019603f419d802702b238da19dc15902ba3c82013c33b004e056479140278f96128c905802707591f2e0ac8f26804f0fac36c85ef2406215c013879190021f6a013c14b01320a3c13080c3004e050c0a78edc875b0564795433b81960e8419d8e371d563acc0af920b1d510cee19b83a1075a0cec3c8920302be42e23c8cf211e56055c7e684af1db90eb6791920321810cee9058f2b2406433207ec0cb016a104c078841b07da0fac07e8e371d563abc19d91e11d510cee06583ed07d6482c759817d8db20eb207ec0fd016a104c20d817d067642d479190c10dbe480a19dc0b501fa05f420980f101320fb43c890b91e4e028c3c688370fb21ffc147829104c2087411280c3200a006c014833b0db6393a3c8c0b501fa05f420980f101320fac3c8841307da0fac1f486d90dbe3c8485e80a31f9a1e343c284af106e21e47e88b890f961e94097902b002609320bec41301e2106c1f6817d1e46430490180a30db21e3486288370fb20a441178631217d05f620980f1241641bc209809907d605f43c8d2030bde213c429887b10ba1f4c3fe828f0522098410e8225018647fc774417d88261b6483940fd819602d420980f101320fb41f5885501fa38dc75491e11d5d03f605a809901e2104c065885508360fb41f58791016a02640788413019621541cd839f0742107c20d83ed07d2393c7408e0b1c1e3c9c866803d1f9a028c25787850f0e3f5443c887b02fa1e943be80fd04424412740c0b50826480c7824e4f88260fb474086df1e4e433401e80a30f0e18c443d8e4f218d3a0620983ed1e4242f401e80a30f0e18c443d90b71c9f1df46e448558742106c20988551d56482c759485587420e6420d841307da215479190c1218a480c01e854301461b4419587850f1221e443587a50f3e393c7e981670952139c38681c308a2036c08880f29c9f0fb41f48e4e90ab0e84209920b20e503c620e84131e5205641f58413083a432c794841b2186065c0658eb1007a02843c6883710aa17b42a9878910d61e7c3c288790f4a1f6490183ed23c242ec04c80f1051e0a44130821d044a030c74090069faf110c33540f18836107420990c30a760fb41f4839906560cd47278fd702ce1c340e180db022203c27d7c6d1234617ba6e4c22f2209219e433864e9b8f3f64184903297133f44184902a8f6f00a40fd4791a16a3c8c8f090c088ef20e43db43e7890e2e22102c3091ebd05f6184903082f30c2477840b78aa617b205ac79108ee414c7fe80b5209a1b5c82a9056816b3ff423b90530f221b44203905520ae1b5405a8efd02de3a8c8278423204d02d62a084071b8e37241f683eb07ce033c7b28423209e128c75184e30296059c22880a31f5e1e343c287890086472406e883710f221ac3ec876d0f4a1e7c8d080f301ea02dc05a817d02f20b84146801903aa081487e5055819e3d94212863520a9427622984c8a13300ac202504b905a20727fecffd08ee412c20c9027818e3d92810c84f10f620727fec47720963bf420b8415209e414c3c88ffd209a1b5c82b84191eca026482a819701963a2401e80a10f0e21ec3be863120a208bc8d4807d04c201440614ffd88ee412c20c8f65018e11dc8258efd082a413c20c8f65082e4154700905701963a247e4c03d1d4b028474dc78f100220949004e0189463f3223bc7911c0211dc75280d51d3610947e490270c6a42c23cec87b0f391dfe435877f01013f2e028807c88ef11dc752905f08463daa23bce01080e1e443688537094613a40b784769e371a848cd44779d4a1e443688e010a6e101c25184e308a213a423b8f811e36052c1f680a30f0a21e43d2878d106e1f640b38fcb008603748d08ffd23f111de29b84070da2128c27481a308ed3ff619583351ffa03d4800c86b0f3d3ff61f683e90f121ea40518edb1c9f037409744778da214dc20384a309c61464221851b23da13a40b386d908ee44fc16681030d1e1a048708ffd0a6e128c28c91ed0da2101c271844308ee040c27484ef01ae06dc80081171c9e1094906500195920cbc56a4ffd86560cd46628ac7091e33227e7c20f04fd3f1e1178f7b822e020601f80809d4b033c700431d853e0c72700c7910da238047e390991d4a1b647e790950846031c7bd4fcfa13614e420684a302de13a27e3ce010f2210647e380c71d353f1e20a84191c021e44368840d02de3a8c0638f7e9d47128c8e34e038d424662700c79107da0fac7008e031d4a106420b84151d3642c404c8fc9204e3f3c0cb8fcd019612bc751803d01421e343c3883710f61f2c3be8fc723c242b47e54fc781323f1c7fe80c300a218c43e2909e9ffb098490890229f9f0fb41f5909c9f9b065c3794fc98db21b6c8504ea5a1321b7c8494e9b9f021b7c7be4e039e361b7c78a4e018f223804701905b07da105478b90a90db242ac2a18e9b095248947e480a30f0a21e43d283ed07d2) (ReplayFast.packedGroup 6 0x16c4314526da1da02fa935c3b9222149a603982d8a4cf1774884c09b221149961c68800a4c7149c263526184ce071c87b40e7838e07640738770a4bf103c129804d015d1ea680087a8a4bb17e42e7524b8d06492a92dc17f10d549562319254a4b3108c0bf80bea4af150c2745255883a16041e05245a48a415a929c78721f9494623183c2a313176c0e391889033023c2ed91f723f62062927c8550cd61784202524d8bb60fc2918c4232461492e17b86aca49300cc0fd5237844a48dc100524785ee0ad2423d1f7108e0922922c79324871e1c0505241845e48fe90691f6a47b062c061523b896219aa8dfc053007a08bc8df47ff8df61bac42a87ff0cd548e61c588008ffb1ff491bc84723ed48d63c391f6a46305fc05d487b8f1a1e143ba90f510f548be02281c7014a43ee87d880aa44f48643c98787014501fe112811700fd46d68da80bca44b0bcc34782b4a4471e1405252218346030a90fc38f0d921cc22b2c56b0ac948661339056a42b21243f4521184c20a32906c789240f46f47bd51ff888611d28c9c425232547e63478a08a1e7047487951e988e2043a291c4990a45478e3438706a3ab20343bd51d3801e02e28e8c71f0a2d472e06e815102550426366831e820b04140848038a39343d405d51c7831a051c18e88010cc2194422d84eaa36b43b488d51a5838e446a291c5230991468e3b6877b00f946860348038a33b1b5c2f7519b84ce466c3c980bca3371f1c04885d904ce0fc48ccc017223546563bd880d078542c6133910b2161464e029910c8acf07442b3518f907a21128c4c2752235461640383a2a2731e14051512b8c5214742bf8461078d44960e78038a20712bc37950fd82b6028a87cd0f1093604bc00a87eaa1c3126c06e812ea1bf16041e250db80a601ea86bc03d014943562318888a19b1284435458d80a602ea2b3c5670b1a1542865c06f0185431e3c990c38f0e430602180a0a177028400080bca1631764856c267049507360e687e8a1531b241c7831ca14309c482b4f8f82fe219c00680ba95e3174c1388618912b14ec90748938b220f3a444c05f07852206029878521ea02f243fc5d904ce21ee05e800f223521e604c91d281fb196407e48738886437a435c0431f1d21a6209842c90cf024c8d248638d2e472a42ec68f08b521662478af0848f0254123424d812a093241cc69721a9162634b85888b171a5c2c545878d2e161a125c0950495202e04a91028d4f1a4c35347198d2a1c6238ac6950e291c5e34a8716878f0ecc1e34313852e0c4a098c093026104a60498128825f024c097412d812604b21e0c3b307810f161d983c48257024c09540bf812202fa154c295055102e604880b88177024405d43c387660f0a051c08f0145029604780a490030a7c91a47fb90161fea3e1c80b0f851ee643987b88f9b20043e647c190021f023d1c8010f451e6e400879a87e321ec1f8476f90f61dba3ddc87b0f751ec641c87b0839b218c0e6483f90c620fa41ec88110cd20de440887e9067220441e47f591021fd23d9c8890f6520a641b8894904f2174449481790ba20a23b8c86b0ee120564358826901f21ac40747eb90f21faa3b6c8790ed91fbe43c88588fdb21e4419464f90d2193a1f8c81707e11fae40a83f0857b1fbc15e47e98fda0af23dcc7eb05791dce3f482bc839b1ee40e640198ee600623b7c76f00311dc63b880188edb1db400c5057883e024487c50558d3646d2358c7670d61414e34f9192a09f1a7c8ca4a7d889629f2141c69d05054136180918e8b471a7c2d1454d8d3e1532818c75923091c3604d870ca04f0bb489c50078d3a4492622c69b1889285e34d8a16a00b1a6c8954af58d362bd20a2c09b0289050604d8140828f026c0a34149813605221e9c3b907a5030e04c80c28e531a743944323853e0c8a190c29f06411cc634e87308e571a7439541438136050a227c3bb089d02be04b80ae8d5f1a6c35746ab8d361aaa354c69b0d511cbe34e872e81cb0a8c07242b5853a0ad22d0c69f0b413ff634f90da8b4b1a7c2d2459d8d3e16722cfc69f0b3d0f461dc83d0879b0ee41e64551877a15427e9c6a121ad11ce350847288f71a8423d44758d4211d223cc6a108f1197632e91d49f5f1d6c8c4483590ba20d27c7c08f029a03748ce80a490ab129c42a479f90d61e7c079485f906e217a740c08f0bb24722727c7110c31383e251853b23a1019e032806705b1382e2e986189b9b128c29d8518971300fc5c44dcb822e209403d878390021e0a3c7c78f100220942164b89822e01ea100c059049107e611c82d88043080401081f890ab129433547818f0201ea3d6c7750f591fc615e880b0fe11e9e43d87a6909f08bc04048478efa1e1e43d8786905f372c6e682d88fff0eec20247fd807a37223edd03f0dae41223ecc29f21c11f2e25184e48f4b1b1c39643ed8dbe17ba1d6c03d045e028488e8290813f00f404f431f853e0e3418f433b926a25e4143896c840b01ac90b851c81fb197c2f285a10c5102d614f831e804f02d401384132079009e05a841f0836104c0138f891f1603f40c78f41029e104c20f841b1f12063c7a0817707da0fac1f4833b1f0e1b7c2f7820510990cee209841f08363e2419d818f1e8205dc1f5840d02de3ebc751433b831e3d040bb8ec907da0fa40518785040b))) (q (q (ReplayFast.packedGroup 6 0x39e04a80e6a76f099c80d53b585ea0ac29d9c5db038e185c3e6911a8a0701bc411850310be0fbc30953b1a76202f287cc0930612176c87c504ba096132a3dbc73f19f9006e00d87b6a7631e6442f8618a75f1c4469e47cd8f9a21821eac3d5275b01a41e753ab807e475620c8053085a4416966807c849310b49668248a1bf016488291d521bd4ea61848157025d062606f818902854e9e17982b0a74b08cc0e781f6a747099c05e53a18ae215a433545039046206c42f87ed0a0613fc0bb846101860f4c130857f0c354e7e0d780c2a69b14949a6422d885a08b4219539d875619129cdc417082a420a9ccc29706f21fc29cbc209272b151c2c4539386ae1c229c8c06f0b2e0f3a9c7c417085d4e360dc925ea427026c25983192425222620f8888a7171024380854102e2182427485710ad22152446c88d0e314ce62ec842f204217b28c7d18f1071222640690f500be222405d846126714bbe9778838a713102c1ff85f309d50f1602c83c4a70f1a1c22c5385845e092238ac6b50e2949a60389268922b010c052891510d14ba60b492e8a70706a428c44318a6a10c29c0c0570fcd323e64b848d191d4dfe055825c970f2e1c2468b8ca6fb0ee4202537b80de0f329bcc103242d4dde0fe8258a427484c0a352e380a6106403dd2e300f54dd600d9270a38700f48e15373806607f29b8c5cb04814dbe20f8888a6db1064215477f8efe1e222c6c17f0b194dae0ac80a4a6d313643438702a6cf143c1ca872ea6cb10340b980ae98cb11d442c4c6398c6319459f8327168531966318329065a31928e4c053239201f23d5c0dd00861eac0974c639682318c1998c6ca6af0a7c14e9356a6c705c41b44c6ba6c631ec635832718e54d8e9b18c6d065e31929b1c32b066a318a9b0c41901794d7e6bf80531a914d769808d46a6b701046d2535982e21be4273535782e20eac37c8366a6ab206c2164f8fa1e243d42118f8ea6a7017c9805351820e00e23d5c7ab0f16029268bc69f0d3a18a2576c68f056d02e602980b895d720dc4454ae995d2345c575848315d9345e24384851a392ba668b8ae9091e3462674c339065a33a25bdcbbb16d60cbc5bd534f8a524d3620a8430a6971064216534996d22de49a3c32f17654a6633992988eef1ddc44253458fe621f29a1c0412683014c03e52c582a6028a877c071079d34de02993009a6b0a3c01391d9258934ce2ac8da49a632c9458b832f16312bce92c8867a1de219a42ccaf310b234c424284811a6934c6699848b1a6d21662468859090e34c299fc06701194cf611d80d8a66f114c99b533b8ba6105c3f5450582ee118428252d1a5a210ba99cc1770a3104ae0aa849b02554cde0ad90fd222e132299ac81d08594cce24d84caa663126420a83f0a5430254950532f879218a2996c4190b1913b602f83c489cf139c1fa84eca65714bc21551d384ce0a3c3e987d10f8e43d48e9929aa3b7476c052470d82ce1c328e5c49b2395148e2298522a38f471c0a153298bb20932929c42b24a62072993c05907854c962f4825aa64708242d58230a64307dc0fd85bd10c94c7e31082170b3d1b0625781448d7f1afc360840486ff0dfc38b531d8b5220e298dc01b005207fa98cc2690495224e1eb806911254c5e206816f09c94b0e022855925851d4635e87510e054c5635d91aea6270e0c05a53118d6a1c5a987c74f0726188c141530d8e724c2e1ba83a2a613194432a850b08ea0b4439653078c3e1cba982c373074534a68a3872a9a4b0d7c5044d238d122822619c5ff09ba1c22618cd23186630c42d48c2e9a4734942d785ad1a45349669485ab1a494c0e40f842ca6031064216882501794bfe35e872ca5fb128c20252fb808a028297cc41708594bde86f92c910d14bd62998428a5e71fac42685eea5e3455428b83950e554bbe0e4820b22354bb62518518a5d7059c974c4a909c94b9e29c91d0a5cb47ec41852e3a59a10aa970d1bd17114b7e02c8b88a39347243bd52dd8f8e1e1c04785d907e2028c0508125000e093296dd18100414b6633285e6a5a71e1c969881d08554b4e02c87850f1220348de92d2a5af071c3b74dcb807e372a96ac11701e54b4e03d8485078520963cd8824a5a31fac40d47c18bb215642f692cb0f82215a967c81b08514b363c18824a597071c0ed52c9901e207a963c5ed204221a2962c82308594b0e2f690eb01414b0601e92bf90d24af648a80a0a577126c1f852b9885a430e861881ca56f0a3405f92b5a1ea1f42959c26721ea446488692b1801e4a6a957d0f525494a8e34692a2a55b003c03e52ab84c2092a93fc26124fd493620e924ca5531fc443b52a78bb21faa952c05f083e02ea951c1f305654a862ec83f0a53f09c405f529d84ce4a6e2ec911aa4cb051c9328142a21b1094886529985c61a9a94bc2d504fd4a4e94980f2a52b13a427286870d7e19aa949c00d00f50e3e364838f0e55442e8859188a52320dc370528f80be437c409879b21414a3622184588f0303cc3d08780a51746e4944c5d30bd94a1e21087eaa50b0e2c18e427984f209ec16c419d833a067c16c52838896485a8cac41b08c64652940c4a309c549fe0bb80c2a4fb11ac227527b83ce00e293cc7dd055149de3fd864ea4eb128409552738bb6446a036c06b00da0b6286fc41d21bd49c601481fca4df) (ReplayFast.packedGroup 6 0x23e617686a691870dec9f846f7836e0daa045c985147e23e44fd86f714c20ba44618a650e86284c52e89e106de461404c8a3f11f227ec37b8a61118629943a1808b012e284c12d8a5d13c20dbc4ab89a50502074c33782e90fc221c4a0f86a7138e169c31081e90c8e10ec4a5495783a60ba4143895703d2501c4e34a138dee298447c89fb118629943a1866f147e17a451689a5050e284a516c099050245d43058a6906ea1ad49888aeb0dc1230e04b88c30c02096a461c601011623e44fd86f714c2230c0f48a3f05d2074c4e3941f0fbe2014a0189e106de025c04c83a30e8e292c21e933d0c8d230e04b86012296096a37bc8f913f6022c92589c7012e00bc00e942103fa096c37b86a9188a1a0446180ed14591bde4ab80990c560a0437b48f98116025c017801d22ae509453082fd200a1ab434088f904ae17240fe48f9945a271c1aa80ef11f1455e045924b284a298251fc08b064a455c4fd81b722d607040de88f913c2292c461832d138e492c51f5157864a465c4e393eb22ae255a8cbc3272831455e04b832504ba1804532832b13c24f9437bc2871349022e399808b0dee27844c28a5d8fca29a4a018a65012e097412d8325067e0d140e989fb138e0dd416e867922ad1bde37b89fb0116025c4c283ab04b9284e50989568def1bdc4c24a3f891e2982509d19714251bde1b7808b0e66025c12e825b064a28fc40383a305ba0b9437b4a3f812e022c12d81d304ba0c9439980990fc221c451f8a6105d2507c4e3835d03d229944ab866f050e1a9c4d285ad0502188452e4a3f812e022c12d81d304ba0c943ad8a6527de255c0f48a3ea7df025c045825b04ba00bc00e8099043a07f414382af134a4fbc318828095eb12541544a3f938e0b7433c82a88def255c0f489c681171ccc04c862d050226940458a610dee28fc4f08af513f650960e081bd1496123c4614af586ee17a44048a650c022612404c2e90cde0cac35b83a310121b8251fca6101361f948b59135064244ec3b582d10cc206fc29f88c308ea121c51f46f7813218b414089a50c6e18ec2f48733064a1bdc9ce8a6513f619bc17483710746201441b86e10d6e1ad44f087e514d1022e04c862d0502269404b863b01b218dc2f4873308060fe43b387650ea61d6c4fd8a6914ca18241b886b501160c9457a866d0d061b844e3888505ba508e8ad83a295eb2bd414389568117025c017801d04ae022c9f78af503f9022e525802f003a1a0c04581fca8431724893541f8ce60aa2a0ec2f128371a241595419866a2784a018a6498871fcc8d7408b9426022c461848f091629846218a2ca82f05c49fb54158cfa1aa29f2c09b27c9504e35b91aea8230e4c397540f8e72503635a8718a8170d9ca04c38b0645501e33991578552455c1d153698f9e4da2a02c02f003a492c89381fca807026c1a6913a93d30b0c35749b7936e2752488c17f122126de4db833513d1500688c90f127ff092c12383ef002604ba9fec6e327f720dc437526d884a49b48c453f98a76070a9fbc6f909d14fd635d8718a7e71a3c89f53f18d7613dc38c48db933606dc46d405d80b601743dc53ef85ee1aba9f6c2f70d060aca9f5c09703d2095a9f4c68f22cd4f9e51a8a55098a28a29f2c38b226928d69f284c1098628d29f2c8ed097e241a490c4f309ee24829f1c3b907764de28b9c2fd0eaa45ca9f0c28f223a029204fd31f013e035c74a457d8d0215f29ecc7210332146a3d6c49b06124ea43d69318a723084c11f531fa0de4e4498f8f0d27b23dd4216881d10361e1c87a93b721754f7e05f93dda56a0a3a9ecc09f01963a529e6c81d10d14f0e8f8828ea723027c74a841901963dd298fc09f01a23a5295fc28d05ca0a3a929c173277d423620b805f04e202f487a881b10d132ee0e3880a813f4f0c786803d197641bc04f92bf20c5027e9e18f0d197641bc01e908d01421e1c40e809f0c624f6204fccbb00ee0f94843822f1976191c84693cd1eea01bc9e18f0d24a6023c9c883cf079a4c7c06181770322062c0cb81af1f7e4204250809f02a641148ff9358a79b32ec9e6906e84931064029822f04914f4e11a85952281423665d906f211a4f0c78693bd807a4ec60508787103a4be265dccbb2036099c0678f74997732ec843822f27a60a3237fc6ff0cd532ee92984070c6618f4846908f019e3dd40298271084a4ef41d090450a8205c480d82810bb64ec438787110e721cfc8408cbb0946145c37f913f09c94f4625193d0a77b4ef480d53db844a0a429ded3d32779494e9e18f0d20f243f43c290f527b63dd48c9908d27ba421c319863120de423c20c853324a54f7683c93c31e1a43f43c491bd1f8d4f6e9e18f0d21fa1e248de93db1f8e421a9edd3c31e1a43f43c3881d27b642349e18f0d21fa1e1c40e80cf25f241ba9edc6330c6241bc9ecd201211d4e0602a9380a7af023c04f53d580de00e29e9c7d30f0e4f0c8fb8f0ca7a314dc28d53c381aa4f0a9e7d19304e24f1a9e1d3c320dd4f3620c805320364f2e9aa93a2a787031c7ba841900a64f0c0638f7508324d5687a9354a5c34b843ca458d884616329e4c26727464f1e95a828ca77f01349df53c584ce0a329e1d3a320354f061fe8628a77f093c05753198bb64c629dec291051e08bc13490870c6642329ddd2cd08654ee602c910510d1)) (q (ReplayFast.packedGroup 6 0x52caa9ac19b018554ce02c91c3822e470aa98c7791076158237fc40b0dfd54be02c8b89259a4be2a96d2871dd952de003929a8a47056c87e85230f154ebe0a980450149495635293ae901f495440794b6aa57010c9d85529882e549e022944eaa4b25c40ea8986aa4707544f050218086011c7734d6da0424a22291d1150a4535ae6b68d6b05b153be0a68fb09c4b388c71282d8a8730374a1c46ff8e0253ba377c6ef0dfd45465c58bb30e722ed232cc65922a1398619a8b4e825b05640a68e60825304a4096801307de0932a90c4af0a2d3afe071845a9d7300cc0a14eb59d7e3ad42968eb8aa3f0fa41f5812f00260932969c41325a53e5620b8f94aa3b12345a644cf8db6133a3e5c5370f95546e255851eaa330f5c1e655178e02102c304551588da1462a89d24b0d5a19fc0fe5511853a0a840fb550fa2021ab434084eaaa1b05c4a7e550ba98a217ca84c82325f110a62968428aa0f1b5ca4a550590ca07f2a81c68d1411540688a84cc87a301a41e84d5f9abe357416c54ff8a76535aa7ec541080e13a2263c499098d53ee20c934b104a02faa7cc5d329e953de92581fca9eb1b648f254f387d617ba43dc87b01414ac6050878d0f0a1dd487a92b0a9e31e5440790d4a8030c24911c1532802488a34ac6950d2e184aa77c4a902d613a2940c4070a6e4a02a65c06f032e532ca6354ed829a5344911477f844a1dfc97d54eb86125002a74c16728d90d0e1c183431001516e0b384a928b5539e0ad86d723b5539625087aaa9c708bc86f54e18f1a537e42f946aa9bb0ef40e8803889e3174c04780a10f1a1e143c3885f2676207430984f1085d536e342857aa98b105ca6254d986560a3aa6bc17109cd53562dc8640a9a71b4456054d18842514aa67c11702a203ca4d2c27f01ca2692a66c53b094642caa65c53b0946188c28d54c986124c62a63c197018553162e98616a85b11840bb942ca987485c28f54858a5e5214a60c417259d52fe9a792c9130952f6350869d0a394a9e04a92a6a9774a1c77a54b983161c32a5bc81f269d52d612d836ca96747e415a868909cd52c6107823ea95f0e141d754ad870a09faa55c473141d52a61c4872ea94f118499354a58b360f4a956d2ad03b1528e00589faa94307442a85287812a4a1aa4fc21d03f9527640f92f8a90b024ca42549b8a5e10caa4cc59107a5525e36f94958ba617baa49c7230d9d5246134828ea91f189c1e9548d929621d64248874a917024ca2a483d907a211443154898e1e18a2a43c35b03f9521624d933aa52f0b4494b5483909a001c88c929aa9030cd44f0547f81be00e2a3ec29d054207f2158c1e905e60d6c15847a18f4203caa3dc42d23e347c41465479853a0a8432b86670ae607f2a3bc3db011951d611b823305b151ce2ec91a4a8d7176ca355471806607da979c2690c3145062e992f283f308d40fc45938b264502a37c7f50ee551b62548144a8a7024ca29546b84d2185aa34c177219550c62069430a8cf012c12d54658fde2132031c09900c6012c8ee527b83ea49ea924c01f2491518e14e82a103fd518624d81550995517e34e86a1032e147aa2ec69f0d4201bc1e9545b83160512a2cc40b2712182275fc5250a663afaa2bc69f07a549ce0e39272a49f102c9275455882a514e25087eaa50f12642ed9286a8a30a8c14f8146a89f1e3c050523b896648eaa26c3f528970ffc3045449903a4d32a23c689056951161f283cea887008c01b81f6a8830aac01042b38d1a0acaa1fc6a102160b62a1ec40b0e0205c4751543b8fde206aa1cc14d0251393e2108e4ea1f3055c87c50bb883242ea936c27524d920263a18808a4b7128492d47ab829a1eaa926c095249950de20b92f4a3c3023c8f048738d4221ca4f0c2e313c14ea624d93a8a7cf052c9f35405942e50129ecc53f27b1435620f90d4a3d301c48f4541f85c6507a9d2c04b2749503e1ba940e89db107c27653f586f64fd29cbc5ab272d4d662a1935898671d84619531586f64c52881c18f220543860a890e090c716ac431419f833e0e4c0615253881a494aa1ac35127d150761a9941c8ebb1d7482a4aed85ea2bb2692c6891a4950ce0818e028acf178c2b34a7d8d4229f2826c67f209950c6254937ca85f12a40b384e8a84f1c04a13542d893214023b8c7710f2950ae251853b09c950a602293eb81421e1c9f543c588260f12a13c4a902d613aaa12c165062a06340a05419831e12bc0b28142a80f15b40fd540384e2448a9f8c3030d594fbe40e933ca7d720749a5538183120b6299ec419265521fe40d90f5103a1f1c43f52b1a5624e8a974d38110060e8a269c4d308094b9624e92e18ef221f43715261880a48ce1dd92329063094c30447a390621e0c3d19292a4a30024008807c8f8301043e052438082465e11293b8a30b1a0435451618766126420d87ea8f8308ac3e05157a37a207c995514b80b22612892c43321ef4b347bd4aeb8a5e43f40ad845325c929a67bd92430ef92996115804123a904f620692e8821304f40844a61844a014c0208a5d947e01f2525c267083210b4980881d001e1f1c94d4a3f8ef643d43be87c724c128b613390f69427014c970910c93f71264943434d869a48e24f0d41f22c24a624e3c40f015d26961dc80732249261620d92508c4b189420249578d6e1b8a4a5c6710b5e) (ReplayFast.packedGroup 6 0x512eaf3944b0a3557be1349122841b0fe41f9820c86230de418844f789ee0e04a0648eb8662255a474c8e911d600e2aebd5ef2bae2ee2af7d5ef166a16a459b55ef8b5a16bc5db423f83d216e411f423185da081c1184bc38e821cdc5e155ed8b4e16846184b99910e4fd25cacb99172957ae5d88bad0b5e2ccaaf4c3311e593f6e7ed86a51fb9579e1fa851aabcb4124820852d2079576e17a95daabc357844814bc58e762f12af1cbb117661cd45da54a580e65292af0c8ed091223d2a77c0f10b0d3cb63a090489e033b8478081571e59460e0e781fa8bbf460c2ef815b29dd177e8c185deabbf054c0af8fdaabbb57743ed9044abbb1b6c36c9078a30705640a7918297332cc42d78b98abb70ad432a80e491a7240c2d788d2abb316bc64b55d7977a16ac59c4b8396f22dfc39d8b82abab2cec2d78bc0aba713142618a2aaba30e0c18e55cf856a194418e42118b6e1902106c21104190dfe35d87f3235651fc134837ea99f00fc22994ceab9b188c13f55cb8bca1012a30c5310dae5182ae4c621219535b66b692f8ab8f106443f842e995332a4655ccab0e7e32caae2c7c7254209a4ae1c017253557060f48a48841b083401c55bf8d8a1ca2248c4630a561242888c099222156f62a186f509cd56ee17e950eab7319cc94c9291a52221ba956c0410fa61f543dd91bd255956de2ac9076ab6b40641848fbcab673fa47ce83091fbd56c666c83271a1956be332865f096953060ea8ff2a4c30b3c160823ca39305fc8e445f38dd617cc37d9260a837064c0cc9474a6774ceca60407b80b201ea949c687227d474613d80c2a2ef1e248de900125252fe62d781d523a12926179941a94770a7417982d8925f0de48a449238ea65622490d177253113f61b8836f17f113d627a8a59147613f449144f59242292427a892ea3470ecc02c91a2ab5b05bc92f55ab80de531a883c041220d568e112822f1fe5561639e9584a4af102c92b5547865e551a2c9c2350b2550c604d943090130dbc404524d87664932578c42515e1564e29d95a28b2f15a42cb520b85fa482aa3fc37b28fd53360cc94cca507042cac94107820e4a0a706c04f1c1934d62f48d34a39f49a48e745038842140a9c5c25127154a4e01f9292a52b0ffc94a55a98d8a1012579c0dd02a22bca84ec52f2139569e0a587a2a5c700fc297811725c55696854851ca60701642098b89237a4c0aad1c4a3262d435620c90d4ab431e1c40e949aab3f1e1c9f74a2d8002001c516407f808201fa2cbc1d10b2e1542acec7b503094d0e1129342ab3709c49805599885a4b3486d5597807a513a03dc41300f51e8e01f852f022e1e8aacac2711bed4a7e212929eab2714348ff55918cca0392ac7c5810ba6107430b558d901a4dbaac5d1330d16199422a5487a90e07eaac4c62307261caaac3c4531e0d561639a873b1a19560e17c94aea78f4f1c05e428985124e8a3c1c0592296204c3c18b88ab0312642949336aaff010c8e050d58a5210ac96490d4a4af1bd492b557d8c521c7c32352b184ce4ac2abdc4af01364df23d1c4530f4555e60c7870caadf066c28d548f8a22523aa40c4172655153e10a854f0b414a36340928ca4171d9c2de86aaa3a31d0ca404eff8b7a285a41ec6970a8e20f276bc453207d177e77f81511dad15462ef85509e37128c8e88f1b2415559e886955f904a10ca938c04b24e20232a3fc6bb061d14262848404a873012c0fd82f328ea019ca3f53eb82aa029296ec44b020e03928edc6810d5942661c186ce9be7010c8ed4de38f0e028400492dc9b33011496183eb289d029e03783ce809f37cc0278d71014e03446a840a780ee36cc0538da526b629740638d8694bb089452e40a785960afcab780a70ada090a100c16d24bd013e6f98043009e4fac6c3404f9b3236948608789237a02740658d51009e4f541008dd49b3355e46fa85dd1b6643043c290f121ea1e343ba80431bc6102cab38d99029a557c6e083092802547c3d5943904c20fbc24b8177049a426400793a31b0d426604c9099018555e66d99577882e55d697c881d289e1f1cab9c0071015029e150829d04a6497c05381fe94bb014c52e5571845e4752ab7c2a1053a013412981f6aabf0944aaf556d9b264f2c6de556ba5f220948c953cb8832014c9e55569844a448a9eac09905420a8c1dc93d4aacf059ca2855658bba102c97e556384ce36eaab0c09d01b14b5e06e92d6aabf0a7c14e870102e20daaaaec3eb28f5556e0e382252ab3202c134921b0519080611282008eff045c3bf555790d2362a85dc81d10361e1c87a90baaaab4c0400093ea9b03555413482711b0151a6a34886aa56b09441b24289a56a0a22aaacd9304ce36f29aad3552431554e1998c08aaa3106443f8868aa9f43b4a3953b9807e08bc9dc554d9ac608946d7535384ce4d4a024c09700924682957d2af0f093dee1158f7a9bc72bac6f1554b881649aa8d0c2a105460ee48d04b73971e0cbc5b9554982d65142aa3c67912ad271e12a89c6aa8b208c900545189525142aa1c29f053a550caa28cf1064e3362aa2c29f053a0cac19a8cc4aa870a7c14e8cd119c60cbc68650eba1d64a22aa0c22b0101002e0058011267554fe1849012aa7b03cc009929aaa7747fc27555398d1a19aaa9bc39521954b1e2e992c6a8934cc4a2454b385ea)))) (q (q (q (ReplayFast.packedGroup 6 0xa7c14e83671ba2105c25d882f2a8e51444b189651676365c0929140897717a425d86b70d5e46bc0a88b268977258c4b28b3b18a645043b284bb18951abe33c82a903a6096225cc3990b4e032416582c9057e0b3414f829d17d62cb425c8c1f06ce1cc46e8882f082e1aba398c399053e169c25c8c1f05ba013c2f487330a86306c3988753184214a4a0791ad26151cc62a1829f053a0d9c3998663059230743b589e10e62074c751840d04bd1abe14f893f1282130c25e92d089730b74399874f0eb62482047c2650e66032414f829d1c221abc70686410ba6169c5978399011e12e4334903d26ae0d9c702874f0eb617bc426879f05ba24e4490cc21183a2484985493985ba0dbc1d18807100621c48d5929912ba257c62a89fb27e91e7e14f829d127224ec6048c11182a27ec174930b235a4fd2334c29f053a19a419495528cd30a7c14e8b2b064e2cb225cce0d0cc6195c0a58669207a34cc385816f097119a60a5816d097337cc6ba408f965e0e64132829f053a1b445f9903d06ce023c32b866926ae05b45028e051aea114c2918c3b0a7e381a047cb2f01921abc3208e0d011e12e2307c05f083e09c49e344b98cc60b2406482650a420e64368876b0e620a7c14e8bf3207a0d9c32b8669140a2fcc81e8399053e0a7436883670a421dac0a582a31872144428a81491b3a03749ab816d1c0a35d425f804321fa30fc3c4848f0f3d023e0648e1104ca1d4c2da8bcb07320a7c14e86d117e640f41b385d326ae05b47028d75097212fc04790fd129e30f462087850c1e1faa5e5c399053e0a743688bf3207a0d9c32b866914092cbe06486af0c8209945e58b2f0b8e1d9c6114b2f8b4e2cbc81e80c91c221ccc32b8669053e0a741d58c0b182e251c61486b7253221b443788372a8e12dc6218c2d0eae309c33b84591849310e8d587f306fe51fc9fa828b250e1f42597d03d075635ac81e8733053e0a745f68c0b182e30ac61486f906c21d3c94c8e05165e30b443681510d760dec6214bcb84ca35745e58d6b8ece1d6c6154bcb84ca1abc06486411aba0c942d386630cae0a7c14e88c3227a30ac61487610e16309c27084891849230e399829f053a1d643b1876918ae307c6098c5318960cb494c8b3b10da06948d588c3179535766ab87670ed20a7c14e8d5d1812303460883311656123c0d98ab29abb0cbc19c8c1b183a2cb40d9848f1569355e14f829d18160cbc60b46af8192384413286371c121abc6db4d33853e0a749168bf3853e0a74195833518111abe06486370cba195c16582c9057e09a413f8be7180217f45ff85a90d5e300a132c0c90cc60b2c16482bf0e56190c2f4804f1c22384c13f8db704d209945f38da904a20ebc699903c84cb032416582c904d232ec13f8be7180e446430087d1180a1ce414540c9ac2635ac1328dfb05960afc5f98e0d2c22387431a8243296e08bc6ff8d571b5a38340648dbb008229746c84d579c4e0b2c16482bf05420a7402681f727aa36ec127827d1b22099c1d790451a670e845fd4bf39ad609946fd82cb057e090cb048bf31aba38240638d8f00a61064699960f22364f1a699d5571b72154c87f91bb27452fceb048d6b1bf6099415f82cb04862fcc026947897e70afc16582432c1e195c33385752c2a025c1ef8d3307722fcc05491dd27aa01446c3935b1aae38549ae535ba6b647546ee56159a6630bab04c0d504c952de16583bf057e195c35582430cce0b2c2d08657087615cc618511b84ce36e26b5c0d104cb09946b58d869bc7378c99a4d9fa96e02826b5c2651b3e35acb048ddd04ce013c20c85d92562001c000911b21da4d82b04cd9f1b6e09946cf8d6b2187430c9a54d6b85960b2415f82cd1aea359c02784191ad610b26cfc0d71b3d552697d8da49b3f18d431782651bf6367c6bc8e1d2c223644ab191a89c3343fc426885721ea44648fd8a2d945a028270ac2671a95367e6c38d512c1235dc8fb878d0f0a457c6cf85d91b71367e87a85ef0da25824710919d0db238546e784072a92367c2c68e190a6e128c0b884e8ac1335c4b0491a8a89f1054a27426584ca584e3178da0a5d31f4c6f4c7c7234936862f48d43809e3772132cdfb2c26033c32387330196199c32b85731bde0afc165824304ca51f401d8ddd1ae258346a8944f2352105413095ab1bd1099615f82cb04860a4c14f829d2c1e096c5f58bf317d215646a48d691a8636848d483ad04ca211c16e832725d1584e0678e0cac23013c6ab862f1ac1583ead182cb05920afc1668d5f044e3522aabc04d28f937ee31995570c6237ecb08960e90ff21fc6a55611818e58446c35105a40208940209104ac2318ac3198e0d083210b443f8db2a06f1054296842f206e1402b07c6331bb93f2620c92b09bf735446b88ddd1f9237eab06cd511ae237749608dd4ac17361cb04c2671b65581e6c682671b6d35ae43f8d6aaaaf034444986331bba35c406590c10f0e20749a59556aa9f099caa79218ac0b14541ca810b0e5a198423d560386fa03e43f356018a221e92affc3bb07e613a422e55fd8d9e48caafdc3890e5957e6363910eabef3b640a88f069fb7012c7ed53df84ce4f7a956d2ad0521566620c9598abeb10041fd80389fb708cc8c14ee19fb6056c77286a51dc157ce0a8814d1e65100e1fc84030c1157c61f983fd0c11) (ReplayFast.packedGroup 6 0x1e4c3cc87872372217c8fb80b701aa35a205bc4bb0ba62bc427e8d7d016e555a27ec739292912ee7138d7907420134822824f2a210a7e164866301921cac25c82cb050a023c15f82cd053e387c6c78d5f1c4209c48c9879923b20a3c21e8caa853f183c04786390592032403a82cb050a360425d8d631aca35846a5829f053a4acc42687d12a0e0a3c6ad8399074235340b894d306cd12ee31c82c90cc6032439580b9051e0a341cc822509fa464c3c98787237210f46548e271b624a2425d866889fb0a3c1cc82c90cc6032439584fd1c5102e602982c90cc61cac16582bf059a1f4c3e891b921ea464c05c80bd1c4a38a40bb83eb0846467470d93d11c2d183e04780c91a8e183c1cc8d8101aa0a3c6b392350fa5183e6ca80c9011e0b24331872b05960a146c084fd887a32a225cc0d7011d0a8e33782310e6a1f0c43b88f8854332bc62d8cb10bfa16a465640758192023c10e8075057e0b2c12182a307aa13f46fa40758192087404786630cae0b2c16482bf059a17042e4863d0c721cac307823b00ea38947148d6305420ebc3828dd107421b6421e8d132b0a3442150c2a1097235ea150c04d049e518a03ac0c9011e0a8c2e085c90b9618f431c860f053a01d41e7931b00a208ec16486630e56087415f81eb1a8e10f434a83af05411a561278d670973360488f91f6854336546c886630cae1c146c183a10db2550c689873b1a2107ae1388425278d01d610e808f0c7203242e085c90c7a183c11d84b9087a174c16582c9050a0b3403a86630e56360410e828d0fa61e1c8dc85ef01aa0a840f586690d2a26cc4da91dc8d2b1cd439b8cb88cd335f48fb8d6485430a8414e81ff18be318401d8735014235f2307c2cb057e035c11e44fd9b0e183c6ea44b99b22183c6ff42a38b721972047c08f1bb90a4e3008735140d029e02993c6811f0324047804f0bd2190c32094d50b8217242e582930b4e1ccc16582bf047a087416684b9012e0134a3180a70546031c03a42a3809a025c0e982a1053e0a7415190d3137a276450e80ab13c20cb447440a78772029c8ee80510cd200fc27e46699ac6351c20b8d81278d13f603e91d5237a52746c944b9ac1a029c25c8d452756359a25cc04321821e248de93b11ac64d046c94293843a08ec6fa80d10196361c6d294031ae1023e0648ddd009e17a43218733011e37d4065804f052613f487a87ef0972012497c881d10461e1c8dc91d9218252541bf8d6689fb206c97c44b99b0e42846ea40bf882e174c42687ef0d2a215c3c890f504e22bc488680bf051e4afc1ba800b09f6017435c888c86ff105c2e9869521ea09c4578910d017e0a3c95f86b506ea002c27d805d11190a9e025947c811f03246ee808f054e0dfc6b18d47082e013c43f92f886ff55b4112804f277a4be440e881b237243d494491930aa6359caab8d7e86f7151c189c84510661582153c0c91bba023c153954d018e0c4c01f8225276235a2189cd492a523512153c04f1bea0a9caab804d0aa64f549638dd4854f354401f93b11ae109961d0828e8367457ca84408f84ca03243318657053a023c02785e90c82169c189837b064a0dfc0e984b904be05bc3858d3309fa355c3b3876903660a9c6088c0d091e2aca27ecd331ad6230c61544b9853e0a745f58be9064e0cbc5f68d6b11850dfe6fa814b009e174c25c837f1ae20c942f486630cae05bc3858d3305161f4c8dc83ed0bda36ac25dc5532aad12e602780a30f1a457c8ec85ef17e60a421bdc37b1bea0dfe1348db286f737041bd873305960b241d5827f053e0a745fd8be709fa2fdc16e83610746301440386790fc20aa21bdc04f0bd20b2c16481d31b8205b413f825b17cd0c4e2d3804f01920dec18985d90ba636f21bdc29f053a19a489e876711860dec197833116550dee14f829d18120ce459643138b4e1ccc14f829d09720c4c60b8c09165a1d643b387630ed2308460e8c1f18361ad4339929909864ff2189c4b90b4e013c39980c90d7620bc35784bb06fe0ddc1bc837b05161f4c8dc87a70f8e17bc1898c290eb23152189c6b72532278443791a5106e0c4c8e595468d5f1ccc36887630e9e1d6c2f78947128a30b4614884d262a4a64a2a8b9886ff12e406486bb105e169c02785e90e660a7c14e84bb0e620b8c94c89e110da21bc3ef837f17da30ac1b386ae86ff1ccc06483ab0eb237441bf8c570d5e2fd21bfd47f06fe32ec3cfd21b05151cc639980c91852257c3988c5307561d6443e86b71ba231548d5837f235e503414594d10fa112ee39987670ea61d946168c270f3e12ec43e482f8b4e1ccc3fb87fb10e2221494c879f0e6330a43b187308f3f1ccc3b387651ad6309c29795468e631ccc6148b3918a61da4aa384c318911aee399829d18162cac1d587590ece1d8c3b48dd1182a30446098c0d0f3e1aec1bd866f09860c3c9a286e289731ccc064829f053a0e6425c8c0906de1cc460983670d6e37443cf830f0fea222c40283a3204e30443a98765182a3034294940e8f3f0b2c164829d04d209fc5fb473186de1ccc3b0874f0eb6303460a8c1105d20e8c40184bba35614a49fa44b98732169c027873305ba12e41b783a3100e200c40287e110e21fcc8d58837253212ec368874f0eb617bc4ae895f18aa213498a945527e912ee027873301920b2c16482bf059a)) (q (ReplayFast.packedGroup 6 0x2b3c55dc379052e1a5c07c82bd08ee06140918ab796ce12145b4483384121a5c431884b273203e407f883315952116056860304b920ce43188451066151c2d581d50cf61582559cab3156e2aec2d48b091506123c5994b09865a048c8248fb3052218ac31987d323b2411481e91b9104610cc216874129e52ace5958ab318222c245fb4ab796022adc55dcb3901d22aea55bcad116662adc5fe8b09841645e2580c32d065e2cec8b18b3495a341243a082910fa646e42f890450c0217f46274aab95562f245e3848f153d2aae5688b0115562abc0748b2295572aac58e80e915512aae5558b1f22c62c946988f2c95570cb48248741091e2aac8b18ab096032f545e88bd3162e458caf48bd695a3218c42287df15a22a8c5ea848f17a12b4633d81d505520cb458e8b23091e2a0255cc72b0c3e1cb436084ef2b1230ac55c8be3155a123c5ed4ab995a2311c628848f15712b465688b011a822c2465e8c2d176d2c065808b0f977a03a45874b018b5e30e45808a97065a048c8248fb30a6a18cc81e4c399872123c5d74c39a2f2081c2478cb695a3328c66d8b6d15a230b6103917898572b8467a848f19dd30a6178834f075d309621b8c218b7e0f6a3f5c5d9012a1e343c287752b861faa60fc04526d5305e2a785a1077a00e22b1d0792b6e3fba003c2672562176400380012369157e2af86490ac530561338fde9827099c80c4c0d84ce09c480e4c0b865e2cfa4d9d015244e3dba4b2c9b312c9301e53e8858980b1e3497d4c03838a527a600d1fd25f52ffe20c91c0885310542144bfb8a864fda5f4c12d17d205347db4bf5838213a25f9c1bf01192fa64ec814d008605645f485431f5a02843c3881d269e08b449d8fba97d7187c3b54be99d4a3f0a4fdc4150a5a4702096c9fb029a056c09680d71cd118ee42d8e4e825b04b40a689fb0296035c5f4840700862fac7518e6b084618ea5f6d0f50ba61fac008910c97d71b448f7863ba562397a096c0d717d605342a089fb029604b47368e6f0e0250f4a7e94d71cd6129c31d862f1ce646143948e710a5649525f5c9fb029a035c31c8e6e97d3033c72244918d4a12425f3d44d09d12f2e133912293f727ec5ccc053238527ee4fd814d1f6e033c79e49fb93f62762502cd3d1a7e1d0c68749fb829a27ec5024b2f822e010cacc4a05aa563f024fdc117029a010c8e280a10f0e4b4c40e8f3d1f6a532c9a78fba93b305340ad8fb8936726cc63d873518f126ce39e87391935259664f8c7d0e8632724b1c2f105f207f2092c1250fd5257e932913a92bb253c12895f080eb094c9f690a900ea280a4a7c6ed0dfa48ca4a3c4990dae498a4a2d2e90519250635f9204927f0b3c16082428c370de48d7818508ee1fe21e8c7111c9e186c1f7857f09fe11841e8493b8946505a49cc4af0285248603483d70119230e11293ce8eab1d54395488d8d6e0c42440c2f9041e08f243fc4350809215e060916c905f569c92f459b80e6166c1e7482184d24eca3f7c52f086608bc87b4791a9c2028205fc271109a215c8af80bf0fde1e444118af1051e1cfc9c747318bb20fb2385c85f1c9d1376ab980a089a7137426946bb85d24c1235cc2fd0d551abe1c487a48d2b19e419a82a88cd31a049f84667895a145a32ec35f22b9183e3419246826704cc18d42f78d060bdc15b410d821a4d42306c46307de0fac294860f106a13fc306934f07834b241e0460f90424d3a25dd0f50b190f5601e82a7a7d61e2480082a181ba533a14fc06f288906ce29d8197241d034e037937b0b6e0f4a064c1b3292902e644091f68093023c0678048816f00f4a7140758e6a282a024c2cb05920324142808f0cae0afc16680490172169c6c08075016e183c71240b7811e012405c80b707aa0a849478dd480eb03240478075009202e405b83d50542360425d80d30bd2169c33386570ae637541538581053d12ee16582c9050a12ec153855301a635ec70c8dbc897717a42d386670cae15d46d782270ab22ffa150c08f009202dc1ea80b900ea0b2c16480c9050a362c6c080c91b2616046008c5d044e35fc15385530bfa3644ac7928b10b502de02480b90b4e01d416582c901920a1404786630cae0afc05b84bb1b22351c31d822f0e561aac6ca8d81180e0a8460184370e762ff225dc0b7009202e42d382cb05920324142808f0cae0afc166865d045e014c0f58e250c761aac6c084ba8cbb02dc02480b90b4e0b2c16480c9050a023c32b82bf1ac63584138860f8c761aac25dc43b054102de05c80c9016e361c25d8d5089fb174c2f6884d10ae43d48fd910d0002028225dc22f00a607ac6bd8d81235112e687591f6816f02e42d380c90bd201d416582c9050a199c32b80b70ae6555a05bc5a70192583c6c380b70ab236bc9af81ea816f03242f485a70cae199c2ba960f1b022ffa024cd87011e032416586670b4a197431c85b10afe01d405b8049054e0a7c71195631b5a10949d98dba853f03246fa8271084a174c30b885b0f0e55246b840b79aa20324047865d0c7a18e403a80b71be902e603a808f01920b2c16482bf059a12e405c863d0c76387c6c78d5f1c3a09c4212919300a64f1c3c987992c1e1e1c8dc91d9051e47dc6bb9557009a154c6dc95110be242c4127832b1b9d02e6047843b053d02de029827103d602e414782252326) (ReplayFast.packedGroup 6 0x180c2a8802f228d2ace559825a815b025c05691469567159ca50957d29fa562a4eec1ad03820b6c30e86230c3e1ebc1c48759185202a4192833f06aa0d5c14a8845037a139c4ee8ab30c6628d48a380ad08212ad62b3825a956755f443f8a35913e122c47649dd89ce187c3ac85fd0c0618ac8a386b9011623f451a890322fa16a486842db87121d6461480a9064a0cfc1aa8357052a06b442281bd0e561b144ee889f05b52a2e33d86790ce62eec9058bc093bb0e243ac872b0d8a1ebc61480a9064a0cfc1aa8357052a06b442282db0916229c47648ad891e12143568baa84e703e41bb82970fe61ecc326830f030e2ea413986992c051ebe1c48759185202a4192833f06aa0d5c14a81ad108a0ea40e081bd0f5e23d45498b1d16d21ac417080ed115a2e8245ac64d11671f7457a48ad96b223d48ed8bb10d26229c3958d290c16187c3018baf04162a944258b93263a45c45d648a78cc2194422d47af83820e243ac8c29114e22b43d780e919ad22b614a88ad02460e243ac8c2901520c9419f835506ae06b44228145038206f4582888d0ff21ec44ee8be9015a058445988b493bb22fc3ac838911f756a469448b5815a180c77147af8eb20e2461480a9064a0d541ab8295038206b419f8145115a1ebc07c812301d2336435b861b09de1f3cafd48b38dae3b923d7c123096e2fa4074816119b21ebc3f9888c915b0e243ac8c29035a07040de8aa901d22f42358c3890eb230a40548325067e0d541ab8295035a211435848a787121d6461481c1037a229a358d5890d8a1ac2453c0eb01de2b32422c1c107121d640de884529521cac32886b32bfe229c46088f701d628aa453c4ef114e22b448f88bb1067048c41948a79146122c477484580560514305861f0c46030c42288a7115a122c45148ad81de03ac45848a7908a22b4453891f2bfe123c3408928915b22b448088a311c22374477869704160b84aff8aa50d021a2c4258905263a23ea456c3f309d2048c45988cd115a130c7a182671f5522ce07489bf2bfe123c34089ce908b23044e280e911ed11de7b6809f2026416caa78fec840f081c59b42bd91aa23840ea88fa852b06b40548355067e0e243ac8c29052a0af423b884519911ac63ac862305b5193634b8ab288ef0af41c4875901520cfc61481c108ee1a043268cc50916330a326c0a906aa0cfc07680e916ed11de3ac82fd0d590af6054833f037a0a5457186b115ad0a561c48759037a02a41ab8355067e0c9461484772b121cac305861f03820a545638a8b15ca2b0c5708add05c61d041058ad713ba2ad445985ad11690a5619282ef052a277415e42958d260a546048bcd16c2332c6508cc7198a03e4337820706fa16b445987410c9a2ae695486a6852b1a4c14a80e917022df458c8b79165a2d4c55585ad0e82580c43692989567082cb0148b58c964a6443a858688ef02a419f83890eb230a423b82e305de2b1a23bc1c108ed22ce2478acf15c111de054833f11661d6423b88b519ca277604485cb26e209448b748b58ca21984247848908b62b62459c9dd091e22ca23bc0a906ae0d5419f83890eb230a455c8ab30d8a1b1c32f8ad1091e2b8445a8ae50c3e4c1c23b8741098621fc10b82190c86531c561943d1f252ae635980a906ae0d5419f832507121d646148ab9159e2b462478a8a959f123c55a8ac715ca16b4339874109864ff43534ab981520d5419f83890eb230a4559ccc516f203a456e484581d22dfa419c0f90c3505f60748aae81530e243ac9031185245ec1d780a90d8e1b1433081b7037a06b416281c122e620cca548845086a05f2555c20904162ca2552c0f92731211628c84050772485a419c6bd0d8a1b1c3288661108a1c8c20295ff18c91696317856f81aa097223bc61f0b4a0ee416dc40510fe05f6301864281530e243ac8c29206206dc0de81ad215207048b983990e5a562439584ef0d82187c42280a918562ae42a985fd22c63a8c0be82db161e336a16dc2db08ee0cc41978b6c88ef412482286d70e823ec45ed8123175d0b6e5df8be5197e30b4588417d988e303c6288b0115a102a61c48759185240c40db917b037a06b485495890e56211439683af05b607048b980a902fa17f48b1917119ce330415e8add15162c2457242bd891e33920bec17d057a2f3458c80e915490af610486970c160af46798cc915c6329c431829501f211da15ec2bd198a123c56342bd84121a5c3058295057a03e42478ced194a218c23bc37d24290af610486970c162b7c56188b510c60df48a3884b0a221fc407f8ada82fb2ad460d848f183902a61c48759185240c40db917b037a06b485495890e562114305872d0d8213bc1d782db058a07048b9869d00920e645558ab3015218042fe817d2466451c28882bc82fb1cb4854872b108a18042fe860b155613bc348860b057a58040be42bd841220cc1bc82970d2e2b3c57f80f9057a11dc0c28123174e12145d6417da4d6380a054c3990eb20e246149173206206dc0e081bd075e0b6cac4872b0e5a13bc8bd81ad21521b043058aab1566211434e804904ba096406a80a902fa191c9c985671616451c01b92330ade258a585c1d304120de414b869709de1a7428895f9106619b42b78acf15fe03e43f387dd055203a45bd4aff961a2a5457f8b0b16131d0419c9048959f))) (q (q (ReplayFast.packedGroup 6 0x954127957d0c9a1ab4078812d061a0c2c34c80fb040e2db45df8baf152e0b8433c8273091e1f745de82a90b7a17245db81d5166d081e2d382970416081c5448a9101fe08f43f8884b10722a548b88a8e847b0b8c16f8a990b922a0a103c20b040e0bac55d420781f2082c14b82e10f721ed4133818681f72d64543848516ad03c634c829701f60de40788b51150e2d7c5ad82e101f224bc3fb87b9040608f455540f181f61a642d3820715362a2454b8a91125e082c07f87f7158e03c42de88391529081e2d3820716da0bac45246998d2e1a645d4420785c203e41bc85a7052e22945df8baf091e24bc5de87f70b92081c3dc48a581f20de414b820b154a1dcc42587f50b0e192c18740fb852e2c6c5408b21162e2c54592869901f60b84105837728de4522356c1230d5a22940a8902a914b05447c391d321711ab609188a70766104c45781510d5a3adc80588a51f2122be434881b21ea4a940a88f60914f229c20c93df02a2408a453c1511ef91ebe93483d28c9b19343d78e651f3e3cfc7d388a5844a21fe029841927911ebe3d78e5f24863e6a3d7c7af1f46554479d47af88261ebc7378f4500b2211611293c88f5f104c1d986ada5424f32326cfa11faa3f147a0954f1f51164e1c48759015a1b1c39586af0a2207040de843b0c6605f2293d005153105f68028ae8825b2c7458d8485150102b605691750d6102b63ac80a9071230a4192833f06aa0d5c14a81ad108a02b416d83a9037a05f426080d9086a23eca7e812d114913061c4869d009201b2056c25501aa02b4321412d85b60a54091817d0f5e0e243ac8c2901520c9419f835506ae06b44228145075207040de82ef0982130c09685270b261acc24a80f923b62bda2c9c69d00921cb4395861d00da146406c928d27ce21fa293c759035a02a41aa833f028a1ebc16d829502460bbc2618389037a0d5c6148527162603a466e45278f5e0b6c0d680a906aa0cfc0a2829502460bbc261817d075207041c48759037a0d5c1928c290d3a01242478ad30a4e229c328872b0c6601b406c452782463b82096c5270c9a04b4772417d85b61ebc1c48759185202a4192833f06aa0d5c14a81ad108a05140e081bd01ae03440be939d0c8e187c30184e9228e40148d9812305de130c3268a6f135e082c2c9464d8a4e14947ec459382460bbc2618a7522f2232a177cbe91dbd05f6068838901520ea406b82db0f5e1d646148325067e0d541ab8295035a21140e081bd05de164c3568325028a229c0be864d01d22c4a326c1230986223432687f882fb0c940a2817d114f169c1718673091e229c55884c30e8223ac9fd86a6914f169c247869d0092048c07788a7111a0c4457b86b30e5a1cac3158ab51fae1462453c7f70ff221c43d8929917d214c40b0459387121d64614832506ae0ea417785928c9b1ec45f481608b270ea41ab83890eb230a435685930bea180c20289cd091e22ba2c9c69d0092019c3218ab50c9a0b642c9825a8c9b193439190cf114e535a326c69d0e5a545433542ef8b4e1a7432a866d0ca21cb439584ef0c16187c31588930a32519c90b80f705de1934459848f0aa32a8c2a88ad2916733742a88bd48c9b0124a1085c7267d0bbe074864d11660ddc177820b05c60b7c45a8123092a061432594ef0f6922d65579421153d22ce55085511589186e35b861a8c9b2c4455685518d6e1256091861a85df0ddc14b869704161f9c45942db8f5e0e243ac8c2901520c9419f835506ae0a540d688450752070414b81bd0d3a01241cc82db0c3e188c30e80ad092a195433686510e5a1464177806d0c9a227c54d8a87152e21fc8a383770d2e082c06c86032afa169c2a888931532485c171874101ee2ae2326c0490d3a188c036866d015a187430f829705c2277432680d90c5e21fc46d88d1116a23f2326c61d0c46187c14b80d72afa17a43019147120e236c46888fd0d6e193443e86e50a621b824eec2e10c46187c30585a70aa2123c5de8b5d16461a5c1058aa51096122c41c8ba30d162ee2036c06d01851546319862b015a1a042738a350822451a177c61d0c46187c3058b1715122d4446f8b6d041621fc8a386970c0655f42d382eb154a123c4258b6f107216f45b542eb85de0bac5b79421165512561c48759185202a4192833f06aa0d5c14a81ad108a0b6c05686230c3e182c3d781c1037a1544afd86b313ba2acc8a384350c8e169c24a8b1715122d445b68a8b05de0bac5b791b116552a2e34b820b154a212c41c8b6b091e482c5b744958eb2191c30f81bd01520d5424a8a97091e2ef42e38b96892b02a41aa835715161d6432395fb0cc2188c30581ad052a06f4192849515852b1e34b829715362a1c5408a99125e0ddc10582e328dd2b0e2d3829715862a1c540837704162b1c17182df153246c45414ac78d2e0aa43ee88430fce162c07b80ff077e11ec5484ac38b4e0b8415487dd1086123c561820b0c9a20e4591920b163d2b0e5ae85c716a92ace0d68295052e0e243ac81bd01520d5c1aa832518520e6444f88df11b6234447e825b05c22a2c0e9864d24f1277630f87590bd217f4301862b228e1ae446f890711fa240c8be808b0b5256e22a8c3890eb230a40548325067e0d541ab8295035a211416d80ad0c3a188c30f81c10d3a0124391851913ba110c3358ab30bfa) (ReplayFast.packedGroup 6 0x3c4406380d11ef23a640208a5d203d11f67fc83b920ce48dc97d8e990f0a032c87a864d1ef110e60e3822523450f8621c867301ae00dc01183b908fa283434683e124962c0c2e189bf12a207f42458a2e88fb0ee406b8e99087211f41f08699022e00dc01188c1091223249258b030b8622c40fe88a90916231234cc0d7077210e4833847d07c20fec1dd93790d32118c9c190848d3300dc0118a3d091229149258b030b8627040fe89531482122e0ea8ff888fb284423e848b141e4f8c45c44398a7a0eec1dc847320ce42142318439141d19ce22880d70772035478884570ce6052c0b390671d323f0c02c803d01ba045c3c0468d945628cc1dd83b9091e120c45d9379144d19ce1fd83bb08ae116c34394fc8c9b486480f461b91ce275c1988a068b27026425695ca8b1307940f880388aeb01a4a8c455d96e6154619383351701149e59f8e611685144604d84a92a95143624d81512139133e22981170a5e124a1a5c03502860d2c0a444c182ca063c36044598a66133a1c5d04d26410dce41292f8861b11d4abd921686174e7c06c42ef8ebe1ae2171c4ab27410b7e25693a0856730347bb42b1884612648cd429583d609c4000912084e71af433e874d0e0908fe1a9876305e252ba11ec67f0ae5081e55e848b091e32420d5c9b10e8626b2099c4af2add04b6096868319aa1a0468a80ef03622e72096c68319aa2bbc34080ed1a2904862ec894481f3048407c811f1a5a34040968d2f035633543a1866f173a0ba411e86a702662bbc24684871a2a346c9418bd90d76200c3f9888d19d60d148248207058a14fc8ff4207847e4a8c69341338b4e19bc17a823f1a4e1a340f985fd040e0acc2ba8aed10fa0d143328d150fe633ac09982e317b108fe4a585a9186e34ac109823e847b1d0c174887722b64c145ec823d0e860ba443b915b260a0a545ec420783e60bd457682b31a2a0d1426288eb19d506ae6968d01025a34bc3a1866f173a03e408f82e9040e1a9c43b80e922b62bbc98281ab17b1081e08f8b9d040e09cc5ec4295891a121c1858d1484e703a411ec1ab15dd081e2d38d2d01f22e740968d2f054a34043a1866f05d21aec40387e10552074c0748aef040e349c11e85a9186e34ac17f9390840f169c2fe8576825b047c3b08601025a345426c9368825b04b408f4183887a191a096c12d19aa03bc5ce4133891a11fc5778d1b0a1a3f4a096c6010ec22894511868906ba0a5207cc11f1a0234b40908b9d01f234bc1948ceb069a32cc1998cd505de0a1c61b41218372047a07cc3250e860cdc19a832b173a335467581b515de03e41708c3681f30c9407c8d270d1a07cc15c40f9864a252c43687b3025a0b0c1608287196604cc5ec913506e603e40908183016209f2096c207064a0e2cae7411f9a0209cc66a82df191a047c192812d1a5e0cdc1958b9d19d628241588651186e0a1c9428cb2825b34941778b9d186e0ca4096411f991a09cc66a82df1a5a348408f835d23f2116208fcc8d1a5a09cc66a811f10de20dc6808d210e8e34bc3b5866f20920d141ad8ceb173a130c4ab4133869a04cc697833717390b7e4158d20823f348416f8d011a421d1c08f8c37061a323208fc483023e346a139cd2d1a4209cc22cc4891a29047e042811e84e734b46808d21091e2bbc3a384c10906346c94c82730ce60ba428887df100a1162288c5a7144a0aa40e98227186e0bfc9c8887288b334042478aef04e61d1c1748458898334b46808d21091e2bbc139874705d221dc8ad8459a60a06a45ec43778156096a139c333066a2e7469784891a2a120c270868704e50c36244894b1a2a349c0f98aec86174a0c68d42ef86ba5702175c6710d4d0b8e192835b06ba2e744468d2e82670d2c09942e183d24e9a16fc48f15dd0a563828c330d7d09ce22c84431a3508f666a81d51a5a16bc5fc8d2f047a278439987471a4203ec1438d2b196618846468601087a190a11ecbf91a5e0c9c6758c8d069a081e1438cb2825b0a1c675834d1965049e33f920a81f70b942a3820903aa19ec15487dd0fc6210c41f88630b12157414385d3083a382ca3285ee81e3128c27440b38f1e028a056c7b10ff100661c480a9075202b43ac86af0a2206b4277835506ae0fd475184af03820a540de83251852164c07880d1003202cc07d812715522ac426182ef2be61d0455780ef23b62a9a093c12305de049c57c84c315f9049e09182ef01fe125435b8b0517d214c477240fb95962a8c07f8550816703a40598be901f6048c1778ee50a663b7207dc485179d02ce5e88cd9024603e430d40198eb202b436395890d5e14440e081bd01520d5407d83890eb202b4363872b0c3e1abc28881c1037a02a41aa8019175e2a5c2428ba880330a541bb80a906aa1d6405686af0a220e24363872b0c3e1a6427783a9038206b414b81bd06ae0c94614820b025a081c5498a9b15122284548867901fe08f43f387730f721f743fa87b5055224bc0c3847d038e011c05994130126049c3d08018847b0e243ac81bd01520d546148a8905c608f42934207956e03b41038ba51742121c8ed8bb0840f121424788ad173e1a045d540f18b26012434e838901520ea405687590d5e1444363872b0c3e1ebc30581ad2b121304277835506ae0fd475184af092e0ffc0e08295037a0c94614839901b2)) (q (ReplayFast.packedGroup 6 0x380c5234879843612fc415830107c221e44658a030e8227e2465c7430e8a294a43cc3e1097e086c2fe882b06020bfc47e82f3047e232c43c48fd91921d0c45b48cb877a0eec1d086db140626ec83b873506720cbc50588e713ae136c348914c90f312fc10d882b06020bcc11f904304a209547f9824120323c2c5e58f7310f226ec50182c5077203b44f984871c0627d243cc3e100561d0c39c8a7b01ae4e7c31186449057086c1f0888d10ca0c0c49e88a9230a20960768950897f086c1f082fd05f2258414489670e6a25a400c821b05f224d2144c6011269086e25f823f1bde37c41f0821b129e410c1d08601126a25e44c488cb2b0640c4844896d0c22264210dc23f04362094317906d10f220ac1cc83b920c2104c4638f7300be40646098288918f00ac450c1ad018521e610d88250c5e08fc1f088790c4622841d09043118e26c44c782510482304c475c0cb1ee5231e10d88250c5e21e4311823f11420ee4830906d08260f843a288c71ee6017c468cc13278d231e015939f115e2842450c8af13e121e611f821b104a18bc83684bf278220ae1078243019609841dc906108263dcc02f93c6904b08fc6f78df107c2191443c88c7104a22841d0904304a225744158964918f191411f908910f20f84a588241019a50847b98271117726c44da87351359209611f83fb006a22ecac19043075e44bc1c383830196052441295b5133122ee6f78df107fa0fec1dd80d504a225749c58f0b274241dc367831906823ef40aa88d891430f845058a070e6a45fc5014879914208fc844864510f2191411f83b920c200ac01a903129520354a1e9419298e3c2c83b8fbd1ee60554913901891430e4c7e7487990f209c40678f7290f30f848bf88a4843712fc11f83e112ce21e444689490d5622c43288923043521e625f823f07c2228410d862312d21cdc0e08954843737bc6f88037005624dc10d887918263dca450c4bf116a0f8432288bb12d21caca5486510a7a1aac45048bb87c21cd48bf8960916b256c015838507120e1c49b89692782030c43ec611056512fe1de83b920a612fc4b385a1042e24dc2ce857f047e0f84015861f11a21cdc4aa8c13273e3dca25fc57f047e37bc6f883e1129e23ac82183a1118d08fe1de83b90b4e12fc43e88b50c02262c45d823f0b5e2864829894c847f22d42fc8601009212fc2d383fd07e60ef401b802300620ee445d85af047e1a7435e87ff129e45740ff88fd0c3e167247ec95b0112090211fc5f90c0201241f088d10e7a1cec46388eb12b6293c11f84372782191211fc2f9006e008c11f81ff296123ae1de83b90d3e16844a788db858644b2468c3bd077229cc8298968918f0ef41dc89ff20a6252245dc5f900920f841de83b914be1a7c2ce85a10c3e253c16182cf14d60ebc39e89fc916b0ee42d383bd097e21f445a88bb0b3a18bc30f83e107b6229a45dc3e1077229b453885af0e82297c50c8c25149d22d643e84bf0b4e0f8445a8a6d0fee29c43a081c1149d22d61de83b90b3a0ef41dc90530c3e25844b3873512d121f62d383bd077221f42d082c322fd22c64b3873912d121f625f887d0c02262243ec5a7097e0f84538887d14e61ce480289fe90fb12fc53885a707fa0fcc43e89ff024e0064304487d87c20eec1dc8745149e31148c288c714621204521850b08e5201634e86bd246512fe40284bf0b4e21f4af8915310e610ec457487d916a12fc402857f0b4e0f84300825110fa1a8c2d488bb10e6299c21b87430c8a232c4fe487d897e20142d3887d116222bc439469585ba1a52465d58320624f0243ec8b504a2180425f880507c218bc43e83a11196508443948cb9196508453b48cb886e0f84a108a5314061cdc8188a7a917716a4526874114cd22d62d384bf04822014458808910e522c6a1084bf900a169c01b8023077222c430088b50b5616b45318a1510ca46140fe83db0b5628bc50a8a6707f60fcc21b8a4d09c6089c25f8fee916b169c1dc894d08760f6a458c805130e16ac49a48a192c21d044aa48058bfa15fc45085a70af22012456c4bf11ed22862fc85fd07c24134450862f115a15c40f788b10b4e22bc1de83bb229a1fd4459c6f7206122c62d383e1114e22be1dc808907bd22b62d38241209a17e41f08089143a28843a1874113e2070450848a7943a288439a8a24914341342fc85fd0b4e0f844508644914b06ac4ce48a1931e262c4be8741086e260a446c7f912cd21f61dc903b0b02411a2bcc3bd006e008c990867f0af121ce50a85a9143920ae01b802310ca41340fb4825a112406413a8f728fef1fdc5384805931626242d689348ff325243a189608fef29b43a189fe8feb27c450e874314411f7e0dc8a568f67271439f89d28f63099c92247a1883e001a094c30902511e3e39193a08f0328743b9c483141d1d7e45c848f14390d2e1fd834a8d771a240fe46ad8156275c473861b065a57044dd469987f600d4473833912be281a339c68f057119364bc832712e1122e34f82d305ae1a748f5447da91a218a1f0c3e120e611f4788848b1ef2032c74c83b92582419a245c3e120e611f478883b920ce104c02f901f218e4e8a23ec47d07c241cc1dc90670826031c7bc805f203e292c9d1908f0f26497c3d3814b02c605bc0b68fc320fa412406e849b061204ba23ecff908fa) (ReplayFast.packedGroup 6 0x40f4a9f8fb6815717f44fe860104a607541598fe880eb03ec3008a070bfa27f433a8253024a08fc1f083b927da01d4501829313ae1d0414b86b713f202ac1ca850f06b25814983860b0c5627d44ff883d20c2119483f40ab93ae0fec01a891b029202ac30d88e7073b048c7d642358b8628820f5c5bf0b7a1fd207dc5c103d60f8407d84c50d32171c5108739144903ee38785c1024a0f841d081eb047e18ac24a85b50b7a08d43a28a7114ce03ec92589d0846b07ac2e081250c5612542e383e107420e641ce8a57035e08d21cec5c1024a07ac31584950b7a16d41f0839d050e0b9411f85e907760ee425f89a3149e2934ac48697041219d42a386b30d92156c4ef883b052e210c3f38779272e03dc2339217147912fe0f585c1024a18ac24a85c707c20e841cc9367046b492c10e821b043a0fec011802b006a06e40df8143011a08d48718366892b0f841d0828707320ef41dc88a521ba5624a0887f70d661b2427782090d1a1b944658743097e142c4f38929148a06e407f849512091b9653b89eb14ae06e40d781bf121224b48bc88cc8d1b1d143a38a768b830f84092828703d60e6434685c1114a0e4c311872f0c8a14f4356c8cb14ee1d1c52b45c18d1a0f8411f83a12086049414381eb10ca17043a28865188a1ab44ca86e513891ab68c286ad145603b446046ad8d5a2684372c623087a1912356c0ed01de06e4451468d847e0f841d09043024a07ac262869910ca170439c89d3230a311451c80ed119d17064c789d10bfa0944a608a6683d708fc1f081eb1be237bc4a783d98742410a0f5c12507c21b940f5829d0d120f6434692330d7a1702262c73d098a2642346c3a11b890f6614e8399043a0d744a782d305ae18ac13f833a83d71b94092821d07c2086c0f586ad043a17a4011802b0d1a02341ec8d43129e1a742e046ad8d5a253c6a982251b4d1a362f4868d129e035c6a1468d843a1a7c043925c83d7049410e821b0dca0f841fe83f3077a00c40f5879f1b8a08d43ff8287207e14c441284571dae06fc3464825804600ac04683d90196034481e8f631df642ec219479f87420f82372c125043a0f8434d91012496415415f821b129e0e8410e8023005608d42e3808c8d5b35441128da4846b3a1c1128fe8843700dc011856d03f907ae1d08dc0824b07ac092867d0d360ff41f983bd077600c4880924b20aa0afc18088a90ffe24f422a8824824b07ac11a930f07c2086c09286ad12c2172c50e46ad8e7a25a42e58a24824b049410d89490513172c4f841eb824a086c1f081eb05111a6653d873914ed0a26092821b07c222342e3894c846b049410d83e1005608d44a489370512259c458874512aa18ac9b3864c851308d4144464d81860a2a149ca030526282a262c7430e7a180453f4235824a086c1f08235098a267432685c9114919361f0864d136a1a74024894e8c9b1cf42e489ac898b08d4092821b07c2131432685c90d311936015869d0c9a253c061960a8d330ef41dc85c114160124315904f129e27fc3088df88c9b18ac2bc45c18b821cf4300898a8b8318044c84579872a0a0a262c12504360f84015862b0b920a2c0618359097e29dc3a3873d14ae4d9c53f44bf87c2232c3a1873926ce29ea1acc3e1140e280c39a874114164d9c4fc4235824a086c1f0823503d50bee2e587f48567281c055861b0d3201d44dd428b856630341348f5a847340541338f6e846b0f8410d8125046a08e4145880101a24982145c23507c2086c092823907e6008c1458601034602ba145ca4907f600ac01a814901860a2c17d900d1ec63eb413389991226048c05588dc85f70e84356428b92da25d43268f630c56303211cc3fb005600d412b85c9097e25e44c58a490e8e1cf44c189912152439c4ba814901861934ad9900d1ec62f2c77d4235843608e42b6812507c200dc01181eb046a094ca2381fe846b08e411a823b009218e406c802b0772030c8e68dd91aa635cc9608de083d7172c2e487f4824b086c1f082fb05f20d6409283af0712172c2e488a6824b086c17d8359097e0e641fd83b1006a0ee41288355067e051c0f58feb1fbe3e7426280950c563fdc13485db083a0a2c4cc88dd024a1f42262c3850af107ae10d82fb06b212fc12884c5074a07ac2bcc20f04fa032c44041eb877240444638f5b00be18ac0f5901c898b086c17d83590c560e9425f825507323f3c46384c51e1e2f2c7bb44c5997609a43cf44bf8b8257c21acc2fb05f2086c01b8023097e0ebc1ac835306ae271c024862b0bf2253c0ff8df91b4e35ccaf78db4897f00ac1c28389070e030c1de83b90c5618048278989132221f44b642fb8512086c1f089670c5612fc4b087350e8225a44aa83890e561cbc9b386b30d9213bc285890f1286254c07f84c505f6121c45444c587120ebc0dd8325092a235225fc21b12ce08fc2f483fd07e616d42de82fd12b618244ac85470cea156c41f8883097e22d41d744bf85fa0c941aa833f11aa250c35b86e5098a476c4a842ff81da22da10dc23f1bde37c41f084bf0436253c3009043074225e210dc4bf05fe57c410d904d0af1086e1f0823f043620ac44682f312f20e84465904303720db2415c967140e0c0417983a114ee410c3a387df06d90bfe25f821b058a0ee4415830105e60bfc43c8a7713a223340768a37090e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d601883bd061619fc11a8572861700dc011924b03fa0b765818a2085b719fc2bd42bd931e0a4e10d803107761c2433e87030d860d7c1b0829305b60af416e89c9149a1d74462845d01da28ba16ec35f06c225c41af8361006e008c33e82db03fe0c9416e867b013e25d47d789352a4a3fbc7ef82a90bb21f742f787f310a64c5488a933285b70ef42b9857b0b8a510a15ec67d00621c0c35e821b0e120d844c842938cfa00c4381870906c21af41f0873f1321086e055803107c2239c14982db120a086c3a2873f1212243433e86bd0e05086e16d89050436492c470421b91ee0b6c482829307760a9415e88a30616242433e845d04350c2e15282db120a0a4c05588e700620f841de83bb0da21ce4aee890d06ce4534340821a857b0b6c482829300620f8401b8023188a1d749f889090cfe027c2e486d703fa0af47f742db852602ac473803107c21d0c3a3873d121223dc48687510d0e23bc24688a3037e23da149c0ab11ce0f8414982db120a1d1c47b84d911de12340df88a285b702ac473829300620f841de83bb0d360b6c47b873f121a0bf602486ef04e50b6e05588e705261d7445184d911de0fec1f983bb0772543c1629217090223ca149c3e107f60fcc1dd890909d61d0c48282858d02116a11fc03700461a1435d421b81da23ba055c0ab0436171c142823f0b6a0bf401883fd07f60fcc0db81ad0382006406a851b0c8618a4a57835709d20a4a14bc1bd01190a1611f80310436097401b80ab0b7a008c2e49144847f02ac10d85c712f908c61c2827c8437086c4c581bd038222ac2478982843700c4118856f046200c410d80c704b9086e018823104361c240e081ad037a006444a82590062190c05583bb077208fc168838508f64f042db8ae8847f236c1fe803700460ebc13e926f12c5086e1f081c1043508c61f081c106ae086e00c823083e7143c53c40ab806202ac0f986470b4a18fa0f9c03122de25f2092c3bd006e008c2bb8573055e07da055c03107c20fec1f98035036e06b40e0814301560d5c274812501f60354323412587f623dc48482db0e6e2432055c8d907e6008c057803507f6050c05580fb93b257da055c3f307f60eec27284e900eb1a1c22d403187c208fc03a803101f641b40558def1be2253c1fd83f3004600d40db81ad0382271c27481431e1641dc7de853302aa23da055c3e1047e00c403a812501560fec01a9043295e06dc0d681c105fa050c7de814f120a23dc311873b1219049611f83b90062418403a83fb006a231c7b981b7035a07040a18fbd01f641b4434881b21ea22248c892a481f718bc055c031047e422405580fb1ee609c4322843b133d03ee05588c700e902ae0188281019e1912018c03101f602ac315807503e60f82018c12501f602ac03a83e1077a0eec018833f2be215ac8a682848063086c09280fb015601d41f08031050b0704118c231050a296c39a8a56850b1cec3a08a7e846329dc53d873714a500c646383fb00621ac437b421b824a0c9407d80ab0c56012403a83e107fa0fec1dd834f067a0d44af885bf043607cc463827f05ae06f42b286b30d9e52a42778197038208c45108741131508c649288f713be20cc46041f385020a2c4d889ad0e8207044d1412581f602ac315807507c2049417883af295e0e24463828b1175049603a88db01f618ac02481250b7e07cc10d82850516267a10dc3fd07f60eec169838907061b3c2b241f380ea236c3158230824b049410e821b0c5601d446d80fb015618e41f081f3046352b446341f387720a0414589a7132a26c44d681d50e823fac7f68ff71e9e017cab340fb8c7218ac024807501f6049410e83e107f60fcc01886010bf207cca0e95251b4e3fb47fb85f31fde50dc41191d929223f7a055c62b009201d434d82fd015618044a794af118e0a2c4b640ab80ea0bf4092821d004600dc024869b046248cca898683024e18ac1fd8035052e0ebca5783870706231c0a4828b134e26540558998852f08c403a812707fa0fcc30485c70c7218ac1fd8355074a56ec3aa81ad0382146c149d0cf142108c603a812707fa0fcc30483fb04620cfc00c86ce84630bf41fe83fb22e642641d74075824a03ec24a8a0305da1a4c1f0830b052601d411f85e90c0217f43158a0713fa0d643a0866f123627e425f84672b1250444ff86c90a1608242a389d713ea156c14b8230897f00ac326899c892b01d407d84658b8e27c203ac0750616094407d8125047e3fcc23289bb03aa17f44fe446581f608fc6f780751be2253c503830b07c20fec01a8865068a0d6c50189d711ce051c3a08fbd13f2048c0d7891a861703ec4bc407581f601d44bc41f3806e008ca03407580ea07cc12b423186f220fc07f87e883e703ec3008a0708ca01d4092823f0bd20f8401581d303e627f42af88410f8612fc4ce849514061d0411889f900ee10f4185449588ca21942da8494897f08fc0e985e901f611940f989fd0abe20ec4218601140e04941f0846713fe218c30584952086219432286db14060a4c83b8741282214dc4fc449581f611940f989fd024a08fc0e985e90abe27fc42087c3043a0ee431c924b1406173c176932300ee0f72233c3bd077218847fe4465824a087401b802308ca17f40fe446580ea095a055c1d52b6501d607d812507c202ac03a89ba8567) (ReplayFast.packedGroup 6 0x9ce0a583f301f64efc06a80c7052609cc83c81511f7d0a4e80a81511f4909ce1dc827320ba3fbcaa78f6e84e70ee40a88fb51e7a55447db41eb819a052c1fd83f309ca07ac0a583fb006a05cc87381430fb209cc14489b901de276a144c329073909ce48b80ef123d07ae1de83bb02e61a7402486ee82e728e407789d2824b033405583e1140607ac0b984d9146604941f080cd0156280c0f584d91466052c01883fb006a086c0a3825f01d6232212fc689053a052c1f983bd07760bd450482b70dde4efc6cd814d1ae5086e34486c306921c120b9c3bb270e00c438480cd02960ff41f980230436484c0b9835d015e03ea10dca33006203343818689024907ae11e869d0d7a012491986870d1205ce519812581de273a066c0ab00620f841fd83bd006e008c1dd821b019a04940b9827304be0a240f584df09c208f434e86bd00921bbc8b182bd03fd07ae01b802305f607ac0fe428980620f841398289077a15cc342812503061ab2144c25f04e605cc09280cd043600c41f08037004607f40ff829305121ab42a0864685131d1c1de83b920a6137c1b08289149e16a41ec429384be05cc01b802303fe033410d803107f60a4c26f84e106c20af698b825c85270ef41dc81730046097c01b81fd20a609cc5368a630a8e273c33d81d3024a00c41f086ad14ee1a5432387e3086e20fc439856084bf00c41f0827304360334092825f03721ab2139c173006200dc011942129ee08d61de867f0b7a15ca0b9c17305ee05cc09280cd043600c41f082350e860a4c12fc3e109be0d7c3449169047908d6018825f043505ce10d8031046a05cc12fc377131505ce11a81730aa609cc10d80cd07c2049435684db0d2202ac01883bd07761d0c39e8a7f229a097c15e836484bf097c4c7427387c2049411a821b019a137c11e869d09c200c41de83bb00921bbc13987471316097e0b7825e84e728ac529848d08fe23049f18a3c847b08f452d873d14a508f63a3873f14f508d609280cd043600c41f0823509be19f411e82db04e646c44aa873f12d10b6e34d80cd077a0eec37782bf220108f611a867d0436033426f81730aa6049401883e1047a198c6d2870506c2549211ec67d0d360ef41dd86ef246609cc36187b303aa3fa419389df0e7e27b211ac173047a274451082351606259a11ac0cd03aa08d42e38ff2846b0fec1f985a7230a08d4271423d82e60494066821b00620f843a2823d013e1b6416e82db13890b76018821b046a0ddc4be42db83aa05c47f4423d824a0f843a2942112aa08d44a64173824a033410d803107c205cc1de84df047a536c144ca4d0e8e298a11ec3bd07761a6c16d8a4d0e7e0bf45354173824a0f840b98a670e861d145318a4d142a08d61dc85c7086e0f6a0b9c3e1006215dc05581ea824b02ac4bc8125019a086c0188173024a086c01890d882e705cc12d4125843600dc11a8023047a521c19280ab13fa0a244dd867b05ba280c092912685130d6c4bc423d815608d44fe81d31132033410d803107c20ec41dc823d140e19d404f86d90da617ac81d8dbf1b8625e41448a030e8227e426d89f305ba07a44a485af20860bfc4ff85b713e10bfe2bf85470b9e158421b883b207a1de4209844125a10b764fe81d3077a00dc01183b9137607f4a0f904f0fc627fc41f85a90a8e1582144c23d046a03341fd83f3006e008c14484e30d02492c8d881fc851302ac11a80cd0436136c4f9828910ca311417f89ba851300dc01182dd29ed08f611a80cd043602ac26f84e113f227cc0558037004608f42448a0322a6541211ec0ab08ca12245014235819a086c055803107c20ef411a823d09be1a1438289f90ae61af4505873b0b7a280a11ec0ab00620f840f58a07013e1b641de90430ae619fc3528a02846b033410d80ab00620f841fd83f3077a08d41b081eb2266191c271843713e108d60558978819b086c06680ab046a281c018870906c225e211ac0ab00620f8411a823d0aee27f42b186d7013d08f61f08031046a0cfcaee80ab05120b6c4fe82dd047a252216ec5cd13e10a261f08031046a0cfcaee80ab051202ac1f086d10ff208f40f589fc847b07544bc835b137508d61f080312bba1b440558037004608d411e828903d6521a11ec3e1006202ac501874113f227c421b8646846b0f8401895dd077a049411e83e10062577401b80232842521a092c037004616f42e49486819b086c1f08031046a5774092835b06a20b74127830b006e008c015809f0dae405478389b31d0248842a981fd060217241078647019a090a1a8c3e10372232a19fcff50dae3fba185c3b920c61b5c82e42dd80620b6c1f08745013e1b5c7f7942105ba158c2e389bd03aa253216eca4d05ba171c50a42dd8062060a092c3e10062049416e82db0616027c2e486d71fde56dc4c3430b80620f8404f86d71fde00c416d893524965492092c3e10062577436880ab006e008c185948703d60492185c03700460b74826918703fd0b761f08743131508d610d823505ba00c4384836107c2262c3a3873d130626443a8868712fe12340da88aa85bb08d410d829307c10af6018837685271a343ef423584360a4c15e823505ba0d6c9f642dd846a0b744e8803105b6299c4b381d51fde0c2c3348453146d0c2e1dd830b0d021152185c8cd01da28da16dc3bd05b5)) (q (ReplayFast.packedGroup 6 0x48cc35986cf0dc61d5c22d838687e7012401883fd0c6218a438d8df124650f66085836100920bec01883fd07f600dc011803504c201840fd81fd290e093c1578345028e03ec1e186310c4637c4afe43c3821610ec1dc90651e1e41c45f4891481f7174c17f841701f64be217fc10b0876012401883fd07f60ec46f08f051f6e48cc09286cf0e3a41aa07dc04907fa0fec40e88230f0e217c705870f0d9e03ec91980a31ae50186085843b0d2e00c439983b91fe63fac6d18fed0c62104c7fb842d0b06161440e8823103646e48ec885f101a4a24a4a828f257e382c33a86b506ea158441d91ab0fce1c64030846907850bee2bf810b05fe0d8417d43558cde00c439982e90d4e21bc41b83b106aa1b8c24c933a869354b478342f5850e280a16ed43b298908d633783d8821708d4018853f07f60eec1dc810b0ea60b749bc9382846b00c41f98461046a1d940df82f5117108d61f98461006228443c08767069208d21f9c3b9077652aa1f0c0cb1eed0d8621d836087b30ba43538887281d0e761dd83b90a2a11ca1c3d5d3115a23ba1c2c9ff0652279217fc2ff0b5e16ac536433f8d0a0cfa1bbca6120590d862e588ae867f0ef419f435d86c24dfa1adc6790d2a1ddc37043598ed20baa1abca7b14d6274ca91896882170fec085851686ab19bc17492910d4d0d461ad937e86971b24854940910ae0d2a1a4c753006108d64f88a11144a08d450e875f14220ee42448a0d28661dca16ec75f142108d639f83e10eb6288411a8325066a183c4de42358e7e0f843ad8a21046a22448ad888b106e1ad433b8a0d261a0b94173894d117217242be4235a81e08d427784f3123a0b74507433f8bf216fc2b9433386ea0dbc4f6430b8ce216a435341d5939e075453142ff94c616b452f42fd877a0ee42db859d0c6a0f6a17dc9610b52256217bc27104d23d7a17aca1d090e283a177c2c505aa090a175c7670eb2042c16dc2eb05b628f42478a4485d7230446484831179042e1fd83bb077211cc90b810b0a350b761dd83b9021611ea16dc487090a294a15fc6b706de0cac18742bd94ee0bac53342b7877a19b433a866f0af6298a14ec3ff25e10a4e1c995cc85130ccc2a8428582e22fea139c5391275097e2078830815f1ccc057423d808653e211ac73709ed040608095da8437101c3e5407380e64f4a0f5c67d05dd06ae14e943882e7109c69a40e78f7a039a092c04329d903be02194f481d3010ca7340cd87ee4a52057c427219d02ae29c8f1a80eb0e0c178833d075d00c6066814b00ea06ac0928031043602ac22b817281570f8401880ab019a049439c89d1015e03a446640af80ea00c409289d1019a19a411e40ab819a01d409280ab137603a407788b70cd227ca018c12500ea1a6c066814b00620fec1f983bd006e008c1dd80350cfa07ac02492330dde1b0c0a381f3015e3ebc11a937683e72fa477d814f1db107ae03a867d019a052c01883fd07e61c24381921304e506ae09280ab03e606ac4dd8a0700ea03340a5803107c20ef41dd821b2bba0d9c8a6868103d507ce03a80cd029600c41fd83f30cfa1af44028703057e543a0d5c075019a052c01883fb07e606ac33484eb03e603340928075035619a44e8823d81de28da0d5c125019a06ac066814b00ea086c01881f383e6027a10dc3fb07e60eec14284ea83e7033419b82930fb506ae46680e913a104969258075819a052c05583e100ea06ac5018a070e6a1d0450589f903e6438c066814b015606ac1f08075140e280c3a089f90e6a282c0f98031013e1b5c36c83fb07e6049448d83590c46267411e821b09d508f6015939f0471086e066814b015601d40d58a0707c2280c39a8a0b0062027c36c86d70e8227e40f9812512360e54287872d0ca20eec22d412593ae052c1fd83f30776048c7d68fb9024a0d9a0d5c03107c202ac03a8049019a052c1fd83f30d5a086c34e81f3087a190c871823d06ce06ac392872724661a3c2758544847b08f435641ab87c201d410d80cd02961ab40f9825f07e6438c0558031087a190c31181ab0d1a0d9c9df82890ca206ac143888d05e60ada144c0cd029602ac1b383e1006210f432186230c3e1fdc105869d013e01241fd83f3005648cc396868f09de143c27580c304721b5c372425f819a052c1f080750d5a086c0f990e3051201d4066814b01560d9c12f4289819a052c1f080750d5a086c0f980fa84bf03340a583e100ea1ab410d81f3047b06bc11e874313ce0a24494423d93d60a2449641f387f600d40a381f30285086e34c87430e7a29fa07dc14b07f60fcc1dd80fb024b21742754075819a052c01883e107f600d40928075053a1a2410d8147100a0af439e823d13da0b6c07d825f09b2233c2468a3885b70a74344880502960fcc01180af06ba0a240d78930857b0a743448805019a052c055803107c20fcc0118a0b0e7627e415e80af06ba1c2450484d9116e12344f942bd81560f8414e8689100a282c39d89f9006a03340a583fb0062086c0a383bb077203ec12f84d90a7622dc4f98473090227d203ac0ab00ea26ec15e845713e6123423f88b727c627d215ec3e10156033402482bd14161cec4fc84d903d50af635e869d24661a1c0f5c0ef13e501d61f083bb0e7a01d4066803103d61c240b98293819a052c01883fb006a09cc0a3941914f1) (ReplayFast.packedGroup 6 0x6aa1a7c0232ac90d36011927a80c7008c031434b8046493a1a2c0230c490cfe01186be8677008c97e433380464422189c023228d0c46011845e8617008c20242ff8046434a01cc02300710bf62ec9473245243a2114c22910d10bee2a7862885eb219c91842ed84ce0a6e18484a102fe49643c987a70f8e0a6c09842eb874231da15dc2bb24310ba640e82e5905a143216dc81d10361f1c87a880b001e443215ec37324310aee87a881b26790ade36d853320964db214dc013048d0a66950933485271b341904229903a1f1c65d420b889a4e820c2c04100b20ecc40d814710360614406869707890616048804100b2104c1d9881d1036207c87a880d237a415c95283c5264e01f4105837d01fe08a43dc87f10f6a212c2c3854907e24cc424d8184833b0674036428389464b9a12cc32b265108fe2a3831325dd08d61d0829080f700fc297811700f508668ab9106842b10548e44213a59a4d32101c6550969075e90483a123e507560e881fe82e7209c3eb41618f0638da0a3c29905361db2085c2130b66153207dc68b1fad0326011838f2aca29e2062c14d0fe6504a056c12302c202b418840618b76469a01bc023042a086401c40358e9a0a0a018c0230f4a56a4396402b992a324c2d58bf0804f0cd41ad40238046042c2e380268047008c0188637004d008e085803105fa008c0188769037a0baa011c02314da00ac538866f1312042c1b0895b087600c439989ff050e26a401a87570696188c52789e50c820cac35b85a70b7e23e452f886f17f220dc4e586e309860d444804035804627fc5388a6d02160d844ad82ed00621ccc1dc8a730ed60dd401a83370746201c61288711296297a01ac1b9120100ae011898914da042c1b0895b05da00c4399833f0e9e1d8c52f8a73129621dc8ad802b06ba2402015c9ff00621ccc9858385050e0d344d44023804e008c04f86370061009e085843b07720f6c085402382160ee4011843b1841008e085843b07720f740858087006a00c4318843b00c2008c2f483b9004e03142e980fb005600dc0ea86190e1e1dac0a380c902e603448f08f0483ab0ee4430885f0f36208c97c823520b5051e36f83b90bd2042c21d8027010e032c0a3833702e602cc01880d10a863c1a0b9c0310a8641a20a3c3b9140622dc0b9828f090e416c7b6958d0fa100de01880350c62042c062802308761ccc6df903d006e0324411881b23b2217c1bf80cb1ec500ae085836100c200c430884370eae0984018802b0ed60b6c1ce864c81f70d6401840c58216021c01a80310c620d8421d9071006e206c87a80c506b203ea062c3b920ca415c1f0403582160d8421d802305f617a42bf83b920c200d483683df0c82009c305842d01f6206c87a905711d5018601182fb0062018406290430c62411a062c10b08760184368802305f617a408580310e660ee406283610e9e1d8c07d802702e610b41cf839b103a208c8dc91d90bde17c414685d710c6210c424886d111e0c2c38b8a7a818b00c4836863120e1018636880230bd2042c2e9843b06c2032481e80611fda09644c3893503ae08948f28e8d01a23c12030c3b9021610ec82d8de106c201242e98031047e48cc373906907da47844268f0521ea42840638f6c80470bec01180310df2042c1fd83bd07620eec024843b0ec21ba46f88de123ae37943188ded1bf2149424c889b2675008e192810b00621ccc011836100c2031407d81d5028e0bec085836103a617a4018873305d20adc436886f10861fcc8d58837057a25644b389371072080c15d8293262225a215ec0310e66082443185870b16227453389a7130e192432585d50dc617b4426911922c251cc38a82bf14d60d2c4f141d580460314030810b06c20c94018873314c62584501898b10c6088c0ea884b068a456c4f3836f074503ee17d80fb05ea258207dc0310e6603ec0a3c9fd08fa252207dc20b00621ccc14382e912b20c2c43a8838818b0184085802306c203ec130833b0c16042c21d81d307724c9414580c507b903ee085802308760af42e980fb0e1e051c30c42bd8772105c20e905a828f216c42f8146856f00c439982bd056e1a9a07dc06102160bec1b0832500621ccc3b580fb132225a41ab8a0b14f629ac17283450666252ca11887681f7018417d80230bd203ec17f83b9021610ec82d81d3202611dc93980c50f923a348de910685ff0ee4085843b20b63c1497d91230f0a089487a8e8d046b42840658f6c81f7148430581d3064a17a401b881d1046206c8dc87c723b243d4a4a9273051a03ec112825b077239fc80880c521423d6a07dc6b500621ccc4c58979112e0d5411a4061821615fc17d802306c210ec0188759006a18c407d839905fe41c401b881d10461e1c8ec92fb051e0a44112806085ff0e64308828f0fa647640a3c7c7104649cc97c901281f70c94018873313220d3c1ab40619e1e3a5c062828a806f0ee497c842d0826419201ac0310eb20e64085843b0bd20ff41dc90610c8241b4314841304c24f0c216402385f600c40118ff300c218c47fb82691fbd008e01b810b06c215fc1ec832505f60fec011803503f607f4a43824f069e0abc1a2814707e60f0c2e980fb05fe184497c881d23724a24a4a85470cea158441f8883070e1a7421bc969050e282a1c3c04900621ccc1fe83fb0776))) (q (q (ReplayFast.packedGroup 6 0x3b4c05d845c87e7041c1f0d08d01763b12137c0bb0826206c406826f1e110f0600f9372820f4c0c08343758bc20f821b9c5db04d2493430c84970e1e147a083c3c10196041a0a3c5db25e5041e083840b013202ec20983bf1c820dcc1ba8e3b287a128c0d98e31061638bc0a3870f0ba238b430c87cd29910dd605d8e3d06e614a430684330c6e208c3858e4286e709a4717410781960dcc05d841307660efc7208e391c76065c97c881d104620b442f8e2f0bb609a492683750c32125c716870f0a3e479c083853f283224e42298e43086e38c21b9c0bb07e60dcc78743f3817610ac79843c187e6117c06580bb0826390471d85811c1e4be423083c088bf032c05d880f1c810fce1f980cb0176104c7208e3b0b024be497b882300a2217ca6382610c2e176c71743f3819602ec1f98e40806f00dc60b445da6a63bda22cc0cb1d8911061848972887325147764147a87a059c0a3443782961162215c0bb06e63c1a1fec7831d990fce71c934d093220749268e2e87bb43cc8a7439f860e05121b9c60d082614bc215881b0766528ca5f42bb819638ca137d4a71c1d09ae01e91c0845302ec9a98eec839b12a40b39256830b567c97d416980be43d440680bd06e64a9208ac4a9238d02ee06880c7030a08a40b481cd24be494c05d826b030a14ec08a8f7084d70614114816924be1034254841309d21b447ba842d103a3d6c8dc8ac0839b034406380bb08ba3d3a08ac0c7022a08a4063818502d212a42068413085a20748dc87831c96392456086d10db20ff427441158f06395a05dc0d1022a02ec0c2822902d2497c2099355203a3f7c4618e7e822b02ec0c2822902d2497c254925701a210341aa85e900be025c20990d526aa3a141cf9105207102ee06880ba81ff3afc93240bb81760efc1148185081a025c07f82bb21aa3af207fc3bf04520614206809705761e0c84040bb830a08a40b484a90826017c216881b21ea02ec0bb814301b603fc406936f08c2373486a8e9081ff104c02f842d103643d405d880d26de03fc276881f237a2074980826b04de292c1d992430229051eabc853b031e1b0408395a4822b1a5c048803f21b6051c3b781150a9607321cdd195220d0aeeabc833b0a76063c0839154830b03440c2423fa432086613393dc830b08fc15d8219030a058c063925f1f223adc92f93cb206908fe06382191ede292c80a821981a20e6c11f81850432031c0b1925f1ee90e6e0c2821902c6497c11f92e31d2908fe11f80c707364ee4726439ba772292c73f423f830a074c10c80c702c60e6c1ee828103a6104c1d9823f085a20748dc94971ec60a2c7ad824f05322b0425e8b3c87bb182c11fc413085a393411f8f5a8737292c9718e7e857b1264292904b2699061606882bd018e061422e42bd818e3d3c0c2c18510d2017c6e54185830a292c7ef80d1073506160c293b901a20f720c2c2bd086e06141f944379fde0f165309014830b01dc0c242bd81a23a540c28e8e84534c0c15d80c70452034415e80c702de03442068413085a20748dc881b07660f1472485d91582522c3688ea31ca50f16209842d1036203487a805f14964a949b7923107890af67228a4b1cbd08a615e8fbf057a0aec06880970452398c02c822f007e437c03e8fc1237a18b41a7881f1f8610a47dd4229818e08a415d816f24be0af401f8437232e3cea21bcfa514c23e72114c2bb02de497c15e80d11cba39b472f82290c5639c21eed3531cfd0af615d816f081a025c15e925324be031c8228f75203648648768436857b031c15e80d11d2a0ba680d82e91ee90af606380dd0126034415e844108be3d3c023843907ba396222fc45f1e95110615e80d126a611048468fe6888340741ec8e7e857b0aec0688097057a3d6c7a780dd0126034402384391c990af61a782bd26a63f7a15ec05f01ba024c1d980470882011c20990171cfe08948e442bb8432405406393531edd086610c82bd05763efc7d28a4b018e3cf215dd25f0296034406382bb0f46391222ac16d138d086606882bd08aa08640638f3a8433031c20982191c89117e9218e4888bb490c72642bd88260af222ac0d105ca0aee15d92e31cbd0b9617293ee85d329847fa42bd85d210b20c2c0b1030a0af474942f580be0bd2220d219038e1dc221ec0d1018e393221bc2671f7e0c2414d90ad2102174419d44058a5a01fa1fec5431cb50f160bb8e8508c2373215ed0191fe629847b94185818e06142098e4d04323d3a0c2c40f078a0ff415e8413030a10b21fec05f01220ecc73c804724320e740e3879321ea176c3b7881b1d2e03749a68e6306aa3a421e2cfdf1cfe230c31583c487f7292c80a41858122206c0c290f524323f7a1f9cff514c2406a1f0c4ad06150f761148e4887b3230caad8f5a878b016480e8ff71eee28fc88343c3a4323bca11fc81d0bb246e487f8ac10dba206c406881d0f8e08fc1e243bd895a179418543bba4323bda1dcc269254213e470543b184ce3bb21cec39d24310e7e7f2834f1fc501fe9dd807e873b099c6f487928737553c73f438784d24a6a1c2cf631e7a43e47ad437da21e0c2a1bac09325750dce0bb82612255008e011858886c3008c2c9435d804623ea1adc02312810d6601184d2820b008c082410d804604321abc02322210d56011926686a3008c28441ab8046) (ReplayFast.packedGroup 6 0x513c12384691dd6011c7fd90092b5609848d484738c563fca234c24715d63b9a123c24708d2300431691de88d32bac12344658a2a0f4a1ffc15509364f5a123cf07048e18ac785424788ca091c1ff934c8873118427f424788c6091c232822b0871119e8f8843288733c24ad582612aba10e2232c1851c65118e0c280d888bf14cc03f43ff903e46f47bd424787fe091c02381850efe3a72123c24707fd110690894c687ff011c78143fd88324cac96693428427084c889439d82aa3ea21bbc41525710616065818485eb099c95b418581a206147b6818505ea224c7f68f0520da0dce1138bcb202506160c2837306ee50f47628f4f1ee20e6e20a952686ef0dcc17a81850a220e743168f4f1ec63cf47bc8e9b275d0dce17a81850a22224c1b98377287a10641fe94291f3a05fc60a94fa86ef50f47848ee71e1614a4113839b08650dce17a81850a22224c1b98377069e533489a825712e650a4ad9437788320ff431694291fd23e741bb8ff887fb549c7f843739dce3c2c77d8ed9044e0ff47848eed069e53341b943fd883205fc1d892b68773064c8f44185873a06147b782471e9d06161ce84190772061499e8c1521750dde0a983768773549c7f7439d85ea224c3168ec51dce3c2c7889201044e0e6e41191d9278a3bb217ac04720b60bd40238f031ed63fac02292fb0f0e20741cd934f20bd0e6e20585dd06663ed48088267280250f481d4377883214b47c792ce86e7095c89a844085eb011c82d80471e063dac7f5818520b909be9a790aa848f568497d423f882a10647bf4179903a20b41dc41158816059c08a417384a251020b0c33f22b9024e20584a906ad017e2508472808f011c02f925f0c5605bc0b9405f80be024c04d834f08c9024e1b9807b1dba017c1b9807b0bba1194205833b01323bc4764921904ce1e4c3d387c7012650f481e4093829e05e49ff405f86e601ec791837300f605841b9846500f6011c0658ec900be3b74254816724ae18ac7958093207a11a4137409386e601ec0658ec9074208fc778405f80be106c03d84a101ba05fc91882f50f26053c3d3903d02621c04128830726c60e6410c8ef0808f11941b9807b0816011c04984a906aa0d5c7a98467048d024e023837300f60ffc0498377018e3d4a1bbc3ff06e6011c04985dd0816025c19d80c7048f01ec7288f8900b20e6a049c07b07663ba471b8edd00b2010431580931e4a37243be92d71de1011e205837300f60ddc1aa804708160d5403d906b0952107c03d80d102ce495c7748f2b08c614ac77881c724320e7413387930f2e0fbc3e388350a02091c0bb830729d10dde2ee840b06e60ffc22f8097067601ec1fe8eab06ee400a1fec3fd00f63eda22fc07b1dd238dc5308ef087ff0ffc1b9c3bf08ca11dc1b984a902ce062492b84790c5612a422f446988a211a222fc07b08bd11a602f807b130a204440988170f36486481784912065117e20583bf07b641ac836907308c61a946408d190c024614275437388d2117c23b807b06e640b492d8fa887fb017c1fe447788d21194205807b0bba50f4199903d1eda3edc8098153244d11a6065807b08d23a32239c3090f5511a602c8465013a2e243be878701b2102c1ab84a917d2435a073c1992165011e2349013008e017c20f807b07664e8c51f87951d1a0894073807887ff03441ff446980f639ec3c1900288cf032c0688ec888cb18ac0b943fda9e248c215dcedd02fe3c8a0b9c07b20d201ec83683fd02e60ffc03d82bb202505ce03d84671fda089c232903d02e618b4839446581a21192233c3bf07b601ec026925f0c5a1154839903d036e1a9436d83a119fa505467f446580f610dc1df83df048209545f743fd80f641b42f483fd00f63db403d80cb0ffa3a32082c54f0b4200dc08295908827021c42c417387421b6c29886a5046a05cc3a5421984324e8a1fec41307fa3b4403d80d51f150ff61fe841301aa117a101c33f04061c1a22fc07b1ed90ff62098ecb1d9e117c715803f1b921df43ce83fd05423b0a1fec45f1c5601ec764840906aa0ff222fc07b01ae3b2222ec7a9239510dead184371d5911666118c35066e2cc2226c08918e9104e0638412886f568c1138e7a886300e4215c44d01c9104e06783ff80f63c12171c35706c20b8a1f9cf270c5a3caa1f0c54503850f0e0038e7e82d30ffc0b443bb8f0e1f1c26e439fa9d61e121b9cbe9244d0aee0ad922680f721a440e8787218201ea137c40b284d08a61289516820f1c8c07e407b845201ea05dca4b1dd901ee03d80bb08260eec02c8ec5297e09bc216407b817601ec08382bb073d041e03d80bb020e104c15d8f2f0c5a3ccc1b98430857701ec99e881b21ea02ec15d407b81760eec03d8f06877702ec22c8e3287731494263439f94963bca1b9c81b21ea0f0a15dd2191dd9041e05d8107082610b440d90f5057602ec209842d103e46f406592df1c810aee1dd8ed2820f041c1f080bb057602ec78692f910362034411885f103a0dcc20983b3264e11847078f0907723bb21b9c0cb01760dcc1d984132a5e4be440e87c72372174c71c9485292e38b4718818b02ca38bcae28269092e0e7c125437381763cbc1b980cb1c7d0dce05d841310d22074411881b10be2034993846107e6065c1b98ef487e702ec1d994bb1e69041e05d810707e6)) (q (ReplayFast.packedGroup 6 0x7fa06fc09b009201a41e2860305fe49ac09f80df072e51d227cc09b007618b40248069078a165c010860324d60d5422b90cf24761514348900503860424172903d0866207440d87870f8e43d47b18efb145a403227bc81d0f0e028c77d44f39e72434457590c883230364316806f09e613dc25f819089ef0bc40d694af2195064630780d909ba00ec03785e90386062c0c885df063613dc04c8603004610ac1ab44f7969e2d045a68809168513ce06c806f097e036426e862d032a13b60d684df8906432a0cac0990386065c0ca818b0bbe0c6c26990492bca45440188603169113760378483273d136e5cd8b75065e2d92269c55d16c22dc41958b6287970f2c57444cb97e2576464944c99932325c3a18c76898f306c6138c491012312a262ca2914a2123445f44c381b201bc25fc483244112f603484bc89770c6c0cc819308e60b64335846b29490a8e5998bb317622ed4af582a316b1055e867831b035a12ec25e840502ae2ecc5bc832b171512f630f900707a512ee0bb904908ee24641ca8030892b2a14a8e8b4689231cd467f448f88d612ac1e9861f0a3d121e86782e482ff10140bf40279386009c52a4485abc612065e18bc5178111fe9a38b6888fb02cc20c8f7888ef40f48248535080911ce256949288cb187cb0083d288bf47a42a244298c3e1192202ca052b0a34ec39c8d0a878b1a84a2b417f82fe4122196d45d09150bd617a832d065e340c57384811a090cb65648ccd0902333a17accdf15aa120467042e585ca56c467842e585ca0cd41978ce285cb33141958cd082ab3c04aef8fb302aa416215bc2d904ab0f942cd415784aa055c799425582be054c7ee42478aba2dbc5b18b7110122d82115cb4f18162d020abc1571dc9085648188f1090e227a109cb4503b705640ae8f32830b3c44842958120f905fe6348c99066a31da076c39918d5029ea1f9269079900ee01d81851d1a00ec7f6803b08fa3db4530901280ff014c2119341125602f201dc03b008e3fac01d824700fe06140238e8b0c5a025c1a780c7056e3dac2029066807718ac123807f0bba50c404b834f030a03b4053825526ca00ec73c80c72b463fc420a8f9d23923d3a053c5dd030a091c03f8097286211f4076834f014e39f472e8e771cea0bb472340a7848e025c2ee807f286211f4076834f1fe21054053842c81db0614123807f012e1774a18834f01da031c74982271c9a3a44731817f1cfd03b6123807f012e1774a18834f01da095431695170aa6031c0ed822b0082084c20a82151f4a47247ad42158456010453092cb1ef21efc41184288427405c5308f7083b701042ee9431012e0d3c1128f7320fe08547de40ed88fa03b41158247012e177403f943100820d3c0ed862d03ba4d04530877b1f4a12ec80b41dd9ee211cc7bc41dba01a29847b140ed848e01fc23e818504821774a188097081e49ac149816f01da0f941128b3118320cb419492ac81db3d9c530900e80ff18ac03f818501da39e20ebc6fd0c1105e6366831c814f568c411881b23b243d41468179014e099c2c68f9a814f18b405341799eae099c7f140ed88fa01fc7f98f4f01d700fcab840a79e9a3d64ad1823480ff0614023807f1d1601fc12380a701d618ac20783550c5a0614023824107be4174063816d03ae08ac5328b3102a23cfa03fc07f030a3a3c0c2824701d601fc207835508fa398c1728e4c80ff18ac03f847d078901fe0208247081e177404b80eb0616125c1aa80a70c5a09540bc81d7045647547bc8f3d0a6601fc9048151001e207440f882d0f7646f426484cb2a821b44076944d0aa607720ebcf732116014c22f4179830a091c075840f0bba025c185806f053e18848658513090903ae0c280eb1d1e061412380eb0c563a449a6882323b2031c74982271c9a4f1473f40eb81d6091c02380c7047e08947b5805327924042075c2470c5a03ac063847e81d7091c053862d012e103c935862b0082031cad180eb0832014cab888d081d7010412a8f791ee63dc429982130866003c40e881f0f7646f4aa080eb0da251342a981da81d73dc423b80eb02f1029e0eb80a7008e0614745417982f24d3215bd02514c23dfa0ebc185048e123c23e862b014e3a1c2078355012e49ac24b8e8f0c5a0adc11381d71d310ade72a8e6d1d82055c15b417f883205fc17a448f8c56029c0c28e87030a0f94747862d1d6a151474c8c830db6180468f40e581ca57d2053c47d014d12260cc87270a39118e2318c26814f18b431595a3014d12161f283cc8907188414f447f9ede41d483e840580a61012053c47f09063dbc11c8419014d120e5328f7903ae3d8a23fcf732116410c80c841900a60e8410c43c5878a3dba23ec0c7048d11de7b782bd1ee1091e12384771fd911e61ca92fe88ef091c7828247030a3a34112804514d23a32234d23b24d5118e625873918990e6e037923c848f091c7738247030a11a473c42478c5606140238463073638d41238ea125f637dc3c39143103a0d3c9a78e9e87370614231839b1c6511ce1d0852d23e90e6e315818501b2091c0c284630a2202641a7840b06ae125c1cd8e6b1d7637dc130946888c718ac23195a30a524492231c46308d2091c04c834f1e1111a631595a3247d091e0c282471cf2091c2348eeb08ee3d54124847288ef091c2348eeb007a) (ReplayFast.packedGroup 6 0x80c4b285fb2492103c1fa85e909860da418380d90286083c0ed8b48841f57cc10541438316050a105cbe91dc907d62fd803b00c2094401081f505f209541214203927e0bbc12190e5041e18a20fac061007609441b685fb2636103c25f80d883b7076c1f98fd929ca43120edceb5045a20743c390d71e21049e3c387a7014a3ccc8708ee480c301840688061081e025c935803b0bba17a40938d43065a07d425581da83eb0f9409385f90c5a00ec0308253081e025c935925f02c60a4c9c681b703ea183c63595e5190507d62cd81270bf218b401d85dd00c2094c207809724d6497c0b182930362031c9c681b70ae2055c15a82c50582065413e87a5079618a20abcc6b2092579426441378c4654dc3d2412780c2103c04b803b04a6497c2ee825f067e18b405381b722ba24fc400938d07ca049c63a8c67064e31ba093d03d209214d46414061807604dc02580610ae2165c0ab91670c5a17f42fd85f9024e06dc0a481bd0382177c0fa808903ee00bc09c926b052608ac81e90490a6a578a0fac03b0b2e15c402585fb029201a41e6808d25ba078c47441ab80d20f1402591a10072082c9354157826e01a401d804b00c215c42cb81570c1e0ad4a8182c508ae17ec0a481750bbe065448188ed091a227a0cac34d085649aa0abc13700d200ec02580610ae2165c31685fd0bf617e40a481750bbe3bfc0d581f702ae00bc0df926b032a0a4c63141ab809618b477f85970ae217ec0a485f900d2078c04493ad079a187c96e81aa82af17e42fd85fd0c5a01241e2803b0ae2165c2ee830503ee055c01784bb091e076e1de93a0835700e450084f882af15140ab81c2832b4124493813908ed0646631903c829301a41e2809b2342052209bc03b00c215c42cb85dd009217ec196814902ea177c09b91670c5a049c01d85970ae217ec02481490bf217f406c81c1035a01bc1ab82e323a2119489a822b20925794af1413780c217ec01d8571026e0ad40f381f5058a036404c806f08620d5a09bc0610bf218b406c813709ba06520c2c46f021d05fe0c2907282c3007ca384149813611a209cc0690c3e0c441e941038c024b6a053c6010bfe058401040758b36029a030c03b00c204dc04280750c02348c010407580c218b409b8069010e0f3462281bf275a187c310859b007602141e28077009206c40e981bd035204748798457072e01d42ef8293054642cc86740758206177403a82b50caa3f4caf3830c826f03640d484de80c3177403086d1026e052c0ba81b70372026c31686010bfe0d549be833f027219740bf90cf18e231a41938c76826f018401d81370c5a18042ff8faf0292012c11b944703fe00cc017833f23c606441a181ad0282177c24a41918bba01842ff8601007604dc0a4804b046e511c0ff802f26fa01a404483cd0c5a064410185130a0e070a0c8c62d00c217fc01d8137029208dc0348089078a08cc024835509fe0f820bfd03d20820af481f41498bfe18b406c912f013213741ab81c3032e062c101413780c200ec31686010bfe00848ae833f026b007401781fa81bf10cc81e40618076064403483c50c5a01840ba81b7034606e409b823701124eb4310861f01be512c09a917f029104d604d804b03c206ac01c8135072d0526867817e826f05d40a5862d00d200ec09b860f22fe1aa401082c10ca2180c18e838306aa121a09bc45702ea18b41e2803b00ea04dca269249029242a4a2590cf080a132c8454137813617743018023026e4df203ac09b0092165c2ee80210d22180c91d937c80c318b40c880690076012c03b81d30bba018430780750bbe084c04681db038206b417883af295e0e24314831b0545084e034804b05c207840448403079a4b7401c41db8bbe18b4034803b009602340ed821307ce0e845a143e7a1162d2c5a685af164d084e2ef838283b7115c2ef862d0bba180c1c181db07422e1c54641db8bbe422caeb86210792084c1f3821503b60a4c9be43e7951a0f9c5c641db8656076a109d5d51775076e596828716a501d6030860f0c5a076c0e081ad27d20bc48b38075075e195436082d118c9076e030860f0c5a06440ed82e101124eb430f896504250bfe5c88b8f0e6a2e32109c2132091076e030860f0c5a0644034803b009602340ed82ff038612f4202818f219d0bfe316803b0bba15140d783331272180c92441dba092422c0ed95d70c3e0f2417f95eb2a42433a17fc545035e04fe257851e80c318b40c88069007604fc2ef8061038206b422f8089206245641e692dd0a0211fc17f944b045657945c9447f9216241a22fc061035a070409f85df00760644025862d00d21774010808d0c0645ec00c937d200a0a4c22f8b83090211fcaf5904288bf412484593492bae0c6e86783c90a39018609f85df032200ec316804900d20f1427b8237011208cc9d683cd0c42187c96e831b0386117ca3a83970642194403084f914020bfc4b244f9a09213e417f852689f3241c46f833511c90c6e0d7831b014e134c0cc90492bca454227bc5df0076012c316802103fa180c017926b0526134c1c1d03d209214d427b8432827f0644065803b0c5a012403483c509f208dc0448233275a0f34310861f09fe04fc915838302821b0453e44db89b633a4660833119a5140682481db09b513fe0c680a6827f012c06f944d1d72)))) (q (q (q (ReplayFast.packedGroup 6 0x41cc08e81358a524212097c4a522fe0b1423a8c45230a219406f83a105e9037eaf280df103a1e1c77d81f30145047617284d509a60a241948337199501d60158069078a00ec002840b0b2e177412882290e0215c442a954b00d205c41b684eb03de44fc1e9862100e325dc499828712d500ae002802b025e0d3a030c963299a0eba015c07100c200ec16482d1026a094c0158655026d00ae015811c80e3012401d8061026a094c002807505de01c4252813788ea0f949bd80d880e300ec129840b00e101d601d8061026a094c015811d07ca04dc934807501b257241e741378caa0b14156847526ea0f3208ec03b04a600142058597023904d601d80050bba00ac20585970c1201243ff812f813204da015c2d30055047642a807186ae0362030c03b0ae20014205859700e20b4c164885500c101c601d8571000a165c2f4802b00e2350c42a4071800a102c030c1432a9500ae2ee82d728ba09f468b4005807601c4025806104a20014a31862d00d20f142cb802b08ae083408e8127025e1c9c0cc81350cd611aca8d41358bba1bb418b8472825f012c12894631fb601a41e290f305b2064c23891e9079a0224924402b8c5a15140154127855e1bf4348402b8c5a433c038803b00c209440158089190500ae01d8071009601a41e2806104a20014a318fdb0c5a00844328545219e115c01583a521e6046e6478abe805700ec038800500c2012c22b862d0a8a09440fd802f004221941578069078a518c2cb85dd0056182493586ed0cd6112420983cc805700ec002806104a249240b980710096518c7ed8069078a0fd4015816503b500ae2ff83f5007601c400280610096115c31690cf0a8a09440108865055e492403483c528c6165c2ee85e90056433c2a2886501a225941078c9316920d1c26386cf0cd6113c0d88069011a0f2427985ab0b5e34e2015c61f099200ac845402797c22f7c39a8bdc800b00ec03885710bf6018431685e902fe1aac0028027074a046c6a18069078a17740de825528ea4df40c9802d23d1046e1288069078a012c2ee951104aa4df422b81c1035a00b493e878f0a35009e01d80d10b2e15c4025814900d20f142f480270236350c2fc85dd00d20f1412a937d005a07bc128836d06ca06d40d391e9091e04d208dc2510c5a1774a88825526fa00b401781f708ae49f49d086ed08e61c8c1a38a01041e235a013c03b04a203442cb85710096052403483c50bba009c0f78233009217e415a825506ca4e84073914d0cce11c432c402784a218b42ee951104aa4df401781f708ae17e415a81ed2742083c23983472bc1001601d80610bf618b42b8807102fe1aac0028545007617e4128862d004e07bc08d81390fca22ca08dc03b04a218b486781e303de17e406886f70b2e15c402581490c5a0d0408d8a5514a2296447a8735041d009e1d2803b009601a4128862d0bba06f48678457036e06b42fc8027098a079c6038038804f012ca8881f500d20f1406593a502c20dac1ee827d14f24cba002c62d0a8a00ec03082510bf618b403890cf0ae205fc35581d30bd217e400281ef03c60d9453c8405023627dc52a8a590d6a009a08dd26b0d9a06aa002c5f90076018412885fb0c5a01c4867857102fe1aac068859700960524034898124d604e424b840502360b440ca90cf06ca0db4183814b20e610cc40e87a7024e00140978fc28237012c03485970ae205241008457069a065453e811b10b1080612881f706ca00bc19186cd24d507d603483c50b3643cc046417f942e047611b82ab075204741824135a7420c5ca3a40718076018412885970bba01c410081f50c12012437e86ed02fe0adc23584ab294a4df4121813482ff177401d82510c121bb437e80490b2e0b1c33584ab02fd07d620781f509ba0362100c071007601842fd82011b420a8a0fac0710076018412885970bba07d4109860900921bf437682b5056f0cb433542b588d612ac28c937d0a2e009421442a3856a0362100c2010075084e030803b040207d403885dd1b420a8c196803b04aa039c10942b5a8ba0b8a151c03b058e0b8c06c425589560b7a115c2f902e507d6207807107ea07d406c4213a4d2084c28c84290a2d084e23882b6841b2194893802083eb479c31195aa80e300ec030820100e213b406c41d785f2080a038c62d0a8a01c20bfc5dd26fa050e1ab8137812e0362038c061007608040a1813700e218b40bf41378076018412885970bba026c935832d096212cc6d0923b2742075a038c03b00c209440a1862d0bba04dc30480490dfa1bb40c281f524d612d432d844907ca0f3498d807100360aac49f91ce83eb00740178afb03f624fc97f41378bf2050c01d806104a218b40f6926b0ae207d409b896510ca1aac1b282c10d9a0c8a0fac03b040203620f6c01d005e0e2c49341438bfe050a0c2c865234e00820a1c03b00c209442ee80490c5a17ec0fa82ab02860cb40c2861f071257ec10987af0cc20bbc23a41858bba00ec03081f502860cf419682ab055e17ec024840f07ea09442cb82030d9e492400d866b009206f406c81ad2196061413c41438c5a07d4030803b055617ec024825102861a7430f8a7906d2084c0f6893f04861ebc106816525b9084e00d9444828718b42a2814283b750949c0414380760184128862d03ea21942ee80490556) (ReplayFast.packedGroup 6 0x1a7453c80df038206f41c480fb011222cca3a81e1021a05f207dc04b003651da06fd067015e21940318545099102be63592b52075018e057905a8063011c01d80050046009c8338fdb0806012c01881c100c6022404988650281024e2ee81ff23160bea031c5dd2492006c01b82310c5100c601380310a8a433c2024031841a00ea013c5fd000a0f6c013402b800a0f6a011c047000a00ec01583df029e102c2ee814320c20364011809906ae1a7430f8031094a5284167893f072a47441a595ed0d064dd2011c5dd007600ac00283df029e050c114840b0c12036404983570526129404c804700c606dc0e081bd2076136c43281f103ca008c57440638bba00ec015800507be053c0a182290816182406c809306ae0a4c023906701f6018c26a810903d2136c06f4109a0c207cc5ca40fb8bba00ec114840b000a0f7c0a780d901260d5c14984a50132011c432810926ea040409a922104c203ec78f8ea7235242ba07dc69b04520f7c13085a301f65284172834b025a1cdc39f8cfe829f56b401d414380760014015804701b215c42b4840b02730d5c08fcdd910a900ae00283e30055030e78b852d1e25022e84b8533213d00ae08f803b0bba00ac12f80d9035a022c0608251015103061c4869d0c46030c03682f90035022e08f803b0bba00ac12f81c101160014023813904a203040a0d0cf005904e608f803b0bba00ac12f81ad01b2022c09c912f0042006c17891d1075d04e60d680d90076001402385dd0456080c00d80c3026f168c6189060823f00ec045802b000a011c08f8137027207a4830861f186104e601d85dd04be036404c813926ea24fc30180308273036404c86030c4600c41ca80c2826f047c53c869d00761774015825f01b2022c002861f0c4604dc09c8141127e0bcc03681af2c0a06a45744141803630c491e922102aa2d1209cd31b273e055a09bd2b505560da40d1922100da24fc00d411f80761774015825f01160014023811f018215140314135a0761164745822f20c104be1798202823f00ec0458005008e094408ec96520cd030684d90a51e3e42ac0609048820303640dc939f09b6098407d408b800a0f8c802803b0bba00ac12f80d910ca022c08087a5127e09ec1ca93750185040601d81010bba097c06c860306ad040643281850042194449f872c8183057c20a80b28117177401d802b04be0364084820d10ca0944002808b0c060d5c02380c10caa194408084b482130c04101410181b2062c9ba83c1247a050413081b9090e03ee8288efd23523a22060c03b0bba00ac12f80d9041a2194002860306ae469c9ba80c1294256bc2d1923c81831aac18182c300761774015825f01b208344328251000a022c30183570d36011c2d0923b0c52030407d81b909b640ea07dc1750385022e128860306ae1b34084831d127e4dd48e84063823e00b4ac287b6805b348468f87351a3900ae00285fd07be009e2a290cf1905008e086847a800b18ac2f48d430bba008c0158069078a001401386eb0df600ec2cb866b0946102c1a7802d24fa136415a40278bd2350c002840b0076008c1a7802f005a00ac28885970bba50f4a66913508e6128c29d84e31d46533403483c5009606c40d183b91b9a51d40a480fb03f9008e01d802b0096001428885e900460b3416482cb009e018c8d08e071b3a3634b0381a104fa2442011c02b00d20f1401d80050816165c2ee8023004e1bec37587ff10aa19ac01780690096102c0db81c109ca110c8c083cd011207f430281f6804f18b400280230816009c03ac1b717e9009e2ee80050076129c0158069078a12949d080230a2208a498986af0b2e215406580d1036e07040d684e70d1e461406f802720e604d409b9348804f1214097802700ea2fa415d8ec880eb14d40f995e2804700ac045803b004600bc03a804b0bf218040ff81fb05e6511a045c62d004601d401d8005081617740808609011607a409c9049012e00b40158069007600142888089023a0f340a181b909f2054c1054143a092100420584e3227e194419089b705ca04d46e34139807650140158a010c3e02249d6408b80ea008c0808139209200bc01d802b009607f4a0280050816022c20080690a2204740a1861f07a605240dc908b1f86054c4694149a7e6138a0a1c0050a22102c2ee811d005e00ec015804b03fa50140348143037206fc0468149029e085208ec09701323be476a8ee51e6e047414d4149880202641e4953b0c520b448db41438816100404b809909d2138c0a581a30d1e44fc27a907308fa3cda09cc02300760014015940500d2280430f83d3007650144938a012612100420581b9227e13aa08ec09701323be41338ed48203008c03a85fd007615c4354802b00e207bc04493ad0c3e2804824898d12ee0cd44b74071820201c4824898d12ee0cac4b940719402188c0384101a7ca01c2011c03b005601a41e28005081617742cb87ff26fa18b409c885500ea144420584a700d20f1425293a10c120a4c12f85e9023a037c0a1868f0046040496e814920e604d4219881d0f0e3c44051814f82a63f0a0a4c1490a4221620a4c40509aa0e840f982fe82871a4426b84d1048e0b94097c12f026f053c105412f8a6a2fa42958f22823b129c03483c5094a4e84149825f10ca45fc8c28c45058a11d4097904905ea)) (q (ReplayFast.packedGroup 6 0x344015402da71a094c8a9802c8063426c85582bd214900ae2f48047000a008c00c802922a6009c015803720ce180402380050bd2008c00c80990bba0d6401840378bd2011c0028023003218040238005005617a401180190e0200a401b80d88063102c2ee803b0bd2011c002802300321c0481d82eb00620e8434e861f12ee52843ff402b8bd2011c00280230032180401580cb0bd2011c00280230032419c01491530a8a00b2015c047000a00a406c802b006f419c81d83a1089900ae2f48047000a008c00c802b06be036483385450bd2011c0028023003200ec2ff80290bba08cc0259153010602140e1839108f218a457d8037020a04ec185402b8a8a00ec06c804b004e07fc0e8802f0bd2011c002802300321bb437e85ff0052454c2f48047000a008c2ee848b061619ac2228449010a2162014c047007600142f4802300321b44013860100422194014804d2306492400d809729ba00aa018c3a118f21cec63e402ba4be052c068816f07be57b484b90a7057a427a014c03b0052026401385e9008e001401180190c02008443285dd0056029c8338359019600b61ef8c8319121d1c63a402b807617a4023800500460064300802110ca006c2ee822906be032c1ef906118622e542d1923d01bd00a601d80050bd2011c01180190c02009c06c83db009607ec0e88fdb00422194af69060804f17a40238005004617e400c4023809e37f200cc62d0056001401d85dd0062009c00c8023005a182412880cb11b60d54025802903be48ac8c5903105a218a42d086650382039c04180e4805317740028027007600c400c8023005a182412880cb0916236c0258297004a00a4032830b12c60b6425581c1242e1222018c0190196009c00c802d00461774038848b004a00ec2b88569009600142ee803107b60a5a018c2330216462c08386290e4e0382013c00507b617ec00c803b004600b430183f5200a102c01385dd035a07048f6944b01ce187c391903100ce5284057866a804f012c00d8296803300b401180050076011c2ee900507c6009c018825f0c120944897813701b20d5c0cb94c70956070400c8204804f00ec016802307ea17ec0138603032e03040e091e6805b18b401680cb005a01d404485dd004600ec03680c30c120944023800504be419c1aa802d015202d404640c38076011c002806d0c06083406140e180ce19aa061cc8b18ea32243a19066815f115c09340758056008c01d806d005a011c00280a900ea419c05780b5943e27bc3a18a1a815f1774304825106aa097c046c34f06160a4c07c407580760014016806d0bba02a4011804b0916011c1fc86031fb6492400d8075006e0234314872721e501b600283db0076001402385fb0bfa419c038806d209a07bc50087e5015d01b62fe85fb007600b4002804720ce01b4038c03b0046001402385dd0616376412a406d809600945f981ec80cf08dc11994752836019c879846d01c2043a016c00507c6011c002803b004600b404c834f0bba00c412f80c300da0944301835506c224fc05a80f880db008c0cb82ef127e1774a26945f00e204bc179862300d901c62ee8609289a065c01d825f000a011c98d94c70c46479c28f80710372112c330893922520c8408040c3804600b401880c30c060d5401d825106c20c842ee825f01320d3c002804701f305d481d85df16ea2e6c1958b84818700ec00280470042006c43294c700eb168c3118c3112ca42ba038c197298500c601d8023005a001402385fb1bb20b8a016c03b0bba00b412f80d8805b17ec01d80230bba036404b830b09160952013c40f01b1008e316802301a2009c0658022804f011c00280310076094481d85dd004e102c07c8071004607040db8075285e129c25286af09164e8401680c3015212140a985351f8900b61ed9005005903e684d8f1f1f0a40a413390bb04dd01c6023803b000a00c412880712bca030c0ac80f90a56425207cc23f016502a643283db224e31149384071808e00ec00280310bfa094481d83a100e202a430f83db20c233f467c85a919f502a61ed80f9092233f2038c0270046001401d886501520b9453c8070815321940df83db224e49c2038c86504a20b946868cd106721aa48a8865102ce0c82018c0270816001401d80470bba18242b485710272009c018803b0816177430485710ad201d42458854806317740238005004e102c304906700e2148401880a92bca0e8463d874118f102a601d85710ad2102c002804702e2047c27440718bba011c0028027081600ec30490670ae215a401880a9037203ec34e8a7910aa02bc1b4831303de01c207dc047000a0472054c927080a1a7442a8312806317742058a170c11009e01180d10062009c0118047000a00ec128906700c640ec08481c1036e043405480fb0909043643286b90ca2574407d93488213011c002803b04a2419c830903b00c6042453c810d025a06e430f80fb09a607a4aeb412d8c3e0e846848d070b52342a086c8650a8a0b92084c047000a00ec128906700c6418481d83a1021210140dc82ff1e06057c82e410987421a8c084821d046a1f5c8ec882710461d2c36d843321250426432804b03fa153c2a284631a1216ac68340fba0ba057481d40318046032c01840df97d23c540a88eda8063009c201803b0046012c00280470062) (ReplayFast.packedGroup 6 0x46242128089008e49b491787c7023618dc1c0885b00b60174839814d1c9e56720a7d1370ae904e62a183d702e24d641d586f90aea4eb4221936306da16d42c7868f229a1daa045ccbb0eea3012022c0d10116032c022807b01f340447b58419000e000404f800520c901167b6905b20263fb402287b0811703e478240699eda053c836401d8e660f5c03480d1009240840508bff003a128c9ec83c50aea4eb423885b50b72165416c83a721e60c1415c868f040d00763c290f50f1a217c8af8419025a0074a4a8af1253e13ec045412d8a52420a044c09f01124bea073c069079a4eb48cf8bea8073034401c40719eca3e0c79f812f1eb900e606580711e0e3dbc01c907b0002405201cc03900e23dbc20c8f07000a039c04f4071807201ec0388ec51e06106409c8f0f02aa04b431b83d71e224bd4411885f275a15fca358eec825b00e40388ec5027205547878271023a04b42978f090a7e115cac38281196905567878271083201ec7818f0d0c820f5c9d6852f0afe0b742174139807201c476280bb800a02ec786407195d600e2013c52d004d00e606880cb1e0a3db409c8f6d1e0a41a401c906f0dae01c208ec647000a191201cd07320d200e431b863120de41c40658f051bbe376c7b690fd01131e3404487848073032c7828f6d02723db48368f0520d241cc320906f02aa012c87e85230f1a41ac3ba853f0e3e440c08e8fb720b6126c435806902ee146c28e840125ba00e480981c5253905567b68f05029f0dcc7f6414595823d6a013c027085d03a60ad86d721fa03a43c583ef2a01050e29880e907de4cda0a0d05b0f42404a09ec0bb1d8904167b58419020904ee20c80068273001409bd0710002404a08fd071023e416a038c0712025047688187a1073a1c7c29f841f023a028c0bb878502d21bca09ac337051d04be06e87ac825b14a4762843304e2559c40d801121ea496476c81cd0691049e20c8f94800309c421285db077621ec3c98000823f42847b6411da55e028a08dc2f72215043e2ec8415269e207414c87c7002e0932086cfeb1ed6230c832410b85323bb2044d1d910be43d404441099ef2571c80f4107a8ba3762082cf6b000e4042081caed2969040611d892081ff05bc2068543095204f4a1786f101fd03f6aaf9192800300048864003845e000a005cf6b2b8e4042001c5d30016000c03e40fb860e0a940b6836681f301ec78140e7800e4052064c0c90039039600390128007000c004944881c308bc92840c995e213ec94f40c3a69e089487b40c1a6f650b486540b5845e483486b40af84c2020a054c45d0541020e1178082806f063418a8036814f0d8c0c840938846001a046cf711496405a045c78d10be47643c28de71ee20dfc84140898ba609c421284fd052a443457890a1253e4afc30b8209272e016c1c09214810b099c041c28d240e1f5203ac77523b21764038826729b242b2038c5d91582099ca4191e480db09a41dd921c80cb56fc39486c70615009e411881b10be1fb4013406380de1c4420a852d1036018c28187ed04c215fc865850507a5018e037852d08421c44411881b0a06217c3f6857f1c9e0f4c1f7843880c3176c13483bb0c75013e60f911d04c9011e2ed827523121f3430c403b840e046a01bc165028900c627181bb09d500be16d92f8805705e489a809b06150016315800480531f94064402788420f42011c41509e100760488bec803701242f94019aafa0016316803b003600140db925e800b17a40238005004600640138701003600ec014834f003a00bc030834f0bd2011c0028023003218141ed897a805317a402380050046006401386eb003657ec83383db000a17a40238023003218042f48047000a008c00c81eb0bba25ec6448c8d06b21cec6414027804e032c01d85e9008e00140118019004e026401585f9003607ac2ee83df006218042ff802906ae0d8402782ef127e019425580368057009c06580050bd2011c0118019004e17e401d801b013217742ff83570d5e075c014c60100420d4c0534027803617a402380050046006401d802701b2012c2fc802904661804031835301261a7401540638c02560c81880fd22ba024a015c04b0dfa1bb41a983a503aa0382014c5f9009618042ff802a804f17a402380050046006400d80d9004e180404481c120ce018c6414027804e00ec02380050bd2008c00c81030037006c063801b01a200ec00d804d004e00a404b834f0bd2011c00280230032103c1ba925f0cba177412981ff0a9e073c010915307be24fc898827d271a18a41888ae880cf08bc1ff401b805217a402380050046006400d834f07b618044bd401b8036032c00283db0bd2011c0028023003200ec01380290036012c30085ff0056454c83385ff0c0217746448c7512f61d1c39e8c8306a23232015c5dd004207ec344848b005e07441ba837c803700a401385e9008e00140118019007617741ef80d9013200ac01886010bfe0dd418584ab00360bbc49f804f006e01963008653209e321464485a9190d013e16382d7048500de33594a10b32168c51d931b298d006e1ef8c310036168ca634031a12e3a848578f19011600b6219803d257900ae432918d22a619f40b980210e0e181c1b04029807600ac92f816f007600ac92f814b0bd2011c0028023003200a43688031005a))) (q (q (ReplayFast.packedGroup 6 0x1347738f4f007a3f247ef404d844a1dfc762841900a64f24776402f804200bc7738ff723ee1e1c40e92010c623fe2017c06f00420054112802f1e1e5264230804d219656ac1cd81771e1218c476c80e31e21013613081211dd900be00a91f72ad21e3413091d92b564f6c8fb8787103a10b421984152736480c31887452109008620b8100802b01ec01080151d150086010807b002a418a010c07b002a109c0029065005e008403d80152b5a01347f093cb018e3d42026c07b2ab6230c04f402f884e001403d801520ca105c03d80152b2e3c0a010c427000a01ec00a8095005e428c417807b002a109c002802f214602547ff842700f60ff4010402f812a01ec00a802f2046031c9e58f7c805f00bc04a925f009a109c002807b002a031c22a81632ad601c2017c015005d027e0638f5c805f01ec0178fea812b109c002807b002a039c00a80df00f6027c7778f151e2e09a42ed934d012a207206fc427000a01ec00a80df01cf428c5758f1c81bf005420b807b013e3c54777949b0a5e208c40f80fd10be205476381470e1e1e8c26780df08c2065c09f409f882e01ecaba8aeb204500beaad9010802b005474a809f002a109c0028e4d1d2e00bc73f40e59c9a38cc74b8001800239fa04fc0c7002a3a5421380051c663a5c031d5771cfd00aea478344802b03940158063013e013404b8427000a103c92f825308aa0a2c0b7816301ce4e6c07c80151eee3f045799082802b005440d90f523260e1207ccf6f202a41d481f82ed1f7100569a690171ee2410400a8fba81cf109c002828b05020dd419080f90236407482380e71f81046ea40881b21ea464c7ad8f63025e3cf207cd015207e3ee4073c30918b1018e063802b884e036404f8427000a00ac0318f0f01134224acb91a927360984ad540638056039c20b842725f2208c42f946b0afe0a7a015c427000a00ac787803d01421e1c40e8063273604b42174063884e0014a4d808920f500ae01580e7082e55d478485290866018c31b8f10812b1f1c04a91992661039e9de8eec8057039c20b806f084e0224aba842d1e0e208c40f885f102a00aca3540e79dda109c0448aeb2029039607382e901f2109c00280e481f30f641128427000a3ddc43f901c81cf031c03780e71e1a3fd497d82250f1a1e1c8ec881d269e110484040e7884e0014073939b01f204060808ee72aea3f7a080c0412ab64ec477640f9a7363c3c096826a81cf109c00280892b560984073949b25f241ea073c82323b220743c391f7051a089477340e59e9e55ac7fb40e3894240da05fd1b923b220a401c40bb8a6a571a059c049010d02ae929808680731b641d085ef051e1d242e88038812302fca4a4021818e0082044c0890365022e96c845a8113102c04c8375000a56ac1c9872b04fe085c31b829e810f10340b78ea32b2614ec251809723ae0d6c0558075881a025c19d85e302de564c29d8ea3019a0d6c235828280e705c4a15406980f63a2a02ed13f0799013e18392aa80973d6c3e08f4e808b063ca74403984c25222015c57f07a611842674027863a1b2c01540219f0600147c040158936024420b85db00421e4c3d383f1002a4ea2010c05304ea4d8200ec9390d82038c0b09249063254e200cc3b524ed001e065801d00720344003801900f6008407c8f028043012c024889302020f5c0108281037e06c40de8073275a1a7c2da85b1004d00660688f051eda04dc7b680d11e0a001c00288930282027a003c03901a2007408e8543000e0064762804f1e1e1904138840b008a1bd41408eed1df650bc76c829b06123c2425193d9226a31644cb805b8bea0c2a027c0d1017500660038039023a150c00e80190c82102c02286f5051650bcaaa8f5b1ec63cf40a994eb227100660038039023a150c002809f0032430c7ad805b1e7a01747b1817126b20eac37c80e7009e05dc6f183e910d50176962815306121e343c280b30eea43c4a8f405ba2060ddc7b84019800a027c003807b0209001e0688f051eda04dc02d8f6d00720344782811d0a86001404f805d02e24d641d586f901ce013c8098007084641ac13982830e3e0fdc1e4876b00321a044f4839080bb001404f80d11e0a047481e901300ea001c3c68423258a41ac8818fb680b7016c7b6905b083e41b408f90710f321604a6f901280b73db482d841f01a23c1400280e5013d009e01390f2809f021c0e14045800a0112010c3d70476012c08081bf03624eb42d880d12966008412e840b0c023a8c0a784e6808f10540934027808e190c2058026808f1be49ac876b0aea1c8489b404588161bd42a1804904a250f49ce828526c6487c25384a5289a1dac34d93a0804f09443808be6803b0344022801d1dce032c0688f051dda3b1420c80271e16224c1eb8f0f104215fc9d640279d8a099c0e3822705fa556404f80051e1d00760658045008e016c00e8f5b1e9e022c7bb401d808a00e4023805b0516106400e805d07ae18dc013800121763fdc848842f009e14b4823943d2105009e80e8fdf203e009c0279017287a403202ec05d00023fdc6fb908880bb40747ef959520310076022803901a2011c02d8641013e096c32181390039016e0028893013e016c2ec813b1ee64b0c7a7405b9fbe366480c4047808a404c7f68ddb1bbe01a47b688931796099c83882230bb6) (ReplayFast.packedGroup 6 0x542f4807504e639fc05d8e988017000c0068e910a52000c0068e91082a002cabf8e32801b000c0058e33001200ac00a95ab1c02098474c8e7f0a6a0032005c003016210f2004c003002a3a5c20b80091d2200b4726800b269d00260018e9700560024290802d01ca10340b780f10da2000c7268d4f01220052016c0031d2e031c0318e328013000c1df8e97082e4e3c40e91b90f8e208c8ec885f001239fa015c0031d1e14bc00180150056000c74780c715d638ca015ce4d0047571c73f400d886620743c387c71b3d002e411881b10be43d40644009802a09a499c8cbb28d60a342d5802a800701ec004802300063c0c830822f2b2e09248d48847082a3dac1308051298e417a001c015000600f48fb878d0f121e1c3ba91bd103a002c006822f075a565c124802d23521f1497c808105ce47bc6c48d8506e2003c02a80570fd21f9c3a28245100609dc12c83a2801b000c0058009165e3dca005c015000647dc3c491bd0f0a43c43c6915f007a002c11783ad2b2e00b48d487c501020b9c1f483eb082a47bc1308371001a015402b85ed0e8a432cad5839b0aae05dc6f38deb1f764f5c09887f102560cdc44289568017000c8fb8787103a0024005934f20fd002e0178003001202249de80038046000c76283b11a6d000e01180091e1608bc00a8003001600e47848415085a207c8de947b04c20e6c76c84a101c2042a01cc009084e56ac14f86270365000e01180091e1608bc2138f0700063c2420a934d0a4a206c3f6947b04c20f94060400380463c1c0018f0f005f002421384832b55000e01180091e16005421380031e1256ac14f82610afe542a001c499002a1054216881f237a000c40d4023801200542f4802f02de008c20c8039045e10b4411881b103e476487a91bd05224cb4040839902ee04440e18543030500e601c8023805e05bc20680c70016002400a85e91ee6361c117802324a63d6c0438f631ee2077420a8543085a2074411881b23721f1c8ec8ac105221b4419584e92652125c00b92a6805f0104075802e808300bc01cc009002a292c80c402f818e3dbc00487ef1ee5008e0048f7300960052005c427002a17a43208009801200bc2d3807b002a031c011905f007218c4833852d001500e603d80708047031c01780150082011c2c88631009a00e401192530a524d3c5258109103a208c05f900c8047014c01780c7009a1054011842f103643d49b092e3047100e602680151ef214a49a7881d104646e48ec882900fa494c01c8f6280fb3de47b786d7028901360468014808f0104063802f0b4e0054023804d00fa014cacd8a4b203901f60e9807b002a3ddc9a7881d104646e43e3885f00563d6a026cf712ad6420a020c0c7005e01f40618225008247547b84011844a0042017c009005e022c92980150bd202cc04b84a3081a0134185408b818e025c01784a3081a0c2c2e880150bd2022c0b780b31d460a14368801500fa010411285ef23aa457caa28f788117025c01784a3081a0c2c00a85e9009b14ecac9816f01e21a1c19f808a805f005401783fb25c600be063804d002a3dbc7ad85d9293620748dc919d005d013604a81d3018e169c1458d371ede3ddc0268f5a812b031c03e8225008247541128041002a3dbc7ad85d9038e14bca4d91f5103a0e648dc87bb0f8e0fb456081d926523d8c36880fa80fb00547a78a4b1fbd01c67b59065021a464c3cc885f0f261f1c8dc841900f600540e9802b202101361348015082e01eca4d8d6d28f6542c40e8221009a46e433a8ac0805743fc5608675070e51ac0e4804c8047109c31890ce8043380c28c400980f6005401081d300123c0c011807d0209008e8fb878d10be457c01e807b1ba6375c2d3905f00e2105483285d3097200aca4a826d0cea01340118613076e0ed4389953080fb01ec0048f03277a41948fb8787103a01eca4d920120ba38048334009802a002409e8009277a47dc3c3881d26963ddc900802f8c623de2015c4b923ee1e348af94950cea217c8ec807b298a0a34008c22100990026037802f00563c3ca4c84610b2200546b780951e1218c453e8415269e14a4788881d1046206c40f91b923b220a48de80391df63bb42ec93391582467433a86d31e0e52e40b88ed90942514c81b810f001200441da80ad00fa20f447f4095805600bc787806f2932164401080151ae201ec08395ab08e218c413082791e223bb490085350bb2207441191b90f8e47644148ac1233a092c14780390da23c1c18383991df605c41558366805747dc3c3881d0056565c20a939b0c624804842402b805e0054ad591f70f1a4764130828f032e1e1c40e806f013217a4acb8433045a480c3688745012a00ac31888950a5e41f204ac521032e4244297907b09464bb40d98273285e05243ec904704ba03b2017c03f005e4ef4784802103a6169c29480151ada4be440e91b9292a19d440f91bd1036174c037809508ce01f413080110736534476c40958c1601ec2f4842704420134a858261050e4e7c4508d09042233da026c37b272900be9de80150ba6105c03795ab04c2542c97c857f1046207c1e9885f102a118430c870f0366133c783402180f6109c010802f1e063fac832803d00e2013406c4071a0be18c44fd9066809b47dc3c491bd2ad20984112803d1f96531a017c015005e)) (q (ReplayFast.packedGroup 6 0x2b48fb8785101a00f404286d104c20164030914b012901860438007015a01bc865839b01ee52640bb807b0122019c044405980ae001c056803d010e11840308081003a47dc2ec80850f1a457c2f6806d04c2098c02c808b0c6202243fe809521960e6c0bb811880b319d400380ad010200748fb8789237a1e14406878d22be1b4402b85d9007a025c04f8087233a1b64369809101f203dc04a83b300b2372420d92a7078e12742a3918e81ef432c0d794d680db015c00380ad007a0184040801d010a17648fb878d22be17b433a877523b213bc04b809f234a46a414692bf051e4a6c125822103960dbc35b856110761f9c3bc80f7087e11d2030c057000e02b401e8097013e10841348053012201840458129263e47dc042806d0f221e343f5915f0eea127424f9289263219d42a3832b25c1048e02b8007015a014c04882690bb600f40438127263e04a40458e4f10b61e1c3e380a526320c1c091945b00f504a600380ad007a4d64ade80f90296059c052839f00f5049e134842123ee0eec3f5885b09f6051a08cd0cd00f5044e00e808104d2015a000c0011e9104460008f74821700046c440878002021a082c0011ed103fe0008f3c81f700047a340f580023d6a079c0011d8903be0008f98805f000401740e780023d9a06fc0011ec503760008f7881a300047bb40b380023932049c0011ee101f60008f9680f300047b9407180023dba031c0011b09013ea00927f02210136000807c80970b5416882c5252e0672016c001005a01e4027804b0a4602ca025c00100fa012c00080c70059012e000804f08a6001406f84ef009603ec01680e702b6010c068804d21fa1e343c4878b23b2400488a80931f9a01c424b80dd0f5621ac26680f301ea0de436e86df0232044c0c380630f6a1f843dc82a904c6087c14640d1800a050c06f40bd8002001403e40b186160a7428b84ad0d8a0c2a03ec08700fa0242055c783017d0286134915f23b21dd4944828d1016154c601407f808e556c02b407d8146001c03f807d022e114c0ad917721f901fe03f811b007a02ac02b85db04d2014c050878d0eea092c18384c1011902ae01e82a700f5028e063804080ff031c0208091010203e408d91f70f1a1e2402b87752002114c4058013017901e606380e680a700f421084991032028400b90fa803b001498f400180f22e64029801d000203547874079803a00040158e9680a7000400e8080806f445c4a3401d821e01fc06a931f00fe035400e811b008e045c03c8056803b046c029807f011e02ac048801d01f2015c2298117007e099c085401d80fe014c08d808f0156115c04880b1049e028c0b693bf07ee0fd492984570122093c2b3848b003a01ec2298036814701dc1f2845318fd00de0a88b46803b063c0c4803703f20072029c0ef01f20344051863100a6023404584230742086402b40ef814603bc03f80a300a6494c0468057008e108c42240d181a2028c077c05300ae0244158808c81a3028c03b83e500fe0344077925301f2015c04682ed00f5034603b83e501a203be2bb8241020a30bc0448559008d034692980ff0239028e03f80d10159024e8818143009902162ec91e480ff04a403f8e95010a049c80d82670c6646a4843407f810a04a403f81270c6a024c5cc86351d3210d487e878d0f16457c88a919d28c217441998e6281272e647478407094639fc13380a30f1a457c04940a38146367c0a591191d462134a6940939d3239fc2ec8ac101de1b44a868e8680ff021409380d70c66024c74a9081210e08bc01e93b700fd024e093863301ae021409591bf2032024c83f412b9d22024c73f4085824e035c71986331e1608bc0428eec8253035c093c11b1732010203cc053007e089451f80788243101c10d929301e1047e95080e28237001c0564115a002045205ec15d022902e604e80bc800302c405e82710056109405c8000822b00fc96a411182a604a2084c10906ad043e3178004803717fc00d410d83f648940ff410b8e620574426885122324004a9e40db81b60374386807a82131024002410185aa167c87740f18a6e03c205ec02b0212035404380ad00a610945c4877b21ea040405e400d801a1462084c02b1d8a284c71941078a56124a053d42f25d61bec22d84470229000e00180a6820b000c21b410180060bda07ec003056503ee0018d5481f3000c81e40ed80063ca2075c0031e4d039e0018e3681cb000c76e40e380063bc2070c0031e55037e0018eae81b3000c79040c9800642da061c0032179030600190b4817f000c79140bb80064312059c0031d5502b60018e8c813f000c6ed40978006377a04ac00320b502460019068811b000c835408b800641ca044c00320d9021e0018f6c8107000c6f04081800641c203ec0031d6101ee0018fb680eb000c7e840718006399a034c003217d018e0018e8280af000c809405580063c4a028c0032125013e0018ea8809b000c759404b80063562023c0031fd901060018f048073000c792402f80063e32016c0031ca100ae06b8006804709a40414015871e0c7c44a400d8af2145a005c41106890026a9a816b0336013ca3640038006109c0034003800601a400180150016393420c8009078638ca004c00300123a442948003001639340118014801300ac2068003001639340048d511aa6) (q (ReplayFast.packedGroup 6 0xc0008007001200bc079811721fa1e248de8639109e01e2003c0070006002c079800102b6000c00580f3001201e405a8066800f000c00580f302220004001845301d2037431e80088003000c006800100da035c0034001a482000400380030c7a01e2000c00300e2000c000800d81e6002e06a80098006021a000c00f000e002400084a30a76101c04e800b04ba05c403994fd00220484251800d0c66014c57440118d0e14ec01284a30352146402e9432801725ec004c007080e14ec251830b0016178c024861d27a2145c0d18008801f10ec003400b8a76001c2038001094602c4185800f0bce194c005870502e20482007c4070ca20cfc005d13f2501002625191d700110006001800101e9002610d844301990006003943d0012011420380030002002c008834f06ea03bc08280fb0e560c241c4800e802350f400180df000e000ca1e8009008a000408780ef01f60e844718309036e2752005c001000e50f4004804500064f44005810f020a03bc07d83a111c60c240d289d480170004003943d0012011429d84a3080e000c1a780ef020a03ec1848153001e06dcadd8b828013101c0148027071a4f42000d43d000e101c001860b050200241ba800b000200a400a818f27a1002ea1e800301bd00060228003001601fc000400b808a001c20384a30006182c14080090616002c1848153001e06dca7e85f71681003e251853b23ae003c6388c6d0e8a006c639400f800e101c251805a8017000c07f4009a87a101c25180030012002c13483a1001e25ac4cd9165006203c44d79435065e264a007c2690742265c8b5899a801709a431c805301ce1a944d540098136000403f9048800f000c00395608007033c051800f0d3a1c3c00580030012032c0cb8099003a0efc03790cb033e098439586610ca2197c026834b0116020498f806d0ba647dc01e91e523521e3436a915f23b2217c944828d0022185200ec0cb015a003c3878009012a020420e91f70f1a217c0a38056801f00240d9804c8017000c00482c90cc61cac0d9800a8007033c004804d0a7e065c90787590012033c02684a327b2065c063801d01f214fc90790a9001e095c0018673003a003c9f680c704ae14fc9da803a8007000c63581b1006a138401d401d832e0024067804d018e003c0b886f907564d64a1e810327f1003e0678021003a44fc0074021803a003c01081970a7e52f400486570096380a010c01d08a200240658197018e0134010801f0e1a01b402091f701b62fa408a8788804314fc0cb800f00120134907871d09464f648658471018e007422194bd019602649ea80210cd61a3c016943d0816029c4d2402d80da4c7c040804123ee1e3405080568043003c00e8653227d0076063804e801f14fc0cb92ed0012002e067804c8013002c0678091001212bc03d80cb005a0f540514009819e00240638061008100267e6810900160024035806f032e0264007853d1c06147c393835d018e1042007c00900d601bc0cb802080170024035806f019e031c70780411c06004a004c0cf018e065c0208061001600243e787231129002e0678005018e010403094c7032e026422284430a3e383c0054009819e007402b94c704c2031c02080cb00da47dc3c687750f1246f494d800f00124e140444009819e007402b94c704c2031c02080cb00da47dc3c6877528e6011c041808f00c2159c33586870d1e0024318808a8013033c0638041019601b48fb878d0eea47648af85d9298e09848ce8265051e024407c8399001205c4a05407d8176033c03e407f808609a4a00406d815a033c059406781ae02ca02cc0c7005f02e406a8005005d014e8c294152501013e020801380a6004c0468007015a00f4043806100ce1ccc02681b3071e013c022805901f1013e00380ad002602340308057009a00f4a1e94ff009e4c7a033c08b00c2019c9ac804c80cf01840298013011a001c05680f90a7e021c01e8059026642a4022804c80c3014c00380ad00c2022c31891a90111018600380ad003a47dc3c691d922be014c009808d007a099407c80570bb202148ce86d129fe0242029c013011a001c056803d010e0984ad58095022647dc3fe878d0112457c02b82690bb20204318808b233a021404886d901f2004c04680570226001c056803d29fe013e36880848027015c00380ad007a013c03380f90026052c0308085003a4c7c040805300fe024412893590e0201b2030c007015a015c02780670026052c07c86d100c2007498f808100a601fc048825126b201b6a2c856d0239018600380ad23ee17648d4878d22be47643ba85ed051e0184a39929b0cea0dbc0e58561018a20ea009c03d012e027c052878d0f0a457c8ec885f0eea43c414692bf051e01841128221045e0dbc044806d0bb202142f6929b0d6e19d400981cb0ac220ec3f987e7235e05ec93a406d803a4c7c04085db1c9e18dc0454067809e015c00380ad007a021c192805900ce021400e808100a6048c048818b02b2516c0b38b1524722c92033c06700c20cac19893e080cf1dd488c878d0fa204d40524061a632092c04085d900390166192805700f603f4911404f80ae001c056803d010e09841348081003a47dc042878d0f0a1dd4878805901f21b64045863101121ff404a806f0736013c03d405980ae09a4040801d000e) (ReplayFast.packedGroup 5 0x1e001c0018005017a000c000801b01b202fc07580390932003401f80af001201541d9841b1b92047c3be40098006036400a8025005605dc05480e4800b000c002804d0c62006c070400780060014000800700120134318852300f900260028003018618c402640078006001c0648009001601443fe800c8017009413091a9001900260018001018205dc00c90cd00e9001e08d800123ee1e248de85231f8e01a2002c0010006003c026800f000a006c39980030026046a001c00f000e000c00b40078036003400780470efe0102001c003001a00040038639012a18e43c1808c800f003408780030c72045c31b800100b2002c2058007001229f4027808b0102023401391370e2214ac5f48b0703722a72001c001001a0164005810f0022003c017804f003e00a48ff80030201004600780888017003401186390016000405580548017008c0878015000e002c00081b900424a5c00e400b8046001c31c863701c2043c076840b0002002405f8711001614ac00840238046003c01c4023801e038c087802301d9007e040811b016e025200bc00100364c7c0468041009e015c08d91f70f1a457c87f85530062005c07c825d00be01ec013801f0066043200bc4b70bb2046c000804323ca47dc3c6915f21fe19d43ba885f013e025c0468325005a020413483870842051c72780170396206435a92e4805b046c8fb8789102a46f40169533012900b608d84510002023408b8fc7011218c4016808b08c2041a018c01b08ae013a017c07707c9002e000800a805b0054a4c401d881647fc23a938908920072009c08d00824c7c0098091011647dc228803680130024032400781a6001a015d23d000d00a69bd8006804f52e40034025a196001a010d39f000d0076004830a8037031c00340198316001a00ac06f000d004608b8b06801f033c00340098132001e000800700e2024c2918008801b00ac036400b83623f4c89b84a509c9001e043800b022218e404380d700f2021c2a0800701e6002c088800d016a01b2006cbe902b21bfc06f400b8002024c00380f30086021c2a080630216101c00580d10ba6003403c802b00da47dc8d483ad23ca1e3413486d122be50bc94480ff0aae1554a7281250d6e006415f400d810e035c06885d30086021c2a080630216101c03691f723ca1e34368915f0eea50bc94480ff0cea4334a72812503021adc00b83b7076a0e1c327863d0ff6037411e830e8017001c07980870c66021c06b8079248201b2004c0f3000f035404340038cca194c22d40018012000406b806c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32099 : (runProg 6 (evenMask 217) (s32099,get4 s32099 0) p32099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7538,(R u1 Z3 1)⟩,⟨Z935,Z4542,Z935,Z935⟩,⟨(R u101 Z1902 101),Z5335,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2794 120),Z6593,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3875,(R (R Z7760 u34 34) u98 98),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4904,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2227 44),(R (R Z5465 u22 22) u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),(R Z6809 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4172,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),Z5037,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,(R Z5716 u36 36),Z2404,Z2404⟩,⟨Z3204,Z6988,Z3204,Z3204⟩⟩,⟨⟨Z740,(R Z4342 u22 22),Z740,Z740⟩,⟨(R u27 Z1572 27),Z5136,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,(R Z6118 u85 85),Z2600,Z2600⟩,⟨Z3355,Z7142,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3692,(R Z7597 u85 85),(R u65 Z22 65)⟩,⟨(R u24 Z995 24),(R Z4584 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1972 37),Z5362,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2839 120),Z6698,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4051,Z7784,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4923,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z5509,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6852,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z618,Z4222,Z618,Z618⟩,⟨(R Z1498 u85 85),Z5068,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2435,(R Z5773 u36 36),Z2435,Z2435⟩,⟨Z3247,Z7010,Z3247,Z3247⟩⟩,⟨⟨Z776,Z4388,Z776,Z776⟩,⟨(R u24 Z1621 24),Z5158,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2644,(R Z6350 u85 85),Z2644,Z2644⟩,⟨Z3417,Z7312,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R (R Z7692 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),Z4628,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u57 Z2070 57),Z5389,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6729,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4096,Z7809,(R u72 Z334 72)⟩,⟨(R u91 Z1379 91),(R Z4963 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,(R Z5588 u36 36),Z2342,Z2342⟩,⟨(R u121 Z3137 121),Z6880,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z665,Z4267,Z665,Z665⟩,⟨Z1529,(R Z5090 u22 22),Z1529,Z1529⟩,⟨(R u80 Z2476 80),Z5854,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3276,Z7060,Z3276,Z3276⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4440,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1786 u36 36),Z5190,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u120 Z2686 120),(R (R Z6494 u34 34) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3496,(R (R Z7360 u34 34) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R (R Z7737 u34 34) u98 98),(R u1 Z103 1)⟩,⟨Z1148,Z4682,Z1148,Z1148⟩,⟨Z2170,(R Z5430 u22 22),Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z6768,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1397 27),Z4997,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,Z5655,Z2374,Z2374⟩,⟨Z3180,Z6928,Z3180,Z3180⟩⟩,⟨⟨(R Z695 u16 16),Z4304,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1546,Z5115,Z1546,Z1546⟩,⟨(R Z2565 u34 34),Z6018,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R u120 Z3304 120),(R Z7101 u85 85),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z911,Z4490,Z911,Z911⟩,⟨(R (R Z1868 u98 98) u108 108),Z5297,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z6540 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3566,(R Z7492 u85 85),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7552,(R u1 Z7 1)⟩,⟨(R u27 Z945 27),Z4550,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1934 101),Z5340,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2804,Z6614,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z186 72),Z3881,(R (R Z7764 u34 34) u98 98),(R u72 Z186 72)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4908,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u44 Z2235 44),(R (R Z5470 u22 22) u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2979 121),Z6830,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4184,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1455,Z5042,Z1455,Z1455⟩,⟨Z2411,Z5733,Z2411,Z2411⟩,⟨Z3208,(R (R Z6996 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z751 80),(R Z4352 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1586 91),Z5140,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2618,(R (R Z6131 u34 34) u98 98),Z2618,Z2618⟩,⟨Z3375,Z7147,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R Z7604 u85 85),(R u65 Z26 65)⟩,⟨Z1003,Z4594,Z1003,Z1003⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5370,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2858 u103 103),Z6710,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),Z4060,Z7788,(R u72 Z285 72)⟩,⟨Z1329,Z4930,Z1329,Z1329⟩,⟨(R u101 Z2311 101),(R Z5532 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),Z6857,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z639,Z4244,Z639,Z639⟩,⟨Z1503,Z5074,Z1503,Z1503⟩,⟨(R u44 Z2440 44),(R Z5780 u36 36),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3258,Z7014,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4404,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u80 Z1644 80),Z5167,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2649,Z6370,Z2649,Z2649⟩,⟨Z3445,(R Z7324 u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R (R Z7696 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R Z1065 u22 22),Z4646,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u121 Z2102 121),Z5400,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2916 57),(R Z6735 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u72 Z383 72),Z4112,Z7814,(R u72 Z383 72)⟩,⟨(R u91 Z1383 91),Z4980,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),Z5595,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),Z6893,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z670,Z4272,Z670,Z670⟩,⟨Z1533,(R Z5095 u22 22),Z1533,Z1533⟩,⟨(R u57 Z2499 57),Z5974,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3288 u56 56),Z7067,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u1 Z842 1),Z4448,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1799,Z5205,Z1799,Z1799⟩,⟨(R u120 Z2691 120),Z6499,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3521,Z7365,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R (R Z7742 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R u24 Z1152 24),Z4690,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2188,(R Z5436 u22 22),Z2188,Z2188⟩,⟨(R u121 Z2944 121),Z6773,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4150 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1401 27),(R Z5013 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2379,(R Z5670 u36 36),Z2379,Z2379⟩,⟨Z3188,Z6951,Z3188,Z3188⟩⟩,⟨⟨Z706,Z4312,Z706,Z706⟩,⟨Z1550,Z5120,Z1550,Z1550⟩,⟨Z2574,Z6046,Z2574,Z2574⟩,⟨(R u120 Z3310 120),Z7126,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z920,Z4506,Z920,Z920⟩,⟨(R u37 Z1879 37),(R Z5314 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,(R (R Z6550 u34 34) u98 98),Z2753,Z2753⟩,⟨Z3574,(R (R Z7512 u34 34) u98 98),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R (R (R Z7588 u34 34) u85 85) u98 98),(R u1 Z11 1)⟩,⟨(R u91 Z970 91),(R Z4564 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1957 u98 98),Z5349,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2824,Z6622,Z2824,Z2824⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3886,(R (R Z7768 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4913,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5478 u22 22),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2998,(R (R Z6843 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z565,Z4198,Z565,Z565⟩,⟨Z1470,Z5049,Z1470,Z1470⟩,⟨Z2420,Z5750,Z2420,Z2420⟩,⟨Z3219,(R (R Z7000 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u80 Z755 80),(R Z4368 u22 22),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1596 91),Z5147,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,Z6158,Z2626,Z2626⟩,⟨Z3382,Z7160,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R Z7609 u85 85),(R u65 Z30 65)⟩,⟨Z1013,Z4604,Z1013,Z1013⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5377 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u120 Z2890 120),Z6720,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z300,Z4072,Z7794,Z300⟩,⟨(R Z1354 u74 74),Z4935,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2320 101),(R Z5548 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),Z6861,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z644,Z4252,Z644,Z644⟩,⟨Z1510,(R Z5078 u36 36),Z1510,Z1510⟩,⟨(R u44 Z2447 44),Z5789,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3263,Z7025,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4416,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1659,Z5175,Z1659,Z1659⟩,⟨(R u120 Z2674 120),Z6398,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3456,Z7347,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7701,Z88⟩,⟨Z1139,Z4662,Z1139,Z1139⟩,⟨Z2117,Z5409,Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z6740,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4122,Z7839,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1388 91),Z4986,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,Z5601,Z2356,Z2356⟩,⟨Z3158,Z6898,Z3158,Z3158⟩⟩,⟨⟨(R u10 Z678 10),Z4280,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1538,Z5102,Z1538,Z1538⟩,⟨Z2537,(R (R Z5990 u34 34) u98 98),Z2537,Z2537⟩,⟨Z3293,Z7086,Z3293,Z3293⟩⟩,⟨⟨(R u65 Z866 65),Z4464,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1815,Z5240,Z1815,Z1815⟩,⟨Z2700,Z6526,Z2700,Z2700⟩,⟨Z3545,Z7371,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R (R Z7746 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),Z4704,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2214,(R Z5447 u22 22),Z2214,Z2214⟩,⟨(R u57 Z2948 57),Z6777,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z480 10),Z4158,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1421 91),Z5021,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2385,Z5691,Z2385,Z2385⟩,⟨Z3196,(R Z6963 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z713 80),(R Z4320 u22 22),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1558 27),Z5125,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2585,(R (R Z6062 u34 34) u98 98),Z2585,Z2585⟩,⟨Z3321,(R (R Z7132 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z926,(R Z4516 u36 36),Z926,Z926⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5320 u22 22),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6556 u34 34) u98 98),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3579,(R (R Z7526 u34 34) u98 98),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R (R (R Z7593 u34 34) u85 85) u98 98),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),(R Z4572 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),(R Z5353 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2830 u56 56),Z6674,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3930,Z7773,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4918,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2278 37),(R Z5492 u22 22),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6847 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z4210,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1483,Z5061,Z1483,Z1483⟩,⟨(R Z2430 u103 103),(R Z5765 u36 36),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3234,Z7005,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z760 80),Z4376,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1606,(R Z5154 u36 36),Z1606,Z1606⟩,⟨Z2633,(R (R Z6254 u34 34) u98 98),Z2633,Z2633⟩,⟨Z3388,Z7172,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7626 u85 85),(R u65 Z34 65)⟩,⟨Z1030,Z4620,Z1030,Z1030⟩,⟨(R u72 Z2055 72),Z5382,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u120 Z2897 120),Z6725,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4084 u36 36),Z7805,(R Z321 u8 8)⟩,⟨(R Z1358 u74 74),Z4947,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2332,Z5569,Z2332,Z2332⟩,⟨(R u57 Z3117 57),Z6873,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z654,Z4261,Z654,Z654⟩,⟨Z1519,Z5085,Z1519,Z1519⟩,⟨Z2464,Z5844,Z2464,Z2464⟩,⟨Z3268,Z7033,Z3268,Z3268⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4424,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5180,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2680 120),(R Z6434 u85 85),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3483,(R (R Z7356 u34 34) u98 98),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,Z7719,(R u1 Z92 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4670,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5419 u22 22),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2935 121),Z6746,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4132 u22 22),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1393 91),Z4993,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,Z5636,Z2367,Z2367⟩,⟨Z3173,(R (R Z6922 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u10 Z688 10),Z4292,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1542,Z5108,Z1542,Z1542⟩,⟨Z2554,Z5999,Z2554,Z2554⟩,⟨(R u120 Z3299 120),Z7094,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4476 u36 36),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1863,(R Z5276 u36 36),Z1863,Z1863⟩,⟨(R u37 Z2710 37),(R (R Z6536 u34 34) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3550,Z7376,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3866,(R (R Z7756 u34 34) u98 98),(R Z162 u8 8)⟩,⟨Z1193,Z4726,Z1193,Z1193⟩,⟨(R Z2221 u108 108),(R Z5461 u22 22),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z6796 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4166,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z5029,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2394,(R Z5711 u36 36),Z2394,Z2394⟩,⟨Z3200,(R Z6970 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z735,(R Z4328 u22 22),Z735,Z735⟩,⟨(R u27 Z1565 27),Z5131,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2591 u98 98),Z6090,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3341,(R (R Z7136 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z931,Z4528,Z931,Z931⟩,⟨(R u101 Z1893 101),Z5328,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2790 120),(R (R Z6564 u34 34) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3595,(R (R Z7530 u34 34) u98 98),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z7541,(R u1 Z4 1)⟩,⟨Z936,Z4544,Z936,Z936⟩,⟨(R u101 Z1903 101),Z5337,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2795 120),Z6595,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u72 Z173 72),Z3877,(R (R Z7761 u34 34) u98 98),(R u72 Z173 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4905,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2229 44),(R (R Z5466 u22 22) u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2976 121),(R Z6810 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4178,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z5039,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,Z5723,Z2406,Z2406⟩,⟨Z3205,(R (R Z6992 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨(R Z745 u16 16),(R Z4344 u22 22),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1580 91),Z5137,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z6126,Z2606,Z2606⟩,⟨Z3359,Z7143,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,(R Z7599 u85 85),(R u65 Z23 65)⟩,⟨(R u24 Z1000 24),(R Z4586 u36 36),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1973 37),(R Z5363 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2841 120),Z6702,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4052,Z7785,(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4924,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),Z5516,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,Z6853,Z3052,Z3052⟩⟩,⟨⟨Z621,Z4226,Z621,Z621⟩,⟨(R Z1499 u85 85),Z5070,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2436 44),(R Z5774 u36 36),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3251,Z7011,Z3251,Z3251⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4396,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1629 u16 16),Z5162,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2645,(R (R Z6361 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3420,Z7317,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3784,(R (R Z7693 u34 34) u98 98),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1040 u88 88),Z4632,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2093 121),Z5390,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6730,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4098,Z7810,(R Z352 u103 103)⟩,⟨(R u91 Z1380 91),Z4967,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,Z5589,Z2345,Z2345⟩,⟨(R u121 Z3138 121),Z6885,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z666,Z4268,Z666,Z666⟩,⟨Z1530,(R Z5091 u22 22),Z1530,Z1530⟩,⟨(R u80 Z2477 80),Z5899,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3277,Z7062,Z3277,Z3277⟩⟩,⟨⟨(R u80 Z826 80),Z4442,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1787 u36 36),Z5191,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2687,(R (R Z6495 u34 34) u98 98),Z2687,Z2687⟩,⟨Z3515,(R (R Z7361 u34 34) u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R (R Z7738 u34 34) u98 98),(R u65 Z115 65)⟩,⟨(R u24 Z1149 24),Z4684,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u44 Z2175 44),(R Z5431 u22 22),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2941 121),(R (R Z6769 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1398 27),Z4999,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2376,Z5656,Z2376,Z2376⟩,⟨Z3181,Z6929,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z699 80),Z4305,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1547,Z5116,Z1547,Z1547⟩,⟨(R Z2567 u34 34),Z6022,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨(R u120 Z3305 120),(R (R Z7118 u34 34) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z913,Z4492,Z913,Z913⟩,⟨(R Z1869 u108 108),Z5304,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z6546 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3568,(R Z7496 u85 85),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7554,(R u1 Z8 1)⟩,⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1939 101),Z5341,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,Z6617,Z2806,Z2806⟩⟩,⟨⟨Z187,Z3882,(R (R Z7765 u34 34) u98 98),Z187⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),Z4909,(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R u44 Z2236 44),(R (R Z5471 u22 22) u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2980 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4186,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1461,Z5044,Z1461,Z1461⟩,⟨Z2414,Z5735,Z2414,Z2414⟩,⟨Z3209,(R (R Z6997 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z752 80),(R Z4360 u22 22),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1590 91),Z5141,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2619,Z6134,Z2619,Z2619⟩,⟨Z3376,Z7149,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R Z7606 u85 85),(R u65 Z27 65)⟩,⟨Z1005,Z4596,Z1005,Z1005⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5371,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2886 120),Z6713,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4064 u22 22),Z7790,(R u72 Z287 72)⟩,⟨Z1344,Z4931,Z1344,Z1344⟩,⟨(R u101 Z2313 101),(R Z5544 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,Z6858,Z3100,Z3100⟩⟩,⟨⟨Z640,Z4246,Z640,Z640⟩,⟨Z1504,Z5075,Z1504,Z1504⟩,⟨(R u44 Z2441 44),(R Z5782 u36 36),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3259,Z7015,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z810 80),Z4410,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1648 80),Z5169,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2651,Z6378,Z2651,Z2651⟩,⟨Z3446,(R Z7326 u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,Z7697,(R u65 Z64 65)⟩,⟨(R Z1066 u22 22),Z4650,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u121 Z2106 121),Z5401,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2923 57),Z6737,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4114,Z7815,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1384 91),Z4983,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),Z5596,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3149 121),Z6895,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z671,(R Z4274 u36 36),Z671,Z671⟩,⟨Z1534,(R Z5096 u22 22),Z1534,Z1534⟩,⟨(R u57 Z2503 57),(R Z5978 u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R Z3290 u56 56),(R Z7082 u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u1 Z849 1),Z4452,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1811,Z5206,Z1811,Z1811⟩,⟨(R u120 Z2692 120),Z6510,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3524,Z7367,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R (R Z7743 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),Z4692,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2207,(R Z5441 u22 22),Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z6774,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4152 u36 36),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1402 27),(R Z5014 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2380,(R Z5671 u36 36),Z2380,Z2380⟩,⟨Z3192,Z6953,Z3192,Z3192⟩⟩,⟨⟨Z707,(R Z4314 u22 22),Z707,Z707⟩,⟨Z1551,Z5121,Z1551,Z1551⟩,⟨Z2578,(R Z6050 u85 85),Z2578,Z2578⟩,⟨Z3313,(R (R Z7128 u34 34) u98 98),Z3313,Z3313⟩⟩,⟨⟨Z921,Z4508,Z921,Z921⟩,⟨(R u37 Z1880 37),(R Z5315 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2758,(R (R Z6551 u34 34) u98 98),Z2758,Z2758⟩,⟨Z3575,(R (R Z7522 u34 34) u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R (R (R Z7589 u34 34) u85 85) u98 98),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),(R Z4566 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),Z5350,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2827 u56 56),Z6626,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3890,Z7770,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1254,Z4914,Z1254,Z1254⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5488 u22 22),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6844 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4200,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1472,Z5054,Z1472,Z1472⟩,⟨Z2421,Z5752,Z2421,Z2421⟩,⟨Z3225,Z7001,Z3225,Z3225⟩⟩,⟨⟨(R u80 Z757 80),Z4370,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1597 91),(R Z5150 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,Z6162,Z2627,Z2627⟩,⟨Z3384,Z7162,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R Z7611 u85 85),(R u65 Z31 65)⟩,⟨Z1018,Z4612,Z1018,Z1018⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5379 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2891 120),(R (R Z6721 u34 34) u98 98),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z317,Z4074,Z7795,Z317⟩,⟨Z1355,Z4939,Z1355,Z1355⟩,⟨(R u101 Z2322 101),(R Z5550 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z6862,Z3105,Z3105⟩⟩,⟨⟨Z647,(R Z4254 u22 22),Z647,Z647⟩,⟨Z1512,Z5081,Z1512,Z1512⟩,⟨Z2449,Z5793,Z2449,Z2449⟩,⟨Z3264,Z7026,Z3264,Z3264⟩⟩,⟨⟨(R u80 Z815 80),Z4418,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5176,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2677,(R (R (R Z6410 u34 34) u85 85) u98 98),Z2677,Z2677⟩,⟨Z3460,Z7349,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,Z7702,(R u1 Z89 1)⟩,⟨Z1140,Z4664,Z1140,Z1140⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5415,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2932 121),Z6743,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z392 72),Z4126,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1389 91),Z4989,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2358,(R Z5615 u36 36),Z2358,Z2358⟩,⟨Z3160,Z6899,Z3160,Z3160⟩⟩,⟨⟨Z679,Z4284,Z679,Z679⟩,⟨Z1539,Z5103,Z1539,Z1539⟩,⟨Z2541,(R (R Z5992 u34 34) u98 98),Z2541,Z2541⟩,⟨(R u120 Z3295 120),Z7087,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z883,Z4468,Z883,Z883⟩,⟨(R Z1817 u103 103),Z5241,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 Z2703 37),(R (R Z6533 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3546,Z7372,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R (R Z7747 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1160,Z4708,Z1160,Z1160⟩,⟨(R Z2217 u108 108),(R Z5452 u22 22),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),Z6778,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z481 10),Z4160,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1422 91),Z5022,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z5695,Z2388,Z2388⟩,⟨Z3197,(R Z6965 u85 85),Z3197,Z3197⟩⟩,⟨⟨Z717,(R Z4322 u22 22),Z717,Z717⟩,⟨(R u27 Z1559 27),Z5127,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2588 u98 98),(R (R Z6064 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3323,(R (R Z7133 u34 34) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z927,Z4520,Z927,Z927⟩,⟨(R u101 Z1890 101),(R Z5321 u22 22),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2781 120),(R (R Z6558 u34 34) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3589,(R (R Z7527 u34 34) u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R (R (R Z7594 u34 34) u85 85) u98 98),(R u65 Z19 65)⟩,⟨Z985,(R Z4578 u36 36),Z985,Z985⟩,⟨(R u37 Z1969 37),Z5356,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2831 u56 56),Z6682,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3946,Z7775,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4919,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),(R Z5506 u22 22),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6848,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4212,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1494 u85 85),Z5065,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2432 u103 103),(R Z5767 u36 36),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3239,Z7006,Z3239,Z3239⟩⟩,⟨⟨Z765,Z4378,Z765,Z765⟩,⟨(R u24 Z1608 24),(R Z5155 u36 36),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2639,(R (R Z6256 u34 34) u98 98),Z2639,Z2639⟩,⟨Z3390,(R Z7307 u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R (R Z7688 u34 34) u98 98),Z35⟩,⟨Z1031,Z4622,Z1031,Z1031⟩,⟨(R u120 (R u72 Z2056 72) 120),Z5383,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u120 Z2899 120),Z6726,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4088,Z7806,(R Z322 u8 8)⟩,⟨(R u27 Z1371 27),Z4949,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2333,Z5570,Z2333,Z2333⟩,⟨(R u57 Z3118 57),Z6874,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z657,Z4263,Z657,Z657⟩,⟨(R Z1526 u22 22),Z5086,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u80 Z2465 80),Z5850,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3270,Z7054,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z819 80),Z4428,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5181,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,(R Z6438 u85 85),Z2682,Z2682⟩,⟨Z3489,(R (R Z7357 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R (R Z7733 u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4672,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z5421 u22 22) u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2937 121),Z6747,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,⟨Z1394,Z4994,Z1394,Z1394⟩,⟨Z2368,Z5644,Z2368,Z2368⟩,⟨Z3174,Z6923,Z3174,Z3174⟩⟩,⟨⟨(R u10 Z689 10),Z4296,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1543,Z5110,Z1543,Z1543⟩,⟨(R Z2562 u34 34),Z6006,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R u120 Z3301 120),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R Z906 u22 22),Z4480,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5293,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u37 Z2716 37),(R (R Z6537 u34 34) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3551,Z7384,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3868,(R (R Z7757 u34 34) u98 98),(R (R Z163 u8 8) u36 36)⟩,⟨Z1194,Z4728,Z1194,Z1194⟩,⟨Z2222,(R Z5462 u22 22),Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z6798,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4168,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),Z5033,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2398,(R Z5712 u36 36),Z2398,Z2398⟩,⟨Z3201,(R (R Z6982 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z737,(R (R Z4330 u22 22) u36 36),Z737,Z737⟩,⟨(R u27 Z1566 27),Z5132,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2592 u98 98),Z6094,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3351,Z7137,Z3351,Z3351⟩⟩,⟨⟨Z932,Z4530,Z932,Z932⟩,⟨(R u101 Z1898 101),Z5329,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2791 120),(R (R Z6566 u34 34) u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3596,Z7533,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7543,(R u1 Z5 1)⟩,⟨(R u27 Z938 27),Z4546,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5338,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2797,Z6606,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z184 72),Z3879,(R (R Z7762 u34 34) u98 98),(R u72 Z184 72)⟩,⟨(R Z1199 u88 88),(R Z4906 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2230 44),(R (R Z5467 u22 22) u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2977 121),(R Z6813 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4180,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z5040,Z1446,Z1446⟩,⟨Z2407,Z5730,Z2407,Z2407⟩,⟨Z3206,(R (R Z6993 u34 34) u98 98),Z3206,Z3206⟩⟩,⟨⟨(R Z747 u16 16),(R Z4346 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1584 91),(R Z5138 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2613,(R (R Z6129 u34 34) u98 98),Z2613,Z2613⟩,⟨Z3372,Z7144,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R Z7600 u85 85),(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),(R Z4588 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1974 37),Z5364,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2847,Z6704,Z2847,Z2847⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4054,Z7786,(R (R Z272 u22 22) u38 38)⟩,⟨Z1307,Z4925,Z1307,Z1307⟩,⟨(R u101 Z2307 101),Z5525,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u44 Z3069 44),Z6854,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z628,Z4228,Z628,Z628⟩,⟨Z1500,Z5071,Z1500,Z1500⟩,⟨Z2437,(R Z5776 u36 36),Z2437,Z2437⟩,⟨Z3252,Z7012,Z3252,Z3252⟩⟩,⟨⟨(R u80 Z806 80),Z4398,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1635 80),Z5165,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2646,(R (R Z6362 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3441,(R (R (R Z7322 u34 34) u85 85) u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R (R Z7694 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),Z4640,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2096 121),Z5394,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6732,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u72 Z380 72),Z4100,Z7811,(R u72 Z380 72)⟩,⟨(R u91 Z1381 91),Z4977,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z5591,Z2348,Z2348⟩,⟨(R u121 Z3142 121),(R (R Z6891 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z668,Z4269,Z668,Z668⟩,⟨Z1531,(R (R Z5092 u22 22) u36 36),Z1531,Z1531⟩,⟨(R Z2482 u108 108),Z5954,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3280,Z7065,Z3280,Z3280⟩⟩,⟨⟨Z830,Z4444,Z830,Z830⟩,⟨(R Z1788 u36 36),Z5192,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,(R (R Z6496 u34 34) u98 98),Z2688,Z2688⟩,⟨Z3517,Z7362,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R (R Z7739 u34 34) u98 98),(R u65 Z116 65)⟩,⟨(R u24 Z1150 24),Z4686,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2181,(R Z5432 u22 22),Z2181,Z2181⟩,⟨(R u121 Z2942 121),Z6770,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4146,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1399 27),Z5000,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2377,(R Z5665 u36 36),Z2377,Z2377⟩,⟨Z3183,Z6931,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z700 80),Z4307,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1548,(R Z5117 u36 36),Z1548,Z1548⟩,⟨Z2568,Z6026,Z2568,Z2568⟩,⟨(R u120 Z3307 120),Z7119,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z914,Z4496,Z914,Z914⟩,⟨(R (R Z1870 u98 98) u108 108),Z5305,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z6548 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3570,(R Z7498 u85 85),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R (R (R Z7578 u34 34) u85 85) u98 98),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),(R Z4556 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1940 101),Z5345,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2817,Z6618,Z2817,Z2817⟩⟩,⟨⟨Z191,Z3883,(R (R Z7766 u34 34) u98 98),Z191⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4910,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 Z2239 44),(R (R Z5472 u22 22) u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2981 121),(R (R Z6840 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4188,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1467,Z5045,Z1467,Z1467⟩,⟨Z2415,Z5736,Z2415,Z2415⟩,⟨Z3210,(R (R Z6998 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u80 Z753 80),(R Z4362 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1591 91),Z5145,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,Z6138,Z2621,Z2621⟩,⟨Z3378,Z7150,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,(R Z7607 u85 85),(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z4598,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5372,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2887 120),Z6715,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4068,Z7791,(R u72 Z289 72)⟩,⟨Z1348,Z4932,Z1348,Z1348⟩,⟨(R u101 Z2316 101),(R Z5545 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),Z6859,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z642,Z4248,Z642,Z642⟩,⟨Z1506,Z5076,Z1506,Z1506⟩,⟨Z2443,(R Z5787 u36 36),Z2443,Z2443⟩,⟨Z3260,Z7023,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4412,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1651 80),Z5172,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2656,Z6390,Z2656,Z2656⟩,⟨Z3447,(R (R Z7343 u34 34) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,Z7699,(R u65 Z67 65)⟩,⟨(R Z1067 u22 22),Z4652,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u121 Z2109 121),Z5402,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2925 57),(R (R Z6738 u34 34) u98 98),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u72 Z386 72),Z4116,Z7816,(R u72 Z386 72)⟩,⟨(R u91 Z1385 91),Z4984,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),Z5599,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3150 121),Z6896,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4276 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1535,(R Z5099 u22 22),Z1535,Z1535⟩,⟨(R u121 Z2516 121),Z5986,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3291,Z7084,Z3291,Z3291⟩⟩,⟨⟨Z852,Z4458,Z852,Z852⟩,⟨(R Z1813 u103 103),Z5235,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2693,Z6512,Z2693,Z2693⟩,⟨Z3525,Z7368,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R (R Z7744 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),Z4700,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2209,(R Z5443 u22 22),Z2209,Z2209⟩,⟨Z2946,Z6775,Z2946,Z2946⟩⟩,⟨⟨(R u10 Z475 10),Z4154,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1403 27),(R Z5018 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2381,Z5687,Z2381,Z2381⟩,⟨Z3193,(R (R (R Z6961 u34 34) u85 85) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z711 80),(R Z4316 u22 22),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1552,Z5122,Z1552,Z1552⟩,⟨Z2580,(R Z6052 u85 85),Z2580,Z2580⟩,⟨Z3317,(R (R Z7129 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z923,Z4512,Z923,Z923⟩,⟨(R u37 Z1881 37),(R Z5316 u22 22),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6552 u34 34) u98 98),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3577,(R (R Z7523 u34 34) u98 98),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R (R (R Z7591 u34 34) u85 85) u98 98),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),(R Z4568 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),Z5351,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2828 u56 56),Z6658,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3891,Z7771,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4915,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z5489 u22 22),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6845 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z579 10),Z4202,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1476,Z5059,Z1476,Z1476⟩,⟨Z2427,(R Z5760 u36 36),Z2427,Z2427⟩,⟨Z3232,Z7003,Z3232,Z3232⟩⟩,⟨⟨(R u80 Z758 80),Z4372,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1598 91),(R Z5151 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,Z6166,Z2630,Z2630⟩,⟨Z3385,Z7165,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R Z7620 u85 85),(R u65 Z32 65)⟩,⟨Z1019,Z4614,Z1019,Z1019⟩,⟨(R u120 (R u72 Z2053 72) 120),(R Z5380 u36 36),(R u120 (R u72 Z2053 72) 120),(R u120 (R u72 Z2053 72) 120)⟩,⟨(R u120 Z2893 120),Z6722,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z318,Z4076,Z7803,Z318⟩,⟨(R Z1356 u74 74),Z4940,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2325,Z5552,Z2325,Z2325⟩,⟨(R u57 Z3106 57),Z6869,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z650,(R Z4256 u22 22),Z650,Z650⟩,⟨Z1513,Z5082,Z1513,Z1513⟩,⟨(R u44 Z2452 44),Z5799,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3265,Z7028,Z3265,Z3265⟩⟩,⟨⟨(R u80 Z816 80),Z4420,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5177,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 Z2678 120),(R (R (R Z6412 u34 34) u85 85) u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3463,(R (R Z7353 u34 34) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,Z7703,(R u1 Z90 1)⟩,⟨Z1141,Z4666,Z1141,Z1141⟩,⟨(R (R Z2164 u98 98) u108 108),Z5416,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),Z6744,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4128,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1390 91),Z4991,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2359,(R Z5616 u36 36),Z2359,Z2359⟩,⟨Z3169,Z6900,Z3169,Z3169⟩⟩,⟨⟨Z680,Z4288,Z680,Z680⟩,⟨Z1540,(R Z5105 u36 36),Z1540,Z1540⟩,⟨Z2542,Z5997,Z2542,Z2542⟩,⟨Z3297,Z7089,Z3297,Z3297⟩⟩,⟨⟨Z898,Z4470,Z898,Z898⟩,⟨Z1851,Z5244,Z1851,Z1851⟩,⟨(R u37 Z2706 37),(R (R Z6534 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3547,Z7374,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3862,(R (R Z7754 u34 34) u98 98),Z139⟩,⟨Z1164,Z4722,Z1164,Z1164⟩,⟨(R Z2219 u108 108),(R (R Z5454 u22 22) u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),(R Z6793 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z484 10),Z4162,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1423 91),Z5026,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z5699,Z2389,Z2389⟩,⟨Z3198,(R Z6968 u85 85),Z3198,Z3198⟩⟩,⟨⟨(R Z722 u74 74),(R Z4324 u22 22),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1560 27),(R Z5128 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2589,Z6070,Z2589,Z2589⟩,⟨Z3326,(R (R Z7134 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z929,Z4524,Z929,Z929⟩,⟨(R u101 Z1891 101),(R Z5326 u22 22),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2783 120),(R (R Z6562 u34 34) u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3591,(R (R Z7528 u34 34) u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R (R (R Z7595 u34 34) u85 85) u98 98),(R u65 Z20 65)⟩,⟨Z989,(R Z4580 u36 36),Z989,Z989⟩,⟨(R u37 Z1970 37),Z5360,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2834 120),Z6690,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z247,Z3950,Z7782,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4920,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2287 37),(R Z5507 u22 22),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6850,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4216 u36 36),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1495 u85 85),Z5066,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2433 u103 103),(R Z5771 u36 36),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3240,Z7007,Z3240,Z3240⟩⟩,⟨⟨Z768,Z4380,Z768,Z768⟩,⟨(R u24 Z1615 24),(R Z5156 u36 36),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2641,Z6262,Z2641,Z2641⟩,⟨Z3413,(R (R Z7310 u34 34) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R (R Z7689 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),Z4624,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u120 (R u72 Z2057 72) 120),Z5385,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u120 Z2902 120),Z6727,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4092,Z7807,(R Z323 u8 8)⟩,⟨(R u27 Z1377 27),(R Z4957 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2339,Z5572,Z2339,Z2339⟩,⟨(R u121 Z3132 121),Z6875,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z660,Z4264,Z660,Z660⟩,⟨Z1527,(R Z5088 u22 22),Z1527,Z1527⟩,⟨(R u80 Z2470 80),Z5851,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3271,(R (R Z7058 u34 34) u98 98),Z3271,Z3271⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4432 u36 36),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5184,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2684 120),(R Z6442 u85 85),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3491,(R (R Z7358 u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R (R Z7735 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4674,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5426 u22 22),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2938 121),Z6765,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4136,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1395 27),Z4995,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2369,Z5650,Z2369,Z2369⟩,⟨Z3175,Z6924,Z3175,Z3175⟩⟩,⟨⟨(R u10 Z690 10),Z4301,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1544,Z5112,Z1544,Z1544⟩,⟨Z2563,Z6014,Z2563,Z2563⟩,⟨Z3302,(R Z7098 u85 85),Z3302,Z3302⟩⟩,⟨⟨Z907,Z4486,Z907,Z907⟩,⟨(R (R Z1866 u98 98) u108 108),Z5295,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),(R (R Z6538 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3563,Z7387,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3873,(R (R Z7758 u34 34) u98 98),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4730,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),(R Z5463 u22 22),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),Z6801,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4170,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1427 91),Z5034,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,(R Z5714 u36 36),Z2401,Z2401⟩,⟨Z3202,Z6983,Z3202,Z3202⟩⟩,⟨⟨Z738,(R (R Z4332 u22 22) u36 36),Z738,Z738⟩,⟨(R u27 Z1570 27),Z5133,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2593 u98 98),Z6098,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3352,Z7139,Z3352,Z3352⟩⟩,⟨⟨Z933,Z4532,Z933,Z933⟩,⟨(R u101 Z1899 101),Z5333,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2792 120),Z6570,(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3602,Z7536,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z7544,(R u1 Z6 1)⟩,⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1933 101),Z5339,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2799,Z6610,Z2799,Z2799⟩⟩,⟨⟨(R u72 Z185 72),Z3880,(R (R Z7763 u34 34) u98 98),(R u72 Z185 72)⟩,⟨(R u24 Z1206 24),Z4907,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2233 44),(R (R Z5468 u22 22) u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),(R (R Z6829 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4182,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z5041,Z1447,Z1447⟩,⟨Z2409,Z5732,Z2409,Z2409⟩,⟨Z3207,(R (R Z6995 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R Z749 u16 16),(R Z4348 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1585 91),Z5139,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,(R (R Z6130 u34 34) u98 98),Z2616,Z2616⟩,⟨Z3373,Z7146,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R Z7602 u85 85),(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),Z4592,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2011,Z5366,Z2011,Z2011⟩,⟨Z2850,Z6706,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z284 72),Z4056,Z7787,(R u72 Z284 72)⟩,⟨(R u10 Z1324 10),Z4928,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2310 101),Z5529,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3074,Z6855,Z3074,Z3074⟩⟩,⟨⟨Z630,Z4242,Z630,Z630⟩,⟨Z1501,(R Z5073 u22 22),Z1501,Z1501⟩,⟨Z2438,(R Z5778 u36 36),Z2438,Z2438⟩,⟨Z3257,Z7013,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z807 80),Z4400,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1642 80),Z5166,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2647,(R (R Z6364 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3443,(R Z7323 u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3787,(R (R Z7695 u34 34) u98 98),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1063 u22 22),Z4644,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u121 Z2100 121),Z5398,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 (R Z2911 u88 88) 120),Z6734,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4104,Z7812,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1382 91),Z4979,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),Z5593,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),Z6892,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z669,Z4271,Z669,Z669⟩,⟨Z1532,(R Z5093 u22 22),Z1532,Z1532⟩,⟨(R u57 Z2490 57),Z5958,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,Z7066,Z3283,Z3283⟩⟩,⟨⟨(R u1 Z836 1),Z4446,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1791,Z5201,Z1791,Z1791⟩,⟨(R u120 Z2690 120),Z6497,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3519,Z7364,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R (R Z7740 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R u24 Z1151 24),Z4688,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2185,(R (R Z5433 u22 22) u36 36),Z2185,Z2185⟩,⟨(R u121 Z2943 121),Z6771,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z462 10),Z4148,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u27 Z1400 27),Z5010,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2378,(R Z5669 u36 36),Z2378,Z2378⟩,⟨Z3187,(R (R Z6949 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u80 Z701 80),Z4308,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1549,Z5119,Z1549,Z1549⟩,⟨Z2571,Z6030,Z2571,Z2571⟩,⟨(R u120 Z3308 120),Z7124,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z918,Z4504,Z918,Z918⟩,⟨(R u37 Z1878 37),(R Z5313 u22 22),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2748 u85 85),(R (R Z6549 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3572,(R Z7499 u85 85),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R Z7584 u85 85),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R Z4560 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1941 101),Z5347,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2823,Z6619,Z2823,Z2823⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3884,(R (R Z7767 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z4911 u36 36),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 Z2242 44),(R Z5474 u22 22),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2982 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z560,Z4192,Z560,Z560⟩,⟨Z1469,Z5048,Z1469,Z1469⟩,⟨Z2418,Z5737,Z2418,Z2418⟩,⟨Z3211,(R (R Z6999 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z754 80),(R Z4364 u22 22),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1592 91),Z5146,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,Z6154,Z2623,Z2623⟩,⟨Z3380,Z7151,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R Z7608 u85 85),(R u65 Z29 65)⟩,⟨(R u24 Z1008 24),Z4600,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5376 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2888 120),(R Z6718 u85 85),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z298,Z4070,Z7793,Z298⟩,⟨Z1351,Z4934,Z1351,Z1351⟩,⟨(R u101 Z2317 101),(R Z5546 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),Z6860,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z643,Z4250,Z643,Z643⟩,⟨Z1507,Z5077,Z1507,Z1507⟩,⟨(R u44 Z2446 44),(R Z5788 u36 36),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3262,Z7024,Z3262,Z3262⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4414,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1654 u88 88),Z5173,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2662,Z6394,Z2662,Z2662⟩,⟨Z3451,Z7344,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3811,Z7700,(R (R Z87 u74 74) u98 98)⟩,⟨Z1138,Z4656,Z1138,Z1138⟩,⟨Z2112,Z5406,Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z6739,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4120,Z7836,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1387 91),Z4985,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),Z5600,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3155,Z6897,Z3155,Z3155⟩⟩,⟨⟨(R u10 Z677 10),Z4279,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1537,(R Z5100 u22 22),Z1537,Z1537⟩,⟨(R u121 Z2529 121),(R (R Z5989 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3292 120),(R (R Z7085 u34 34) u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z859 65),Z4460,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1814 u103 103),Z5239,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2697,Z6518,Z2697,Z2697⟩,⟨Z3540,Z7369,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R (R Z7745 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u24 Z1156 24),Z4702,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2211,(R (R Z5444 u22 22) u36 36),Z2211,Z2211⟩,⟨(R u57 Z2947 57),Z6776,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4156,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1404 27),(R Z5020 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z5688,Z2382,Z2382⟩,⟨Z3194,(R Z6962 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z712 80),(R Z4318 u22 22),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1554 27),Z5124,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2582,(R (R Z6061 u34 34) u98 98),Z2582,Z2582⟩,⟨Z3319,(R (R Z7131 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z924,(R Z4514 u36 36),Z924,Z924⟩,⟨(R u37 Z1885 37),(R (R Z5317 u22 22) u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6554 u34 34) u98 98),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3578,(R (R Z7525 u34 34) u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R (R (R Z7592 u34 34) u85 85) u98 98),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),(R Z4570 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),Z5352,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2829 u56 56),Z6666,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3914 u22 22),Z7772,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4916,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,(R Z5491 u22 22),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6846 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4204,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1477,Z5060,Z1477,Z1477⟩,⟨(R Z2429 u103 103),(R Z5761 u36 36),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3233,Z7004,Z3233,Z3233⟩⟩,⟨⟨(R u80 Z759 80),Z4374,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1603,(R Z5152 u36 36),Z1603,Z1603⟩,⟨Z2632,Z6250,Z2632,Z2632⟩,⟨Z3386,Z7166,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R Z7622 u85 85),(R u65 Z33 65)⟩,⟨Z1029,Z4616,Z1029,Z1029⟩,⟨(R u120 Z2054 120),(R Z5381 u36 36),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2896 120),Z6723,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z320,Z4080,Z7804,Z320⟩,⟨(R Z1357 u74 74),Z4945,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2329,Z5567,Z2329,Z2329⟩,⟨(R u57 Z3112 57),Z6871,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z651,Z4260,Z651,Z651⟩,⟨Z1516,Z5083,Z1516,Z1516⟩,⟨Z2463,Z5820,Z2463,Z2463⟩,⟨Z3267,Z7030,Z3267,Z3267⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4422,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5178,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 Z2679 120),(R Z6418 u85 85),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3465,(R (R Z7354 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,Z7704,(R u1 Z91 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4668,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5417,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2934 121),Z6745,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4130 u22 22),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1391 91),(R Z4992 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2362,Z5618,Z2362,Z2362⟩,⟨Z3172,Z6921,Z3172,Z3172⟩⟩,⟨⟨Z681,Z4290,Z681,Z681⟩,⟨Z1541,Z5107,Z1541,Z1541⟩,⟨Z2552,Z5998,Z2552,Z2552⟩,⟨(R u120 Z3298 120),Z7090,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z899,Z4472,Z899,Z899⟩,⟨Z1854,Z5245,Z1854,Z1854⟩,⟨(R u37 Z2708 37),(R (R Z6535 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3548,Z7375,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R (R Z7755 u34 34) u98 98),Z141⟩,⟨Z1174,Z4724,Z1174,Z1174⟩,⟨(R Z2220 u108 108),(R Z5457 u22 22),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2952 57),Z6795,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,⟨(R u91 Z1424 91),Z5027,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R Z5710 u36 36),Z2392,Z2392⟩,⟨Z3199,(R Z6969 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z724,(R Z4326 u22 22),Z724,Z724⟩,⟨(R u27 Z1564 27),Z5129,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2590 u98 98),Z6086,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3339,(R (R Z7135 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z930,Z4526,Z930,Z930⟩,⟨(R u101 Z1892 101),Z5327,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2788,(R (R Z6563 u34 34) u98 98),Z2788,Z2788⟩,⟨Z3593,(R (R Z7529 u34 34) u98 98),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R (R (R Z7596 u34 34) u85 85) u98 98),(R u65 Z21 65)⟩,⟨(R u24 Z990 24),(R Z4582 u36 36),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1971 37),Z5361,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2837 120),Z6694,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4050,Z7783,(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4921,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2290 37),(R Z5508 u22 22),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6851,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4220,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1496,Z5067,Z1496,Z1496⟩,⟨(R Z2434 u103 103),(R Z5772 u36 36),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3245,Z7008,Z3245,Z3245⟩⟩,⟨⟨Z770,(R Z4384 u36 36),Z770,Z770⟩,⟨(R u24 Z1617 24),Z5157,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2642,Z6278,Z2642,Z2642⟩,⟨Z3415,Z7311,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3780,(R (R Z7691 u34 34) u98 98),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1037 u88 88),Z4626,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2064,Z5387,Z2064,Z2064⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6728,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4094,Z7808,(R Z324 u8 8)⟩,⟨(R u91 Z1378 91),(R Z4959 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,Z5579,Z2341,Z2341⟩,⟨(R u121 Z3136 121),Z6877,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z663,Z4265,Z663,Z663⟩,⟨Z1528,(R Z5089 u22 22),Z1528,Z1528⟩,⟨(R u80 Z2471 80),Z5852,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3274,Z7059,Z3274,Z3274⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4436,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1765,Z5185,Z1765,Z1765⟩,⟨(R u120 Z2685 120),(R (R Z6493 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3495,(R (R Z7359 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,(R (R Z7736 u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),Z4676,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5428 u22 22),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2939 121),(R Z6766 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1396 27),Z4996,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2371,Z5654,Z2371,Z2371⟩,⟨Z3178,Z6926,Z3178,Z3178⟩⟩,⟨⟨Z691,Z4303,Z691,Z691⟩,⟨Z1545,Z5113,Z1545,Z1545⟩,⟨(R Z2564 u34 34),Z6016,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3303,(R Z7099 u85 85),Z3303,Z3303⟩⟩,⟨⟨Z910,Z4488,Z910,Z910⟩,⟨(R Z1867 u98 98),Z5296,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2732 101),(R (R Z6539 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3564,(R (R (R Z7491 u34 34) u85 85) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3874,(R (R Z7759 u34 34) u98 98),(R Z165 u36 36)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4732,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z5464 u22 22) u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4171,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),Z5036,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2403,(R Z5715 u36 36),Z2403,Z2403⟩,⟨Z3203,Z6986,Z3203,Z3203⟩⟩,⟨⟨Z739,(R Z4336 u22 22),Z739,Z739⟩,⟨(R u27 Z1571 27),Z5135,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z6114,Z2594,Z2594⟩,⟨Z3353,Z7140,Z3353,Z3353⟩⟩,⟨⟨Z934,Z4536,Z934,Z934⟩,⟨(R u101 Z1901 101),Z5334,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2793 120),Z6590,(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3603,Z7537,Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32099 ok32099)
