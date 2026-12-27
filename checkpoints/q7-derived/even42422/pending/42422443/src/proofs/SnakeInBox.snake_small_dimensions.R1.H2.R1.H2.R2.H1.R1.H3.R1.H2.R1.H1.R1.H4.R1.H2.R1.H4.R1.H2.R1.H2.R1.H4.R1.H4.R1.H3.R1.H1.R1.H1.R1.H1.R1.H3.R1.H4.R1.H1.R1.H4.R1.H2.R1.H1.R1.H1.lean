import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s27668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307491728326696) (lf 57349) (lf 57349)) (node (lf 97318524526761) (lf 1135043460572610680) (lf 97318524526761) (lf 97318524526761)) (node (lf 8265136760400524181660) (lf 8191237158922709663770) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114816731)) (node (node (lf 113260302041222) (lf 131955758227542) (lf 113260302041222) (lf 113260302041222)) (node (lf 12416622745) (lf 16577331248) (lf 12416622745) (lf 12416622745)) (node (lf 16443613413) (lf 127558247841886) (lf 16443613413) (lf 16443613413)) (lf 141303956119745)) (node (node (lf 981886983952621714) (lf 136354475409528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1026937276964839618) (lf 129754385449040) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 68726792429613) (lf 3547567)) (node (node (lf 1384489) (lf 1008900885805629480) (lf 1384489) (lf 1384489)) (node (lf 14295916741) (lf 693631313126834188) (lf 14295916741) (lf 14295916741)) (lf 2007251) (lf 3252619))) (node (node (node (lf 1597603) (lf 1135014320024813612) (lf 1597603) (lf 1597603)) (node (lf 132503030800529) (lf 98415418064904) (lf 132503030800529) (lf 132503030800529)) (node (lf 123710025097375) (lf 129754184122416) (lf 123710025097375) (lf 123710025097375)) (lf 139105067180253)) (node (node (lf 14161207443) (lf 131956831969382) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 2023504) (lf 1564735) (lf 1564735)) (node (lf 1108016365787996386) (lf 1153029265336877124) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3227913)) (node (node (lf 10551960982613777399830) (lf 1080958478769815576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1695949) (lf 8559919828922833928200) (lf 1695949) (lf 1695949)) (lf 139104127393965) (lf 3178833)) (node (node (lf 11879653513) (lf 1080969475228434476) (lf 11879653513) (lf 11879653513)) (node (lf 8120885333) (lf 120955675049996) (lf 8120885333) (lf 8120885333)) (lf 8389566549) (lf 3441023))) (node (node (node (lf 1122313) (lf 109964250529850) (lf 1122313) (lf 1122313)) (node (lf 1387172460663054386) (lf 16577036300) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 17181712604) (lf 8560280138883256778800) (lf 17181712604) (lf 17181712604)) (lf 141304358985967)) (node (node (lf 2080579607) (lf 131951865495580) (lf 2080579607) (lf 2080579607)) (node (lf 12819226783) (lf 107764152582212) (lf 12819226783) (lf 12819226783)) (node (lf 136905372803303) (lf 130849266335814) (lf 136905372803303) (lf 136905372803303)) (lf 3277089)) (node (node (lf 158333969612824) (lf 6862963500321660567580) (lf 158333969612824) (lf 158333969612824)) (node (lf 15906480269) (lf 9127460872) (lf 15906480269) (lf 15906480269)) (lf 140203907735783) (lf 3162463)) (node (node (lf 1342130966965370914) (lf 1035937877135769646) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6107586587) (lf 999876089399001100) (lf 6107586587) (lf 6107586587)) (lf 2023543) (lf 125357412974692))) (node (node (node (lf 900812294652502150) (lf 116561655914580) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 2023615) (lf 1071933684510515212) (lf 2023615) (lf 2023615)) (node (lf 13134604257418583777378) (lf 14898937926) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304359002353)) (node (node (lf 466969) (lf 1135012668878323776) (lf 466969) (lf 466969)) (node (lf 140750441873584) (lf 12013142086) (lf 140750441873584) (lf 140750441873584)) (node (lf 9150666052579048063144) (lf 8781713149551467921500) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391797)) (node (node (lf 15369412781) (lf 123158725361692) (lf 15369412781) (lf 15369412781)) (node (lf 2752593) (lf 1062924286098456584) (lf 2752593) (lf 2752593)) (lf 141303419363505) (lf 3195245)) (node (node (lf 11879702695) (lf 16107962568) (lf 11879702695) (lf 11879702695)) (node (lf 68725718556701) (lf 8781713105571002810380) (lf 68725718556701) (lf 68725718556701)) (lf 9445854497302812360888) (lf 878307490923020316)))) (node (node (node (node (lf 155655) (lf 1026927928699289640) (lf 155655) (lf 155655)) (node (lf 97318524493969) (lf 1117024664285020260) (lf 97318524493969) (lf 97318524493969)) (node (lf 9298167940976408625308) (lf 990876586591436826) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2072701)) (node (node (lf 9731940489) (lf 125359359549540) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 990890336124108848) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 129757942218856) (lf 1892455) (lf 1892455)) (lf 9482770506747171569856)) (node (node (lf 51129237069837) (lf 1117019161089736806) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027736546106338197510) (lf 999920075568562268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1639378441399468076) (lf 3260741)) (node (node (lf 57727649128457) (lf 131954818482216) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443416773) (lf 8781343810401557757964) (lf 16443416773) (lf 16443416773)) (lf 2056419) (lf 3449251))) (node (node (node (lf 4630618117) (lf 1035935128356700206) (lf 4630618117) (lf 4630618117)) (node (lf 8855234388183685070992) (lf 990866692798906376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 140202699579551) (lf 882802289357127728) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131228)) (node (node (lf 12147990675) (lf 136355549569144) (lf 12147990675) (lf 12147990675)) (node (lf 8523358271) (lf 16577708126) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720846502) (lf 8191345268403510935620) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195149)) (node (node (lf 122608365592731) (lf 131954818351128) (lf 122608365592731) (lf 122608365592731)) (node (lf 1695939) (lf 84671522357256) (lf 1695939) (lf 1695939)) (lf 9298240007368015970476) (lf 3293521)) (node (node (lf 15637749897) (lf 123158725492780) (lf 15637749897) (lf 15637749897)) (node (lf 189124053745748) (lf 130851279847436) (lf 189124053745748) (lf 189124053745748)) (lf 7852433461) (lf 107212988088350))) (node (node (node (lf 1188972293469052934) (lf 1116999922454822970) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 516119) (lf 135799081844748) (lf 516119) (lf 516119)) (node (lf 15772475619) (lf 8707908134668730171440) (lf 15772475619) (lf 15772475619)) (lf 140204578824415)) (node (node (lf 10671562903) (lf 123156577779752) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 990899676335603763) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 1062970465587003462) (lf 128108608430249) (lf 128108608430249)) (lf 3457321)) (node (node (lf 811043) (lf 8412490002516081475612) (lf 811043) (lf 811043)) (node (lf 7449747535) (lf 129751499767816) (lf 7449747535) (lf 7449747535)) (lf 140203773452463) (lf 3318163)) (node (node (lf 7315234829) (lf 123158725656640) (lf 7315234829) (lf 7315234829)) (node (lf 16846135515) (lf 1152998479011299340) (lf 16846135515) (lf 16846135515)) (lf 974935) (lf 138551552508028))) (node (node (node (lf 147337511141389) (lf 126457260564582) (lf 147337511141389) (lf 147337511141389)) (node (lf 9076653869361316282518) (lf 1153057303689166860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307766132963) (lf 17180917830) (lf 130307766132963) (lf 130307766132963)) (lf 141304358969537)) (node (node (lf 32437673631771) (lf 125357748519012) (lf 32437673631771) (lf 32437673631771)) (node (lf 1614019) (lf 122057803939910) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 8781713156148537688168) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 125356406571170) (lf 131956428996636) (lf 125356406571170) (lf 125356406571170)) (node (lf 14430150867) (lf 8560280116893024223240) (lf 14430150867) (lf 14430150867)) (lf 141303419314353) (lf 3162479)) (node (node (lf 16040452263) (lf 1035953272043389028) (lf 16040452263) (lf 16040452263)) (node (lf 1567320846287667228) (lf 8560081968405024210970) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 2056315) (lf 123158389817372)))) (node (node (node (node (lf 548883) (lf 1135014319756378152) (lf 548883) (lf 548883)) (node (lf 132503030849681) (lf 806221308240166920) (lf 132503030849681) (lf 132503030849681)) (node (lf 69825364418591) (lf 8781650062872800903194) (lf 69825364418591) (lf 69825364418591)) (lf 68727329366109)) (node (node (lf 96766755176584) (lf 136354475827320) (lf 96766755176584) (lf 96766755176584)) (node (lf 1531963) (lf 13154312260) (lf 1531963) (lf 1531963)) (node (lf 61029808365639) (lf 140753327095916) (lf 61029808365639) (lf 61029808365639)) (lf 3162371)) (node (node (lf 121506572230797) (lf 1135043455203901560) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490487432) (lf 1071978769118249054) (lf 13490487432) (lf 13490487432)) (lf 132507057823949) (lf 3227975)) (node (node (lf 89464347826477860678582280) (lf 1080990365681238056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6376054855) (lf 8117360102938608271372) (lf 6376054855) (lf 6376054855)) (lf 1728691) (lf 3219847))) (node (node (node (lf 4764803079) (lf 878307492533633076) (lf 4764803079) (lf 4764803079)) (node (lf 434227) (lf 1071955126732570632) (lf 434227) (lf 434227)) (node (lf 9371954918371161129118) (lf 8707746005082144538672) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1139548161054703836)) (node (node (lf 14295670937) (lf 1144050657881211000) (lf 14295670937) (lf 14295670937)) (node (lf 8523341871) (lf 15838666860) (lf 8523341871) (lf 8523341871)) (node (lf 66527500754985) (lf 8560289157077627813956) (lf 66527500754985) (lf 66527500754985)) (lf 3326221)) (node (node (lf 2080612377) (lf 1080950782456741916) (lf 2080612377) (lf 2080612377)) (node (lf 1925315) (lf 8707556831907562078216) (lf 1925315) (lf 1925315)) (lf 69826438324327) (lf 3211609)) (node (node (lf 128105521160329) (lf 1117002670294368300) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794139) (lf 8117450174931155845132) (lf 1794139) (lf 1794139)) (lf 16712114357) (lf 107214464483380))) (node (node (node (lf 110511187370119) (lf 963877535526600768) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515687) (lf 999876089398845452) (lf 1515687) (lf 1515687)) (node (lf 59930430972003) (lf 120959433146436) (lf 59930430972003) (lf 59930430972003)) (lf 9445881518900173848766)) (node (node (lf 10671546503) (lf 109962840899630) (lf 10671546503) (lf 10671546503)) (node (lf 11806492703664705568816) (lf 999906881429028932) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 136904835899593) (lf 1071978764487606342) (lf 136904835899593) (lf 136904835899593)) (lf 3309867)) (node (node (lf 12148088995) (lf 9371720694350722990108) (lf 12148088995) (lf 12148088995)) (node (lf 16040845519) (lf 8117450172732132589576) (lf 16040845519) (lf 16040845519)) (lf 9372026984762365821102) (lf 3539301)) (node (node (lf 130304007577741) (lf 131956429291584) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967070875) (lf 8560280119092047478796) (lf 14967070875) (lf 14967070875)) (lf 2023639) (lf 878307490654584856))) (node (node (node (lf 112160656195725) (lf 139651400097918) (lf 112160656195725) (lf 112160656195725)) (node (lf 4362543145) (lf 1112496870435356698) (lf 4362543145) (lf 4362543145)) (node (lf 15906676963) (lf 15838576720) (lf 15906676963) (lf 15906676963)) (lf 141304224751857)) (node (node (lf 10404368998033204142098) (lf 138551888052348) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1459221260487139394) (lf 130849266253875) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1007723) (lf 3522871)) (node (node (lf 6912598055) (lf 8486529180390187106332) (lf 6912598055) (lf 6912598055)) (node (lf 8043744303020015894674) (lf 8707863076682223829000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153054011731804336) (lf 3309935)) (node (node (lf 26941189365801) (lf 1117019164847833190) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510733455517) (lf 10335420442) (lf 121510733455517) (lf 121510733455517)) (lf 8523833435) (lf 1144021518205829148)))) (node (node (node (node (lf 1335431) (lf 123158389948460) (lf 1335431) (lf 1335431)) (node (lf 132504104607917) (lf 16577003528) (lf 132504104607917) (lf 132504104607917)) (node (lf 12913288357382309134366) (lf 11811815472) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 14020088513050675347548)) (node (node (lf 10109185075051814371347) (lf 131956697751652) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 104466155454618) (lf 2023494) (lf 104466155454618) (lf 104466155454618)) (node (lf 108203214782563847118569510) (lf 999906875724578884) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3547567)) (node (node (lf 2080595991) (lf 900805697581842456) (lf 2080595991) (lf 2080595991)) (node (lf 745551) (lf 7231754255613330292744) (lf 745551) (lf 745551)) (lf 132507057627309) (lf 3244363)) (node (node (lf 97318121824393) (lf 1080959579623637036) (lf 97318121824393) (lf 97318121824393)) (node (lf 135254830145746) (lf 8781442889593360089100) (lf 135254830145746) (lf 135254830145746)) (lf 8121131109) (lf 3539325))) (node (node (node (lf 10134560903) (lf 131954483036212) (lf 10134560903) (lf 10134560903)) (node (lf 1532083) (lf 792710503654096908) (lf 1532083) (lf 1532083)) (node (lf 140752589668572) (lf 999895880608301104) (lf 140752589668572) (lf 140752589668572)) (lf 115457138711704186634747966)) (node (node (lf 116560313385106) (lf 131951597060120) (lf 116560313385106) (lf 116560313385106)) (node (lf 17114341567) (lf 17180917811) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404901) (lf 8781695121958818873412) (lf 132506789404901) (lf 132506789404901)) (lf 3293467)) (node (node (lf 1297071879068287000) (lf 8486258964412544385052) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 15906480325) (lf 792708305905909768) (lf 15906480325) (lf 15906480325)) (lf 13503584176538449985582) (lf 3195229)) (node (node (lf 7181131821) (lf 9372062976718496792620) (lf 7181131821) (lf 7181131821)) (node (lf 6241869851) (lf 8781532961585907662860) (lf 6241869851) (lf 6241869851)) (lf 16443547861) (lf 13423370384))) (node (node (node (lf 110512261243017) (lf 131954483134528) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466535) (lf 1112516660705427468) (lf 1466535) (lf 1466535)) (node (lf 59930430971973) (lf 130855037943876) (lf 59930430971973) (lf 59930430971973)) (lf 70927023808577)) (node (node (lf 1677910025) (lf 109964048859200) (lf 1677910025) (lf 1677910025)) (node (lf 1153027620231119024) (lf 1062957276212330564) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136905372803241) (lf 1071978764487606352) (lf 136905372803241) (lf 136905372803241)) (lf 3244337)) (node (node (lf 15369412771) (lf 1008911880116764700) (lf 15369412771) (lf 15369412771)) (node (lf 22549241934) (lf 8781532959386884407304) (lf 22549241934) (lf 22549241934)) (lf 141303419363565) (lf 3457383)) (node (node (lf 3288719399) (lf 123159531028564) (lf 3288719399) (lf 3288719399)) (node (lf 1810525) (lf 8781650055176219508748) (lf 1810525) (lf 1810525)) (lf 113643749955258445950943288) (lf 131954482806808))) (node (node (node (lf 11745239175) (lf 1117009268907638868) (lf 11745239175) (lf 11745239175)) (node (lf 8120639529) (lf 1112519960179884058) (lf 8120639529) (lf 8120639529)) (node (lf 15906709733) (lf 127558113624156) (lf 15906709733) (lf 15906709733)) (lf 141304224686273)) (node (node (lf 120407194837147) (lf 131955757809750) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377215173) (lf 140754065293382) (lf 125908377215173) (lf 125908377215173)) (lf 16040943843) (lf 3375425)) (node (node (lf 15503515811) (lf 1117024659453181980) (lf 15503515811) (lf 15503515811)) (node (lf 7852499029) (lf 8781713103371979554824) (lf 7852499029) (lf 7852499029)) (lf 111830139851395718072385586) (lf 3391859)) (node (node (lf 1369121227842879528) (lf 131956697989220) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 123709890928797) (lf 129752707727386) (lf 123709890928797) (lf 123709890928797)) (lf 16980599019) (lf 1116999920575774750))))) (node (node (node (node (node (lf 155653) (lf 109964250382376) (lf 155653) (lf 155653)) (node (lf 97318524526737) (lf 1144050659827368056) (lf 97318524526737) (lf 97318524526737)) (node (lf 9298167940976811344028) (lf 8560172040397571784730) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816699)) (node (node (lf 113261375783046) (lf 1117010368419266646) (lf 113261375783046) (lf 113261375783046)) (node (lf 16711622837) (lf 1112496871911751728) (lf 16711622837) (lf 16711622837)) (node (lf 15906676933) (lf 129757271130206) (lf 15906676933) (lf 15906676933)) (lf 141303419248833)) (node (node (lf 1286173) (lf 139653010292862) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 135805524607056) (lf 56630687948871) (lf 56630687948871)) (lf 1639378441399517284) (lf 3178821)) (node (node (lf 26940786663433) (lf 123158725460008) (lf 26940786663433) (lf 26940786663433)) (node (lf 134705007206597) (lf 693631313797922828) (lf 134705007206597) (lf 134705007206597)) (lf 2007219) (lf 3375481))) (node (node (node (lf 106663500726406) (lf 878307492130979886) (lf 106663500726406) (lf 106663500726406)) (node (lf 132504104607889) (lf 135798813409288) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202833862815) (lf 130853695766576) (lf 140202833862815) (lf 140202833862815)) (lf 141304224719085)) (node (node (lf 14161240211) (lf 1117019164512288870) (lf 14161240211) (lf 14161240211)) (node (lf 4362592315) (lf 14765416540) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394278) (lf 1044942872669454404) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260681)) (node (node (lf 10671579287) (lf 6862999526919656341528) (lf 10671579287) (lf 10671579287)) (node (lf 1679555) (lf 8707493781512778776584) (lf 1679555) (lf 1679555)) (lf 9298240007368016167116) (lf 3211601)) (node (node (lf 15637815465) (lf 9150449846254446313516) (lf 15637815465) (lf 15637815465)) (node (lf 5839167513) (lf 122055186694156) (lf 5839167513) (lf 5839167513)) (lf 8389566517) (lf 3211649))) (node (node (node (lf 9740061028098481635332) (lf 123158390063162) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1387172460663054386) (lf 882803942651101196) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6913040483) (lf 8707854091473201627184) (lf 6913040483) (lf 6913040483)) (lf 141304358985951)) (node (node (lf 5838675991) (lf 1116978479159509020) (lf 5838675991) (lf 5838675991)) (node (lf 17114325167) (lf 135802839941188) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404873) (lf 140746078945350) (lf 132506789404873) (lf 132506789404873)) (lf 3326241)) (node (node (lf 158333969596440) (lf 900814493943431196) (lf 158333969596440) (lf 158333969596440)) (node (lf 1695823) (lf 120955406614536) (lf 1695823) (lf 1695823)) (lf 132507192058031) (lf 3211615)) (node (node (lf 1417261) (lf 131956429144110) (lf 1417261) (lf 1417261)) (node (lf 8255135771) (lf 1044912086343794700) (lf 8255135771) (lf 8255135771)) (lf 991351) (lf 126456924602470))) (node (node (node (lf 1155085) (lf 117661167542358) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 1071955127001006092) (lf 1368215) (lf 1368215)) (node (lf 13134568226422340206660) (lf 15570108486) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 141304359002337)) (node (node (lf 10268893321) (lf 1144019868133081152) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 16576544838) (lf 1597507) (lf 1597507)) (node (lf 8855486620552901755048) (lf 8707908159957497610334) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424565)) (node (node (lf 98967590600866) (lf 1026930676673052700) (lf 98967590600866) (lf 98967590600866)) (node (lf 5839167571) (lf 1071931485487415304) (lf 5839167571) (lf 5839167571)) (lf 141303419347177) (lf 3244397)) (node (node (lf 12819243183) (lf 136354475868280) (lf 12819243183) (lf 12819243183)) (node (lf 1567320846287716436) (lf 9445795892225754628108) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 1153058410315284664) (lf 109964250284060)))) (node (node (node (node (lf 286727) (lf 1035935127954047016) (lf 286727) (lf 286727)) (node (lf 132503030849705) (lf 1117024664419237990) (lf 132503030849705) (lf 132503030849705)) (node (lf 1826911) (lf 999883785980395546) (lf 1826911) (lf 1826911)) (lf 70926889607277)) (node (node (lf 11879456909) (lf 126458871177318) (lf 11879456909) (lf 11879456909)) (node (lf 12416524441) (lf 1062947930162167856) (lf 12416524441) (lf 12416524441)) (node (lf 57731273482311) (lf 130857453863016) (lf 57731273482311) (lf 57731273482311)) (lf 9482770506746634698944)) (node (node (lf 6241361933) (lf 136355549151352) (lf 6241361933) (lf 6241361933)) (node (lf 98531217821735768159698950) (lf 1112516666074136668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104396091627) (lf 3342661)) (node (node (lf 10920724719606218145800) (lf 1117002670025932840) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1098999269653364932) (lf 96766418878476) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056403) (lf 3473785))) (node (node (node (lf 1105927) (lf 131954482987054) (lf 1105927) (lf 1105927)) (node (lf 8855301943827497320592) (lf 1112510063367127048) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9371954918371161194702) (lf 8117450194722365145136) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153060609606975724)) (node (node (lf 14295670931) (lf 138554572824700) (lf 14295670931) (lf 14295670931)) (node (lf 4228341807) (lf 16577790056) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 8560280149878373056580) (lf 1908841) (lf 1908841)) (lf 3244301)) (node (node (lf 14966579351) (lf 1008923974476415000) (lf 14966579351) (lf 14966579351)) (node (lf 1794255) (lf 7231817306008113594376) (lf 1794255) (lf 1794255)) (lf 9298226494919463764140) (lf 3342673)) (node (node (lf 101716705222793) (lf 1026930677746794540) (lf 101716705222793) (lf 101716705222793)) (node (lf 189121772027928) (lf 140746884644876) (lf 189121772027928) (lf 189121772027928)) (lf 16980582645) (lf 107213659177000))) (node (node (node (lf 1188972293469052932) (lf 1135014320964337722) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 93696104730989123072213014) (lf 98415686582284) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15504007331) (lf 8781713125362212110384) (lf 15504007331) (lf 15504007331)) (lf 140203773386943)) (node (node (lf 10268893319) (lf 131952670801960) (lf 10268893319) (lf 10268893319)) (node (lf 4362592305) (lf 990899682174271556) (lf 4362592305) (lf 4362592305)) (node (lf 136905372803301) (lf 1071977664975962182) (lf 136905372803301) (lf 136905372803301)) (lf 3522857)) (node (node (lf 1368227) (lf 1080958479038251036) (lf 1368227) (lf 1368227)) (node (lf 6375989319) (lf 130851011411976) (lf 6375989319) (lf 6375989319)) (lf 9372026984762366017742) (lf 3375461)) (node (node (lf 59926672416781) (lf 1035937878343729216) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832853147) (lf 999876089399083020) (lf 14832853147) (lf 14832853147)) (lf 2040055) (lf 139651064135806))) (node (node (node (lf 1206988891270258692) (lf 16107765955) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4362543157) (lf 10335182874) (lf 4362543157) (lf 4362543157)) (node (lf 128108474425541) (lf 14764703824) (lf 128108474425541) (lf 128108474425541)) (lf 141304358904033)) (node (node (lf 50029725442067) (lf 126457260146790) (lf 50029725442067) (lf 50029725442067)) (node (lf 1728707) (lf 135804584968262) (lf 1728707) (lf 1728707)) (lf 7449976939) (lf 3408183)) (node (node (lf 125356406571176) (lf 1117015863360159772) (lf 125356406571176) (lf 125356406571176)) (node (lf 14698586323) (lf 8707854069482969071624) (lf 14698586323) (lf 14698586323)) (lf 1153054011731837160) (lf 3211631)) (node (node (lf 16040583343) (lf 131956697792612) (lf 16040583343) (lf 16040583343)) (node (lf 123709890978005) (lf 8707655920994969059354) (lf 123709890978005) (lf 123709890978005)) (lf 8523849851) (lf 131954482839580)))) (node (node (node (node (lf 548899) (lf 1144021519011135528) (lf 548899) (lf 548899)) (node (lf 106114751766697) (lf 630578722608611336) (lf 106114751766697) (lf 106114751766697)) (node (lf 12913288357382577635406) (lf 8781713113267584204826) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 114852675792889672658419804)) (node (node (lf 1204243) (lf 138553499082876) (lf 1204243) (lf 1204243)) (node (lf 4228341787) (lf 16577495108) (lf 4228341787) (lf 4228341787)) (node (lf 61029808136231) (lf 140753461313646) (lf 61029808136231) (lf 61029808136231)) (lf 3195139)) (node (node (lf 14832345229) (lf 1144050654458658936) (lf 14832345229) (lf 14832345229)) (node (lf 127556839309448) (lf 1112519965682810988) (lf 127556839309448) (lf 127556839309448)) (lf 132507057823917) (lf 3260743)) (node (node (lf 11879653543) (lf 1117024660258488360) (lf 11879653543) (lf 11879653543)) (node (lf 5839052823) (lf 8191147079233580695564) (lf 5839052823) (lf 5839052823)) (lf 9224480056518695862450) (lf 3375485))) (node (node (node (lf 4764917767) (lf 109964250480692) (lf 4764917767) (lf 4764917767)) (node (lf 483379) (lf 693631311851765772) (lf 483379) (lf 483379)) (node (lf 9371954918370892693662) (lf 8781532981377116962864) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153060609204256988)) (node (node (lf 14295670941) (lf 1144052856904466556) (lf 14295670941) (lf 14295670941)) (node (lf 12953575611) (lf 16577822828) (lf 12953575611) (lf 12953575611)) (node (lf 66527500738601) (lf 8707863109667572662340) (lf 66527500738601) (lf 66527500738601)) (lf 3358995)) (node (node (lf 4362330141) (lf 6346436651858344083484) (lf 4362330141) (lf 4362330141)) (node (lf 1925339) (lf 8781343808202534502408) (lf 1925339) (lf 1925339)) (lf 69826438291503) (lf 3227993)) (node (node (lf 8560118009301034123400) (lf 1117015864433901612) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376104027) (lf 8191237151226128269324) (lf 6376104027) (lf 6376104027)) (lf 16980549861) (lf 107214867136570))) (node (node (node (lf 92919001391241) (lf 123158390112320) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515671) (lf 999897532962947084) (lf 1515671) (lf 1515671)) (node (lf 57731139264581) (lf 122058944790596) (lf 57731139264581) (lf 57731139264581)) (lf 2105473)) (node (node (lf 14429708439) (lf 109963243552820) (lf 14429708439) (lf 14429708439)) (node (lf 141300197744817) (lf 1112511166905303108) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899561) (lf 1153043558988234822) (lf 136904835899561) (lf 136904835899561)) (lf 3326251)) (node (node (lf 15369314467) (lf 900815593455075356) (lf 15369314467) (lf 15369314467)) (node (lf 1827023) (lf 8191237149027105013768) (lf 1827023) (lf 1827023)) (lf 9372026984762097385646) (lf 3359079)) (node (node (lf 15906218125) (lf 1117015865776078912) (lf 15906218125) (lf 15906218125)) (node (lf 14698569883) (lf 8781641047976964751372) (lf 14698569883) (lf 14698569883)) (lf 2039929) (lf 109964250251288))) (node (node (node (lf 112161729937549) (lf 123159530987604) (lf 112161729937549) (lf 112161729937549)) (node (lf 4362543129) (lf 98416626024474) (lf 4362543129) (lf 4362543129)) (node (lf 15369789637) (lf 15972810832) (lf 15369789637) (lf 15369789637)) (lf 141304224751841)) (node (node (lf 10404369013426501156891) (lf 139651399680126) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1459212463387459588) (lf 130853897093190) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16040960235) (lf 3359035)) (node (node (lf 11745435815) (lf 9150611967044938924060) (lf 11745435815) (lf 11745435815)) (node (lf 1744981) (lf 8781650052977196253192) (lf 1744981) (lf 1744981)) (lf 1153054011597586608) (lf 3342703)) (node (node (lf 35737416622125) (lf 136355549610104) (lf 35737416622125) (lf 35737416622125)) (node (lf 139103053766813) (lf 120956614574106) (lf 139103053766813) (lf 139103053766813)) (lf 8523833403) (lf 878307491057238046)))) (node (node (node (node (lf 1597575) (lf 1035935128222482476) (lf 1597575) (lf 1597575)) (node (lf 132503030833297) (lf 882780298319126536) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025195679) (lf 120958090969136) (lf 123710025195679) (lf 123710025195679)) (lf 14020102025498824900700)) (node (node (lf 1237139) (lf 1117018065000661092) (lf 1237139) (lf 1237139)) (node (lf 137451705688242) (lf 655411) (lf 137451705688242) (lf 137451705688242)) (node (lf 131407277777123) (lf 1044942872669372484) (lf 131407277777123) (lf 131407277777123)) (lf 3383707)) (node (node (lf 6375596059) (lf 1008892088638734360) (lf 6375596059) (lf 6375596059)) (node (lf 876623) (lf 630578719320277000) (lf 876623) (lf 876623)) (lf 139104127590605) (lf 3260747)) (node (node (lf 128104984289447) (lf 900825490133614636) (lf 128104984289447) (lf 128104984289447)) (node (lf 1108007568553951382) (lf 107761535320076) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121131093) (lf 3359103))) (node (node (node (lf 11208302727) (lf 1116999922052169780) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 1112485874379390988) (lf 1466531) (lf 1466531)) (node (lf 15101313244) (lf 1044931877553094704) (lf 15101313244) (lf 15101313244)) (lf 115457138711704186634616894)) (node (node (lf 116560313417874) (lf 756690508969213980) (lf 116560313417874) (lf 116560313417874)) (node (lf 12819325103) (lf 17181335680) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 8781713136357328388164) (lf 136904835916005) (lf 136904835916005)) (lf 3326235)) (node (node (lf 158331687895064) (lf 1080956280014962716) (lf 158331687895064) (lf 158331687895064)) (node (lf 13758931085) (lf 8117360100739585015816) (lf 13758931085) (lf 13758931085)) (lf 132507192090855) (lf 3244381)) (node (node (lf 1342130966160048162) (lf 9372080991117006307372) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6376087635) (lf 9445615748240659480588) (lf 6376087635) (lf 6376087635)) (lf 16443547829) (lf 116561319952468))) (node (node (node (lf 756688309946753158) (lf 1116999922857476160) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1466519) (lf 1062926485121556492) (lf 1466519) (lf 1466519)) (node (lf 64328477483077) (lf 140750642741316) (lf 64328477483077) (lf 64328477483077)) (lf 70926889590849)) (node (node (lf 204823) (lf 123158188392512) (lf 204823) (lf 204823)) (node (lf 140750441922744) (lf 1112518863486812228) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789159081) (lf 8781650099156684619868) (lf 132506789159081) (lf 132506789159081)) (lf 3309873)) (node (node (lf 12148121769) (lf 1080969474154692636) (lf 12148121769) (lf 12148121769)) (node (lf 22549241934) (lf 990866690986786824) (lf 22549241934) (lf 22549241934)) (lf 132507192107185) (lf 3539303)) (node (node (lf 4228259887) (lf 131955624050772) (lf 4228259887) (lf 4228259887)) (node (lf 68725718605909) (lf 9445732841830971326476) (lf 68725718605909) (lf 68725718605909)) (lf 141303956283625) (lf 1116999920173121560))) (node (node (node (lf 11745353873) (lf 1135023667417153620) (lf 11745353873) (lf 11745353873)) (node (lf 8120639513) (lf 11811577904) (lf 8120639513) (lf 8120639513)) (node (lf 134705812644037) (lf 129757136912476) (lf 134705812644037) (lf 134705812644037)) (lf 141304224555201)) (node (node (lf 837756402579759250) (lf 125359359131748) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 954875284611965122) (lf 135804450734160) (lf 954875284611965122) (lf 954875284611965122)) (lf 16846282987) (lf 3408193)) (node (node (lf 15503581351) (lf 1144046257217454108) (lf 15503581351) (lf 15503581351)) (node (lf 64327672045637) (lf 6493947545257412608012) (lf 64327672045637) (lf 64327672045637)) (lf 2023669) (lf 3424627)) (node (node (lf 1369129474381430828) (lf 131956832206950) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 139103322218653) (lf 130852219371546) (lf 139103322218653) (lf 139103322218653)) (lf 16980599003) (lf 1135014319085289502))))) (node (node (node (node (node (lf 286725) (lf 963877533915988008) (lf 286725) (lf 286725)) (node (lf 132503030849709) (lf 1144052858850623612) (lf 132503030849709) (lf 132503030849709)) (node (lf 9298167940976811278492) (lf 8707745992987516633114) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16846250171)) (node (node (lf 113261375897744) (lf 1135024766928781398) (lf 113261375897744) (lf 113261375897744)) (node (lf 12953526441) (lf 135801497763888) (lf 12953526441) (lf 12953526441)) (node (lf 16443547845) (lf 130856782774366) (lf 16443547845) (lf 16443547845)) (lf 9482770506747171700960)) (node (node (lf 1946378253) (lf 131956697333860) (lf 1946378253) (lf 1946378253)) (node (lf 12027736550504854511682) (lf 135805658841168) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1639370194860933164) (lf 3195205)) (node (node (lf 31339370061833) (lf 1026930677478359080) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832804037) (lf 8559982881516640485388) (lf 14832804037) (lf 14832804037)) (lf 2056439) (lf 3408249))) (node (node (node (lf 872488965) (lf 109964250431534) (lf 872488965) (lf 872488965)) (node (lf 7084346957107568115856) (lf 990866690986631176) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122610245099679) (lf 140749300564016) (lf 122610245099679) (lf 122610245099679)) (lf 141304224653533)) (node (node (lf 10537345171) (lf 1135033563021803622) (lf 10537345171) (lf 10537345171)) (node (lf 4362592303) (lf 16577691740) (lf 4362592303) (lf 4362592303)) (node (lf 1108013067185963174) (lf 1062957271447371844) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3326217)) (node (node (lf 12819095707) (lf 9150395792063801491480) (lf 12819095707) (lf 12819095707)) (node (lf 1794253) (lf 8781280757807751200776) (lf 1794253) (lf 1794253)) (lf 9298240007368016167084) (lf 3244369)) (node (node (lf 12416524425) (lf 9298023798844391161900) (lf 12416524425) (lf 12416524425)) (node (lf 8120885273) (lf 127552744914956) (lf 8120885273) (lf 8120885273)) (lf 7852564565) (lf 107212585435160))) (node (node (node (lf 1188963496369373188) (lf 1035935129162006586) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515701) (lf 1112496869495832588) (lf 1515701) (lf 1515701)) (node (lf 7181492323) (lf 8560289146082511536176) (lf 7181492323) (lf 7181492323)) (lf 141304358887647)) (node (node (lf 5838725143) (lf 131951999713310) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 107764152664132) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404841) (lf 999920069864292422) (lf 132506789404841) (lf 132506789404841)) (lf 3375401)) (node (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 122054918258696) (lf 5436465223) (lf 5436465223)) (lf 140203907735759) (lf 3244383)) (node (node (lf 3288702989) (lf 131956429193268) (lf 3288702989) (lf 3288702989)) (node (lf 14967087323) (lf 1062926485121712140) (lf 14967087323) (lf 14967087323)) (lf 1040503) (lf 16107724944))) (node (node (node (lf 147336437276676) (lf 15034024131) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023591) (lf 1071933685114978316) (lf 2023591) (lf 2023591)) (node (lf 13134604255219359170628) (lf 15838576710) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304359002305)) (node (node (lf 12416393353) (lf 117661167124566) (lf 12416393353) (lf 12416393353)) (node (lf 565315) (lf 120958292295750) (lf 565315) (lf 565315)) (node (lf 9150634525732254580904) (lf 8781695136252470034526) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473717)) (node (node (lf 125355869667490) (lf 1035937875927810076) (lf 125355869667490) (lf 125355869667490)) (node (lf 6107603027) (lf 1152996279988043784) (lf 6107603027) (lf 6107603027)) (lf 132507057856689) (lf 3260781)) (node (node (lf 131404458762415) (lf 138553499123836) (lf 131404458762415) (lf 131404458762415)) (node (lf 1567303803656110108) (lf 96767358402586) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 1121531563521933496) (lf 954870333855924252)))) (node (node (node (node (lf 548871) (lf 131954482937896) (lf 548871) (lf 548871)) (node (lf 106114751783057) (lf 135799081689100) (lf 106114751783057) (lf 106114751783057)) (node (lf 69825364451415) (lf 1071941381092065306) (lf 69825364451415) (lf 69825364451415)) (lf 68727732019293)) (node (node (lf 11879456905) (lf 16107962435) (lf 11879456905) (lf 11879456905)) (node (lf 16711622825) (lf 13153894451) (lf 16711622825) (lf 16711622825)) (node (lf 61029942616135) (lf 140753058660456) (lf 61029942616135) (lf 61029942616135)) (lf 9482770504547611443392)) (node (node (lf 10537361549) (lf 138554572406908) (lf 10537361549) (lf 10537361549)) (node (lf 128106595131529) (lf 1112518865097424988) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639781) (lf 3162439)) (node (node (lf 10920940896786848227366) (lf 131956429094952) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1761367) (lf 7231916387398939181068) (lf 1761367) (lf 1761367)) (lf 1859795) (lf 3539321))) (node (node (node (lf 1543577607) (lf 1116999921649516590) (lf 1543577607) (lf 1543577607)) (node (lf 8855301943827497287824) (lf 999897532694511624) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8265145767599913156766) (lf 8191237171017337569328) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153060609606975708)) (node (node (lf 12147990681) (lf 139654084452478) (lf 12147990681) (lf 12147990681)) (node (lf 4228341791) (lf 15838576691) (lf 4228341791) (lf 4228341791)) (node (lf 66527500755045) (lf 8707854102468317904964) (lf 66527500755045) (lf 66527500755045)) (lf 3260685)) (node (node (lf 14966841503) (lf 1144046256949018648) (lf 14966841503) (lf 14966841503)) (node (lf 1925327) (lf 693629114103578632) (lf 1925327) (lf 1925327)) (lf 9298240007367613317292) (lf 3359063)) (node (node (lf 128105521225897) (lf 1035937877001551916) (lf 128105521225897) (lf 128105521225897)) (node (lf 189124053745688) (lf 882782497476739084) (lf 189124053745688) (lf 189124053745688)) (lf 16712114405) (lf 107213927612460))) (node (node (node (lf 84122371432583) (lf 109964250579008) (lf 84122371432583) (lf 84122371432583)) (node (lf 1515699) (lf 135799081926668) (lf 1515699) (lf 1515699)) (node (lf 8634112179769926238370) (lf 13153910852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9445881521099734106302)) (node (node (lf 14429659287) (lf 109962706681900) (lf 14429659287) (lf 14429659287)) (node (lf 4362543153) (lf 990899678147739716) (lf 4362543153) (lf 4362543153)) (node (lf 132506789388489) (lf 1153042459476590662) (lf 132506789388489) (lf 132506789388489)) (lf 3162411)) (node (node (lf 1859747) (lf 9150359765465805717532) (lf 1859747) (lf 1859747)) (node (lf 7449731143) (lf 140746616209416) (lf 7449731143) (lf 7449731143)) (lf 9372026984762366017710) (lf 3391845)) (node (node (lf 11879686285) (lf 131954818678848) (lf 11879686285) (lf 11879686285)) (node (lf 14967070931) (lf 1044912086343876620) (lf 14967070931) (lf 14967070931)) (lf 2089207) (lf 878287699444989976))) (node (node (node (lf 95118293082253) (lf 136352865214584) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639465) (lf 12013748250) (lf 3825639465) (lf 3825639465)) (node (lf 15638241507) (lf 14898937936) (lf 15638241507) (lf 15638241507)) (lf 141304358904001)) (node (node (lf 50031738724379) (lf 16107765904) (lf 50031738724379) (lf 50031738724379)) (node (lf 1859779) (lf 135805256138822) (lf 1859779) (lf 1859779)) (lf 893035) (lf 3424567)) (node (node (lf 3154452519) (lf 1135030261869674524) (lf 3154452519) (lf 3154452519)) (node (lf 14430134419) (lf 8781641045777941495816) (lf 14430134419) (lf 14430134419)) (lf 1085498367919587504) (lf 3244399)) (node (node (lf 1071961176731410598) (lf 1117018065336205412) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123709890977949) (lf 107762474844186) (lf 123709890977949) (lf 123709890977949)) (lf 8389615707) (lf 1116999920441557020)))) (node (node (node (node (lf 9518817198302440767492) (lf 878307491996762156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 132503030833321) (lf 806229004821676040) (lf 132503030833321) (lf 132503030833321)) (node (lf 12913148743045081579550) (lf 107763951239216) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 14020102025499227619436)) (node (node (lf 1812127763) (lf 139653010710654) (lf 1812127763) (lf 1812127763)) (node (lf 8254873627) (lf 1466438) (lf 8254873627) (lf 8254873627)) (node (lf 108203214782563847118798886) (lf 107757508804676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619)) (node (node (lf 120956816408716) (lf 1144052853481914492) (lf 120956816408716) (lf 120956816408716)) (node (lf 15570903176) (lf 5682227753418909384712) (lf 15570903176) (lf 15570903176)) (lf 139104396091597) (lf 3162443)) (node (node (lf 11342766217) (lf 1144046258022760488) (lf 11342766217) (lf 11342766217)) (node (lf 52232641470535) (lf 8560081960708442816524) (lf 52232641470535) (lf 52232641470535)) (lf 2007157) (lf 3391869))) (node (node (node (lf 4765048839) (lf 123158390014004) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 806229005090111500) (lf 417827) (lf 417827)) (node (lf 9371950412022486253726) (lf 96762392526896) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2089087)) (node (node (lf 98966516727954) (lf 109961364504600) (lf 98966516727954) (lf 98966516727954)) (node (lf 12953575599) (lf 15973376110) (lf 12953575599) (lf 12953575599)) (node (lf 1621361843598311524) (lf 8781650085962545086532) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162395)) (node (node (lf 4362330137) (lf 900812294920142876) (lf 4362330137) (lf 4362330137)) (node (lf 1053962173398220994) (lf 96766150443016) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 13503584176538450182222) (lf 3277145)) (node (node (lf 3959808045) (lf 1144037462198173740) (lf 3959808045) (lf 3959808045)) (node (lf 6241869907) (lf 8560172032700990390284) (lf 6241869907) (lf 6241869907)) (lf 16980549845) (lf 107215269789760))) (node (node (node (lf 110511187435657) (lf 1026927930309902400) (lf 110511187435657) (lf 110511187435657)) (node (lf 2023609) (lf 1112511163147206668) (lf 2023609) (lf 2023609)) (node (lf 59930162520133) (lf 127556503011396) (lf 59930162520133) (lf 59930162520133)) (lf 70927023841401)) (node (node (lf 7895918115861830975622) (lf 123157383086132) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 141300197695665) (lf 1044942877702815812) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474212521) (lf 1153049056546455622) (lf 128108474212521) (lf 128108474212521)) (lf 3440943)) (node (node (lf 12148121763) (lf 8412499009715336232988) (lf 12148121763) (lf 12148121763)) (node (lf 1958095) (lf 8560172030501967134728) (lf 1958095) (lf 1958095)) (lf 9372022478413690945710) (lf 3408231)) (node (node (lf 129754184654988) (lf 1135030264285593664) (lf 129754184654988) (lf 129754184654988)) (node (lf 16846119067) (lf 8560289126291302236172) (lf 16846119067) (lf 16846119067)) (lf 8658034805) (lf 123158389784600))) (node (node (node (lf 112161730035853) (lf 1035944475614822484) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120705081) (lf 135800021368858) (lf 8120705081) (lf 8120705081)) (node (lf 134706081112293) (lf 17180917840) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751809)) (node (node (lf 10404369013426366930962) (lf 1035944472192270420) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1459221259480481796) (lf 130849870561350) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 15906726115) (lf 3440955)) (node (node (lf 15503532199) (lf 1080990364875931676) (lf 15503532199) (lf 15503532199)) (node (lf 5704933445) (lf 8707908112678497615880) (lf 5704933445) (lf 5704933445)) (lf 958563) (lf 3482023)) (node (node (lf 35737416622121) (lf 1035951073959657558) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709890928845) (lf 122056126218266) (lf 123709890928845) (lf 123709890928845)) (lf 8255135803) (lf 109964250300446)))) (node (node (node (node (lf 1335443) (lf 131954482970668) (lf 1335443) (lf 1335443)) (node (lf 106114751733905) (lf 882803942382665736) (lf 106114751733905) (lf 106114751733905)) (node (lf 140202833862871) (lf 122057602613296) (lf 140202833862871) (lf 140202833862871)) (lf 141304224768237)) (node (node (lf 1269907) (lf 1135032463510175844) (lf 1269907) (lf 1269907)) (node (lf 1126004372998078618) (lf 1466448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777063) (lf 1062957271447289924) (lf 131407277777063) (lf 131407277777063)) (lf 3178761)) (node (node (lf 6375596055) (lf 8412417942723020161048) (lf 6375596055) (lf 6375596055)) (node (lf 876635) (lf 8117197971152999383048) (lf 876635) (lf 876635)) (lf 139104127590573) (lf 3293515)) (node (node (lf 128104447402121) (lf 1008911881190506540) (lf 128104447402121) (lf 128104447402121)) (node (lf 135254360342678) (lf 9395814412) (lf 135254360342678) (lf 135254360342678)) (lf 8121131061) (lf 3383707))) (node (node (node (lf 1237127) (lf 1135014320561684532) (lf 1237127) (lf 1237127)) (node (lf 1466515) (lf 9395658764) (lf 1466515) (lf 1466515)) (node (lf 140752589668572) (lf 1062946276331012144) (lf 140752589668572) (lf 140752589668572)) (lf 115457138711701987074490430)) (node (node (lf 116560313417880) (lf 109961632940060) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325087) (lf 17180917879) (lf 12819325087) (lf 12819325087)) (node (lf 128108608659657) (lf 122052099571782) (lf 128108608659657) (lf 128108608659657)) (lf 3440927)) (node (node (lf 1297071879068287000) (lf 9150341751067296202780) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 15906611405) (lf 107761266884616) (lf 15906611405) (lf 15906611405)) (lf 140203907735787) (lf 3277149)) (node (node (lf 1342130966965370924) (lf 9150422825756193669166) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8255168603) (lf 76971183226892) (lf 8255168603) (lf 8255168603)) (lf 16443416757) (lf 117660831580246))) (node (node (node (lf 900803498022609030) (lf 1135014321366990912) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1564839) (lf 1062947927746248716) (lf 1564839) (lf 1564839)) (node (lf 64328745918533) (lf 655430) (lf 64328745918533) (lf 64328745918533)) (lf 1729453183866994752)) (node (node (lf 3825410057) (lf 131954281414720) (lf 3825410057) (lf 3825410057)) (node (lf 140750441922736) (lf 1071964475467087940) (lf 140750441922736) (lf 140750441922736)) (node (lf 136904835670185) (lf 8707908158857985982556) (lf 136904835670185) (lf 136904835670185)) (lf 3326257)) (node (node (lf 15369347241) (lf 954873082634993692) (lf 15369347241) (lf 15369347241)) (node (lf 22549241934) (lf 999873890375745544) (lf 22549241934) (lf 22549241934)) (lf 141303419363561) (lf 3309929)) (node (node (lf 7449485359) (lf 123159665246294) (lf 7449485359) (lf 7449485359)) (node (lf 51133398294557) (lf 8707908114877520871436) (lf 51133398294557) (lf 51133398294557)) (lf 141303956185273) (lf 1135014318682636312))) (node (node (node (lf 13892837521) (lf 123159665205334) (lf 13892837521) (lf 13892837521)) (node (lf 12953526453) (lf 12013928496) (lf 12953526453) (lf 12953526453)) (node (lf 15638241477) (lf 130856648556636) (lf 15638241477) (lf 15638241477)) (lf 141303956250849)) (node (node (lf 981871590655615122) (lf 126458870759526) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1026932878649893058) (lf 135804584968272) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1941613) (lf 3440961)) (node (node (lf 15503515783) (lf 1080958479172468766) (lf 15503515783) (lf 15503515783)) (node (lf 121510330785989) (lf 84671790792716) (lf 121510330785989) (lf 121510330785989)) (lf 2056437) (lf 3473779)) (node (node (lf 1369129474381430824) (lf 136355549806712) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 139103053717661) (lf 140747824168986) (lf 139103053717661) (lf 139103053717661)) (lf 16980598971) (lf 1144021518340046878))))) (node (node (node (node (node (lf 548869) (lf 123158389915688) (lf 548869) (lf 548869)) (node (lf 106114751783081) (lf 1080990369707769956) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298154428528259072156) (lf 8781532969282489057306) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9372081034554964132026)) (node (node (lf 113261375897734) (lf 1144031966183538774) (lf 113261375897734) (lf 113261375897734)) (node (lf 12953526425) (lf 135801497845808) (lf 12953526425) (lf 12953526425)) (node (lf 9003074085041039229124) (lf 140752387571806) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482770506747171700928)) (node (node (lf 6241361947) (lf 131956831551590) (lf 6241361947) (lf 6241361947)) (node (lf 12027664488512300269574) (lf 140754065293392) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1639378441399517228) (lf 3227973)) (node (node (lf 57728186064937) (lf 1035937876733116456) (lf 57728186064937) (lf 57728186064937)) (node (lf 16443482325) (lf 8707556834106585333772) (lf 16443482325) (lf 16443482325)) (lf 2023635) (lf 3424633))) (node (node (node (lf 4630585349) (lf 123158389964846) (lf 4630585349) (lf 4630585349)) (node (lf 8855301943827497320616) (lf 990890333439754248) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 140202699612319) (lf 882802288686039088) (lf 140202699612319) (lf 140202699612319)) (lf 139104664527069)) (node (node (lf 12147957907) (lf 1144040762276560998) (lf 12147957907) (lf 12147957907)) (node (lf 4362592287) (lf 14899634270) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365787996326) (lf 1071964470836330564) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3178765)) (node (node (lf 14966579355) (lf 1008911879848329240) (lf 14966579355) (lf 14966579355)) (node (lf 1925325) (lf 9445363544462503018504) (lf 1925325) (lf 1925325)) (lf 8855504637150434525356) (lf 3260753)) (node (node (lf 15637881001) (lf 9371810775139363586092) (lf 15637881001) (lf 15637881001)) (node (lf 8120868889) (lf 129751768203276) (lf 8120868889) (lf 8120868889)) (lf 7852564533) (lf 107212853870620))) (node (node (node (lf 1188972292462395396) (lf 131954483085370) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2007221) (lf 98415686500364) (lf 2007221) (lf 2007221)) (node (lf 15504023779) (lf 8707863098672456384560) (lf 15504023779) (lf 15504023779)) (lf 141304358887615)) (node (node (lf 10268893331) (lf 109962438246440) (lf 10268893331) (lf 10268893331)) (node (lf 9371810785588751483038) (lf 135802840023108) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136904835915977) (lf 1044956066809086022) (lf 136904835915977) (lf 136904835915977)) (lf 3408169)) (node (node (lf 319523) (lf 1008900885000323100) (lf 319523) (lf 319523)) (node (lf 6376005711) (lf 127552476479496) (lf 6376005711) (lf 6376005711)) (lf 140203907735727) (lf 3277151)) (node (node (lf 7315267629) (lf 1144046258828066868) (lf 7315267629) (lf 7315267629)) (node (lf 14832853203) (lf 1071933684510670860) (lf 14832853203) (lf 14832853203)) (lf 974951) (lf 136352529252472))) (node (node (node (lf 147337511018500) (lf 125357748936804) (lf 147337511018500) (lf 147337511018500)) (node (lf 2023575) (lf 1112519959240359948) (lf 2023575) (lf 2023575)) (node (lf 13134604257418583777348) (lf 15972810822) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141304358969569)) (node (node (lf 101165338640520) (lf 15034024080) (lf 101165338640520) (lf 101165338640520)) (node (lf 581699) (lf 135804450734150) (lf 581699) (lf 581699)) (node (lf 9150666052578913616040) (lf 8781713150650979549278) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522869)) (node (node (lf 125356406538402) (lf 1117002669220626460) (lf 125356406538402) (lf 125356406538402)) (node (lf 6107619411) (lf 8191345235418162102280) (lf 6107619411) (lf 6107619411)) (lf 141303419347121) (lf 3309933)) (node (node (lf 16040468655) (lf 139653010751614) (lf 16040468655) (lf 16040468655)) (node (lf 1567320846287716380) (lf 7231916395095520575514) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1153058410315186360) (lf 963877533110681628)))) (node (node (node (node (lf 286739) (lf 1116999921246863400) (lf 286739) (lf 286739)) (node (lf 132504104607919) (lf 630578718045208584) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364451359) (lf 1071941381092147226) (lf 69825364451359) (lf 69825364451359)) (lf 70926889492573)) (node (node (lf 97316510998665) (lf 16107962563) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 13154803780) (lf 16711622809) (lf 16711622809)) (node (lf 57731273252903) (lf 130857722298476) (lf 57731273252903) (lf 57731273252903)) (lf 9482761497348356702400)) (node (node (lf 14832345243) (lf 139654084034686) (lf 14832345243) (lf 14832345243)) (node (lf 15570903236) (lf 1071977669606621276) (lf 15570903236) (lf 15570903236)) (lf 139104396091621) (lf 3211591)) (node (node (lf 10920940896786378440712) (lf 1080989266169593896) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5839151175) (lf 792710504929165324) (lf 5839151175) (lf 5839151175)) (lf 1859763) (lf 3187075))) (node (node (node (lf 2617319431) (lf 1135014320159031342) (lf 2617319431) (lf 2617319431)) (node (lf 8855301943827363070096) (lf 1062947927477813256) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9371954918371161194654) (lf 8560172052492199690288) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1153060609606910172)) (node (node (lf 14295474329) (lf 1135043458626453624) (lf 14295474329) (lf 14295474329)) (node (lf 4228243487) (lf 15839158380) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498665) (lf 8781641078763290329156) (lf 57731273498665) (lf 57731273498665)) (lf 3293453)) (node (node (lf 999903581552459926) (lf 1008893188418813980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1794243) (lf 8559982879317617229832) (lf 1794243) (lf 1794243)) (lf 1957999) (lf 3178841)) (node (node (lf 128104984289417) (lf 131954818514988) (lf 128104984289417) (lf 128104984289417)) (node (lf 189124053729304) (lf 882782498147827724) (lf 189124053729304) (lf 189124053729304)) (lf 16712114389) (lf 107214061830190))) (node (node (node (lf 92919001325703) (lf 954870336271843392) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564857) (lf 990890333708189708) (lf 1564857) (lf 1564857)) (node (lf 1876069) (lf 13153992772) (lf 1876069) (lf 1876069)) (lf 9445881521099733975230)) (node (node (lf 10671546515) (lf 131952939237420) (lf 10671546515) (lf 10671546515)) (node (lf 8657575985) (lf 1112510067393658948) (lf 8657575985) (lf 8657575985)) (node (lf 132506789388457) (lf 1044957166320730182) (lf 132506789388457) (lf 132506789388457)) (lf 3195179)) (node (node (lf 11611218083) (lf 9297933718055750565916) (lf 11611218083) (lf 11611218083)) (node (lf 7449862223) (lf 882780298453483528) (lf 7449862223) (lf 7449862223)) (lf 8855513644349823500462) (lf 3457381)) (node (node (lf 15906250925) (lf 9298113881832055013440) (lf 15906250925) (lf 15906250925)) (node (lf 16846151899) (lf 1071933684510752780) (lf 16846151899) (lf 16846151899)) (lf 2023655) (lf 878294296514854936))) (node (node (node (lf 94568470151309) (lf 138551888470140) (lf 94568470151309) (lf 94568470151309)) (node (lf 8120639541) (lf 882803943590625306) (lf 8120639541) (lf 8120639541)) (node (lf 130307497681093) (lf 15570108496) (lf 130307497681093) (lf 130307497681093)) (lf 141304358772929)) (node (node (lf 50031738740763) (lf 136352864796792) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 135805524607046) (lf 1613893) (lf 1613893)) (lf 909419) (lf 3473719)) (node (node (lf 6912548903) (lf 1144037461124431900) (lf 6912548903) (lf 6912548903)) (node (lf 14698569875) (lf 8560289124092278980616) (lf 14698569875) (lf 14698569875)) (lf 1153054011731837104) (lf 3285391)) (node (node (lf 1450033) (lf 131956832010342) (lf 1450033) (lf 1450033)) (node (lf 139103053766869) (lf 10335338522) (lf 139103053766869) (lf 139103053766869)) (lf 8389615675) (lf 1135014318951071772)))) (node (node (node (node (lf 1204359) (lf 109964250415148) (lf 1204359) (lf 1204359)) (node (lf 106114751766673) (lf 12013600776) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913288357382577569822) (lf 11811733552) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 14020102025499227619420)) (node (node (lf 5570256915) (lf 1035953271707844708) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 974918) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214755541699262988326) (lf 990899676335620164) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3318163)) (node (node (lf 1302559) (lf 6346382606463792283672) (lf 1302559) (lf 1302559)) (node (lf 647235) (lf 76974940848136) (lf 647235) (lf 647235)) (lf 139104396091565) (lf 3195211)) (node (node (lf 15637749927) (lf 7084333445201925619756) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038389123694614) (lf 8707655913298387664908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389599349) (lf 3416479))) (node (node (node (lf 1122439) (lf 1035935128759353396) (lf 1122439) (lf 1122439)) (node (lf 1482931) (lf 1112473779751305228) (lf 1482931) (lf 1482931)) (node (lf 141302345490653) (lf 990888681219342384) (lf 141302345490653) (lf 141302345490653)) (lf 115457138711704186634747998)) (node (node (lf 116558702772370) (lf 123155504037912) (lf 116558702772370) (lf 116558702772370)) (node (lf 12953575583) (lf 16577839214) (lf 12953575583) (lf 12953575583)) (node (lf 1621361843598311464) (lf 8707908145663846449220) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3195163)) (node (node (lf 4362313753) (lf 8412471988117571960860) (lf 4362313753) (lf 4362313753)) (node (lf 14832738501) (lf 7231916385199915925512) (lf 14832738501) (lf 14832738501)) (lf 13503516619794991923246) (lf 3178845)) (node (node (lf 7181033517) (lf 9298276000423524368428) (lf 7181033517) (lf 7181033517)) (node (lf 8255152219) (lf 8707745985290935238668) (lf 8255152219) (lf 8255152219)) (lf 16980549813) (lf 13422952515))) (node (node (node (lf 110512261177481) (lf 1035935129564659776) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564851) (lf 1044933529236733964) (lf 1564851) (lf 1564851)) (node (lf 64328745951333) (lf 129755526299716) (lf 64328745951333) (lf 64328745951333)) (lf 70927023841345)) (node (node (lf 1253401) (lf 109963646206010) (lf 1253401) (lf 1253401)) (node (lf 106115624272048) (lf 1112516664463523908) (lf 106115624272048) (lf 106115624272048)) (node (lf 136905372803273) (lf 1071986461069115462) (lf 136905372803273) (lf 136905372803273)) (lf 3211569)) (node (node (lf 15369347235) (lf 8412553052910864777244) (lf 15369347235) (lf 15369347235)) (node (lf 22549241934) (lf 8707745983091911983112) (lf 22549241934) (lf 22549241934)) (lf 132507192107241) (lf 3424615)) (node (node (lf 1433647) (lf 1144037463540351040) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 8707863078881247084556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034793) (lf 1035935126880305176))) (node (node (node (lf 10671497351) (lf 131955624009812) (lf 10671497351) (lf 10671497351)) (node (lf 3825541145) (lf 990890334647713818) (lf 3825541145) (lf 3825541145)) (node (lf 130307766132933) (lf 122060555403356) (lf 130307766132933) (lf 130307766132933)) (lf 141304224686305)) (node (node (lf 102815008792731) (lf 123159664787542) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840344261) (lf 135805658841158) (lf 125907840344261) (lf 125907840344261)) (lf 16846266603) (lf 3350935)) (node (node (lf 11745419427) (lf 9150620974244193681436) (lf 11745419427) (lf 11745419427)) (node (lf 6241820741) (lf 8781695088973470040072) (lf 6241820741) (lf 6241820741)) (lf 811091) (lf 3359091)) (node (node (lf 35737416605737) (lf 9150621006130030886998) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103322218709) (lf 127553684439066) (lf 139103322218709) (lf 139103322218709)) (lf 17114833147) (lf 1035935127282958366)))) (node (node (node (node (lf 1597587) (lf 1116999921515298860) (lf 1597587) (lf 1597587)) (node (lf 132504104607913) (lf 882780301741817864) (lf 132504104607913) (lf 132504104607913)) (node (lf 123710025162911) (lf 127555160834096) (lf 123710025162911) (lf 123710025162911)) (lf 141304224768221)) (node (node (lf 1728659) (lf 1144039662764933220) (lf 1728659) (lf 1728659)) (node (lf 137451504287898) (lf 974928) (lf 137451504287898) (lf 137451504287898)) (node (lf 131407143526567) (lf 1071964470836248644) (lf 131407143526567) (lf 131407143526567)) (lf 3211529)) (node (node (lf 6375858207) (lf 1080949682676662296) (lf 6375858207) (lf 6375858207)) (node (lf 1486246157188972610) (lf 8190984947447971807240) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 130307497500845) (lf 3342667)) (node (node (lf 12416589993) (lf 8486367059599694495788) (lf 12416589993) (lf 12416589993)) (node (lf 135254830145686) (lf 9395896332) (lf 135254830145686) (lf 135254830145686)) (lf 8389566565) (lf 3408255))) (node (node (node (lf 1368199) (lf 878307492936286266) (lf 1368199) (lf 1368199)) (node (lf 169328549208114) (lf 12013633548) (lf 169328549208114) (lf 169328549208114)) (node (lf 17181712606) (lf 1071953475719970864) (lf 17181712606) (lf 17181712606)) (lf 115457101795695841518534718)) (node (node (lf 1237015) (lf 1026906486611935260) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 17181892736) (lf 17114325179) (lf 17114325179)) (node (lf 128108608659625) (lf 127550328799302) (lf 128108608659625) (lf 128108608659625)) (lf 3211553)) (node (node (lf 158333969612828) (lf 6420241642551826022428) (lf 158333969612828) (lf 158333969612828)) (node (lf 14832738445) (lf 9127378952) (lf 14832738445) (lf 14832738445)) (lf 132507192090799) (lf 3342685)) (node (node (lf 1342130966965354530) (lf 123158725509166) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376087579) (lf 990868890010042380) (lf 6376087579) (lf 6376087579)) (lf 9298276040562678857908) (lf 15033983120))) (node (node (node (lf 900812294115631238) (lf 1144021520621748288) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1564823) (lf 1112518859728715788) (lf 1564823) (lf 1564823)) (node (lf 107598678076773038304280644) (lf 14764703814) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304359002361)) (node (node (lf 204809) (lf 1116998270368809024) (lf 204809) (lf 204809)) (node (lf 1153027620231119024) (lf 1112519962998456388) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9150666052579048063176) (lf 8781695135152958406748) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375413)) (node (node (lf 15369412777) (lf 963880281889751068) (lf 15369412777) (lf 15369412777)) (node (lf 22549241934) (lf 1044909887320539144) (lf 22549241934) (lf 22549241934)) (lf 132507192074417) (lf 3178861)) (node (node (lf 11142328850567662002214) (lf 125359359590500) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 68725718605853) (lf 8781695091172493295628) (lf 68725718605853) (lf 68725718605853)) (lf 1153058410315284712) (lf 1144021517937393688))) (node (node (node (lf 95668115996806) (lf 1035945575126450262) (lf 95668115996806) (lf 95668115996806)) (node (lf 12416622761) (lf 11812134960) (lf 12416622761) (lf 12416622761)) (node (lf 134706081079493) (lf 140752253354076) (lf 134706081079493) (lf 134706081079493)) (lf 141303956250817)) (node (node (lf 981886983818403986) (lf 16107962512) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1026937276696404162) (lf 135805256138832) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 68726792478821) (lf 3522881)) (node (node (lf 8486285992611741450374) (lf 1008911880250982430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832804051) (lf 7231817308207136849932) (lf 14832804051) (lf 14832804051)) (lf 2007267) (lf 3539315)) (node (node (lf 1369129474381414440) (lf 138554573062268) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9298167940976811344076) (lf 882790194058133530) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816747) (lf 878296496611885096))))))
set_option maxRecDepth 524288 in
private def p27668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101a3abc33f13422374044806d080e27341c283108c7f0cfc1e281ef080a14ec63482dd059e267403688da8a7737e40958e2a893331741a38c61078a0d246338df7152e31946f781ef06862e746ca843718d20b7430582cf1c4215cc2558e3d189a0ba419b83350a7a14fc29d81d5132e267c4d381d903b612643ab863e9c7b00a47234d9598ba2e741a38c610692319c6fb8c651bde18240f78d951c7939260128e479bce019a71fc3371c7d38f663481ef05ba0b3c0ea899c9b2b0d0c18d86451bf2045c096812702562fbc7158d95066e31346938c630aba38f2025c04b000201226c6c3771b19391635087810db1364669384591b21390e1c283009c7f0ba471f83fe9c830ba41804cff819233b2035c31b0052349c67f806a9c7f0e0c1be8e2c9c7b1a2c342828905ad38ee0b981ec853708e414d4e39851e09a271bc0370112020a71ac0891a8938ce01b808900bd38c637b86c29c5f044c20387e1070e0dfc716ce27066938ae1e284370c8a0ffc2158d8b8ba2362a714c2990c0d389e27d84f90b25389613e82d69c47059c1228268997b3344660834f197933461a4834719a138860ea89a09c1707ec0eb8e0b010d387e0e385069c3b035c05b4e1b8b6a164a70cc5fd0535385e17685929c2b037c0a14e13850e0b5a708cd2b0ebd383e07282689bdf37bc62e4e0d824e37c2358c6f70d61382e08b813e9bdf37dc6f78c649b2b0c640828d949bdf0c6c6f74e09859e04fa702c645078a0cfc08984370802381421546c18ede1b02703c7910e7138161bf839c8eaf1d5c3c487a09c0717441ce47658eca348c1f34e01810a37fe0438dfd806e02426fcc3c50c8a37e26fdc3c51bf310dc2184df7838e31926fac037011202026f9c2e9067611f417e4df1813a18ca6f7c5070ec237b63c88de09bd702741e880fc9bd301a46f3c6b10dee1cac1b04de5804a019a6f1cdcb0e51378639183609bbf17442e684349bbb0c941908ddb8ba217342154dd98abe153a6ebc1a500c1375601280469ba715842a84d958ebe1d9c3c787490d6a1abc6ca4dd18646373e11e823b004534b601281891a59373630485069b971d2436d4dc98e561cfc1ac831907c9371e0d880e500c1371619b838505f5370e0b789249b831d243b34433867601d2217c433065610ba6dfc32d066610b229ec5450a7a0cd26b2c5cd057e3592327c5cd0c9d36f62fe862a9b7702740114db9851a06ca6dbc78f0d3a011238fc71f063d36d66c987229b6700a46d8c0671b5f0d646d6c6b10dee1caa6d5c283016936a615c82d88bc7172c2f14d3d8b9634f26d3c7810d41179e2e5828909ae179a6bec5cb0bcd1e6e6be879a9b4b1e443b04d138b96344a6d1c28f1a25368626c8d989b3f0ae433682de852f08cc07482969b3b08cc14b4d9b8f3a1e6a6ccc5cb051a17826cbc25f05bd3656032800301e1364e3c887049b231d8c17a4d8f9a021a9a6c6c2e51b0f00a46c380649a7b137469e4d8b86d20e726c4c2e500ce361e179870b8d621bdc3854d858e821e3c39046e38f121b8a379c79d0de513162628d809b0709fc0d94d8182ea12926bfc4690b25357e2e5828d1abd134e2e584d30bc1350e2e58d5e8dcf0b0c2a7421f850a0ae410f82d88d7b092c6a186bc8d331a6437342438462090a6bec79d0f051b263ba86c89af7145c31747878f121e1a6bcc5f70c5535de36487750f1535d628e81669ae71b843c24d71843615ca6b7c13b0d521e4435f4d6d8b6e18b237fc6990dfd35ae22384868eb31dd43ac4d698b9616b46b382510bc11dde2e585b10506178234dc69b0eee15e26b3c44709491b863cb86e09acb180c3274d638d361ba412547538f3a1d4a6b0c17b0a86129a6afc5ab0bc135762fb859299eb08e467a4d5b8472173430185929ab31d4c3ce86c49aaf07246aac4ed0a0d1cb63ce872c9aa717dc3264d09829605fa319c3cb01f918be319857d0c5d0a7e11c85fd053d0a6611c82988df3092c68486f89a63172c69842e18b9e05e422584a285bb0b8412782dc9aa3027407e4d4f8b72121a4dac99d0cb226d2145c28b03651d76057807085a70b5416982688d2f1a5c3ae4d4d83a60d040394d4b9a4e34a43b1c7630e0f1e043834d49850a06cc6a3c25d05b1351619f811300e11cc614485e68dab1c143c8873083bf077c12586d51a871e243764d418b9634f269fc33b00e534f614685e69a7715f42c5838a9a7307340394d3782ea129a69ac28d0bc934ce14785e69a630a3c2f24d2f8b5a177a696c06703f21aa43c886d69a571e3c3664d2985ca116401382f48d2b019c35586950e0e0bd2693c4590a09349613e82da9a471dbc39e4d218d2e1b4268fc4f3066934761e685929a371e443674d1987a20cd268bc031008d345627781dd0375344e2d585e29a2306bc02f4d0f8f2e1de2386c78f0e19343627685049a17092c36f8d098f3a1ba2683c1a100bd3416366878f0d4d340e0d4805e99fb0b142fb8cfc9a031e3c35a4cff8ece1d243574cfd8b9a108c331864e99f702940114cf986a2154a67bc5cf02ea09a267ac2bf0c060a72679c355010d33c60a9802299df0cec17e4ced850e039a2a4c5cd0a9233ae0bd84a89327282c2578992835b03341cd419b835a066c13449f78b8e17244fb49bd85460a944de4925888612520a7c14f004509ce13582731249) (q (ReplayFast.packedGroup 6 0x1602366c6bf16fa041c5d046bf820a042c5f946b98f221aa235ac2eb0669197617482fc8c7b31443078c5a8483090403246378e7a1dbc384458181fa14ee00b8080899318043274451806e016a1cec64703d6154218bce1908090a7611c82bd0539090635487910d3e04e606f8044812f162427d84a50aa901ae11c829c80931bdc36e4043862e0d1463881c700d60c5c1a2834d18e631c41a58c6d15420d0c18d8043012e31ac02486090a0e1d843c886bf0dae1e8c09c811702563514702808918ea2d0416780df028104e6304833f078a31cc5508df918ea0b3c0fd81d7010e197400d803d0c6a0cd421a84fb073a160431540978206041c3ab8bf08093040c1a2834d18e60d2c6368aa1153a07bc1a183c5067e101c29d8c7505ba0b3c6a28385070e0dfc04483111c4e213419a404380d60c5c1a28c71069631b418d8319012e04b4095813918d618f4120834518d60d346398aa1153a0d0c35a834518e2183c63a834d18e60d2c63683430062010c02480410c8a157467c863711da132404184bd119600642284241868a31ac638831b063218f41a6834518e631ac6388aa1153a0d0c12086b5968200dc0448e3703d21a8613482c7834a039402d42418c120d341a28c73069631b41678c7505922a8454e803104820b1c024cc6f01be0122163c6450aba33e4343849d0bba09a2024c31b0312352c366804884830b3c16582cd0592037c1204139862e0d141a58c6d012e049c5f8812b022e01ac1a68c7318e22a840f7834306360c6419f82c70c12141c3af87610f1e1e4435a86bf01e2024c0898d451c0a01d403b8c7505ba0b3c3f081390046035c0aa80b4858f01ac19f831706960d1463683c5012e04ac1a68c7315422a740f783431c5631d416e82cf1341025e0358317068a31c418d8319012e31ac31e86b906960d1463682c707a20d0c6fa8b410c1e31d402186a08d730d2c1a28c6d058e0f441a18df5168200c41a6831b06320b2416782cd0596037c350863d0483182430882408d43021c00b810d01f9090663981d703d207ac12081f91c8a0122120cc7318da31d43228aa1153a06241208c6f017e157413485dd0d0d0b1e18d8319058e18f63b28506858f0d141a18df516820d34639831b0c1e31d41638043010a021c01e86370aba31bc0c48d4b0da207fa31bcb4112b633b406f891f00da2482021c34d068a31cc018831b03ae07ac0fd86d70db21e443c087610d9e1a8428281bb089e00140a2845101be010a228c1ef030206240b38c6f0aba38944ad42c7869a0d14639834b18da183c63a864517e20d0c6fa8b4100622a8454e81ef06360b2416682cb08a20a4431b81d703ea076404382c7007e00f4134863d0d7215746378d4b189e0cec39c87910d3e037c024463d85920d341a28c73069631b43078c750c8a18245a08a9b153e0c6c09a811904961bb43c487a10c7a1b6c2ae8c6f1a96012c366cc4f0d9a1a7a36dc687132a17746dc4637868a183c63a8611068637d45a08031069a31cc1a5831b0c6e1ae42ae8c6f0312352c0fc86d1989e1b5c366c33b0f221ce235cc93112fa01b4462463785960b3418d8135023209040fc86d70db21e443c086cf0d4218dc0dd424198e631b463a864515362a7c0c18189049631bc37486ed0aba1e743c486df0f42090431e89c712f602b44964451868a2fc41a18df5168200c418d831908a203cc35a86b90f1e1d2434e86d1037a06fc0fa8005008d1146018831b063204d422880f50d6a1ae43c787490d3a1b440de81bf03ea18de002804288a300c418d800f000606fc6db86cc812f0d141a18df516820d346398c71069631b45508a9d03de0c6c1e28df918ea0b7416780df02861afc3c887610a0e18244d0406b862e0d141a58c6d173e01ac081810502162fc47068c6a80d70c5c1a28b9f18e2072c1a68c7315360d2c6368a9f03de0c6c18c80690d5e1a9c3a4878f0ece1ad428385050b3e1b6c08b812717e203c407980970bde01ac63581150c1e31d432281d512a2252c31b855d0f3e31bc3cb84510d8501ae18d81cb00d21abc3a487670a0e182435487910d7e07bc0358e0918e91b0e3bc857880d70d0c29d8437066e1b0c627855d00d631ba36dc31b18e22e7c0e587670a0a113c36886db03de0d0c70081d703f207540c081bb028a0592725c10d013a02ea721c017020138be00c81649c4300640b14df78d06252a6f7c38508fa0c026f6c005037d268619f8e2e92b723744d0806d12b537ae22785049bd30ba472146c38c8a1b0a6cac02908b21a524cdc37307c9265e0a7805a8c7f037c025431798ca31741a38df718c20c5c62f863f132e2a5c626833b13352a5e18c837706c2267e1f2899d9c0e1c8a4cdcded0e730ba418d83190ec21ce428283e5089e0dcc18049978206041c5f78757824e37aa382c7610f221c8a361c68b0d0a0a2416b812d03d610c419985508c7f317418b8df7173a317c24cc10b1bd10c5e62e834718c20d246338df718ca37bc30481ef06860c6c1e28499067e18fc21b8c6905ba0b3c3ab831705d20cd429e853f1c6e2cfc1b080df0e461c9439587910f021bdc3b087330d8614140a0844f022e0c0421a8373071a0eaa18bc33f18ba0d1c63083c506860c5c62683610e461ca43c887490e0a1b6c0fd81d71c6e2cfc188802711b2266c179806d06e6) (ReplayFast.packedGroup 6 0x3fa77bcb9f1682009477c8c6b02163bda77ccb9f1682009477c8103020a2fc41e58d51024e31b462e8e458e7a00c41a583911c893be65a08b9f004a3bde03286ab1b4e1cf462e4ef5866a03fc779c60505353bc634f86b90f393bbe08b813a9ddb1abc6e08eeb89d2120c638844f03921412774c47d0f2d3b9e0b584db0a4d3b9606b813a9c3b2e7c08583d917e2045470e4ee382b2008a70ec11b1dc204ec0498e1c9dc3046c1df80f09dbf00f401f82689d970ce476543d3864a0f541e98edd99a23902492c34d12491ba609286e89d873b0c5cf4ecf813a3b3c6a84edb835610d275ec2e71d793b6600c81669daf389c68c4d05852213b40e481bf1a0a01a276ac435085a19142204781821e1e02769c4eb0a09189e19e8627070e101a768c4f31a313b3e20380ff057a1c62766cc73038a3064765c4831ce13b2605b80bb01923b1e14080e69d8b00a422c870b00c93b0e0e4877a852b11dc677429385260a5439c4ec18682074c03a4e9d8b623a7275fc3911d713af61bb8d869d7702d42de80b68e770e44735873b1d730d3424683048e171c2c17a4eb789ee3ad627a85928e771c4439d4eb387220c1a758c6dd0b263abe27b83349d330d542ab84f308f23a62756c4770f2d3aae37787429d530ba419c83349d4f13bc3774ea59ace153a751c2f3008a0dcc70e4ea18302011a74fc33908ee197273fc3391cfd3a7614185e29d3700740b24e9988da3a42035c3c9079601aa74bc6b90a1b0714033447f867211bc23f82f90dba101c28683349d2b0f4c2c94e938eaa1d042304e91867a148c35ac6270c421b7435a85929c9f393c1d54e1b86d6386a738c4f3039e39c2747cda700893a3624187969d170d546fa4e898aca08a2702c1171c093a1e0d2805a9d0b002c1844e83867a3a0631285229cff120c32e4e1b8bf6386a73ec4831c8135fe23a8d7e8947111c2514e7b8b4a13bc1a681dd1a2a1c7c0de814906ca17d4230874f0e2d39e632f862c9cef0c8419685269ceb02cc0b54e7389e639c62ad85269cdf13cc2ab85269cdb0ee407a4e6b87660f92734c6b100c9399e38683089ccb159423c85269cc71054730c7470e25397e19c847f0a5616d47204e5d838a306272dc5b50c59396619c856508ee149a72bc52b07fa390272ac1a900b5394e06780d10045142630785089a330d4468c4e51889e393e1b98e409c9b183c2834e458d3a38ae38683069c330c840384e0d8dd61d7a704c3b907662fc42c08c6c9c0b075c03f4e01839a01ba6fcc6d30e3d37be19d80708def1bdc3d04de9834a1142236c14d08d9375636187549b870ee437582e718b9368e1bb82f29b2b052c0114d818702164a668c473090a164a4ccc7490a6d004668083b901e200443754925891a0c223d1c291037d1e760128064845f13341174797866e37a23cac02905e51e460f3808488db11b424d844c8f1f0d54042478983ba26623c0c09d016d06ae30182bf053506660cc81ab04d10c5e11c8316812f161404b477f868a1e8a3bec34506b51dee1728d94873b0d541ce47758b8e370a3b7c5c71249125e2e38496892b171c24a42f385ca0bca178c2e505e10bd617282f4872f17241cb45d98b86176231dc5c50c7518e62e2863886170b9c185430585ce0c12184c2e706111da625689f2847f08c411f430785ce0c1a38cc2391c311b6e38086da8b030d4c2c04701868a3342365c7010d951bde3c487188d671e2435946d38dee1b4a35dc6f70d751bbe3c886ee802b1e4400a474f8eea1d3a361c7970d851d363cb87948e831e5c3a640998f3a026239ac76f0e691cce3c087328e231e0438846eb8f1e1baa348c78f0d211c763c787688e371e3c3a045798efe15e238cc77b0af11c5e3be8578863f1c6c18f47158e320c7a377c717063d1bb638e831e8dd71c5418f424b8dde092a359c6ed04951a4e375824a81331acc04c40158d260052348c691002935a62e58da28bcf19fc2f34d538b9e3602262c5cf0989134e2e68d52851b0a342694d618b9e358225dc4bb1ad1359e2e78d66843f19b410f4d338b9634ca697c5cb1a5d1cc62e587309a6b172c69a4d378b9e34da139c27504e519362e6864c86e30bac1b845e58b9617922f0c5cb0bc1177e2e585de85f70ba417d46518b9a1942252c5cf094933ae2e78cea8953173c25444a18b9e1282251c5cf0945129e2e784a6889b0bb422642ff85d20bfa0d6c5d103590e662e88398873717441cd439f8ba20e7a180c2e906011bc61aa86f093ef170c4fb4cef85d233ba6e2c37308011d1e3b787469b6f091405a4301866e0e0c24283008dbb0f2436e4d0f8342016a65ec321065610025f9c1e11a111dc60f082688e931d243b849c788d611ec2c949a1866e0bf6174831505f9265619b82e91bde256e174895a92fb0d540f3854e8d531e44354897a807700e401d497b8392019a4adc3151b8924c624484e2807700ec134492d89d614e2490c1c900d1247e6ac818c8ec71d8c28248c580521d9a3d1c0250ecd1de61748dc48d4b1bdc35247679b5e01923b2c5f90b6618aa3b0c0311ba91cf601881388e73092c2bc8d0f0dd51c260ea816a8de300fc0f480828dd3048c13446dd878e164a34ac0290d291b6e65e834b069a336236cc1b104d11b5e12587010de11ade3c886b68da3007405c46cf8622138a2c0c3d1024e))) (q (q (ReplayFast.packedGroup 6 0x3946db477189da349a3a2c34f0dd51cee01b808d0e76266a387c09d0046052c134812503c601fa34ac105077e046c20cc4150e861d1435b871101e20eb6004830686db0204387808285ef317477b8037173e2a7455082f7189e0eb41b6809d083231bc0d48dc700c2035c07186950206042c6358633024e0494636839f04d20e440a5886300451a5604e8b9f0052019475e86ad18d61b040878eef0c65106604e8c5d05ee313c77b8b9f153a2a8434a8103021631ac1e5863301fe049c091812518da0e7c20c839110c63b0c638829b067a3aba34acb9f005201947628c710d2a3af46354695813a3bdc2428c19173e0f2c08786330fc622f403e81c5067a0cd42798dc286db2e7c17b8c4f18ba2fc40828ebd075a0db427e8c6b18ba0bdc62782e7173e2fc4082802900ca1ac435587070d5e348477b848518322a7454d8a9f1542361c17a869509563a646398d051cf51a5617b8c4f173e00a45f8810500ca1aac38382f5089e31741738d8706e60db435889811dee121460c8c6f1a0e1dc407280e30d2a1dec01087e3015a1ee402981668ef731bc62e8ef7006e2a745508023029a052c68784a504d231cc27981eb010e0b142aa4695803a029c34a81668ee33bdc2428c19006e018434a80b902b6054440b80228d2b3bdc0ca81a50d4e34045cf8bf1020a00dc54e8aa10126026c770826918da04b4687808703d631ca1b6cb9f17e204141b643ad973e0bdc6278c5d075a042c75e45f183d207ac13443ad85ee2e7c54e8aa118d62474081810517e20f2c6a8809d024e048c09280ff18da0eb4638833d0c4e0c5c187843f08f218942b184070a460dfc75b4419806e0ca403e8023029609a40728de8875b31741a58117173e0bdc627802905ce3bdc54e8a9b153e2a844af87711832072c34a877b00ce117422a86a70d561ab438d87070e661b04179837507220dcc20c8415016e17c406b869b02820eb43c182cf059a17624afcef7006e2a74550832900fa008c761814b18de09a40728e54923b31ac5cf82f7189e00a462e82e71b0e01941b986ad0d8224744af4dc398e6343e353870d0d5e3484492800b1a29341e60c8d05838a2e7a4afcc6b12be13f417b8c4f173e00a403286ab0e0e0bd43578d210d6231741738d871dee2a7454d8a9f15422fc44c08d050ee2306418784ab1d3239ec63947718ee20c3a682cef7173e2a74550830f0ee239724cdc037011a343a4c0c34306a60d546368c73077e13bc38f495f973e0bdc627802900ca1ab43608c5d05ce361c1b98c6b06da24761e58f0086db0bdc6278b9f18ba0b9c77b8c711d8a31bc0d4802900ca1aac38382f5089e1a9c3578d210d622a745508bf113020db43b88c19008624724aec3a3027524766388ef7006e2a7455081d509da05940b586eb028a052c12283bf037631b40eb8087122f04ac09682688ee300dc0468e550e77020404180e501c61c3e160877086db0d0c1a9835518da31cc1df84eb0e3d0bde62e82e71dee00dc5cf82e91dda31ac08582f71cfe31c41b684851832072c0218069013a1a9c01181451a0a13b437583b1076604040938c6c890b00dc0468d0686db3bb463582f71cfe31c45cf810b17e204544c083b900d21ab4691899b05d23bdc01b82ff08fa121438780e31a62259c4a1895d0742055c4af802306da380a387c2ff00c2057c05e42f79dda31ac1748c5d1dee00dc54e8aa10e1e0bdc002873b013a008c0a6891709060ce4720838107123adc2c983d50669245e6358b9f02163bdc01b8c71039213b403486af0d5a3484360891c8e770bdc0008eed18d63bdc1868c6f173e042c62e8bf107721cec24183391c820dcc1f287370e7e1c3435889251d9a01a239dceed18d62fc41dc8115173e0bdc001800118ba1c3c77b830d18de042c54e8aa118e2260403486a70d5a245c6808d23064a3b841f28c6d06e61cea4c0c1c9173d245e63883b9173e042c62e8ef7006e1a9c3568d010e1a348c77080f1124a0f941f38c6d022e31cc3078087010207240f381d518ea0154775891685ef31747768c6b0e1e2e7c08582e9153a2a8403286ad1a460bdc24183391c820dcc1c0838907ca3adc1d8833485ef3bb477b8b9f18d6042c03286ad0d821abc6908c5d0e1e0ba401b8c7105ee02740118145039213b448ec1bb03ae021c0418117024e023402b813f087630640ea81f513010bde5cf8eed18d6042c03286ad1a461b043538d01153a2a845f883b907ca0dcc70e8c6d05ee0c9439dc3cf079a3b7217bceed18d62e7c08580650d4e340435686c11a463bdc5f883b907ca0dcc70e8c6d18e20f9c3078c75022a1c343578dc118ba1c3c1868c6f006e1cec17b8eeb0276045c040808d00aa306448e804309fe370a775c37318ba035c1d180b71d72024c04f809b18e603c47018645022e10d239dc2e9173e0cd47758e408e1f3bdc1868c6f173e042c173834306420d4c1aa8c6d18e60ecc1c8873b1d720dcc3878e410dde120c2758c709ddb0ba477b8037173e3bb4081810517e202741c287970046056405d4eed8ef20cdc18082e918ba2e7c54e8aa11dfa3a34638879708e61b7419a89211dda2e7a780c10f013a354405b8eff81ae3bba77ecef7061a31bc5cf832b06a60d546368c7307223ae438786b90d6e019400280031d1a3b846388bf11a0a3bee0878ef9813a) (ReplayFast.packedGroup 6 0x341608580649a030d1400a8ba098e70d14638c73d18df1a941ac4c6d80ea39041fe852c8f47346c35c84ed03921bbc03383b1000a1e8c07f4c6b9c0e2a745a484770f2e39045a183730212313e1dc83e4953b346c35c84ed03921bbc034806701da37b2535c4770aca396429681a302d639042fc84f5048e360217cc7231c0e1c8417386eb1d4e13a42768ba9174e155c23b85230f2e18241f18ba0802b009401882e7095636bc03280670206070c0e48c4f02120d6439187210e4a1c346d3830706121d84022839307220e3c244818102de035c13b818d0d8a005404e80b71d7602d417c8381046e2a7453585650eae3072535cc5d0133172c270401597f229ac23b81650132051400a4c4f989e11dc3cb8e4118362a9455183890702159462ec52d0a4e17e475a4c4f9dd231ea60cc72306b12fc627b84f507060df42c94b419bde34fc6a2810d03a22d0c5948b4909da0d641dc8aa18dd61c8254fc72106ad1a96352872a8d3f1a7c1844a9d97f21d5c6414a9b8c4a0ffa4d0c48313412666388872492c313cc2ad81e706aa1bc475285268e6f26741f4473586a610b238fc5050e0a1df2389cdc10e071ca41ad46ed804a1af63be8dad00cd1a8e1dc86ee8d3f12bc68b469d81ca375a17bc08900e101f61728d90801f317417382f700fa2d040078103153a2a8401b808900e201bc1908323067e0d046fa8e371d8a31ac63881d7020e38245f886ed013a30640118043028a13b46fc8ebc8d23023c70043c382c202f2049c0271b4501f603e83c3183101f617b807d068231c42768c5d0062003c19f8c6b020e2fc4081809d0676313c3ab804318da0ecc04943c385ee003c081831e81d713cc2a8409385ca1bbc375869f0e063a8a03ecc5d001e040c03e8c4f004e024c5f887571a09024e62e803105ee003c08180710116306403a81c300fa313c0138a9b153e3b04638804309da352c39e84ed05ca1a7c34e8d1b1b261bbc38682f501d603b41e083c30612115422e8691037a1c5c0a381dd0eb21dba03ec00f0206317401880df00fa31ac0838bf101261d5c636834b07220c1c389847d0e6a393a049c00f00fa31ac0838bf118ba037c018804105ee040c54e8aa118de11fc6f48eeb00960dcc1c4869d0d461c3439a8925075631cc1c883550d7a31b203ec0411329003e17b8a9d1542003c03e8b41006e0224038806f06420c8c76280931232016a049c07d16820bdc007808900e20c846fa81171d8a38dc6a28c6b1bde313c38f8323006e2a7455080e501c609a45cf81770e6e008c6808093013a03c45f84919834a06540a78715813609a2376c95f0402032422846bb93321bb203ec00f05ee3bb462e84fd1cba306402187150e3e397460c807d189e00c401382e5001e2a6c54f84ed0d751c7e17b833f18d60c9400783b907662fc476a8c6c8e2b01f46278c5d1cba306427e80430062009c1728041001e13b418880df0272391448c869f0d3a31b46c986ef0e1a0bcc1d8830706e60ddc1d08c6b12c2259c20384371ad11aee38a871f1b4e1c1c38886bb008e011417a8ea305e60c1c0c2818301b2115422e8093013a0d8c5f8829301e93b560938d509cbb003c17b831f8116380203ec2f7001e3bb403e84ed05ee003c6f7808b086613f460c804318ba0b9c0e1833b1cba11f43cb831f18d5397603e82f7001e37bc04584fd1832010c62e82e7008211fc2278ed488ff0c54677407d85ee003c6f7833b05d20ec423f8bf1013a354407f807d1cb9181614d8605066911fe17b833b153a2a841dc83bf18d631b41a9847e8da71824295400f801e31b462e834b05ee04345f8811b022631ac1dc841987221062007cf0105ee02240078d4d18e1003e17b811318d631741738aa1153a3c0476183531bea04ac4af8c191c6e075c08b810d17e20ee427e80431e12070c276871f0d761b4c0074f0995422a7478082f71d860d4c6fa812b1c6e022401b807306463c243504f0b8bae274a784c03702ee05cc67d84509e030bdc0898c6b021a2fc41dc8b411e023c1c6274771838e1dc2783c02706ee18de5cf863705e53a9e1a68ea69e0b0db4781c12b01013c067808c7105ee0cec54e8aa11e0601b473f8483062a3904773c389070202cc75b8ee69e07353417b431f863e1bac691875f07ca0dcc6f58e40801f003c0784f0189fa0d4c2768c5d05ce0bdc0898c6b1682037c0868bf107723c041b983e50e6e1cfc3758e31069a010c09d8c731832045c3c84f0185ee0cec17d8e411dfb11f418a4ed589da071c76a4ef787722e7a751c0271d453bce7038b9e9ddb3b046384eeb9c963b760b084329d3f13b43774765861a3a7a23fc2e90ef20e143cb83c502261004203847f066a10dc3b24ed58dd61d7c2824ecd839a10ca762cdf5058238da761c353025a37d275ec4ed038e06ea757c4ed0375003e00781ba82230cfc08880709cf709bc2ec4e5d866a04947794e1d880a10042da85f90b2537a617b81891832371e0458d38857f180c15f864c9b870af407f4db786a6049c6fa4d878e9a1852687c1d100e51be637c82d08d7b0ba409383d11a32389c1b48ed482431af4090479181161e42683cd23063d34167228c6c973f0ddc1f2495f806e02341b6819912bd048e091812503322606134895f81ca114248ec0d3073d1b5617986d507551b660ce86d88ef7)) (q (ReplayFast.packedGroup 6 0xcec69c47179fc234fc637800f05de01046348031068a1df439187211b4a1c347b88307001e3244634834505ce070c55c8abd09da1bac28285070bda0d9c2cf84430e2e1d3c23284ab062923e61d288f89fcb22dc1d288f69fc716bc2ef43eb85d20df41f58e2c9fc331bc6488bab004a25ec7efcde7001d3f760e48c909fb70d241ad86a98d521c8a376c1c90dd93f6617383b306961baa7ebc54f0a9a0b1427d8fd58846193a637c483001e3a3463f8c6f18d20d147e883590e461ae468b80df1756012c7e9c1811ceb074c73a8ec09fa30ce47204c6f98d2003c1a28c6e9f9f00c47594e7d867239f27e6c7230016346c75e4fcb813a04027e4c36907313ef601b808d1da9154e22787968a9b154c196854c9ae73ef46b98e7a9f8f0d0403a40fb813a03ea759c34b1d653f162cc84b31f8709e42ec4fc18b46090a7dfc4d91a813ef62ce82429f770fec22046e38dc6090a7dcc6570bd618ea7dbce9d1a82059a79dc55b1e750a0e2d882829f6b0adc16d4283850617927d9cd9b0d893ec61758f548f7f1efc0114faf8cbe344a6d4c2890cd236a2160c2c100ba017c06880e502e609a27d6c635071a10aa7d5c5af1a613ea67b480689f4f1c8c3be4fa5821601a27d1c1f904e207ea484c90907420c127d0c05d09b6016a7cfc77d1f3b3a5c3914f9b804a3e666f3850c8183019c35c87231bd1025604a80c101e13e5e7188e149f2b0cc42aa4f93824a027477a46a580621a943be499d933a0f9a7c8c39111ed3e3e12586c903153b560f38ed49f1b0fdc05d4447888e1282352c6a5008d3e2e3be86a50ec13e260e28bb69f0f06540a581629f0b026c07180b8896f12042388592896b174c3bb84b7096a0604227816a9f070d4c0404f8184de090a7bfc16f092f110c24b4dd986aa079c6ec469f804e1c8c39087251b261c346d3869f05e93cd624084710db93cbe7978f349efb11e41a081d31cdd398e01883911cc60c1a7bdc3b9020e03c27bcc1c709da0d747bbc7050a093dd601382f29ee706ec3b7450b867a0ccc28584069ee300c41844f6f8396019a7b6c2cf028537160818dc49cd311e4292473f87ce39a439f4f5181be3d426c7cd8f00c92a6e1e2843715353dae19d82fa9ed336b43be4f67838a38f27b2c34d060d3d8e02a80909ec301b40ea4f5f98d6090a7aec12505353d6e22187389eb3041476b4f57850e0b6a7aac0cd1c053d4e12f824f01cd3d460258f4f9b4e1c941b0404598de01127a6c30913320d6a7a5c11719e53d2610b82dc9e8f02e47a2c01d02cd3d0e19b8e409e830fdc2da86289e7f108c16286509e7b016426d83149e77073c7044f219e422e3a063c0cb018e008a79ccf2f05e93cde01380449e6b116417a4f338ab23822798c49b0a9d0d7e1a3835e9e5f36d41ad4f2d86660c942ac85229cf7167473d4f2b8d321e624bac4b112e936260148d889e530ccc1958f278b9e17342a5470383f6010c6e587028e2b02f405b82370e293c9601d80609e4726244f584b313e53c861c88b929e3f13ac1a486ea9ba719146e94aa195420d72779cef30e453c761a38f1b98323c661d983470ddd2e7e1dc8107173d10260008eec8807100c19284089e2f04140e5806881a30344064805c81ef17f407b4f1580523412789c3531be93c461a58f0f87221a52786c34100e13c2627681be9e0300c41834eed86ee3bae1ac8db505e53b5e01480649c33386471b4ed586aa020a75dc6c90e2d3ad64ce835c9cbb0d5471b4e4f82de12bc0c74e4582c6059426587768a5b137469a45258a4a0c9c29649ed8046373c0bb82688bf717e42fd833485630ac431c49e9895a1dba4c5c01902d11986174833706690f862d083e10c2d134e33082c30a8e134a14ec5410ca103de07b829c930b27a44c58987095a26124f4c9ed096612c44f449ed93e212bc4f64d85868e0d5c6c284129c1313cc2944e018bee193a6fcc3b307cd37b61e28351066937a61a4835a99f3191467c4dd78062370e4928dbf93321df200ac0151b470bbc1884d91839a01d26a5c10b0ecd31b61968dbf08560b1432641bb828e05c40dd4c6b8d921b925a0cdc31aa129fe0c684610e821b1a535c333080100560078315002a2cfc59e8b3505ce0d145358a7f162d0b4e01e82d294ff0d14173808b168129ae50b8a1906b21c8c35c8c6b165229fc5a1810b00d2070c0e48a6b169129fe04e8797021e11dc3d18b48802b00541884a7b822601d2491c4f709ea0a861c48d80847f15940e8847718d9005618a8015047e28f460b423f801e12ac1738345006228f453d8a7f01be0d6439187210e4a1cac703870d1b4e1ccc71883070612012c1c9839102de307423e87971c82306c1b983af04f2063436286c71ac61b84150823f12463b04610875709da1a8c5f2492386e6040c08680b3015e04ec1f28be5053203bc4914d01821a354251ec47d034639040e6816b016601d22bccc6f0271005600a831085f336bc68b4015801e0c5417c8c1717160d1400a42f985f22e7423e87971c82317c1b9810b1a2e1ac46e442f985d212ac1a280311dd234041ac87230e421c9435c870d1b4e1ccc18383090b92122468b8a41147e28f406f8391071e012c5d1818102de11f4720837307120e0417c83af07720edc2e9827916fa13840c68ed70ad21b2c5d48bab092217542bc4d17804a) (ReplayFast.packedGroup 6 0x375224ec49d174d40d61af87210e362eaa819c1a5032a09a2165c2cb03f940760ec81db0d2537ae0a58f8702ce070c6f5449d971640745ce834509560104172835b0e461ca4390870d093a075c81049c380f604ac16389c2a0431d246e58d1b1b4a13b475e90310dde002c6e090210a7140c627681c71a1a3af40fc8fa30016051c0c783090d8a1d4c7b9502f889e3432816c391077540560008308893b12745ce901d03520d141ad87231b4a3434227902b068a0d6c39181c71a36051468a8ba8893b00dc80e81a9082a33cc1aa8083173a0d141ad87231b4a1c8417284ed1a1a113c0ea901502d6091424e8b7d2006245c5d1502b83aa0592024cdcb069201246e0501da03a2e2a814d0030e41409e1a2877d1e5e409639080011ccd408e386892481ab038c04d80d4a03b40745d2440f83ba3a9c2078538a0431034183501f86ce37547b946e988b213b40e386e9000a1d8a80ec45906c21c8c6d28d0c9c2310ec47f49c39d2e04ba374c7711c223af2350c8ff00f6270a15dc2bb03d904ae01b812b00f61a82163c03700f60b1c374501989de40627d9c01d02c514ee14881451e1104061a981270a760402686c1c71a19370627587491b9637040e381dd1da6141c29c853703f207ec7d18dc51f66393a7e5c3b91f95406e0ee85389f97041c1f2449d8dd212747e54ff583d604b46794fcb8dd201ec6844ebb87723fd26accf1f0e411dce1ac801180221c82024c1c703ba01247bc81f91f4636b46ac8e4e8d770f2c2034415893a34221ddc11b077e10521a7c3d11f9501260ee81c709d60b941a786bb0a6e0eec1de876b0ee6369468d80490a0a34547d181f908ba11540a38ebb031d387670e8334a033077429b42c1806e02246fa82c11c6d3dde7bb835e9f270f2c7c94efb87963bea80bc0371b9d08ae0f18085056e08aa80ac237047605a2809c19f048a05aa808c02b1d4238ba70cc0371c31403e7e581149e0700f47814e43824e390c679500d864a0ccc294450b867a1494285852aa0170d241a28b62a01300dc187805e9d630cf47584e6b821639aa646c3211919401e1a68f00a00b0d1434fc0310d3d400e1a39001877e1baa3a2c3b309de1d127ffc5651cd13ff601889249ff70d241a28cca9ff30d4c01b808d1e0903ce1df811b01e53fde1bb8d889d2b0f5474a490980521c2c4844fdd824e316a6dacdb506c13f6619283330a552a5e78a810b0d721c8c54b83589f27316c0878f92853f17f42db829f18b618b27dcc14b02c93e0601081629eff0d4c0434f138ba2034c1344f0f86420cb46f040998b9e026276bc27d1f693a5e0718450990f00a4643877c9ccb3f643904e6385ea36d41af4e19811a020a34ac34b0d2937c61a58e629ae709bc6b9423f868208fa51ec33b147937860e78e649b8b0aa47dc4dad895e3dfa6abc59d1f0134460448e188f230d543c84775895e1dd23b1c76305e929ee19f8a7a992719cc6b44c9186763902236c4f908d90a362d6828c991b0cb42944915846608d4489c4ef037d238e48988e30cb62452643cdb505e931fe16781fa98eb0bd46da8de88a070f6c2814c698b76121a373c6e70a951e563ca8dc51dad316e0878df0984b00c479b4bfd868a3dc25d5c391069610525cfc47902c911be2378c74969b0a3c2f14abf83962af61ac8dad1f492aee1868d10921300a4286471780523bb2237cabd175611bc63f83610e461ae438b8fdd1f491c5e55e8bab02162afc55d86b91c0e3e9478a81c318b60ce473e848306e60e241c083e90da73adc369446f957a2eac2378c910e2e316c47ac02911ea0d8238bc717169a11bc6488abd17561de41868c69191a0d141ac87230e4236943868b9f12120f141e58c871e1e2ff25cfc35306aa321c75f8c9292131e5c2278abd17561c5c5a68abf15761984274850503961cec61248f58e461ae46d28d9300ce355c17a446f973e30946f08c9306923a5c39187210d72364c3868c93067a1c5c5a6808d1e26316c3b283850f2e3234697846f18d21234250890911e93c4e55e8bab005201943ca8103020a0dcc5fe83cb0eae10fc2004e97973e30946f08de91925378638b8fbd16992e7e6f08abd17563a3462d80291d2d2af663a8abd1ff62e7c6a28c7e973f0d64391872b1c62381c7fd8ff91fee2ff438b8b4d07b2041c1dc83e506e62e7c62d833b061a39042208d2f12020e841d388f7027622dc06681171e260e7a5cfcff7173e2ff27fdc71701122d327fcc717169a02244738d4508813fde38b8b4d011236dc643810d00e20cfc0078c7f068e0ecc38b8b4d011237bc62d82e500e20d046488ff3001d3fd678f8a9e9fe70d647f8ce9f0e45355e2808d569fdf029c0114d8d801604e23c9c10b1b19185e34d87930c2d385e1758e168e2f1c5c63a4eef82063bba38bc71718b6009c55e83590e4a369c39e8c689fdb009c7764feb87ce13a43694fe183a614aa637c08b1da91c5e637871717fa003c7f0835b0e421c3463480311d66321c7f3c10d0ead31be0078abd868a31a238bcfe718fe0ee455e87231c0e1c5c6378c91001e3f8419d810707ca0dcc0458e41184a3fa62278f789fcf2af43918c6f19223fa42768fe69fd3044c7f04fe79b4a31bc6488fe1067601d40e185530a092af61ad800e8e2f3f8438b8cef157a11f463787170ae623b255ecfe11573)))) (q (q (ReplayFast.packedGroup 6 0x1ca4391834903b62c6a207c45508ba009c172877d068a1a9439187211b4a364c377870d0a0e3dd41b285ed1ee20f0636187550ee90b1e0528ba70782075c1638361004e1c8c3928da71a36363475e42c78a5e2c6c16383451f9a0d6a1e0c0a501220d545d38083003200ac29782c7004e13b40e38763089e3d3c1ddc047030240aa1bace31027d0b1e1728a13141e2c6c1a2835b09da071c39187210dd6369468d870d0ee2343428383070612117422a85ed203d07660138c72814b02940ec8a4d06ea02245438b030b0e15ec01b82ef06aa39740eb86e915fe06a472a8d4515f60e2c1bb82c70aba3c9c04c8331064e01c4039815719f50b1e57d8a87160616142bd826104aa2c1c16f8629059e183c4e741d9814a07645408ab3058e0dd6132826104ce07b404480371a2238dc03f8353021a04ba163ce5d03ae0104021835b0e461ca4390870d05ca1ba48108a98858318c434341d9814a010452f8a3b14920d141ad87230e521c8438681d914ce076e6d282e503ba1dc481041d994920d141ad87231b261c8438d870d0e52372c68d8da5141a170401b80410a5e1dc4686903103b211540eb8a5519e6045c1ba41d98a5e29241a2835b0e461cac71887210e1a1ca46e58d1b1b4a28342e585c10b9e00dc02082e509da071c3b88d0d20621bac2838a59089e117422a81d703b607642f681a909c233cc2ae8117024e29a451b89050782036c070873884bf0efc75583ba833b348c77b40a5801e1274052819c83230ee478f414f874a22020a1c38b017103462768d0d0ec61d7c0028d2b1d7902961608143029e1b540448037058e029412f82630192310a052c61b058e06a40448037014a075c1ab87231b4a346c0688ec506420ca4038807319f6070c20740d1811200dc45c81ed09da37aa052c39f0c360b1c06881a90956035c04480370082344471b807f02060c84194832b065a045c0398dcf038613b46a2810d015a02940578cfb08760d5c097837102ae052c0a687230e560af416284a91b4a38c42828507027a117430486070b2616fc26b898d138a27ec138816f1ebe0642163c08906aa397474586f11d8a032416346d582860b040a783531c6e075c0448f031d8600dc0d4872f11aa22e40f682591f0e1b540e1844f09da37ac3b1875f000a34ac75748d586a638dc6fa80891d8600dc17786f11a8a04ac54485910b06373c1bb838b10ed1cbe0d48e33099a1b6436ac3531c6e37d40448f031d8600dc5f5812a881f0514757414f85de0c3c20780d19c66022401b80d106420ca40388073014a053a068ce33032a02247628df51c6e0344163c2c7025d103e2078e328583022401b82ef00ba1cbc18741b186be0e44390871b0775050e044803705de06c436a88f906c2311c3958e3101ae12ac04482c11d8a0c846a280710876384408180ad0286235447342c18e5638c406b8089006e0b04190832900e23bbc03f80e5014a27b2160c0d7011237d471b82c103ae016408b84ab00821c8c394872b1b26372c7188eef120a41040378907087638440e188fb1192130c26b8fa308ba23f44808e4f1aee1762623c25f04c603247458c4383da01fa46ac8d509ae0b3c6b9890097d722e40bb816691f30bbc0d8872f811200dc72a46d585de06c4021804101120d4c16080371d863c0c36a805906b61c8c6c98df5022e035c3958e31120a241c71b872f11f1241e255844f097a134426682f11196241c485816f04f2166c2ec8a8b9aee063a482c2cf028123e604480371172059c0a581ec9173039405680a700e20c8c4f6472f86a638dc160803701123b0c78186d500b237d4378872f099a1f146e7812a8e5f022437889c30db308dc11d81668dab016c7d090450db106c6044830f0361186e1a283471871163e11e82370171103e53e903c83630b0447683550ad9067624e858f1516067461e8c47068a06a4044803700b6035c1c88d4518860ddc1d586d50e5e0004715419d893a2a2c2c7840f0302022401b83610e521cac6e58e31033a035c02c82c1064201c40398103038604ec70281f8833b06740d881810956022401b805d1f4222e426a84dd120a242c2cc827b11f20c840388073038607fc16785d911fe1e1421d83fb0e9a0f6430d890c91f300dc04487c51b9e3b146fa8f1311f1103e24e8a8b17d61c0401b808900b6035c2c782e506c21c8c394872b0e9238c4625832100e2040c09d8c83191e3194277840e989700dc044805b01ae38cc2558df5022e410421d88ff0282232426684c309ae0b3c47d88fd1202110c2cc8fc50f161d3c2304beb95160d547628e8b006e022402d80c9025e397437882c7811200dc163810d1ba201c2545c58f011200dc17283531b6e3b0c7818e37207e30f45458beb068a1b6402d8d4501ca310c13483770772041c0f483e5189613bc683503f8b1e0d4c16080891e063b0c01b903f0db2136c822c7c51b9d410e1a4834519ad410619f8071020604ea81fc0370112016c06b83531bea045c6db8d4500860d6c3958e31027631ec0838bf89bc70d6c6f181f8a07b02241a98ec31e0640ca2c7c58f0ada0224177830f11d9163e1aa82ef061e0b06044803705821ee46e743bd846e08ec2c1858f090e059a1bacbab07220ef41ba503b80020c1a81ccbdd206f123480c4375860a0c1c000803505ea0bcc3b785a506ea) (q (ReplayFast.packedGroup 6 0x78c4c081af03320c3c4b646918bae27c21b6c3bf06d90e7e1a18ebe86db0e445d58e611d710d0e38886e2845f0d246d880011b850806066839e827b00dc0468fbd131204f41178ab7040108be5318dd11a71080609e899b01ca038c01b8989011a3ef41b683211a722ea209ec48505de0c3c4cd80d70342121404682010d2234e408180ad064208bc6fa82c9022e003c1a483570e5638c409e4201834208044c48a4b14820d0a525ca5d1496356436c83490386113c1ab87058e0a3b4a1a1c99b01ca1cec7fc83431606003c17289890402363474b898917453a5e27582e506be1c848008b7c9b1b2f145eb825f170d2c0e39d83291336039407180370e1f0234387422f839a08bc0b54a3786a63c0a4d9ca37146a09a2100c2ef1b1a08040e1808d035e15947518228840326cc70c808d05de2c0c6bb830f04012c0e70c82ef035e26d212fc4ef0722097a580c349068e2f621f9c3f30a55262647a898903c2078c755899b0342038c0728b0103863564559826893033a5c4c04b019d5626240f181e1090a23d4177808d061e06bc74b845101ca3b3c5808b0304d13b3e75588f51f7a410c6d94eab93123a8e1778ea28a1700a435c8d9300ca0bd417981030a153a8e0d089b5839e35644cd81e303c202346bb8e9701ca11e42b2809904d1262624282ef131226d40e1808d006e01fc24282ef045208944cd830f050e15a47da49b5811a00dc04183431b66003a4d9c32d064212141778de1061d26260d7830e92db038c02e42018402233238cc95912da195c4b74627936a26ca210c9f313de12c44c4437f813a0cf41e58c5b13f63bec31382bd06fe1c6477a8eb70a5210142b38421087d0b8617081649d2704145fc4e65833e064c1344e43821631ea719c10b16d538ae74d8ea28a17113c1b9850a9c4710f44d44e1f8666101a498c44f1261381608282409bd736d417a4dd58c3a164a6e6c7051bd1370674e85e30b5a059a6c7c2b90aa1257e7fc835304a6093c4af4d8d834235de04690089ab308dc11d81629a570d4c09380809a4f042c5a14d07833608a2647cd130bc616bc2034c878db2006401e8e229897040c3ab48fd846e23f247ac8f5001d311e2278c86882b00fc20a4c438ce63a722bdc8db0cb22402160c57b0b0a1734160407d89d601f25f5d0050ef9235646a8749160f1ca46f44afb8eee059a54fc5cd0a992a661d983e2951335646f44a87863a0f8a534c3b31689299674e81668d1b172c2e6868c8e2f0d1438b4a3b86e63baa3cac6b91b261e52514c60f07cd28962e285c70a6927ee08783cb1d9d1aee08786ba809327ec61080490392012471e800e93f727ec0074a1387a2390a507c3471b6528366f38f6e93f73d9c02449ed868a36ca4e7c4eb1a4d27161a59000923f04146c7891e931b0bb40a68022923f0414770490783ae23561a488d4920b3e746f448fd84fa09a247cca9d0e45235627585369173091405e477183221d8e1a48a9e8e5f3fc41af46f586be266475946e99cca0d7a371c72506bd1b5615a82d88d271b8c37a462989d60d34377461b820e0ee4783428f8d060b72068c39110c50126024800e814b039c14788ee8093029402480d08b7f009c797445587663a7a207c77502de037448f4049881e012422a445d868a305a22ac1d9182d103e0248b348777055401141418e46364c7ba87251b4e1c8438683451e020e8c61240d9868a3bb2049ca7b0776070c6e64049809216fc0a0840f06c2009c27681c70ec6115422e87230e521c946e587491b4e024c1a480d881271c8c6c9809318f9103e2078360889b0534226440f8b7e01243918d931eea0dcc172840e828316fc0248361004e1c946d387231a36037c09c804b00163af40eb81f50281103e0218da509da17043778609081d17062768e1e83fb070c53d41b7836e07f2165c693203a0b2a2dfc049092b12541b04587830606ea24ac0270e4a369c24a41418e5638c43928da701be04e40a0850580563d2a24ac73d18c9012650c8048870f0d9c6ea404996920e1c1b0900b092a1c84386872900921c8a24ec4eb0a0d012617284ed0dde012478c83b91b822dcc7f38b32809336943b88b6d145228940244495a0161c8c6c98d1b038e12541b982f3000a34545a5449589da1c8c6d281c70a0e182417286ef081f0ec41dd438786c22d24021840f000a1c8c68d8da505ca13b40e387711d7a3c2437781d705220ec41c383b116863c641dc8b451c862ca21c3c1c70e46369427685070c120a443908b47142e3bec1dd846d16520e1c1bf90031c4e164c5a286490c0d103e3918d9305e60dcc6d282e509da071c3778507076218241ed8b4307770cfc0898406858f040c77c41db895e06ea0dec10d1df106ee2218e93092903465c582c7174e076c0dd802701a20d246f487230e521c946c98dcb0e92369c7ba82f50b4a115406c40d183ae299453084ed038e03442078bc683772e9c0ed82c7014a02440dd877d1bd22f1a0ddc0270e461c946c98da705ea113c0dd801900560eea0ddc0270e46364c17a84551eea16943928da70e521d246e580830686127406cc4eb1b263dd468d8da505ca071c0ee89151d7a06f480c86ef0a0e3e8c0fd81bb001617bc15185c706ca3cdc36180d90d2512760ec8bc683b70b1c5d380a5093901260ed8048893b2c946f487210e1a) (ReplayFast.packedGroup 6 0x70c72c8565034635641a7437f9bd21c8c35c81c905c3349c034407d80fa038c007808d167a0234152871716850a960468b1680fb02343678313001e038c29781ef00fa12d40e182e106fe287c50d8b55091a1df44f788eb0e42088411182110e1a261c4e589c1124a05b413882a500663e3a1bfc52f03860b84071808d11ea2d241a68b47142e28642468869118a040c082837f165112d61a68db3045e2d5203ec08d062614bc58c8b21091a01f40e182e113de1b8c2b38b271bd21ca434b84b50d211b8e0468b211632409c591407d96421234297807d1646073c17089ac80fb01f44e7800120461d7a367c08d0a5e038c36786e28e1f36bc03446cf867a15940d181cf1bc211e427a8165029612a436746e38dc602345a446e3811a2cf447a8b1685c334dc22382e0877b13ac38f40e381c6022c55c80e30e1e003c0458d45027a0d34173831f021a315c62883439d762fb2071c34d001e0cb41a1808d01c60ce41de862989060bf21dec33908ee39041c083890aca12ac0e781a31bc21b8c1a7c0991d6d038e00780e31bd21c843868ffd1749038e1a1800f0e1e1dac6f487210e1a401c3928da70e4612ac06f838f0096060423e8ba70db21c34803838d17fa12442e38d1b1b4a0b9c31483b1077a070c809816517422904071814b03220d4c48b834f16f90ef6277891507791dae77483438e1e0d0c007434f9db60d3a1a1c34317351cee046895a8e6b0cac203471186720bf2387c1d9001d1b8e6ac81a314ad11fe227847e8d7f3b6c080469586a63c12283c3d1024e1cd2104c56704110ef676985070bda167c34d874b08c90db630483e886870d34196c02518e10b1e18a8e7e84cf0d0c7e742098c4a14920f1c087041202020f0cde90e461ca439087490e1a3ae41c6834d05ce13bc75387450a6a0ec41dc8b1f0c6a2c541a98127086906c60458d448333022c09ec3411a1d048e14880e5824e0d3a071cfcf174503061dc81071451023607180c11f7a04f456f8b05011a2ae45338af7068a0b9c0d0899b0e1e0d64589872303921ae454e80690f4629e2071c0c10342266c7de80e301ca06643878cd681cb048c07180c1011a3ef40cc8ab9178e07241b0872301ca1ae4606810500d1066607183bc8247038c0608fbd1981038e06081a1133602347de80e302462ae40cc870f17c10666091803713e2038c06081a113363ef4072895f0e1e339c7888c128247038c06081a1027a3ef456e8b831975038e0608037011a3ef40718345024627c455c819901ca257c5c481b117b10666091803713e2257c0e4812301c60d1417380c11f7a03941ad8db10e461c840008a9d0e1a3acc608412381c60d1417380c1027a02347de8add02460cb45dc412381823ef409e8c1903921ae454e80690f46301a071c03701c627c44af80c11f7a023455c8bcf19b20e4434a80e5181d038e060813d1f7a329a060c0e30342266c046819915721c3c0f08aef14922b8c0e483491bd203043918005000e1ae468d8e9f153a244c03483b1024629d20f0c99b03420664071870f15660d340718199011a2ae401b8abb03c2078c5258a5914aa12341ab83530e5238643a4890683c7023401b80e303322aec55c81e11bd21c8c35c8da503c6072411741e383923e9476985531615078613082670b9e174457f8a4d091a07240d781d7010601fc1a98afd025e1b8c4b6843a835f13ac1a685370ed61db468d87111d0a3aba0ccc0e3034204f4046819915b6073c6bb89b51d110666071813d09de2b0c1a682e7006e02345638199148a34e419f8acf06ae1c8c3908f1903222b4c6958a7083330d3417381c91bd2030439180050d72346c54e8629122601a453883b102470a4416340e3811a048c55c80e3173a0db40468123157200dc4f880e312be06641cf8ba28333023455c81e2824704f40d080e303320234091873b035e2eb20cccd59039a290a091c0e3006e023439d81e106420ca403f8d3903322adc091436d81c6023435f8ab9177a023401b86bf1576038c4f88ab9179a03944af836d17951afe071813d011a2b145d7832d8e7606be1908d3881c706bc01b89f1011a003c0d0899b065a37a439186b912be038c07281e100fe04bc15b82250386073c242ce9300d10cb60078037035e27c40d0899b011a0cb20d7c1af077b04f462641af877a00dc0d789f1011a2aec00781a11336257c07180e503c201fc09782b7044a070c0e7822f19110ef60d7803713e2023400781a113360cb66f487230d7236944af80e301ca078403f812f056e08940e180691da6154c35f41af8342121404681af0db2405c1de84cd0f8906be0d7832c97071cec7878d76865b068409e873b1aee0c841968de118ad06be17381af001e0d2409e8de90e461ae44af81c9153a01a460087a3820602743d141af801e07241af87210e1a3acc00081ae9607000475941e1834202340f043bd9ab2073c1de470f9cfa073c24180b102d503964cd80e501c600dc4f882e90e1d2ade04e8d9494972924046803715760e7c52c49f5821a37ba4f8c2e91b9d01766f7805d015e3daa1b6cb8302360db20f1c08d006e2aec5d241e183c2078c4c0498988763e424b6c321070a27ea0ccc13d16fe2ebc01b808d0332020c03f8353022e2ecc1df90348247023409146e3872227d20d7c34d1b61066601b808d03c2))) (q (q (ReplayFast.packedGroup 6 0x39bc2b2890703ce12fc1144a3580fa3182518cb4514622e8c0128a2f001d28c630d8c1d027a1db23bfc1c31a7e07245d142d39daa1bc4169476d9906003c30d8c1d168a34e45d18025039228ba30dc1ef0eda314c0248a3119022d143b68c53004e003c63080311a9a11e45d1861b1bd21af43bf8f8b0e461c940e181030302364c6d38e2a8c37320423c84fd001e321430d81c31cdd28c65a2876d18a6003c5f58c608edb2d143b68ba3001e00940e28a2f80ce1ae4391877d18c11db65a28a2f0312320423e8c9101be35143ae876c945f003c7a88b44808b0d140224a2d83a6149a514c2cf08dd289e74e80b48a6f1234275834d0a6d19362a382c30c99288613689028417082c71d49d58caa275250fc3cb021e1002088c089022128762a98d0c820334ac0938101007e0aec0424a1b824e10c250cc2e9061e1ee250bc7230d72257a50ac44111cd28466f38d1693e30cf454d49cf806e3dfa225c179089612924e5c67f099617824e2c2890b5a1a042f149c18cb635ca481c24318d6063a2c8c4cb1a5d0f062e384430781160e2c885830715032e06480cb0101238632a88e08af715ec48149b5836a235a4d9c65f0a95266e76c8060930f0cf43128f3292f70d1417c496d8b5e178a4afc1c51f49247e0048ac4916f36fc5fe423b84b2093445b823b08f206ca489cde90e4636c468d88f9800a3452353c1cf034611e40b5423b847608dc47c461b9b1200a46f286ab0e0e0bd42d28da70d4e1c3430d48f983a605a245bc23b046e074c0b147a389e60cf46f64773811a01223b5c35519e637f40424761867211dc291461b8ec2161c5fe40098c36002451f876b142e379435c87230efa2a523b5c009006e27c454789ed1529002630d8009038a28fa31bc3190c6d186e3b5861b001207bc0448d4d0ee51dae30d800903de0964126823b046e1e8c0b48163089e06cc23c876a8f4707bc0e987728f2707bc024477380922a3a3b5c00903de01245608ad90e870d147bc471f83121a9230dc9f1006e2a5400480bd142e2abc27681c7047608dc38f877d089e1c940b38da70302012c06f8a16882f249c0988958817b074c05e42418392391a11cc1c9037300946d8419983922af205ec23b046e120c0b4401181162ae2004ca7d0012004405e808d047206645168a11144203941a28a15020a093412d80e706b2163c3918373070a381c6278a268333023412c8257049a096c11c8237047a06641a280f314a603944d980e70b1e02d41b983850206293c0cec3590772267a0ccc2e91b9e00ac11c8a4715d200940728e0514e503ce1a2832c817b00440048a7d011a08e405e8efb01e628745218a6f020a1e7435c87230efa2b02079c239017a3bec04680f30f462842079c19903b203cc5394199811a285a05ec08d04b2095c126825b047202f45278a531422290c072861b136502f60468239033228745688acb01ca042c68b8a6f0d5a0ee469183e506e6093412d823701ce045405e4199811a08e40cc8a2d144e03940858f15142a067435641998f2608e458480e514ee03ce0828de70f3900460048a7d011a08e404580f30f22045c0cc8011020228b457481d915a1004609e8d4514da2a545578aa3068a13b43be81070021066653e808b011a285c19d876b01be005445a40f3811608e40798101162201f457440f392be045c04580f300fa29cc27783491a8a1a4457240f3916e2bca004ca7d04ae096c2058199025e244c004808b0f223514587807d15c900261a3808d12da00245088773020a0efc08d8347011a079c1aa8a2105ce090447c85510c6a105c3a186b90d6e1bbc03481b901e523e617384e909e6271451786a7124109062ad835d11f228ba004c3bf023600246f88a468013009448f8105001209024b6c08d142a28d40128c7114e5244e12b825b081604bc046895f12f60d1c12b825b081604bc1d9895f011a0b9c4c3811b122628444b68743175525b635c8e07153a25b4517491385ce0ecc1a3835f05f21c8c39086ef0e1a13b44894987946a0be450a497b868e288417c8a4692bf1e4454a88b780fa2ad23b9c08d146201f4510419994fa1dcc551835f0e46381c35c8347011a22dc4af8a2f12da0664508496d9e2a39ac50e83731cf9257e35c83b3011a3a7c172800712da25ec50848b794fa1dcc551835f0e421c3439183b3068e0be445b895f12da291c1738e9e92db022c4fa8a8e92bf244c045810d13ea3c3456c4913948e297403e8bfd14c61224483c1e706aa13cc2ad854e916f1dcc551834705f20d7c3918d93046e3dd41b98e4b0f470764523477384723bea3b6c43b116d04061e881008ed7093412d80e68ebf00dc4f8473b88ea3ac2371c07d001e2e7404682e1167d0dfe04681ef06fd1b3e0828c088d2f1a5c64c46a994d22d0a34bc6a906bd1a460838772896b003478f42e1804a3f6a0f0c00d1e31038e227801519dd01f603e808b027a3514071808d001e2d241a682e703c22d0a117c10d063d07861ab872103222ca43a28fe7168901f603e80e3011a07bc00782e103c208bc4ad84b51bd21c8c39086b90e1a24940008065058e38ca25ac2c716e908be6f487230d720dfc0e4822f1f4a2da21bfc779066e00520f0c08d1642123439d81e116390b861a6808d1dd20a941bf8b49067211dc720835907020e2439186b905c2) (ReplayFast.packedGroup 6 0x306a47bcb351b46305400780df182e31cc1a2806b1836186c003800f06b21c8c3928da70096060474f80f11cfa120c73a461b87660ee40338fe717c907f63cb844f03fa1c0a035c06b17160cfc47b861b0ef2305247bc01500d61e060448b8a8c3701ac5c58a35146101ae035800e8c0b0c94302406b982e01ac3bc83850c36015460b8781068a2f9408283590e461ae4462c0691cfa0672035c345182a01ac5f28105118901ae7ee83cb182a012419e806706be36cc39181c3021e3bec06a8a5300d52396312843e873f019c472839f166a099c60b48e5982e019c1c888e5123a316a1cfc067006e305c1cf839118460d54040891d0f7a23dc7c9833718290e7e0338c17073e307c1868c1511ef01240338c1707220d1c62d891d06b236cc47b87230386294e21f86250a151e5635c87951eb20f2c5f24141801e1df459a8141001d1c2e013870b1bc9177e2ef8d2f0b56148a517c00f068203c419f8c511bd21c8c1a483b30027346c74f81dd00263af2376c08900e504460078a53145e2e6c3768110945f003c51788f514a60d1427e85bf0ee62c5a529cc4d149b23d45ce4a2f98aa23d45d2463786ee18dc7764a1785ca1d12234c56308d1281e1aa8d1e93ab04f407847378e6e0d624e5c32714d5267e2ce8e7b1b0e1e12234c4691d6e188c23a852488d3149c294847508d237523aec75d1ed510661df811b069610624cbc3891921264620f891c8b1b16342bf838a931f0324211812e8ec71d8c4c784ad13211d8e25984b1140d181614c829b013a0f5477a412987a234040de81290c091ce61c0838918b91c761dc81071de61df2006c00d0af11c161fa87228e071c146f4404580620112217c10d1d8110b6216842f079e1932319c4b3138117fe0b681f1031909fe11b827f04d11256128826301cd111619d82f6884b19644ea441b83262fca20ac19708290fd61738ea687d70a244e540d5813a2d0201cc03901a90de60e78ffe862f13f4381406b80d60c5a196c3f507d50a4e1198292857b17fc19a40f181e2003a07acd6f0f3903c6632834506b203c463d82bd174e03d41b98e35092a315c15e8ba706760bec0788c7b1dfa3d0a07ac32d01ea2d22196c7250e66369c390870d01e231ec632849518ae037c5fe83af009612c43cb847d191103d60788c7b057a38d45d340f198ca0d141ac872b1c621c946d387210e361c3439186b71c0e0af45d382e7092a315c5588aad065a2d2401880df02722ff47808fcf0096000c1c9838f00ce05bc7f38bf90772041c07a80f107ca1bbc1f38e15055a17bc1bc844504e21ce2196ce0706760b9c1748089006e37bc081832d17f20ee41f286ef09d240b40338f8306a6045c19a895d084a106c47b432d811227d215ecc65068a0af4319832d169118ce1a283590e461ae44cb8068857b125462b8ab3155e1d8c5a4810305d21c747498e430c661e5c1c28efb0ef602ec15e803b1dc5265e046819c8ec703cc63244958ee612545a4471d813a3a4a348c325085914fe1a88dd285c30e04713419d839207146104109824e273a067c0250052033c0848111811a2cf2084cecb019f033c2798029182a0ba419c8e7d1a32003c60b837317ca0d14084819c81f33ad41f240cf801e285c1b040cb86ba0dcc4cf4067801e033c63b8de700ce023460e80cb12be2e8a067c067011a30740678c53145e1c8c6d28797089e120c52940cf801e032c5d1802900ce02347cc8c1c8197019c0658a431905032e03384fd0ee6314c00780cb0ec61c740338c61001e032c0468c1d0692293c81b8c80819703e463b833f190a019c04480371d160d547628a45022201cc629812f05d2033c065899681f30b8460e8c8500ce003c1ec8a4d18a60ba419d80891cba3a2c1aa8d4d00e2045c0218c8309da10ec34888ff17ea14fc07c833494a734346414a4f861a37ca526c067148b1dcc521c0891a990b86046806785c2320c0338ba31486314c5228c8514970d042418f7d05f929165218c53168a31840338ba3001e0d141ac87210e1a2ff41708c83091a320423b8c911fa63d42521c00f18c207645a24a3f83123d4239dc4690e7528d60e98a7a80cf2d140128fdf00ce341463b4067968a00947ef806705c2320c19e8a43147e32140e28a351839290e51787231b262d1401282e11906113c17a848318a528fe5a2802500ce070c1708c831ce6143460e4a2f86c2003a3bfc3691d6d0b8617084fd0efe2e8c5178c531463022c0244a2f945e32143bf8ba305c22d14007808b183a3d44007835506760ba427e8aa9154e0624640847d1c82318402184ed06c20b9c39186ef07620e041c48e2c945f1dfc5d1800f05c22d141a4808b183a0d6c39187251a36369c630873d838e3454002873c8eff07245a28e49001d186e031809085c32d1430d82e1067a0d0463b8ba3001e25ec63042e1801e320c1708ba3004a23d4629877f145d28360128a0c85c3320c1708c850642003c5548aa70676314c013804918c20d140e6876d1e5e32023b6ced5007a079c2af822b1a0d0b863b682e117451db63b68c8306760cfc6298c7700920b94007834906b61c8418f8191021a2fd2170c00f0eda0b84641476d801e0d2419e834118ee0be45d1461b947e2d1430d8c1d0eda28c400781c3190225846428dd718c128fe30d8c1d0eda28c40e18a35190a)) (q (ReplayFast.packedGroup 6 0x50419180511dc60752028c93d00a6029c07380ad033a0f4c02784ab056e24ec02c815900a201c202cc28100a6029c056819d07a6013c49d81610ed224d44a9894303e20172027c4ab0516013c02c8151048f1f8c0114141833a039c056805307a605040eac0711ec60752028c051012218120acc15908ba25ca0acc159126e12b449c4159896212cc4b8414186e202c41e983ad033a12ac49e82610eba0a641238d6707d6050402883131cfa15b20a0c159016205021f5c0e7014e24f415b893b0eba0f4c1f58ee308070ca47ca43eb80a20d540488084848f16ec0b083d306e2067425580ad00a602c417d82471ad6128c79982dc875b0674056805307d50dc61e98053015a06741b883ad080612ac145804f00b21b4c037440380a602b40ce837107d70eb4791858111810eb6255815f1ace1e3a1b8c3d30cf20b720cec3d3033a0dc40568053075a19e44b4407f806e01fa1d6c3d305b90dc633d82dc833b0a643ae893d00a606747638155015a09840588141009a014445e419d81ce02b4029875d07a6067422783eb075a253c4a8894d0caa0dc423743ad80ba100c29283ad05b9100e02e81c701e10eb62b183ac87d7017422782810b620fac0e380f10a4a19fc2f143eb929619fc16e419d81ce02b4029893b0eba0f4c14c805d033a16c427383eb0806252a0cec05d01620674273c95712aa06d44a4419d82be0674201c1c701e211e41d6c1c5174906764a7894512a2250449f894d1266168432a819d0f063f0a1b8cdf7128d039e05680e6831f09e40b6818e81cf0a0449d8d1101cd091e3c0896683ab22fc46184b3117503ee25584a5130901c6285896280a724f415b8299020603ec029406f8be627aa029c05307a60b7433d8683020624ec3ae80b103aa01bc193807100e901be05883d30eba24ec02982dd0d0619ec0ea824700de058407883410a4501be53d806f068214a2123c0b107a61d7449d805305ba1a0c33d81d509fa01c453d806f8162040c123806e80e302c41e9875d1276014c16e86830cf6075449e807105020584058829907a61d7402982dd0d0619ec340893d04c205540ad84e70ed20502038c0b102060cfc2038f53065e01c402688f683ab040c36688c506e215440ea8e8302c20cf4294437186421cd2029c103127a0adc49d875d07a60a6405882dd01f6014c3668403139632f431286790aa207560ea80f100ba071c3c48bfb020a2ea2123cedd1921050612380a7046e3fbc4c6832f06623ec41b84053820602c40298403053224f415b80fb07a605041a0833b00df012403741418206100c03a8161192201bc760804880df31440838bec80a7040c05880531a8a29ec49281551fde0134676405382063b041e982dd0cf219d42db8299127a0adc07d80a712761d7405882370c6217e4037879500a6056c1d68075064225742a881408f2b1d7449d893d056e0a6408180fb07a60b7433a867900de16dc76086310bf2029c05882370f2a0eb403a8321064625742a888fd1dc601340a0c0490282019c5178c5891fb38bc043479587a60b7433c8675053224f415b810301f605842c084e680df040c140807100de0c8c0b0815b02aa23f4273cf2309ce1e524aec321064a10c249ec28107a60b5a49dc3d305020ad416b492586460cbc200491d85d20c4247ec7691fdd23de0aa8fee918b0c9c70f463d8c7a03c23cacbf7020e31e21d6c433075a1b323c7c97912ea24ea1e9c281011a039a1d6c3ad07a603fa3c0c935096225923b4c05101cd1d8e203844086e30dc430385928ebb173415c88fc8da7029c30dc98d094918163c784a68be71da44f7458180aa33b220cc4191151142e49a84b312cd11764bb84af12791066259880c87cb1d8c4c98a0885330acc056829905020b5c0468cfe877b0e843de43ad9482042c552429985660eb46a88298875b0cac1978604873f0acc14d419d8be6366c0ee82b080d70b9474f405d80ba306c1d68c15033a2e2c007806b00ce305c1a283590e461ae41c28fdd17ca0414462406b982e06745c5800f06be1c8438d83470816017460d806b205a0e7c5f243ad80ba306c03583ad1a8a2e2a1d6c02900ba306c035800f009211746d8833d06b2070c391850b0d721e543128f5907f610fc2c08be4833b017460d806b1a89017602e800e8323151c0f640cf89f60cd202ec05d182a033c54b8b8a819f017460a804900d6353202ec06b019e017459a830d006e340a02ec05d171625ec60b405d819e01ac0c8830d006e0172067c06b019e37bc081861b13ea2f940ce8037182e0d1420c835900ce1c8c390872b1f06381c35b870d1c62045c1f28f7b12ba0eb20cec06b019e064619d8b3501be00540c888b4819f2e2c60f8c17068a0d6439187210d721c346828fa5000224947598c2300ce033c0ce419186761d72035c1410f02003c0c88c15005201ac60d82e1821618da0c8c00f182e0d141ac8141001e305c1a2806b183602245c5810b150229f439186b91f4a070c0ce83391cfa120c1b9838907021b4c39b41418122064460a8141182d064647b8cef001e305c0c8848301e106461738cef089e01ac60d82e1184637a41de872103860644219810d17c90b861a2835919de3dac19d82e9150229f448e806706a20b8419a83cd079e3342170c5b9150229f4170491d868a1c8c173806b08aa) (ReplayFast.packedGroup 6 0xadc043440392de014e25580530bc2268c4dc85170a1e100c17680211146354c0b244038bc226e428785170532014c255894106620c8c17680210652227c25984030b9a17dc35a8d6d02d1229e2a084a08807143c28b846f114e19644f589fd118a100c2b848c5804223140b449fd85da12944fac2511a8d229e17688a71aa6204a4f5c2ed10ae354c400489f8a1e11bc1768897094212942a0825104ba227c16c865910a926e625582ed00a617844d189b913d612842a0846f13df0ba4187897a93d70ba445184b3112e1e5443449b99346178402984ab128211bc4dc88a312a622944058655050a367c45349b985da12841768d530a82203c40886551025268e25582ed134612941288d7c934f204432b8812934712ac2f080211346145c2878d5f02c9268e255805308de22944d188a70cae1cc442b49a380a612ac175888b1a663f8c3eb8875074621fc3d7c41d07311786255805305da228425282510bc21eba4b2c9651151014e02984ab06620c8c2ef89a2934b12bc40649a380a61ebe45485d708dd014e255846f00420a643d789a31372014c0b48d5f0b6e269c4dd89a5095a196444f89d78b9a17dc70b49bb90b612b442a49a7934612244d389749373268c3d78489095625042378517134a12b444e865b0ae2269c42a49a593461ebc25589a512d226643e349b784d63f024d3c3310652087c14281590aa926967df89a38f5e12ac17489a3095e0c3c43349a389560ba418788028f5f12ac4a087af0ae125e602a80b88f6712c443647af8902144c24487af12e62574287846f05da0bac3d984031ab625e44aa8971096206d442449799f02250413e8d9e92af07145d647b38f5e144c7c089730a1e250423785470f6609f436a47b392aa12c4457895711611ebe287846f051a1ebc4d184ab1332087c4a747af890225e4146850f0a26122417682eb134a100c6ad87ad0f5e06d43d949a588de151c3e587c90caa1f1a4d1c4ab08de25ec4ccc2e91327015c189497b90da21bc32a887092f312ac4a0857092ef0ba4561848d15bd25c6416882292c70ba4619848d184d25064b8894112c60ba44ba8c5492ab2554408497585d231342468c5892e325041768963094225c24b9c0211c8925c6174830f10d125be1748c5492d7086c0b2496990ce12b44364967915222844b2c4b11019178619883231a8617842d6852292c725042ad82e9061e21aa4a9c9531149257640f881b09621ffa4abc65710b52556400865b101d254e451865b10ad2546189894f909a21b432d886e929b22b4454865910b1252e10b87c4929322ac454865b10b1251e45686591151251645686571155250e268886a92830cc41918de0927f0e3476d493d8b6e059a49dc1f710d613544064939815a1ec249bc391110124d60c080d700b524ce17483110f712496174830e8e0f218c7d887d28d3b0e8c3ed40cf86a60f3c06745e584a6365a0cec47909062ed45e6844f033a2c8401382f50e0e1c94499419d88f22f34499803708f2120c5da808d14b211c42408a57089e24945e886dd0e461c846c9870d05ea0bc40008935178611e45ef8373090612047598f65061e2f541d0869d13e217940ce89f2926b00dc19e8bcd140e2f0c18783450d3a0c1c2f283a110d924ce3be8bc2924b2ed45e683771b6a0bc211ec0271cc5028e11e80a3096d240e0bd8d670a9523f62e785cb08411c2e1e684b6894f07143854449894a129c224864b06a2154247ccda51c0e183c5438e4c91ef0ff472d43e18caa17ac1f048c58cf209f40ac46318bfa18c2416c82f0cb620b221ac3d106a6286a064c0c9058a108c0978d651df610f2066c0cd019210d2461c3fb0cee35ea109c28504260b62460c28504260b5a45fcedf010d22f66858fc09177169c48147e384fa0b623cac4cd061d05ee2a5817b0aa11e3e19c84830a4d1ce619c82fa8aeb13cc2ab854a88cf158c30e852288c7118c2ba84668e6b1ce439a478989e60cf41aa8f271c2e1b74503432b8656281a3c0c9fd13fe196c4e8476d9a5e3f8c7a147699b5e3dba3aec37d0dba38723a3c373075d1cee5018a050cb6275a330c6dd06fa389c33047398e72269432a89a28e73196432b89b68e6b26ec4d3865b13710cae1e3832b0e75111e246844714151c9e0138f388da70c4c43546cf8c3a188c70b43e38766183c1f1424f84ba093c0d9467582e214cc3b7460582da07d40c645f987620f8a2f9c96b0cb225ba0d7c48d03ba06ba1f8c35507f20fc41fe8e3e8bc70d543b6438386923fb2196c3830659160624187391cf908ae0e288f90a1908a6041803d045208ac73245318cbe3802285c2890bc1139e144868112d9128e15c84c8809b0134048449d8b5e2d32209cec1067e120c73e8bf107fa3f8218dc391063a0c6c24e8747082614c41af899906091276393835e88bb0fe41c543eb87ee0e2a1e9c00915c10eb66e6849c8737022c69f437188860ab63aa874108c90a66004800e852f10a416280d30c9e162c1cd41f1838e07245c641d58c0e385a0cec57108f215ba0acc2b5041e0b7a0a8c6cf177d050615c864e81cf041c5c3407f856e0ad403f40a78b9e02641f28b0a80e30cbc0114059832a3ee2026c04d010d014e19183310a55013e1e98281009e097416b4051855a0a5a027c19d09560a0c0ce80e7015a029c02983d3009e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6255805305d211bc3e7808f0b0a18f416c87cd1292315c17682eb12aa09c4056816109721fa44a9865b0c16171c0b78819103e356c0fb8849031a08cc15186c50de6358c0da8d9d12e204642a3823b0ff102b64a482e90042006c0b280ad100239543f248018436227a3f2c2e90622253a3e7c05300421f943e78a6509970bb417485ad0996121a3e7c63d0b0a1f3c1fd888e8f9f1f94047805308de0bb417480211d3a1f3c0b347e59f7e1f923e7c5ad0f9e121a3e6c46f07f616dc6bc84dd912a196444843ff90ce0d9617484d7061d0b6604787cd10aa18f42c2805308de0ba4171894b10ba167c4538c570c16140427f8c4d151a2a4440a82d910b6214c1fc884f07fe056c40084b318aa0d9442b84c310990d9622184650e96003c34d834506ca2a821ffc85505da008441881671aae131437288570e9e12b4221846485b3252c45387cd0c7a0cbc191802105b20ffc2d78e9d1b42059a16cc08f0f9a18f42c2801f07f213743bb82d889bb008426e8a64914f023c3e6846f1292254474e88a692a300847db494b8c7a1614047894a8f9b18f42c2808f0f9a252e1fd88528f9b023c029846f13d60ba41768c55090e16b42eb885a8c7b023c02987cd0c7a18bc42e44dd89ba213231ec05305d218f2453c46f004227ac42684dd02cd1f3617480530c7a1f323f2cd3d10d51ebe17587ae8f9b014c31787cd011e11bc4a487f10fca0ba444f47f188de22bc32c88b305d2023c4a488210fd2082c41681f3182a0ba40d181a112a1082e161854704151fa6410846f115e196445985cd04ea170c04789490532224c02982ed05d20084175881102ca058c0fb85bb090e385c6ad84ab097217a4425895304660a8c0b7818d0d8a1bcc6b18d9d036a25c408c85471e7e1fea3f2c21b0f911f363e687e48fcf16bc1c547e580a60bb417487e50b5a269c24347e580423a740b38d3d10dd1f36029862e8b0b161422087e88b0b023c3f0846f00360ca43f787cd0fda19643f487f10fd6134c2c247cd8fd2023c3f087ef19261f341fb87e5065e0c8c1758c8f04a6380c1d187e68fdf11bc1978323003e1fbc203865b0fda127451348478746220210cc8a9115a195445541f183e23e24618408f85ba0864047894b103a27f441588a704fa0b6c15981b5108d27f610c82dd041a1f124a5c2dd0432252a4d1c0210512370249ec0210b6624f24a0cf410175229e0d18f8090470ad46c742198432208c3d6c22305b9086602982dd05d2086411187ac90470c8c039821905b920162da80ba8da7108c6b2408f85d21b4c16e8323011e086403980530f5b177c3d6475185da229a369c7c5011f3d24029808f044615ca047c05305ba0ba440e85df011e1b4a2efcc5703922e6a20cc81d113214044554403883222620c7c891112a1954449405393fa014a0a1c4790a4503de3ec83a710ed014e07b818100a6100c0108b9e80a7268c0a181d301ee014c4a084fd02c2215423187510d9627fc41187b50bbe216c0c780410121177e19885df0646050c0b085230eee130440249ff80a613f44d1814302c22154231874b0ea60cc42ef83230a4603dc4a0854310ae1dd42978571100b268c0a1816110aa03dc02984fd08c6215c3a886cb03020ba474e885b09ca09e472780410621150e176854319d5177e4d18804828703dc0c080211aea03dc0c0846f06620c8c01081670286144c2ef894881d303a45f649fd92820b724f5c84d108613444a449a789a221ba3e7c8430f9d268e1748a29128230524a3c819128706ac4244843899a132c4a748279126195c44a47cf9286252235ac9a31125117e00f80b885b334cc05c429f874221f20a1c02108f2059a07bc7cf01ee16ac2e5833106460bb417482eb0652007c6898e9d1ad2093435a814281ef0b643e780f70806014c27e833106460bb417482eb104e0a7c26985490586149c2708e0102b6117c447841d11020e841f5887688bf226c451883b088609ac2d3845e853f11bc20182d9104e0a7c421880f09b621b2421c6591026136c438429f86620c8c293829f1151209e16c87cf08de143c4a387cf08060ba417585cd0bee247c6bf42d985b2100c400885909b62132402c51710b10fae2da83ea8f9f0b64201846f0f9e201240cc8b10cae22ba402c2d9080611bc4aa880d09ae200a07bc2d9080611bc00d832901ee200440289a7101a201c2ab8f3f010d201607b880d08de0b6407b88050042145c72248059002006c1948955101e196440388130b0b33f4043429f8cb619644598517115908ee23789a30cb6195c79f88b0834f11bc42e885b0caa217c79f8852832f252426d894e81ef100c4a0819708f2201419883230042074c03a8fe102d203dc14f41978806069c0cb81a908f20b644a0846f0042006c19487cf100a074c11d816914f635b42c28087122e10f440c8827036a210a44fc2cf182920160d4801b0652024404147cf88f20cc4191852309b613644a746518cb61f1a16cc2d9050a227a16cc02105b2203428b850f02c9178602d831085b3100c4a0846f102220342ab82d9101e195440988070572194420e88051b3e0a1c1d287ce85b3250414485e105b125ce146897293730e8442749a38cb6224234cc7db0cb61f4222fc45f0ea21a6412148c58742214244fc5e112820b7a39ac1c50e69178600d8329056a) (q (ReplayFast.packedGroup 6 0x25141b2886e809b0134459846f01861ad416488af04ea046444e894f0f5e22144a482e9074a0e84188830f0fba21ec02084c309b602c44a98955011e20f208cc46f0592030c4a780c308de0b244a482e90f29030e02680c310de134449240c3809a030c45540e9803e12744b680c91b55030e02680c309ae21ba061c04d0eee21bc69e802102cd02ee26b8fe2811f12bc0b788ba809b11bc05d804d011e030c413888f0c9a15f46d081968187023c05d804d023203a410283650a8621c43d7864d0afa17a43018b4d1b42200c43088670fa6218c420886904e205bc2d080c30b920d8c11982a31eb50816074846f05da251443b88990f5e15242d0886b1102228469e85c906c626942218e9d107208c44db86df0dca1a6c3a7860b08c103a623785ad169a03fc4a288770fb21ebc423408f8176013423780e9040a0464105808f128a0d94438408f86620ca43d786d31e7e023c2f48215042212ec07f854e842b0ca44928365098e3f5a108c52f10d6200c430886710c621042a085a106c608cc1e08868841734f4438808f0afa36844354205911e3efc0cbc205032e222407fc0ff12e5081644784d710c9065e227802115f5046617482eb0b5e03243f7838a81ff144c26540c985d20bac1fc87e681030bb443484c510050136237865b0fda251c064846f0592196c07f869908de0464164818b12920bb402685490586065c40f820500a6006c1948e3b010201b402485710122144c02a84e4832f11bc0c582c91292082c4aa81f70f8e084402e404d85922524194804c8233062c16489490652151c026c9710f8e01340da881e809b086c036804c81ff11bc32d80c9026a1fe2074c01b0652021a064c46f03161ad41648949058a08ec211829d0a8e254c4b88171058a108c237865b0da62124119823b0a8e26f414b829d13ee220c07480c908de196c34e887881d302bc05987db04e620ec06188bc817711bc32d80bb01d204dc3ed40e9820611bc05d86b5031612e432d80ad02661fe205dc103003e03a424e8e9d017503a6081801f144d02b6162898e811f0b147ea40758746218a029c07500a602b4081801f0176127405a40759d3a014e056846f032e01d4029808f02321ad400f8103065e03fc1748585189a264421188830722019a047c11900a611bc32d80750606023c17489490ea2254c07484ad113a1e544a740e9860625ba029c075003e02b4081832f032e03fc181808f00a611bc17682e910b620fc2e182330232252442e8c570ea2165c305895310a603a43f981a7058a0a5c211852f0a8e214432789710afa05c424388551376110c3b78c9b19621d541ca86c280eb023c237821510b6217c32a885d00ea0b64047821500ea216c237885f0caa217426e80ad0206007c7c6407588de023c10a885b10be195403a885c842b11bc18182e9042a175c62a421588de062c04784dd015a040c029801f042a18ba0cbc0ad0206023c029846f003e16ec26e85fd032e062a2fec46f011e16ec26e80ad0206014c00f885b10be195442e81978bfa065c4a044dd89ba214a2ddc08f08de0bb41758d5b0b76181435a88528c0b02b40818053003e065c40245bb815a040c25c8cf4860702b4081808f08de04642dd885b10ba195442f8853097233d40568103011e16ec237811910ba216c429865510be12e402982e91292315c41f80e90fe6069c14b854110a2215c17482e317da313400780ed06063fca074c83f05d203a22ddc0ad020611bc08c86b5031612e467a80ad020611bc08c86b5031612e4047894905d2161479f855f113d161617485850cb6212407487f88b0b0ba442580e90ff512e6197801f01fe1b4c07e418b9032196c32c88b2823312e403ac053032e02b4047846f003e040c19780ff0c120ba40c5883f18ae040c19182e9023201d40e6800f0b0a2ffc5f383450e2617022c2c2e905c603b46268c15068a13b470685c082330ba408c8bec897302b4081808f08de007c05d85b505b20fdc42984dd0b9a17dc14c8e1685b302b4081801f017609ae2da82e905d60e2a10ac3f7017611bc056808f10b6014c0c581978b6e36f20c5c103065e0c8c174801f01fe2fb444f8d91023304145cd40ad88de023c2c2863d05b21f3c056811903160fec26e85f70b9a223c14c8e17127a136c432418b804225240cb884302cd046605687cf05b2023c029846f05da0ba408c84870afa16cc4a48215107622bc40c826b136e1d4432686e512a620b4364818b12aa057440f81b51285062e0b882e903ea18140c587b300820c4a10ac05305d211bc3e7808f02320bb424385b312920b6432d87f11ae21f2208cc0ad0f9e18f42c2808f00a611bc010816702d2085408c82ed1aa60ba41fd8889111612b462a42158f9e18f42c2821507f6224210ac0ad0042059c3e78169011e014c2378119929208542b940ad8f9e0b6431e8585011e014c23782e90f9a252408c8955015a12e432d88190ea2254c280889b095e3152280c2ed05d231a225cc46f0f9e023c02985850c7a0b643e6811912920ba43f488010f9102b608c846f05b21f3c02985850c7a1f34047894905d2008405685bb02ca20043e482e908de161416c87cf011e014c31e87cd1292046405680210b76059440086508233014c174846f0f9e161431e82d90f9a315c0af815b0fe2196c44d8501103d) (ReplayFast.packedGroup 6 0x94e32c81f510e2134c41240d180ea21b443382eb00a2194c341866b1f8a2134438878303ea1d4c6cd88251b8a150c2058869073203446d6424784a621bc0288683109a07d40fb8825102e150c434816109622704419421980ea21b413c80210036007c10c825310de0144341866b109a21c4155824702320ade17482eb0b721172155c2a90bd60144329859705da0ba416886fd0df61e1c3a685d907c21854255886109fa353a129c05f053219dc2d9846f13ae21c432c87ad1099086603a886d10ce0864129829d10dd094e13c80510ca61a0c3358fc5109a21c43c682a90dfe0b4210cc07510da046643080ad87420e9c383407585d619f408c805110de324c68987d304a6380c03a405f8f8a086402f82ab0f71017e02f80ac85571f14174830f00360c447d08fb105550ace28784cd090d0ac611b85b70b250abe2fb85ab1cf10aae3e383bd0f750a7e0ef88731f620a7a151c599095a1762130c25504c20b5a02fc05f053b0ba417583ea846316d44eb421585da0bac4b384030b9e08542d98d5c842b0bb410a84a084330d943dc418b915a14cc450408f913612c444b405f811e062c00d893300b6017c02087c5053a08c433e821909ae0a0c6988595100e222441a816f095e2882118c2310f8d0a763e2818b003624cc02f87c3052f0ba4261830e84f70ba42b1830e846302b40c5801b1266016c7d8808f00be1f1417486830f2a0c3c25582310f6a023c3e482790316006c499805b0f8a1ef43e0827b0c6624e43d3427b8ca6165c2ec87850e9a19ac3e583e1074a1eec3d28d7301621ec2139c2e912c630ba136c80f095a2022125c2e905d616f41c5423b86620c8c29181610a5108c60c587aa843f01245c642198b5a006c02f805b09a234c210ac33100360ca400f821182f6186c2a5420f8b961734343420b818a2202102c8a9114212b444c418b83161f120f4c25304c606ca0efc8730faa0e9c448419190fa064443941d58cfe19b40d6c0d3034f1f540d3887c81a70cbc17583290732380c0698430834f0e94448419187461f520c5c18b1431063e29982b08317136c3dc404d809a014442e404f80a2013c459417f866631b207fc2b901fd05c627b8466817b02f420940a78b96029a0acc3411fc1053e1a5902c826300fc20d412b83d21052028c60900a103a6096812a818700fc64340bf8b960b02047c7c900a30144047888f029e088c056c0210036007c3df408f81860144047828702b202fc79e801b00420ba418784c302fe0c4402a843f05d63d5414c804f0f96173415c8423007209a2047c04f00a2023c0618131029d023e00d808f022e0ca402880c3017e03a4056808681d3087c174801b01d1023e05f80c300a20ba400d808f043e0b74074c2230bc1023e047804f0ffa049c21f408f8186023c028804f01d222c43ef87fd056e04c42f2812f083e0e94443414f85ba0142098c2230f9503a605f80c300a20ba400d821f05ba088c02d83130f52157c79f40c3817e0ba418880c30fb202fc02a87c48187030c02788ad0f5e053a062c3a50fb1030e04788a8817f21ac02887ad0f7102b66cf825105720642047c051009e0a24047836510e2367c11187b8811f01444358d3d13450146047804d10a610fc026885b10a602b4418826f0462013c42f841d084621443f980bf107e17bc02883a50fa102fe062804d10b6170c2378949009e217c17682eb0c06356c15f864d0a5e15044b88953055e05c4125875913d20e8442a85b9109d0146026804f10be216c429841d10a2108c02880af1371014602687f310b602b4418826f0b4601443f040ad809e013442f8e9d10b6214c06187e10316214405684230fe604c43e880b1137102b602682eb05da013c42f80e91ab620fc1198e9d10b6165c23788530186173411b8e170bd212e42e1894900a6063c3f981a7058a02b429785470a8204bc3e8897112a602fc13d82ab02e21b5c21e81df0f320f640f78619032f13f4024418f809a3a7442980c30fc20cbc19181310fa202c4203843c83170bac027804d10be3a7442980c30fc2107414b81ad0fe604c43e840e9809a3a7442980c3065e0c8c2de876281870134027885f0166213c42d87af1189013e026846f0c6a030c10c804f0caa216c237865501d20b72028c69300a103a611187c6809f11bc0618635031e013442e88af01d2062c43d804f019b0e9c3ee404f865e0ca402780cd087d062e061804d10ba11bc31a82190316088c3e4418b8c6a0a64026885d01d216f43f180ff86620cbc13082b303a903a6061846f0c6a086407480ff09b625ea07fc46f018618d44f740e9818611bc31a89ef1022030c457883d0b3a09bc026885d08de18d410c82e9095603a444e897b0986229418884430082393c36286c70ea61d0433a877508c220bc29784fd041e15ba074c0c308de18d410c84cd12f5030e04780c3111e03a443b8e9d031620f42d48731138a03fc437418b8186223c07488770b42023c39889c510d603fe69e84c7115617142f5883911322034450823104da110c07f8fb111020d8c34d86df048503fe1b9845e818703fc1ff808f0bce030a08cc86501d22182061c08f05121cc425584c109b221a44018e9d106609b40b7886501861b2c0c681ef051d030e3ad867502b22092047c04d10b20d94426404d88de013431a86570316))) (q (q (ReplayFast.packedGroup 6 0xc8c29482bf1f01010e02682e90086315a047c08f0102122403a810f057e144c4ae410f811e043c0ae8964809f0cc419185b50b72148a021c07505d2010c3ca80431152020440e816102ba259441c804d00a6194c6b9404383aa0ba403a8311049601740268053031e157403a805f00aa095c0408119034e13ac27e8043011e171c1748c4d151a003c2498205075a0c5c39487211b961d243868fa30a7202245cd86bd1606013a0d3c075057e088c02680530a6606b433581d7009a014c00d83290d12069c0ef80868233013408c805284af063c02680530aba0ba462c418f811e063a125c075057e017c010896a8447023c244804d00a60cc417483290446315462c855d0a96198c44742238c1202041d6800e83ab12240ea40ad809a014c17482eb0b6a02b41c540b78b0602da06dc04d06620ba41948f2715bd013e15485eb009a014c329863b009e1e843ed80db0d65081602682e91bd20d6c1a28c9e83ab0ac403a41ad902607d442f40818102023c0e180f70912063c0d684e101e2071c0d1805c835b02040e1807500420afc0b2408f891201d4102808f057e09b20c7c04d12dd03de026805306620c8c174852b0a4e247c2ac85630d9e25dc56b4081838601d4026805306620c8c04080f7010207540c081c300ea013402982e905d60aac30e89651ab211e40c6cad7096d03de13d8528810302040e18231115102060e181d503023e046ac823101ee05bc02680530ca609e40c686cb0f1a17642cd8597031e020443b80b1053a06b20c7c1c3009a0ba443d824b14f6177a0c6c1c30302063c118818d0bfe07bc49d882b10b20ad471241d583860754111823180ea0afc266818e844701d402f880d09aa26620eac1d5038601d4026805306620c8c174820b0a52203426a8ad515ae1b3a10bc04d00a60ba45478a930d9d082e03a804d04f6014a0eac1c300ea013402980f704f6043e026805306620c8c17483290a52043c793818b951e1b3a087c04d12e903de25581c300ea017c1748993031d013e2cb804e818b062c41540ad8c3e385a053c0c5115101360538323066202b4026852300ea1dcc48e40d184060aea066c3451e9901361748075009a0c3a027c2750bb21e6c6e2404d814e013c02685690ac60122056c247015a133403a40ad848e033405680a7009e013403a868f11520a8c3d7820a819b091c053804f009a02b43434051942e1c82027c0cd0446014403a804f05460752066c0a7009e01d4066801f01ee08c41918331014e033406885b90a46013c07b802102d2017c10b8f6081a3029c066804f0446014406886850b9a0cbc19182e905d60e2c20280af0532385c3218399034d03461118051009e03340538331065e0c8c17482eb0b9616bc33480d10716101408782991c52385a111c0a7009e224a0efc2eb08520e6207bc32f064602cc202824a809f033405382eb09ce01d415181df049603dc45787dd074a22143d78399086e013a07bc0cd09ce03dc45480cd00ea0bac0ef824b00a210dc1cc80f70546082a0efc0f71072029c06684e700ea03dc0ef88a900a2194c174830f095635ca0efc8ab01ef017c111828e819b095c07b80a7053e03340ef8050853f0a8c03a425784ae03da066c0cd115d095e15c82890cd20b6a0efc66f03bd05ce0b9854e842b017c19883230446085c29440ff803e389405c40f781fe029c027868100ea0a8c34180f711510336066887a81ff01d402f825703be029c027867f0512017c010801f0b1e02e42d8823b058203fc16b821d042e059205bc29f112102b62688074814f017c174801f00ea02b40538215016e11bc26e888f09ae02ec189877712f102de05380b7111d0b0617682e909a2121a159c3b3068e1cba05bc07505d202dc188408f811e12cc25788a2855716cc15940b780ea029c02f80550ce202da10ac299042a0b7413086cf0091085603a82e9055502de05681ac814f01d400f82a3053a02dc02f826b1886085403683fb022a0b0433b815b0b6e08dc19781610806029c3678631201e049c21d40a7814e026457f8aed0e2e2962160c26b00ea310c10a829d054602b402f801f08de02dc4618f4912990afe15f805e842b007c10a807505460a7405b42bf89b62662159c2ed05d20aca10acfbb0ce619dc135807505d208543b98310842b08dc19883230d9e149c23c815f042a2aaa135c24d07f601d4151801f04d602e2158c05f05d20c3c188805709c10aae0468310849b01d400f8231854602d2056c07505d202b4118825b049a362c1518faf0b060fdc0d342a380be095e1748252815b01d402f82e9015a094e02a8310815b17342fb80ad08bd091e492807482e311e40b842198b4626dc7958614831f14047c041198d060752068c25701fd02b617682eb056102062d989d680eb2194435807510060204129886d01a2194c34186770cd6213443788710bd6091c26780ad031e086441240d180ea200c129886d053211bc028886f01a2213432c887113ae16d408c42538cfa3efa056c0510ca6165c17682e905d61e7c3a680ad10c216e41c58d4f07b213f4309421980be0bac10c8dc4848f09d402886530ba6017c175886712d20a8c3c187531b3619d46e288250433102c1cc807b10c610443fa40d18cee017c11082dc80eb01d4436821903de091c068886f0cee11bc12982dd1099) (ReplayFast.packedGroup 6 0x369c01880271d421c8c3908d930e1a0bd4498830883a30d040e8808b00e62582066c4f305de0d14188809111ce10ec22083510c8a15642a584890812033212cc93f01c9095e2b188ec84a7110416e8a29139109361a88f271a3a0812125c4890199091e19b81cf1cfa120c1be8bf10a56188403a42438f2e08fe22787428037006c1dd40cf8036033a11dc01b1ca504a600d8128818f006c063423780363fba118c01b140d08ae00d8ed08447006c3d1421b8036405a10bc01b0bf5085600d8918841b006c29e420b803633c2102c01b0669080e00d8cfa8047006c01141f5861a06a4030847d05fe02c6058870883bf36941aa8e9f1a1a17041d8844f0c123d0c1968e3e83ab191421d41bb9bd21c8c0d7c6b91a3608aa0d6c33d188e39c20d3c0291f3e01720c8c37705e1063e2448e6682671de40998314831707740028ebc815b074c24180ac82fb006c01b8919130105e60e381ae82873484583413780360c0419b83550cba0bec23983f1065a1d72099c55f1a8a1e5c53d8779097a080c54f8132826b173c54f407386aa022c2af85e300e60c9c79340a789e615941aa89071e4e126c05341338abe08fc19f81131a8a1e5c3bc8385040611ec23584bd0a9a04cc36e84070bee198c31541338802272c65e8f310db904661c08074821f191448140ff922e22fa040c08106f103de0e681e701160d5411440db868a3ce4775877d17d622dc35284430b4a1c940b78da714fe09dc61240d394f60e1408983c30f2d034622182ad1ee503263be88b70e461c846d28d1b0e1a071c27685c11a1a3a7c7b98f01018b17b42cf8443070d02de79c8eeb0b4a06ea056cc9106e60d04219852b02060db2053c01b09e60d5419e832b1d2102061aa855709e61a9c0f381cf0346154411385f70cca35b203ac16502d605342de859280db006c6dd406582ea12fc6b3405f89ea3aa42c64053882e04d4099891a809f0224708404d8cae19644884043803605e40be80228043006c26482bd0c9d007e7918d670841006e00f8075009a014c198832305d20bac01080430cfa0c3c2688523009e102c1cc801b126e327200dc04f009a014c00f80430cfa0cc4333832900ea0ba418784c70a960b8c00d8391193e3254456840d1511013e0268053003e010c33e80750d020a8c3ec804f0192216409b87ea809f013c0268053003e010c33e807505461f641d18876809f0134029801f008619f41988667065201d4174830f098e152c191802109a2148c48e801b193a32cc65d8ca5069a10dc0368359195a2edc391872102161ae4386903b00c9006e0268053003e010c33e83310cce0ca403a82e900be0c3c263854b0bb6134401085cb065e0bac00d8419009e2644701825b04c6385c30380d1010d013e00f8043009a014c33e88808087007c03a824709ae223a010c01f00ea16ac010852d0db2007c03a804d00a619cc32f80d30b96017c17480ad04a60642010c01f0b5601d410b82c0803f01d4198832305d20084027801f0086148c25e830e8087007c010804d00a60bb42ac85630941007e027801f004201d40268053008609ec3474043804201d4026805304f6010c03a82a30fae228c00f804f009a014c34387af074a21fa027c043009e222c021804f11460084026805305d20a7448f88750d9e17441d0887e809f0084026805305d2173c0c5401f80420134029801f0cf6189404085cf009d02060268053003e199401086250cf619e402f8081041a031405b80db0d9d02060268053003e0084312867b04c2013e05b86ce803f0084026805306620c8c040866d0a52148c07b801f02ba259a00fc08106460cc4010804d00a619b4291823b014e0ae42e6821505da006c00f84a10c36190412c804e81ef0204191833100420134029866d0a4608ec05382b90b9a085417682e915aa03dc2508641009f385c0278e1301fd03de02188a3009a014c3298021010219b411d88371cf61e14370826f114a165c12140a7804213f40218075009a014c32982ed05d612ac23a84bd1ab6228c4528837108a17bc4cf408180ea0a8c010804d00a6020411d8563048d0206010804d00a60cc4191801f08be091c2b185230d0a0adc05a402180ea020414b804d05d2020402f80430042206c10d80a7184e30a41a288b706b62cdc390870d0612000404486bd1719029e0218081009a014c05386831115029e021808100ea0afc405885703ea20a4021885700ea0a8c3eb805f00f604d43fb402180ea0afc01081c304620592040c081001d023e3be90250d79020603a82e90622020402682e9189902061a2807500be015402183590e421c34053830480db022402f40438086043c036808100ea0134029865306620c8c174808f0232207c41080f70a52057c2cb84cd0ffe0c4c0b782791f8601045454119811e043c026805305d204642ac85670ac6144c65c82731946013419882e91bd21c8c35c8d1b02b208ac5da411980da08ec087c06d046e1224026805305d2010c04786cf15ae158c23c80f702b61382036c04300da09ac244804d00a6017c19882e906521894311820b016e1b3c4eb8f2715be1a3408780c4816f0ba405b410f841a0982036c24d02060204026805300be0ba4087806d0086023c08c85631946326c7d48bb48233010c047804d05d2315419183310285043e02180750662)) (q (ReplayFast.packedGroup 6 0x338c0fdc36107661c12057c34505ce293c0578b7106363c6a057c43b015d04060598051002204041948ce88203293c21d80af16f102ce0288011010e0b9c020877d0e4202cc08082c70e8a338a080c77d0e421c34008843b015e3f3c64140b38efa1c84386804101660b1c67440b3887602bc7e78ce6815f00240594051810e02bc08081fb064629143be805116dd07ee0fd826f18ad07ee6a68ec108f202243be87231c0e0b8c08682d882030b9c3be872103f604043a281d9196107ee17382ab0e8a32ca080c3450efa1c8c70382e71d8211e408182eb020237e4304815909d23c6a080c1d9021a3002057c0af03f63534080808916ed07ee1378cba82030d141738d4d1d8211e4044877d0e4604341758b32815f099c05740b7804e0d14352816f016d02be0ec8cb4810f021c05780110202048c0fd8c41149e2cea0fdcc79149e2d9c1b0818b8dea1c8c00582788247099c033410199be336c527826716d902be04384fd062e02bc03e82ab19520d7c39187290e421d24386810116a2022401b8e5504022622080cc2b068a0b9c78081dd1d3e103449640af995e2914024877d16da07bc391872103161c92043c08719ba0d046a6808916d207643148caa810f021c03e8009020202bc527843b01662daa057c34505ce02bc6a6808909de1aa4550410180fa0024080843b01e202ce76081d308fa0cec7208df3132e0e04059816b09b6149c2928c5d09ee23dc130868c8203076462840af84d632b2043cce119b63534760808916da07646578e7d08763f2406f8391015e24aa009c087174a048c080808705da2ea400986e309fa0cac58b4013868a22dc24886e300ba13ac6f487290e9228946e587231a36369420581dd038e24547bc80130b8224b40fd859f076e0ed437b8dc485db13f417682ab17350bb65dc877d00921dcc39187210e4a07bc592818b9b261c346d380448247040427e808717a22f4c15586e31762048c1958b1c82471b8c0c58b908203021c5d0812305da04045d2407586d201d2080c10117c22c8c03e832b806e07d2080c353068a1d9473e8b2506e601f41ac80910e46381c7e5810116290bb6091808717420d4c004877d0e46381c174807d068a1df4390870d1e020e343918e0701e201040488e7d06e63f2c1a98b7d024e0f4435f42e994ce2f8473e837307020e247e58eb717120f447544123810e2e6c0438ba105d201f43be872305d2346c1a282e700ba13bc0ee8eed0d4600145be812303810ba63be87210e1a1c8c7038353068a09661bb8eed1f9600045c48307024e0f4412c412989de1a8a043c08702520cec176832b05d20d14173807d011a13b43be87231fce1a8c599432b85da04a419d8087065601f40468b6c865713f40248c50862f337c1558caa85db04a4043831705d90c760248fe717cd0c5e19d831705d313f402482e8862f1df43928da70e421c343918d9303de01f40228c5885db0cec1a281d918e60d6465780050e4601f468d8273185504a6043812918f204a47f3834505ce322c75d8bf682530d14094847d149e39041b983590e46381c1768b431f960c0e7f38b2885db0d141ac87231a36381c1b98c73000a0bb47e58dc71fce01741398bfa85db371c63e827300b904a627e812918a213f409482e9868a0b9c7f3834318b104a60248a311a71021e1a9834505d2021c18e8317002204a41948b7518920d6417b86ed0e521cac08181c31b9638c40fc412985d2021c18e831700820c5473f80f0810f0ba41a98345010e04a41a0833b06060d645ab872b011236dc6fa80371c62301408b8e55020e3b92094c353068a0bb423e8a4f1be639041b9832b16d60d643918e071f9604a4598432b86e60d4c00481d31d82040c5a187370c1205647348fd909ee158c26d844102d6376c0bf85bd0efd0bb617680f0810f021c1a0833b18ad021e19580f108fa39041b981d31d82040c1b080df06a60d1439087250e561c346d387331c623c045fe804b075e04ec1c684890302174c08b8e2f09c2021c2b1844108590cae06f80f100820c440e984790efa1c84392870d1b4e2ff402584890302138c272816b0ac63a72194cd4d1cfe022418a4323996e290c5aa431d86820cec65b431786a632e4655877d0e460fd41dc812918050c0e1a0833b19590bb66a6808916790bae7038ec102061a8c1dc84e907ce18240ac42e9948a0ba40ec877d16d21c8c1bb8e071f963f9c59742e9948a0d4c0ec877d04de1c8c1a084791c0e0b8c09482d884d709ac02442e39d82040c18e84e902b218241f384ef16d90b661a282e716521a8c5a142d183de0112160c2231645062e1a283590e46346c0c58c72857f3eb429a42bd867a2f640a78b890d76239450f42bb97be1d945dc41df85562f82077c1df06b503b607780ed027d077e0ef8722856f06c402442b589e63a02158c43f05523d244bf89c900aa014a155c07d009109be3b9826f00910a8e1518778855328a402e42a39d5a0c5214fc07f11810a7622a8b1e852f36dc616428f98020d4c0fcc089006e38dc6fa81d7022e07e449a813a84f70b9c1a2835d08aa1c8a119c5c70b920c120dfc233037d09e668d827284ef0d447948dda84eb32444cb8d8084e7077475e425b8622096a137c07d16f109b627886ee808b00c4013804517fa011c20782f484d701f4670425b8e4a) (ReplayFast.packedGroup 6 0x1c8c703834506aa0ddc7768fcb00022e141838eb3071a2f54064c0e507a2049c76d405388820b7415488da80630d141ac8031011a13f401cc049173500c60468039033a00c201cc773176d00c6018843b0e421c341a28009007200040298489060a03641c88bb280a704ac1aa81a90aae026427984e309c2153c2ba86e70a6236a40d589811386148c02a8325201e354402986cd125d00e60d4812b06aa155c04c84f3068a00241838309071a1224270854f0aea1b9c29881ab1302270c734852300720c94134900f0bba0ac2018c7210e1a0d1401880011dda2e6a018c1a902560d442ab809909e60d14004830706120e3424484e10a9e15d415780e90c8a148c2208690802b048c00980450a5e0d14173801516420d543be87230e421c34780838d00622ed41338bdd01922e540f384ed1d3e3c6435183b117aa2e140938edb14250326068877c80631df43928da70e421c343918d93006213f40574015868a0d6400980450246032406687210e1a1c8c1a282e706aa039c0f3801509122ff42768e9f1e321a8c1d88b1f162a049c5098cf3005624fc18540158346157c0f7847d1bb2138c193801481cf004c0228123019203340488b170026011409187210e1a2ff43928da7068a3c0407384890b9211f43958e310e661c8c17380d114723c8420580df0726012c0c0816f09c2174c1d784ed1d3e0f743518e1502760a9c138812081a314bc06840e788fa0bbc297855d0882239c47d84d709b6110c48088c90b320ab43ba40cd8e4a369c390870d0e460d1417380cd0abe079c07384ed0d463c6458a8b1f024e284c67981ab0056092c2a640e783ce157c27e8d930a5e0d141738bfd015e12246ec854d09da13ec3518f1916fe2ecc509864b0535033627e852f00922e340688b1881931c9439987210e1a048c00980450a5e03342af81a301022c8c5fe803109122edc6ec847d019103363958e310e4a369c390870d0e46381c0918013008a0d140048091019a11f40c68b2314be2e5c7808bfd071a122406f8fcf00962f5c0c08a3701ce157432284e10a9a17742f840e797c611047b6850701cd06361aa84f30aae39f43b08ea906e618242fc40cd802601140668049176d03360098045024606340668b18831b004c2ab8045033a02441aa87210e1a2ff424485750622239c26f86671429048e00980451741032627083270ba6390406f8746810f39f47548e1b0ec101160048045011a00441a281df06260d64390870d00a307341aa8dc718de1e440f3808b064e00ac46888cd11ce0c240da848911ae153c2aa85610da50116022805101920d1417383590e46021c74f812300b9021e1a283590e4614bc173808709da1a8c78c818d17d23f9c622418d81a22d1a043c34506b21c8c29782e709da3c640c680d1010d06361a283590e46381c23e8c9106e63f2c1818066819301141a283590e46014417380c909da3a7c3518f19148a048c14b8be682471c8c6d285c1038e0f7c06ac72b1c621ca46e5835503f1032602280510a5e0b9c1a284ed1e360d6439186a309fa012406480d1063a30b2068c2e7068a1c8c74f84ed1b4a34342e081c70c220f6c05b40c996a63f9c59540b78e421c343918d931a362ff47ba80d0808b0144022833b068a0b9c00480b716160d546e38c4106b61c8c6d28e9f1a1a0ec4227820509f213ec13a40b788fa00242768aa519220e044cb835506760d141738e27040a0ec45504045808a32ac52281d916d101160288009008a06a40048a45159e0d5409580891d8a2602023c10d013a06f43bd80d5052200ec7848145004501160ef852f068a0b9c0cb8acd15922d440648c2a80631df43928da70e421c343918d93006201140138f7517fa0bd4023837b0b0d01460048051068a02dc09180f082fb022476286ed0de205f2091c33b04623b0473e83b10206032a05bc00900a2048c05b8041148a0c8a05bc52f068a002418983590e461c843928d930e1a369c05b81d1196e02bc5ba40b7868a0d643918e0701e20d0427982311a9a074c76083b102060f9c30481590a523ccc1a2835904621c84386852f00121eb45a382a913922ff421e80b7019e0f340c641df839a01ca028c05103be02245278d4d19b9077e028812314963372091cf7d01e10146091834103a61bb40284123995a33745868123146207342f140519efa01445b44123809232b2043ca3d00b901460ec8caa8027004c028808702460d141738ba909d63c6c0334123810e004c028812305de077c10081fb17aa2f5c3b28b1e84032f8415d8b2483bf048c0098051068a00c43be87210e4a1c343998f0117fa12240ef807d09223acc1004267833a1c42100c04101221724177800917aa2f5c52a8a5108fa39f41b98381071210ec75b88ff11f6037c1c7844d0ac6118c1d7859317b61d2c2ea85e90d35077e7598bd88247021c0098051024607ec0334123868a2f645dc877d0e421c34080cb031dd902ce0ef8bb6810f004c5d08051810e01440598de90e42019c1d984b50de902ce04380510166048c13d8ce5149e2dca059c2e7016608046f481010e4108061a282e704020ecc74f8fa6840332d45228b7281670b9c3be8721016604063a2806681671df43928da70e421c343918d9309fa0d1417380af08aa32d2057c2d1009101460438051002202cc08080af0652)))) (q (q (ReplayFast.packedGroup 6 0xc088806d011a025a052c33701b9025e01a801300062edc0ec82c080db01740208013048600d40784041806a000c01c40358026088c0198067068a0d6c390871b029e000c5be4033867a0f2c118401380062e8400984ab00060d1417383590e461c84392870d1b4e1ccc01980411bae3dc418a8035008a39fc06f8be1009612bc2588191075d00d6009834506b21c843868f710956010418a869f006a025c21d88e713c215840364097891204c40f38355002612ac00480d1012e086c22088e700da25f413b832709f20a8417d406d8442260c25784b113be16444f1403580260d141ac87210e1a3dc42558041062a1c946d380030122044c21d8a3701be012c45a84b1014900ce009834506b21c8438687290e9212ac00182e70066027401a856d01c201b45cc8b971d7214dc3b88f2103ae04245bd406d802600d403640e1862a032604888ec80db0d141ac87290e921c8c68d800305ce40dc5928be1006e13b40e386e90d462f640368b88806b000c009834506b21c8438680c901c20d141ac87210e1a08cc39287330e361ca43a48dcb0e46000c173818d206e29845ec83b31756040437a83911e32047c08e8bb9006a36140c386b31cfa1e841b986390bae0ea2064c34506b21c84386872300060d4c0728b991d720e341fa80c907722dea072c4fd06a60d141ac87210e1a1ca43a487231c0e0024001903705d209645dc40e197323c8475c409d80fa05e2019c013068a0d64391800305ce02740708033011a0a74591403386aa03940194113862a024447340e5868a0d6439182e71d3e0ecc03340338a5e0d141ac87210e1a08cc38d87291b961c8c255800305ce2f5c52d8113172e0ecc5d58391031a00d401986eb023e0c146c284e9030e1acc24486350f42152c31c86530ae5038600182a5013a000c58b834500060b9c02e803701e20d643918d1b1d3e071c1dc8b7d00db039429d806c813b0d54009834506b21c8c70384ab0012000c27e84f301c207ec7548e7d006e0dcc7e58b7d013a0f544c68a41054103861a283590e421c3400180e1011a241c58c8489202a3bb2070c0031736004c255830f000603840da8101172506d621d84ab061e27842ac825281c3004c1a283590e46364c0da83550e421c3411987250e661ca46e58e0700060b9c11a83731f960bcc178800108a60c1c184838d091e12b425780c914662dec1c9838f075e063436180e1059508d61bb89d913b6156422040978c92025a10dc003173506fe11a81be836b116c1bd82f0830f061c16681b484030cf42ac82b483f70c5473f8b2283f30df473e41f58132248a058c4f70161077e27a844c83a313bc80d41bd8ac639a20dbc0430c3506d60db81fe831b0edc13641899e7a34f47f2890082f30234592416f8efa1c8438687290e920d1424684eb1b863ae429a840d096904de085873682570d14173825e824707247d241139d662f5a06ec355026e034c18a40d7876626741af40d3860211b423e86611c8102de19f8ec11cfa120c0e980bd07f20ff472b85cb0b9a098429284f30d123ba42b8409393e20aa416e85711399014627983f30461011e23f8d0c802b0c4c46340038006044c19f8d9100ba000c0288041132a000c53d81c3008e0144069877d008207bc3918da5068a0b9c2768d0d1d3e17042cf83b101260dcc00a852f147e02da028c05100060d14069835b1c6a035a031c0631a89035e3918da50006343422787971679034e02380f080c71de402a80d280a3011c15b8002808f28d4001c1230256000c0468011068a0c4c1ac87210e1a01f40288c588007048c0018063008e0cec19480d700ba03c43be817901aa31f206bc05d0246011c19d82fd089e000c03183290e8628fc5b54095a05e0bf2023c12b18a2000e02e81230256018c001832906761df43958e31008e022422280d5020615b406b8e10808f0ca419d82fd089e1d0c078400380ba0d14173877d0e461ca43958dcb1c62000c04a821b18ae2a4c74f83b11a36369427681c71d3e170478d86a3008e0f7c1474095800603c43be87231a360d141738b3d0e3e001427681c71d3e3c2435183b1052206f45f640039d82353408680891d82040c3be87251b4e1c8438687230d6e381c1a28b3d15222fb40c4871f1e022ff41dc8fcb0096000c247848b07ce16841b1809501ba0a4c73640d7806e02241a98ec31f0638dc08b8e3b0276035c228406380c6004a095ca450255035617b86ed0206070c06a412b80c60d14009816f025616fc5a1412b82de018c009812b17d62daa0b7c16f00c6004c095812305de0c4c1a283590e46364c0c681b4832336940c841b580c6004c1a283590e421c3434f805104dd065e45c8714832313b42818e9e831b11640c8416f809204ae095816e821f0d44087416f80c6004c5f58b428257018c009834506b21a7c760810d0e3a2ca2091c0630956004a080c35f0e421c341a2810082430d1412d40e98c1e3552073cda50a12394447c40d988fa11b413a40b1879e0812018c01300620244188825705ba0aa446c404583b22ee2018cee9036228d43be801580ba012407887251b4e1c8c68d8b3d0e7a3162009c013008a0054058803081a3158467c40b1974a023405840cd8eca07d2058c47d03520c3417f803700c21d940584031802a048c009804500622ed43be87210e1a) (q (ReplayFast.packedGroup 6 0x4864e481f3137d0136471804d11c2237a08fc2c50041047647888ef0caa23ca08dc73b084a280432b89d2822707a40d98cf702e504460f38226807300e423741099c623722080c6d11f0a383a076c0ed06bd03ce0868fc681df18dc0778107170103be625863681db1c8c7038a9881cb13cc2a780eb0896191c11d8cf681b700ec050802281a71484053c2171ad90206053808081a308c479a8050818b0cf411883c90402156423884810f11030e067824c80d30ce42798e5f00d2149a02ac4f306aa3c9c19c8e7f09060c54291875f00a902ee0858fa50d5e1ab46e586c1059e382a022c3550a8e011404140b38a8e109c4e740a99cb639f204ec0130991026e2ac85131c45025e19d835502f9024e0a680c3131a059c11b80a90156065a00dc39d06aa3c9c061809302aa091400d82370152027c04d80ab032e164c2f8849f1a11024e0b3808f089626ca047c16708960f92034c52b0ab2085c31640538002003a022c3550a8e00841628dfe806708c4067870a802709746b386e68007157c1aa80028003004c079800080070cdc14c81a308fa0264069400180060004019899480071df4391800300662d0c35c8123002500d61808299090626840fc81cf034615941a78e588007000c0198b49039e000419c8e7d09060a6401a81a30aca07d472c4035800200cc17e40039ed200040198013000624844ca8d268063071402e4003800200cc0098003068a024401880691a4e0a8c0784031801203c40e184831cfa0ce41b98e8d07020bf4029856308d214945158609026d000600080f3002500060198b3d0002004c47a80f0800300040198035006201f45a54031835a004a000c01301e601140198b5100022d5c009834503310006019804516a200c40198013068a01f46a5835916b20004390818f120d011601881ef002600a447a80db008a2d0c019c08d00ba024c255803309da004c0e5834505ce1da43be808f1fe601b400087230e42171c6d28d1b0e1a34342e081bf1ee603141834093812602740198345012e31e4057cfe90f2d02760098033039627b462a809789da004c0e5834505ce1df43a186bd011e3fcc39187290e42110c22b84af000a00042e38da51a36372c38681ff1e1217040df8307059e17d41b3861681270d140098abf0065023e0098345011d00ce046803300260d1402e806d838a244a022c717002500ce0468009006603c4746805d00260d1402281c50e1e042c63e404580260d142798e7f06721d9473e848306aa0e24022821700aa18b42ac8f26808b08c427985231e5a011405d844105ba28a4085846f1e1631e202ace7d071200dc1aa84f30672120c10b862d054215641ce814d131a1e3c10a80ab02cd011629581c30e1d010621c8188807317cc4ac4033806200d4019877d0e461c8435c870d1862004c001834503e214343878001020a3acc6028fdd196500ce01a80310012004c0198c3315060cf4118822307920f1c1e58c2d096e2f9c1af8201020a046c39582a906e900ce009834518b200cc5f681c5020a1c3a018c0350062017201ac1a7002500c63be87230d7231444af8013806a00c41bf8012806b00c40098ee9008200e42758003006a13f40188013068a15b46f487290e421d243868045172a12340b78eb90a6a2e4c1c68635078a0d4c21584370eda11bc2eb84470f2d011602080391bd21c8c6d28013143a00c2020c003006a2e6401880130f2e08fc01cc031006a004c0048003007201f40468a6717c226840d182468073004c0018345007201041b087290e923ba481c8b9680833a340094039802600d40018e8d17c100c601c8035000600c427e804117722ecc03e835f0316087a020c4fd006a000c1a282ab00922f6404e835f0b7e02ba018c003173600d40018039008a00d400180b300da12ac018804100260cf4001805502e2025c5be812b00cd01563be87210e1a1c8c6c9843f05520b744e888db1392015426b892713a60e941d38f6500020bca036c00300821df4390870d0e521d245d283451d7240dc79040418efa1c8438d80350026000c1a28bd90dea0af40008a3a8073010427e80350006011401c4041808200d40018045002600d400180b309560d141ad87230e521cac6e587491c623f740188ba900ba06a468d8013078a0cf41a9820509d212ac001819d068a07741fa853916fa18d403684370ac61a846fd406d88de0aa463f81c302ca051407681c0808300d40098003008213f4049806d086e0c3c2b58093008a087c0248bbb0bae0b3c4f987311399024e5ef82ab176901b6020800300260f1401a877d0e521c843a4870d09fa0d141a9806d177216fc04e804880db123427582bf1d7101060208003174901061878003002600d41a280b3008a1df4394874900da01047758373012501b600180350002370c5d4404580fa011404e4041977240dc5c640358026010477480030012004c01a806d0082034419b834505ce2964072808d01b903960048a5901de2e52068c33714be2f741aa80d2815f1c8c39087251b261c346d380ae812f316c7ae8efa808301040468003068a0d6c04b855f162e04845cd409780da000c5da81d9164101b6036808d012e03444ca801281a302342558035000604440018345176e2f5c591869f06bd025e036808d0026002400180971482029204bc06d0956) (ReplayFast.packedGroup 6 0x1104187809b0236062202cc0130446008c22080371fea02842ad84f3006605641a88053067214646ee830f023601640b5806100f60a0407f40c5931a0a82055c0ab1e89028627980330046004c1a88f270a4a00dc7fa821509e600cc291802306720c3c05040bb978630ec05d8cc6814313cc291833900a6046c01fcf2318c500ce011801300a6023401f85110a2600cc37685cb0b9a2a1457c8735149100fe00982230902120c2388053007e026c69784410f0100fe27983410185008e18a80130446014c2798e7f0046056401f855b0136024446c82cf01a101ee6b08547130a2f0c66a8735187500fe279802302b214940e780c8804739fc0098053089e008c288803314462b0c57180271bd5008e2408471002613cc06183410a3e0324483806502210086474816b119a1ddc0fb88ef096630ea009c4f300421564011852306720c3c03d802109e6156400980230a460c844118f27007e00ec0e78e251c26266a03dc0210ab213cc011852306720c3c01f80210046004c2ac84f3073a00dc29183211e4e08540108559004608040a2803f006e0184009807b02aa08da03dc03f006e01847d580210ab213cc011852306423c9c1ce81670296040201dc1a500760852011c03f002600842ac84f308e212040ab851f06aa00dc062823100463c9c48186011d2a0dbc1eb403f8026074c0e180210ab2014c279803f02ba01ea01fc01303a6070c010855900a613cc01f807b8a460ce4095403f807e004c010855900a613cc22784710906120428f831306aa03141188f27120605f43008e9507ae0dbc33484210086007a01fc013039e074c010855909e600fc291833900ef0c4c06440719786331c7fb8c9a807f0d5424183130026147c0ab844f00421564107805309e6240c32084b704620dbc03b817d00e2199c01f801e80ef00842ac820f09e6240c32084b7002605840ab836b06de01c401e803f024602e2009c0210ab213cc4c385251e6640346468341009a3c9c0098641096e01dc05080db018e0b5c128827d1ace3ecc0b1854f00320e7c0a6807b201e1dea063c0210ab2149479984f3191a3c9c009804d0c8212dc05080c701b706940a980db2065031e3c7830f014200842ac8525130e00dc0308145090234c2051c11f135d028627980210ab21e3c18980771e660d040644077804215642798c8d1e4e1494799804d0c8212dc0098341201a261c0d580a102220b540f3890705a622fc6b3807704c604bc05181b68143054c732815f04760284063900f0169011603289068043008451a8021008a053c3cb8045038605020a7c33d04620f2423884810a261e220a0c0530255046e3bb830f1a8234cc4cd404580420cf40bc805309e614ac22784710906120411886dd14922b0c4848a8480430084521802102f213cc0b98037087a0b740a083391cfa148c0228fe3023611ba0a0c053189a003c5ce8a9718bd047e02e81c5173903ee1878f2500c209f471040d1986a2e3c61b8a97184d026e6618ccd17922a5c650404d89e60c842888902804305e427984fd0a5e013419e89a10626034404d85230a56047c07d85410a8e151447488f10042167c0ad816c80430c4c47488d30b4e0084127816c81f7047c029804d13420c4c068833d09e6026c29581c301f6047408f804d0eee1cc44d08313029d047e026817913420c4c068809081f7330c5e48ca1141e334a068c33d00a63b040e9823101a20fb42e585cd03122be204dc04d134205e4029848108e2113c19e82310dba29245118ac3094e2a12026c315013601340bc80530316047c0b78d65057205042c4818d042627d407d8c62831b14942a388d1136a23320c5c09b023e23c447788d90cb611ba0c3c6f106aa14942a380831316360c717416f823e026c08e846e8257003c5ce8067141e313204dc3150eee13cc026815902f2014c08f816f0256070c1aa86f11b723b6404181d7013505be08f8e7f009a05e427e852f02de0a2428585950afe35244fa86d5094a05b6474801511a205b40ed88ea82df047c3bb814f89fa23c446988f311b217ac32b821882571ddc0b7816b0afa093c327411f89e605e402681590121026e6318b9d00ba34b459f408583d6024a026c053089e120c189809b030e01341a0843d010a08c42518188810b013421e834103a638240298179089e120c0c3809b062606242a3814e809b014c2278483030e026c189812b0a22062c026811d09460832026c18b0256144402685450a8e047c042404d8316014c2278483030e026c026418b82f202420c4c9e713ca19544f1418799862d94650823d19a504ae0298179089e120c0be809b062613cc1aa80131206008428f812b0226007c04886f082fb32fc5af8ccf047a326a095c179012204aa04dc483062612040bc850b051a05f421e809b130627240fb805c82fb13cc0b9834103a614a20b9c483089e014c0b94179811a073c2ad8c8d09e6149448180130c9e162c79d833d1d960c4c21c8d2f1a760e644ec89e3074227720b9c00f173a019c62680291cc505c63bb8d4102d505be3bb8d9902d504862a38120829f017409089a8829b0b5c7098e86828b1a3c0ea86868227093c142811282570174095828d11ba233c0fb88ca826f23744858659121d04ae237890d1216196c46e40a78a2e1454053816a82471a2c34786471c71))) (q (q (ReplayFast.packedGroup 6 0x11440bb820280bf000461b40598766011a02bc001177d0156819805a80a7047c6d8405181e2072c5ce404987720ecc605400d8002332a003c0070019010602e800f00920104027c001189901160008c9680870004664404181e2010402180630086013c020c00f00ce0104021800f00ce011423e8c9106e6000421d888d13f2317c07684ff1e3901160078067008a010a026c0071e39011e0658c90808b0d1c1ae87231b4a011a021c00f00ce010c1a380af06be1c8c0008347177e0ecc74f843b1119010e007806703960d1c55e800118be072c27685531eed01061a380ae807f0e1419b89fa807701fc709403983961262019c001171d008e0008b388043000461340158e7e0c643b3401380a60f4c009855709e60d54793846d1d32021c0408f7d023e005200fca4f019900766978170803711c40ef4015973a31347fb8c5e8027014c1e98013002a18942ac805500a60f4c01080150ab213cc1aa8f27003a006c1ce8045003e047c187803b135d008600a855900a60f4c009862500aa13cc00f80150ab2007402280768037007402983d30026005431285590042015400a855909e6014c1e98013008a007c08f861d0c46189403883e50896006c0b24021803a014c1e98013002a156427985cb0cbe0d541ce817b0a96024c252401d80a60f4c00980150c3a18942ac860909e6043c0108ec10206007403280331a9a156427983550a9e008c03c820a803b008427980150ab2043c02983d30026146c28e8483089e187431283550dda240c189817d055e0072019cae315d6035c573402189060c3c02983d3002600542ac801f0a3a028a00fc1cf00a60f4c00980150ab213cc00f8665004239dc2a580eb0896081c0b24021802a007c02983d3002619942ac84f306aa240a00fc1cf00a60f4c00a855909e600cc73b8f27073a079c088819f01ca22fa00ec8fd003e108425b809f0085005602983d30026005416e835509e6156c0e781e710463c9c69282290aa20874700816b09e611c4240850f0a36030a00ac0150072074c010822300a60f4c009834106a202c46b68169029600740b58e711cb61bb414580b8802b008402983d30026005419c80cf044602a200ac021044600841a8803900a60f4c00984f3007e005401b804101363fd4026805100be14540678231079a015c51b80692065015e0ca81a507a6015c034805900c101a65618ae315ce2a5c524406181fe164c6b0844c80bf00dc7fa804106a213cc7939033146e015c0378d530afe1624316405186a2029c1f2808f0896034c0b2404d98762f0c0e280ba802b00fc01083510072014c1e9801309e60c4c020804d0192145c28a80b1040a0f3400a81e9049e014402c85930122113424f8d6104fe262c04140598a2e15fc262811f135626c425689ac80a3095413281b2809b32fc5af8c3b1f362f0a020c7771abe16ac0b5862d0a42033a01fc02106a213cc2ad8f27039e014c1e981e7120e04440ba8449033e03fa010c03f004235340208e7f00ae292a020c02103a629ec01c80211d82040c1a08e7100a60f4c009803f1abe182421e8041009a0c4c1278e0100b101360108d4d007e015c02983d300261824760810309e600e40228041068239c4030843d03a6357c0348121135101066618cd301ae3332010c05307a6004c01083391cfa01041f782308083008473f8e7d00a60f4c009803f1abe010428b8e5b0bee0b1c2378057026d0106010803f09e61e3c73f8e7d058e015c7e48040804300e40268053067a39c4010404d887a017c01f805307a6004c028846f009a014c1e980131abe15ec034c05700b1017e02983d300260144237803f1abe093c7008439062601664f189c90cb2279a028c03f03420c4c2ad843913c100fe01c80510f2e0ca402983d30026016428b8051007205ac3bb803f00d2047c23785450872189a028c03900a60f4c00980590a2e145402f8ec106aa01440534061986a30e406b8c3680bf014c01f8021823e04aa00ac3130122005401088d880b300fc01c805307a6004c279804506aa3c9c026817b01d6152c04284a4809b380416282c30ed501161a08a2c807f00e402983d3002613cc2ad81cf044e39dc74d8e2f03ca3804108403980a60f4c00984f308e21204287851b0186014c1e980130a36143c2798355046202744814033808a014c1e980130a1e14740884023813e12da009c4f300260d4401180330ab219147938823120605ec2a58525094a23040494033804600e4011803300b20b72019c3390066008c009804d0a3e17343258649096e036c01f82df050e03ea01fc08d0067008c01980399e760b72019c3151cfe008c398805306820cf401c80590066146404d8091030e0472019c039062a008c398801306a2014c019803e80b3156c0e7852480730d0428880e10026008c026864b120e359c12882da806713cc08981cf040e064c75285248047004c1a884f300461564322868b0d0e240c0bd854b086e0a0c79684a50afe017c6988d351e8d008e00984f3004600cc0ac80a10446110402c8d4100c208ac11880b3022a1b3401c4061804601640ca81a50026088c22080371fea0284279803302b20d4402983391bba01842a380fe80b3004c1118023088200dc05084f30066056402980590456033c11880b3022a1b340308e7d0156031438c8af880c3) (ReplayFast.packedGroup 6 0x28345d6401d86e2125a00ac015008a000400a8011169e39fc18a80110006004c00a8b6320162d3c00e8ec1144602f45ad8de90e521d240e886350e46381c081848300b22d7473e837303a6011c1f483b90c122cb40de844108690076009801516c60044805800300da2c6a00ac0f100320054008800303de02dc00dc011009d005600980110002002400a801b193e39fc18a8ec11cfe39f424181d30026000457b83411dcd006e00a80110036000462f8ec10206074c1a48001009e39f41b980f901e6012200dc01b002200041638c4c803700540088001001211e400d8c971cfa000457381d306820d4c0588f510302046200dc0150022002423c8ec10206074c1a48341002600041a980b106b21c8c7038c4d052a39f4056837306660fa430481bd1cd2110426d817f1bb601d200ac01b002a004400180130db600040dd8bbf178213bc0174015802a006e00980178002319a00ac0150022000c00483491cfa0ce400081bb14920d84394874920320d4c24480b100360a8200ac011000600045d68013193e0d244ab81b8802300443c980168023004c00a8b4b003a28d4008401d802a2d0c008801506c21c8c00e842f165100761a482e502510046009801500222c9400b81c5002600540088e3d1649004600a8b17002e07bc0084015803228d400a4019800e01e200ac0190002004c633834100020d246f487270e46113c76081d30206317c00a80f317dd00561728014803300040038bbf00260e0c5e340079f36001a00bc001000e2cfa008c349006236ca003c05d000e06c40038003004e0a640088013067a005c00086db06b21c8c35c8d9305e60dcc03c8f5913f62fba00bc01700023f746f38f5917dd005e000833d06a60f1410284f50026009c1778a49178e005c1898bc3094237a463a8725089e073c6d39011039e082409883532026007448b81e31309005e0008013178e0d2419e8353078a081427a802705de159418880df06b21c8c3928d931b4e0bd4025844f0302138c49484950951004600180f100022932003c0070022022c4ea40078002004400182e50532008400b8019000e073403982b3199d006600b879100020b94662801909da0494604902906bd005e637803d002e1e4408b8001011604b400c800718c61bc40f3855f026a09a40cd822d05a609f41648f57016a02e40818373021204fa00ccc6f007a006404581e70f222b9c0e680f71cca15840b18ed7044900860018011004a0084172831f021a00046628023181100960088003004a00860138021063d0096008800301160a640e6800115ce332c01383491bd21c9c392844f1b4e404c808869480470efc5448c7c8043040c31b40159c0e0ee47f586a28023000c0088015152e23d40098042802b000c008801500ae00040098bc1068e0ecc1af872300d62f1200ac0570002009c07740118006004400a802705c100560008c5e8023000c013805707060044013802d0c6d00465808eec800f36d469440038006008c00380030041001e001829900220cec00a800700022a1406e40158022000c0038001016e30fc0fe8c3c800f000c003805e8023000c008801300022e3c0268c3c8023000c0008b8f187e00941a48052800700440328011000e0a6401580030266000451180bd16c607f45b04003800e004401580150006256a00ac007002200ac00a807d0dc600d45b0404580022d82015c00116b50046003802b002206c4022402b805601c4000802500de004c0038c97193a1a5c0f3800100d204147ee8bfe805701bc0388013000e0a6401580f080d30094034402b83ce0004015807704720d1c01f8cc480ef265403f402b804a01dc09383d119e6005c01580fd0272040c7784077800201fc19b80cf010201dc081810514ea1de41c287971d9201ec18a4077822e01da040c3c506aa377c052407f800200940a8806980d21e7203dc09f138d01de06f80f480e301bc003807100022eb2038c0570532000452480a480df013c0038299132a01c403780250002332c7ed82c7199101c67fd807100ae000457380250aca0ce46d881c30b0101c6021806f004a00047ed8cca80df2efc03e8bd2809b0094120400780ba001c0008b3e802b00045b14007800e013400a405b888215ac47f404d85320134037839b0676070c02d406f85321b8c026405b81c61c0a026c07d0022013402d82c71789013603e805b069201dc0088bc51492159423b8fd106e60e041c487371d6e18243b0402f809a01c2016c103020e1d5c5c4401580de001c000801500222f1a00ac06f000e00045788af5004a345c08586ab0d5a369c360807b19ae005406f863f0272385409d802f005a0a9c13886f880f7345c358810b1b920dcc7e8873908ee0c52037c00700de004403cc001173901de0818ecd173901be0f380251a2e042c034c6ab0d5a369c36080df0272141409d40158c1e0052003c06f000e01f45a7400780de01a4117807d011604f45f68c9d0692001c3b8406f80d20a64037407186b215e40f0872280df01bc0458d4d000232746e38327193e1e440f3853f06c2049c650872317fe381c060406f811635340e68001193a01bc0398c5880df00040458c99062613b43db8f1c80d300045d68a1100cb00045a7405b86920be201dc037053e00ec02d406186a600dc1a080891d8638dc17b81ed1c76)) (q (ReplayFast.packedGroup 5 0x1600080051899001e5cd80059bce0014009800700120004008800b1f4900460038015000200140088013187a33241b08723038a1ae401f8484802b000400880050026000c5e2806319910046004800d0072000462f8009001a00041b087230d723c5c01f8bee801b001c02e4009801201e419d8003000a03541b040098006001c0048005001a00045428096801b001c0194005802e00040068e8d000900360018005000e003461e836100c61c8c0d78bc4801b0014006806300050036003800d002201443814011971e0724381400d8aa60016008800d002200140008003002a290c5df4015800602340dd8c36800b00040088003011a30dc6648015003200146634019949e000a00ac003011a004461b81bb177d00460008c6700020d24001808d002a000c008808d069202240308def020634fc708851300b2019a008c003011a0d240088015823e2af45ce4011800602341a4875f006e022469f8def0076040c00f83570e5638c4001808d0ada022401b804100b63b0c51b8f83017e3bfc02a400b8392257c61e4007811a000e0008003167d00166f487290e921c8c6d28349038e34340ee9019095e378a001c007001600140088003000200545068bc2801700440008c4d0022000c19d8005002a0d843918da50129001e0088a3f0005001600080070032002c0108027002a13f4008800303de000400380050032002c00d8bc1038e2efc1af87231b4a03a200dc023179100660088001189a2654002800100160d843918e07067611f4720837300ce317c0028011000607bc00a84fd07c60094020400b800a1c041ad87290e921c8c68d8da50022000c0008015000a1c04255800b002d00162558007000a00640008bc70022000c0ee8015038e0d2400083610e06378c46a8723030600746d2859f0b81001600d89950009002e68685c10b3e09cc0059018800b006425580110002001464b8c9f1bd21c8c3948da51a361d241a48001002a00440018f7903ba170475e90190c22002e0a3801c800b0cec00c84ab08fa39041b980110006000400a81c700563fec665835b0286345406f8725000a002c747402b802a004400181c700020cec20583610e461c947038da51a36039c3998fcb0b8234347a880df0c1a18440c283ab075e17643c1878b0de61cb43a784650aee05241cb8f0904923672013ca49148e029200cc011000231344ca8019003500962ae846e8033002400080190676033c0128ae701b100960088003004a070c219810306c23d4439581f71f2d009619d80cf001200541b08f510e460604073846f0aba11f4236809904e9008e2ae80408043005400880030002) (ReplayFast.packedGroup 2 0x78007000a00a400080030016002400982e11995000e002800d1ece002c00080090026000c71a8bc6800f000400880068017002c00a8029120a003200ac00b000200460018a451739002e00381bb0019001e00380091486000a004c0030ee6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27668 : (runProg 6 (evenMask 217) (s27668,get4 s27668 0) p27668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h30 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h94 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s27668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4272,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1228,(R Z5850 u48 48),Z1228,Z1228⟩,⟨Z2377,Z7357,Z2377,Z2377⟩,(R u121 Z3143 121)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4636 u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1423 91),(R (R Z6452 u30 30) u94 94),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u82 Z2585 82),(R (R Z7723 u30 30) u94 94),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3309⟩,⟨⟨(R Z670 u69 69),(R (R Z4886 u8 8) u48 48),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1763 u66 66),(R Z6618 u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2771,Z3620⟩,⟨⟨Z989,(R Z5320 u48 48),Z989,Z989⟩,⟨(R u74 Z2152 74),(R Z6923 u99 99),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2933 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4364,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1246,(R Z5994 u99 99),Z1246,Z1246⟩,⟨Z2417,(R (R Z7640 u30 30) u94 94),Z2417,Z2417⟩,Z3192⟩,⟨⟨(R u65 Z447 65),(R Z4696 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R (R (R Z6504 u30 30) u94 94) u104 104),Z1553,Z1553⟩,⟨(R Z2641 u99 99),(R Z7740 u99 99),(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3353⟩,⟨⟨(R Z750 u7 7),(R Z4962 u56 56),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u101 Z1889 101),Z6727,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2799,Z3689⟩,⟨⟨(R u82 Z1027 82),(R Z5460 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u44 Z2226 44),(R (R Z6986 u30 30) u94 94),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2952 57),Z3883⟩⟩,⟨⟨⟨Z141,(R Z4476 u36 36),Z141,Z141⟩,⟨(R (R Z1329 u18 18) u30 30),(R (R Z6060 u30 30) u94 94),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7674,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3239⟩,⟨⟨(R u27 Z518 27),(R (R Z4764 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1596 91),(R Z6534 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2678,(R (R Z7774 u99 99) u104 104),Z2678,Z2678⟩,Z3472⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z5090,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u101 Z1941 101),(R (R (R Z6831 u30 30) u94 94) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2837,Z3750⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5546 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2294 37),(R Z7004 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z2999,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4556 u36 36),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1389 91),Z6093,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2563 u18 18),(R (R (R Z7700 u30 30) u94 94) u99 99),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3292⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4857 u8 8),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z6570 u99 99) u104 104),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2695,Z7840,Z2695,Z2695⟩,Z3564⟩,⟨⟨(R u82 Z927 82),(R (R Z5150 u36 36) u48 48),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z6853 u99 99),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,Z2894,Z3811⟩,⟨⟨(R u71 Z1180 71),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2348,Z7034,Z2348,Z2348⟩,Z3100,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4292,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1233,(R Z5857 u56 56),Z1233,Z1233⟩,⟨Z2381,(R Z7364 u99 99),Z2381,Z2381⟩,Z3158⟩,⟨⟨(R u71 Z380 71),(R Z4652 u48 48),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1427 91),Z6470,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2594,(R (R Z7727 u30 30) u94 94),Z2594,Z2594⟩,Z3313⟩,⟨⟨Z680,(R Z4895 u8 8),Z680,Z680⟩,⟨(R Z1788 u36 36),Z6654,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2779 u38 38) u56 56),Z3637⟩,⟨⟨Z1008,(R (R Z5378 u36 36) u56 56),Z1008,Z1008⟩,⟨(R u74 Z2163 74),Z6930,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2939 121),Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4404,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1250,Z6007,Z1250,Z1250⟩,⟨Z2427,(R Z7644 u104 104),Z2427,Z2427⟩,Z3205⟩,⟨⟨(R u74 Z491 74),(R Z4712 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1560 27),(R (R Z6516 u30 30) u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2646 u99 99),Z7754,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3373⟩,⟨⟨Z766,(R (R Z5017 u36 36) u56 56),Z766,Z766⟩,⟨(R u101 Z1894 101),(R (R Z6768 u30 30) u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2803,Z3694⟩,⟨⟨(R u82 Z1031 82),(R (R Z5466 u36 36) u48 48),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R Z6990 u30 30) u94 94),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,(R u57 Z2956 57),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4504,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1372 27),(R Z6068 u99 99),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2525 121),Z7682,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3251⟩,⟨⟨(R u91 Z544 91),(R (R Z4792 u8 8) u48 48),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1606,Z6545,Z1606,Z1606⟩,⟨Z2683,(R Z7784 u99 99),Z2683,Z2683⟩,Z3512⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5096,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1961 37),(R (R Z6836 u30 30) u94 94),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2850,Z3756⟩,⟨⟨(R u21 Z1105 21),(R (R Z5710 u36 36) u48 48),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2310 101),(R Z7008 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4572 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1393 91),Z6100,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2568,(R (R (R Z7704 u30 30) u94 94) u99 99),Z2568,Z2568⟩,Z3297⟩,⟨⟨Z621,(R (R Z4862 u8 8) u36 36),Z621,Z621⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6582 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2700,Z7849,Z2700,Z2700⟩,Z3572⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R (R Z5174 u48 48) u56 56),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u121 Z2093 121),Z6870,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2903,Z3818⟩,⟨⟨(R u71 Z1193 71),(R Z5774 u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R Z2355 u38 38) u48 48),Z7339,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3105,(R Z4164 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4308,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1237,Z5954,Z1237,Z1237⟩,⟨Z2401,Z7390,Z2401,Z2401⟩,Z3175⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4664 u48 48),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1447,(R (R Z6495 u30 30) u94 94),Z1447,Z1447⟩,⟨Z2606,(R (R Z7731 u30 30) u94 94),Z2606,Z2606⟩,Z3317⟩,⟨⟨Z706,(R Z4901 u8 8),Z706,Z706⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6682,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,Z2791,Z3645⟩,⟨⟨Z1014,(R Z5408 u56 56),Z1014,Z1014⟩,⟨(R u44 Z2175 44),Z6976,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2944 121),Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4428,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6022,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2432,Z7649,Z2432,Z2432⟩,(R Z3209 u94 94)⟩,⟨⟨(R u74 Z501 74),Z4728,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1571 27),(R (R Z6523 u30 30) u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2656,Z7759,Z2656,Z2656⟩,Z3380⟩,⟨⟨(R u16 Z778 16),(R Z5069 u56 56),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1899 101),Z6776,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2817,Z3726⟩,⟨⟨Z1035,(R Z5470 u36 36),Z1035,Z1035⟩,⟨Z2276,Z6995,Z2276,Z2276⟩,(R u121 Z2976 121),(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z176,Z4524,Z176,Z176⟩,⟨(R u91 Z1380 91),Z6081,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2542,(R (R Z7691 u30 30) u94 94),Z2542,Z2542⟩,Z3262⟩,⟨⟨(R u91 Z555 91),(R (R Z4816 u8 8) u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1628 u30 30),Z6550,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2687,(R Z7789 u99 99),Z2687,Z2687⟩,Z3524⟩,⟨⟨(R u82 Z911 82),Z5101,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 Z1998 101),Z6842,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2856,Z3783⟩,⟨⟨Z1137,(R (R Z5734 u48 48) u56 56),Z1137,Z1137⟩,⟨(R u101 Z2317 101),Z7023,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4080⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4588 u36 36),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u27 Z1399 27),Z6256,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u82 Z2574 82),(R (R (R Z7709 u30 30) u94 94) u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3301⟩,⟨⟨(R Z640 u5 5),(R (R Z4866 u8 8) u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6593 u99 99),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u37 (R u21 Z2720 21) 37),Z3579⟩,⟨⟨(R u27 Z954 27),Z5178,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2112,Z6875,Z2112,Z2112⟩,(R Z2910 u104 104),Z3824⟩,⟨⟨Z1202,(R Z5780 u36 36),Z1202,Z1202⟩,⟨Z2362,(R (R (R Z7345 u30 30) u94 94) u104 104),Z2362,Z2362⟩,(R u57 Z3117 57),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4344 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1242,(R (R Z5988 u30 30) u94 94),Z1242,Z1242⟩,⟨(R Z2407 u48 48),(R (R (R Z7635 u30 30) u94 94) u104 104),(R Z2407 u48 48),(R Z2407 u48 48)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z429 u10 10),(R Z4680 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R (R Z6500 u30 30) u94 94) u99 99),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2619,(R Z7736 u99 99),Z2619,Z2619⟩,Z3339⟩,⟨⟨(R u16 Z725 16),(R Z4911 u36 36),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u37 Z1879 37),Z6721,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2795,Z3665⟩,⟨⟨Z1021,(R Z5427 u56 56),Z1021,Z1021⟩,⟨(R (R Z2217 u99 99) u108 108),Z6980,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,(R u57 Z2948 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4456 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6053,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7655 u99 99),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3233⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z4747 u8 8) u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1586 91),(R (R Z6529 u30 30) u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2674,Z7764,Z2674,Z2674⟩,Z3447⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5083,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1937 101),(R Z6820 u99 99),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2830 u56 56),Z3743⟩,⟨⟨(R u21 Z1051 21),Z5507,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z2285 37),Z6999,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2980 121),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨Z187,(R Z4540 u56 56),Z187,Z187⟩,⟨(R u91 Z1384 91),Z6088,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2553,(R (R Z7695 u30 30) u94 94),Z2553,Z2553⟩,Z3271⟩,⟨⟨(R u16 Z570 16),(R (R Z4849 u8 8) u36 36),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1654 u94 94),Z6558,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2691,(R Z7810 u104 104),Z2691,Z2691⟩,Z3547⟩,⟨⟨(R u82 Z918 82),(R Z5141 u48 48),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z6846,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,Z2887,Z3789⟩,⟨⟨(R u21 Z1149 21),(R (R Z5754 u36 36) u48 48),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2329,Z7029,Z2329,Z2329⟩,Z3074,(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4612,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u27 Z1403 27),Z6288,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u82 Z2580 82),(R (R Z7719 u30 30) u94 94),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3305⟩,⟨⟨Z648,(R (R Z4879 u8 8) u56 56),Z648,Z648⟩,⟨Z1752,(R Z6600 u99 99),Z1752,Z1752⟩,(R u101 Z2738 101),Z3614⟩,⟨⟨(R u91 Z977 91),(R Z5187 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2129 44),Z6881,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2929 57),Z3835⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z5839 u48 48) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2368,(R (R Z7350 u30 30) u94 94),Z2368,Z2368⟩,(R u121 Z3136 121),Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4276 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1230,(R Z5851 u48 48),Z1230,Z1230⟩,⟨Z2378,Z7358,Z2378,Z2378⟩,(R u121 Z3144 121)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4640,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1424 91),Z6456,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u82 Z2586 82),(R (R Z7724 u30 30) u94 94),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3310⟩,⟨⟨Z671,(R (R Z4888 u8 8) u48 48),Z671,Z671⟩,⟨Z1782,(R Z6620 u104 104),Z1782,Z1782⟩,(R (R Z2774 u38 38) u56 56),Z3632⟩,⟨⟨Z995,(R (R Z5375 u36 36) u48 48),Z995,Z995⟩,⟨Z2160,(R Z6924 u104 104),Z2160,Z2160⟩,(R u121 Z2934 121),Z3858⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4380,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1247,(R Z5996 u99 99),Z1247,Z1247⟩,⟨Z2418,(R (R Z7641 u30 30) u94 94),Z2418,Z2418⟩,Z3195⟩,⟨⟨(R u65 Z450 65),Z4700,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1554 27),(R (R Z6510 u30 30) u94 94),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2642,(R Z7744 u104 104),Z2642,Z2642⟩,Z3355⟩,⟨⟨(R u71 Z761 71),Z4979,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u101 Z1890 101),Z6728,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2800,Z3690⟩,⟨⟨(R u82 Z1028 82),Z5461,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u44 Z2227 44),(R (R Z6987 u30 30) u94 94),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2953 57),Z3888⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4488 u48 48),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1330 u10 10) u30 30),Z6062,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u57 Z2490 57),Z7675,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3240⟩,⟨⟨(R u27 Z522 27),(R Z4765 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1597 91),(R Z6536 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2679,(R (R Z7775 u99 99) u104 104),Z2679,Z2679⟩,Z3475⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R Z5092 u36 36),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1958,(R (R Z6833 u30 30) u94 94),Z1958,Z1958⟩,Z2839,Z3752⟩,⟨⟨Z1095,(R (R Z5568 u48 48) u56 56),Z1095,Z1095⟩,⟨(R u37 Z2296 37),(R Z7005 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z4560 u36 36),Z247,Z247⟩,⟨(R u91 Z1390 91),Z6094,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2564 u18 18),(R (R (R Z7701 u30 30) u94 94) u99 99),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3293⟩,⟨⟨(R u74 Z593 74),(R Z4858 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1659,(R (R Z6572 u99 99) u104 104),Z1659,Z1659⟩,⟨Z2696,Z7843,Z2696,Z2696⟩,Z3566⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z5151 u36 36),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u57 Z2067 57),(R Z6854 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2896,Z3813⟩,⟨⟨(R u71 Z1182 71),(R (R Z5771 u36 36) u48 48),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z2350 u38 38) u48 48),Z7035,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,(R Z3101 u108 108),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4296,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1234,(R Z5863 u56 56),Z1234,Z1234⟩,⟨Z2382,(R Z7365 u99 99),Z2382,Z2382⟩,Z3160⟩,⟨⟨(R u71 Z382 71),(R Z4656 u48 48),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1428 91),Z6482,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2597,(R (R Z7728 u30 30) u94 94),Z2597,Z2597⟩,Z3314⟩,⟨⟨(R u16 Z686 16),(R (R Z4898 u8 8) u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1791,Z6660,Z1791,Z1791⟩,Z2781,Z3641⟩,⟨⟨(R Z1010 u18 18),(R Z5379 u36 36),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z2164 u108 108),(R (R Z6971 u30 30) u94 94),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2940 121),Z3862⟩⟩,⟨⟨⟨Z88,(R Z4408 u56 56),Z88,Z88⟩,⟨Z1251,Z6008,Z1251,Z1251⟩,⟨Z2429,Z7646,Z2429,Z2429⟩,(R Z3206 u94 94)⟩,⟨⟨(R u74 Z495 74),(R Z4716 u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1564 27),(R (R Z6520 u30 30) u94 94),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2647,Z7755,Z2647,Z2647⟩,Z3375⟩,⟨⟨(R u71 Z768 71),(R Z5029 u48 48),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u101 Z1895 101),Z6769,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2804,Z3696⟩,⟨⟨Z1032,(R Z5467 u36 36),Z1032,Z1032⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z6991 u30 30) u94 94),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R u121 Z2973 121),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4508,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),(R Z6070 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2529 121),Z7685,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3257⟩,⟨⟨(R u91 Z546 91),(R (R Z4795 u8 8) u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u16 Z1614 16),Z6546,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2684,(R Z7785 u99 99),Z2684,Z2684⟩,Z3515⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z5098 u56 56),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 Z1969 37),(R (R Z6837 u30 30) u94 94),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2853,Z3775⟩,⟨⟨Z1111,(R Z5712 u36 36),Z1111,Z1111⟩,⟨(R u101 Z2311 101),(R Z7011 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4576 u36 36) u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1395 27),(R (R Z6249 u30 30) u94 94),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2570,(R (R (R Z7706 u30 30) u94 94) u104 104),Z2570,Z2570⟩,Z3298⟩,⟨⟨Z625,(R (R Z4863 u8 8) u36 36),Z625,Z625⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6584 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 Z2703 37),Z3574⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z5175 u48 48),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u121 Z2096 121),Z6871,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2906 u104 104),Z3820⟩,⟨⟨(R u71 Z1194 71),(R (R Z5775 u36 36) u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2356,Z7340,Z2356,Z2356⟩,(R u57 Z3106 57),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4312,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1238,Z5955,Z1238,Z1238⟩,⟨(R Z2403 u48 48),Z7395,(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3179⟩,⟨⟨Z406,(R Z4668 u48 48),Z406,Z406⟩,⟨(R u21 Z1461 21),(R (R Z6496 u30 30) u94 94),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2613,(R (R Z7732 u30 30) u94 94),Z2613,Z2613⟩,Z3319⟩,⟨⟨(R u74 Z715 74),(R Z4902 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6704,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z2792,Z3647⟩,⟨⟨(R u82 Z1016 82),(R Z5412 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u44 Z2179 44),Z6977,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2945 121),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4432 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6037,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2433,Z7650,Z2433,Z2433⟩,(R Z3210 u94 94)⟩,⟨⟨(R u74 Z504 74),Z4732,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1580 91),(R (R Z6524 u30 30) u94 94),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2662,Z7760,Z2662,Z2662⟩,Z3401⟩,⟨⟨(R u16 Z780 16),Z5073,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1901 101),Z6777,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2824,Z3727⟩,⟨⟨Z1040,(R Z5491 u48 48),Z1040,Z1040⟩,⟨(R u37 Z2278 37),Z6996,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2977 121),(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z4528 u48 48),Z184,Z184⟩,⟨(R u91 Z1381 91),Z6082,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2544,(R (R Z7692 u30 30) u94 94),Z2544,Z2544⟩,Z3264⟩,⟨⟨(R u91 Z557 91),(R (R Z4828 u8 8) u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1641,Z6552,Z1641,Z1641⟩,⟨Z2688,(R Z7790 u99 99),Z2688,Z2688⟩,Z3525⟩,⟨⟨(R u82 Z913 82),(R Z5105 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6843,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2857,Z3784⟩,⟨⟨(R u82 Z1140 82),(R Z5735 u48 48),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z2320 101),Z7025,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3052,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4596 u48 48),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u27 Z1400 27),(R Z6258 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u82 Z2577 82),(R (R (R Z7710 u30 30) u94 94) u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3302⟩,⟨⟨(R Z642 u5 5),(R (R Z4867 u8 8) u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6594 u99 99),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u101 Z2729 101),Z3589⟩,⟨⟨(R u91 Z967 91),Z5180,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2117,Z6876,Z2117,Z2117⟩,(R Z2911 u104 104),Z3825⟩,⟨⟨Z1203,(R (R Z5783 u36 36) u56 56),Z1203,Z1203⟩,⟨Z2365,(R (R Z7347 u30 30) u94 94),Z2365,Z2365⟩,(R u57 Z3118 57),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1243,Z5989,Z1243,Z1243⟩,⟨Z2412,(R (R Z7637 u30 30) u94 94),Z2412,Z2412⟩,(R Z3184 u30 30)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4684,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R (R Z6501 u30 30) u94 94) u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2621,(R Z7737 u99 99),Z2621,Z2621⟩,Z3341⟩,⟨⟨(R u16 Z728 16),(R Z4914 u48 48),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u37 Z1880 37),(R Z6722 u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2796,Z3666⟩,⟨⟨Z1022,(R Z5454 u36 36),Z1022,Z1022⟩,⟨(R Z2219 u108 108),(R (R Z6982 u30 30) u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2949 57),Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4460,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6056,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z7656 u99 99),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3234⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4752 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1590 91),(R (R Z6530 u30 30) u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2675,Z7766,Z2675,Z2675⟩,Z3449⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R Z5084 u56 56),(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R u101 Z1938 101),Z6823,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2833,Z3745⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5508,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z2287 37),Z7000,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2981 121),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4544,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z1385 91),Z6089,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2555,(R (R Z7696 u30 30) u94 94),Z2555,Z2555⟩,Z3277⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4852 u8 8) u48 48),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6560,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2692,Z7835,Z2692,Z2692⟩,Z3550⟩,⟨⟨(R u82 Z920 82),(R Z5144 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6850 u99 99),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2889,Z3792⟩,⟨⟨(R u21 Z1150 21),(R (R Z5757 u36 36) u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2335,Z7030,Z2335,Z2335⟩,Z3089,Z4112⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4616,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u27 Z1404 27),(R (R Z6449 u30 30) u94 94),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2581,(R (R Z7720 u30 30) u94 94),Z2581,Z2581⟩,Z3306⟩,⟨⟨(R Z665 u69 69),(R (R Z4883 u8 8) u48 48),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1760 u66 66),(R Z6608 u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u101 Z2740 101),Z3615⟩,⟨⟨(R u91 Z980 91),(R Z5189 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2134,Z6920,Z2134,Z2134⟩,(R u121 Z2930 121),Z3837⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z5843 u48 48) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2371,(R (R Z7351 u30 30) u94 94),Z2371,Z2371⟩,(R u121 Z3137 121),Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4284,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1231,(R Z5852 u48 48),Z1231,Z1231⟩,⟨Z2379,Z7359,Z2379,Z2379⟩,(R u121 Z3149 121)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4644,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1425 91),(R Z6460 u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u82 Z2587 82),(R (R Z7725 u30 30) u94 94),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3311⟩,⟨⟨(R u16 Z673 16),(R (R Z4890 u8 8) u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1786 u36 36),(R Z6624 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z2776 u38 38) u56 56),Z3633⟩,⟨⟨Z1006,(R Z5376 u36 36),Z1006,Z1006⟩,⟨(R u74 Z2161 74),Z6928,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2935 121),Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4384 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1248,Z6005,Z1248,Z1248⟩,⟨Z2421,(R (R Z7642 u30 30) u94 94),Z2421,Z2421⟩,Z3198⟩,⟨⟨(R u74 Z486 74),Z4704,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1558 27),(R (R Z6512 u30 30) u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2644 u99 99),(R Z7745 u104 104),(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3359⟩,⟨⟨(R u71 Z764 71),Z4988,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u101 Z1891 101),Z6729,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2801,Z3691⟩,⟨⟨(R u82 Z1029 82),Z5462,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u44 Z2233 44),(R (R Z6988 u30 30) u94 94),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2954 57),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4496,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z6064,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u57 Z2499 57),Z7678,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3245⟩,⟨⟨(R u27 Z531 27),(R (R Z4780 u8 8) u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1598 91),(R Z6538 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2680,(R Z7782 u99 99),Z2680,Z2680⟩,Z3508⟩,⟨⟨Z830,Z5093,Z830,Z830⟩,⟨(R u37 Z1959 37),(R (R Z6834 u30 30) u94 94),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2840,Z3753⟩,⟨⟨(R u21 Z1098 21),(R (R Z5634 u48 48) u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z2304 101),(R Z7006 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4564 u36 36) u48 48),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1391 91),Z6095,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2565 u18 18),(R (R (R Z7702 u30 30) u94 94) u99 99),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3294⟩,⟨⟨(R u74 Z605 74),(R (R Z4860 u8 8) u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6578 u99 99),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2697,Z7844,Z2697,Z2697⟩,Z3568⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z5152 u36 36),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u57 Z2070 57),(R Z6855 u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2898,Z3814⟩,⟨⟨Z1183,(R (R Z5772 u36 36) u48 48),Z1183,Z1183⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z7332 u30 30) u94 94),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,(R Z3102 u108 108),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4300 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1235,Z5878,Z1235,Z1235⟩,⟨Z2394,(R Z7368 u99 99),Z2394,Z2394⟩,Z3166⟩,⟨⟨(R u71 Z385 71),(R (R Z4659 u48 48) u56 56),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1429 91),(R (R Z6493 u30 30) u94 94),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2600,(R (R Z7729 u30 30) u94 94),Z2600,Z2600⟩,Z3315⟩,⟨⟨(R u74 Z702 74),(R (R Z4899 u8 8) u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1860,Z6664,Z1860,Z1860⟩,Z2784,Z3642⟩,⟨⟨(R Z1011 u18 18),(R (R Z5399 u48 48) u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2170,Z6972,Z2170,Z2170⟩,(R u121 Z2942 121),Z3864⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4412,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1252,Z6010,Z1252,Z1252⟩,⟨Z2430,Z7647,Z2430,Z2430⟩,(R Z3207 u94 94)⟩,⟨⟨(R u74 Z497 74),(R Z4720 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1565 27),(R (R Z6521 u30 30) u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2649,Z7756,Z2649,Z2649⟩,Z3376⟩,⟨⟨(R u71 Z770 71),(R Z5053 u56 56),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u101 Z1896 101),(R Z6770 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2805,Z3716⟩,⟨⟨Z1033,(R Z5468 u36 36),Z1033,Z1033⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R Z6992 u99 99),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,(R u121 Z2974 121),(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z4516 u36 36),Z172,Z172⟩,⟨(R u91 Z1378 91),(R Z6072 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2537,(R (R (R Z7688 u30 30) u94 94) u99 99),Z2537,Z2537⟩,Z3259⟩,⟨⟨(R u91 Z548 91),(R (R Z4803 u8 8) u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u16 Z1623 16),Z6547,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2685,(R Z7786 u99 99),Z2685,Z2685⟩,Z3517⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5099,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 Z1970 37),(R (R Z6838 u30 30) u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2854,Z3776⟩,⟨⟨(R u82 Z1133 82),(R (R Z5713 u36 36) u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z2313 101),(R Z7012 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4052⟩⟩,⟨⟨⟨Z287,(R Z4580 u36 36),Z287,Z287⟩,⟨(R u27 Z1396 27),(R (R Z6250 u30 30) u94 94),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u82 Z2571 82),(R (R (R Z7707 u30 30) u94 94) u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3299⟩,⟨⟨Z628,(R (R (R Z4864 u8 8) u36 36) u56 56),Z628,Z628⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6588 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3575⟩,⟨⟨(R u27 Z941 27),(R Z5176 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2106 121),Z6872,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2908 u104 104),Z3821⟩,⟨⟨(R Z1196 u85 85),(R Z5776 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2359,(R (R Z7343 u30 30) u94 94),Z2359,Z2359⟩,(R u57 Z3111 57),Z4180⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1240,Z5966,Z1240,Z1240⟩,⟨(R Z2404 u48 48),(R (R Z7633 u30 30) u94 94),(R Z2404 u48 48),(R Z2404 u48 48)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u1 Z417 1),(R Z4672 u48 48),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1467 21),(R (R (R Z6498 u30 30) u94 94) u99 99),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2616,(R (R Z7733 u99 99) u104 104),Z2616,Z2616⟩,Z3322⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4903 u8 8),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6715,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,Z2793,Z3661⟩,⟨⟨(R u82 Z1018 82),(R Z5414 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2181,Z6978,Z2181,Z2181⟩,Z2946,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4444 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6038,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2434,(R (R Z7652 u99 99) u104 104),Z2434,Z2434⟩,Z3211⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4741 u8 8) u36 36),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1584 91),(R (R Z6526 u30 30) u94 94),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2668 u36 36) u56 56),Z7761,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3441⟩,⟨⟨(R u16 Z783 16),(R Z5078 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6818 u30 30) u94 94),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2827 u56 56),Z3729⟩,⟨⟨(R u21 Z1044 21),(R Z5493 u48 48),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z2281 37),Z6997,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2978 121),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z185,Z4532,Z185,Z185⟩,⟨(R u91 Z1382 91),Z6084,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2547,(R (R Z7693 u30 30) u94 94),Z2547,Z2547⟩,Z3265⟩,⟨⟨Z560,(R (R Z4831 u8 8) u48 48),Z560,Z560⟩,⟨Z1650,Z6554,Z1650,Z1650⟩,⟨Z2689,(R Z7793 u99 99),Z2689,Z2689⟩,Z3539⟩,⟨⟨(R u82 Z914 82),Z5109,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6844,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2858,Z3786⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R Z5736 u48 48),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 Z2322 101),Z7027,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u44 Z3064 44),(R Z4096 u48 48)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4604,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u27 Z1401 27),(R Z6260 u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2578,(R (R (R Z7711 u30 30) u94 94) u104 104),Z2578,Z2578⟩,Z3303⟩,⟨⟨(R Z643 u5 5),(R Z4871 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6595 u99 99),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u101 Z2732 101),Z3593⟩,⟨⟨(R u91 Z971 91),(R Z5183 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2119 44),Z6878,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2916 57),Z3830⟩,⟨⟨Z1206,(R Z5818 u48 48),Z1206,Z1206⟩,⟨Z2366,(R (R Z7348 u30 30) u94 94),Z2366,Z2366⟩,(R u57 Z3124 57),(R Z4216 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4356 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1244,Z5990,Z1244,Z1244⟩,⟨Z2414,(R (R Z7638 u30 30) u94 94),Z2414,Z2414⟩,Z3186⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4688,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1496 u94 94),(R (R (R Z6502 u30 30) u94 94) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2627,(R Z7738 u99 99),Z2627,Z2627⟩,Z3351⟩,⟨⟨(R u16 Z731 16),Z4915,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u37 Z1885 37),Z6725,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2797,Z3668⟩,⟨⟨Z1025,(R Z5457 u48 48),Z1025,Z1025⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R (R Z6983 u30 30) u94 94) u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u57 Z2950 57),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4464,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6057 u30 30) u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7657 u99 99),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3236⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z4758 u8 8) u36 36),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1591 91),(R (R Z6531 u30 30) u94 94),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2676,(R (R Z7771 u99 99) u104 104),Z2676,Z2676⟩,Z3463⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z5085,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨(R u101 Z1939 101),(R (R Z6829 u30 30) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2834,Z3746⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5529,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z2290 37),(R (R Z7001 u99 99) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2982 121),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4548,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1387 91),Z6090,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2558,(R (R (R (R Z7697 u30 30) u94 94) u99 99) u104 104),Z2558,Z2558⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R u16 Z582 16),(R (R Z4855 u8 8) u56 56),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6562,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2693,Z7837,Z2693,Z2693⟩,Z3551⟩,⟨⟨(R u82 Z922 82),(R Z5148 u36 36),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R Z6851 u99 99),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,Z2890,Z3799⟩,⟨⟨(R u21 Z1152 21),(R (R Z5761 u36 36) u48 48),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2336,Z7031,Z2336,Z2336⟩,Z3096,Z4116⟩⟩,⟨⟨⟨(R u71 Z335 71),(R Z4624 u48 48),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u91 Z1421 91),(R (R Z6450 u30 30) u94 94),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u82 Z2583 82),(R (R Z7721 u30 30) u94 94),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3307⟩,⟨⟨(R Z666 u69 69),(R (R Z4884 u8 8) u48 48),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1761 u66 66),(R Z6612 u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2753,Z3616⟩,⟨⟨(R u91 Z982 91),(R Z5218 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2148,(R (R Z6921 u30 30) u94 94),Z2148,Z2148⟩,(R u121 Z2931 121),Z3839⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R Z5847 u48 48) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2374,(R (R Z7352 u30 30) u94 94),Z2374,Z2374⟩,(R u121 Z3138 121),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4288 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1232,(R Z5853 u56 56),Z1232,Z1232⟩,⟨Z2380,Z7360,Z2380,Z2380⟩,Z3155⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4648,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1426 91),(R Z6464 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2588,(R (R Z7726 u30 30) u94 94),Z2588,Z2588⟩,Z3312⟩,⟨⟨(R u16 Z675 16),(R (R Z4894 u8 8) u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1787 u36 36),(R Z6628 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2777 u38 38) u56 56),Z3635⟩,⟨⟨Z1007,(R Z5377 u36 36),Z1007,Z1007⟩,⟨(R u74 Z2162 74),Z6929,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2937 121),Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4396 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1249,Z6006,Z1249,Z1249⟩,⟨Z2424,(R Z7643 u99 99),Z2424,Z2424⟩,Z3201⟩,⟨⟨(R u74 Z488 74),Z4708,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1559 27),(R (R Z6514 u30 30) u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2645 u99 99),(R Z7746 u104 104),(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3372⟩,⟨⟨(R u71 Z765 71),(R Z5005 u48 48),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u101 Z1892 101),Z6730,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2802,Z3692⟩,⟨⟨(R u82 Z1030 82),Z5463,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u44 Z2239 44),(R (R Z6989 u30 30) u94 94),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2955 57),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4500 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z6066 u99 99),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u121 Z2516 121),Z7679,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3246⟩,⟨⟨(R u91 Z541 91),(R (R Z4789 u8 8) u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1603,(R Z6540 u104 104),Z1603,Z1603⟩,⟨Z2681,(R Z7783 u99 99),Z2681,Z2681⟩,Z3509⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5095 u48 48),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1960 37),(R (R Z6835 u30 30) u94 94),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2841,Z3754⟩,⟨⟨(R u21 Z1099 21),(R Z5649 u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z2307 101),(R Z7007 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4568 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1392 91),Z6096,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2567 u18 18),(R (R (R Z7703 u30 30) u94 94) u99 99),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3296⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4861 u8 8) u36 36) u48 48),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6580 u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2699,Z7846,Z2699,Z2699⟩,Z3570⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z5154 u36 36),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u57 Z2076 57),Z6869,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2900,Z3816⟩,⟨⟨(R u71 Z1184 71),(R (R Z5773 u36 36) u48 48),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7333,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,(R Z3103 u108 108),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4304,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1236,Z5953,Z1236,Z1236⟩,⟨Z2398,(R Z7375 u104 104),Z2398,Z2398⟩,Z3172⟩,⟨⟨Z391,(R (R Z4660 u48 48) u56 56),Z391,Z391⟩,⟨(R u91 Z1430 91),(R (R Z6494 u30 30) u94 94),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2604,(R (R Z7730 u30 30) u94 94),Z2604,Z2604⟩,Z3316⟩,⟨⟨(R u74 Z704 74),(R (R Z4900 u8 8) u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6666,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,Z2790,Z3644⟩,⟨⟨(R Z1013 u18 18),(R Z5404 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u44 Z2172 44),(R Z6973 u99 99),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2943 121),Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4416,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1253,Z6018,Z1253,Z1253⟩,⟨Z2431,Z7648,Z2431,Z2431⟩,(R Z3208 u94 94)⟩,⟨⟨(R u74 Z498 74),Z4724,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1570 27),(R (R Z6522 u30 30) u94 94),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2651,Z7757,Z2651,Z2651⟩,Z3378⟩,⟨⟨(R Z773 u80 80),(R Z5066 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1898 101),Z6775,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2806,Z3725⟩,⟨⟨Z1034,(R (R Z5469 u36 36) u56 56),Z1034,Z1034⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R Z6993 u104 104),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,(R u121 Z2975 121),(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z175,Z4520,Z175,Z175⟩,⟨(R u91 Z1379 91),Z6078,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2541,(R (R (R Z7689 u30 30) u94 94) u104 104),Z2541,Z2541⟩,Z3260⟩,⟨⟨(R u91 Z550 91),(R (R Z4809 u8 8) u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u16 Z1626 16),Z6548,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2686,(R Z7787 u99 99),Z2686,Z2686⟩,Z3519⟩,⟨⟨(R u82 Z910 82),Z5100,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 Z1972 37),(R Z6839 u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2855,Z3780⟩,⟨⟨(R u82 Z1134 82),Z5723,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z2316 101),(R Z7014 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4060⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4584 u36 36),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u27 Z1398 27),Z6254,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2573,(R (R (R Z7708 u30 30) u94 94) u104 104),Z2573,Z2573⟩,Z3300⟩,⟨⟨Z634,(R (R Z4865 u8 8) u36 36),Z634,Z634⟩,⟨Z1712,(R Z6592 u99 99),Z1712,Z1712⟩,(R u37 (R u21 Z2716 21) 37),Z3577⟩,⟨⟨(R u27 Z945 27),(R Z5177 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2109 121),Z6874,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2909 u104 104),Z3823⟩,⟨⟨Z1201,(R (R Z5779 u36 36) u56 56),Z1201,Z1201⟩,⟨Z2361,(R (R (R Z7344 u30 30) u94 94) u99 99),Z2361,Z2361⟩,(R u57 Z3112 57),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4332 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1241,(R (R Z5986 u30 30) u94 94),Z1241,Z1241⟩,⟨(R Z2406 u48 48),(R (R (R Z7634 u30 30) u94 94) u99 99),(R Z2406 u48 48),(R Z2406 u48 48)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u1 Z424 1),Z4676,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1470 u30 30),(R (R (R Z6499 u30 30) u94 94) u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2618,(R Z7735 u99 99),Z2618,Z2618⟩,Z3326⟩,⟨⟨Z724,Z4906,Z724,Z724⟩,⟨(R u37 Z1878 37),(R (R Z6720 u30 30) u94 94),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2794,Z3663⟩,⟨⟨(R u82 Z1019 82),Z5420,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2196,Z6979,Z2196,Z2196⟩,(R u57 Z2947 57),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4452,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6040,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2464,(R Z7654 u99 99),Z2464,Z2464⟩,Z3232⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4744 u8 8) u48 48),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1585 91),(R (R Z6528 u30 30) u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7763,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3443⟩,⟨⟨(R u16 Z789 16),Z5082,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1936 101),Z6819,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2829 u56 56),Z3742⟩,⟨⟨(R u21 Z1046 21),Z5506,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z2284 37),Z6998,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2979 121),(R (R Z4011 u8 8) u36 36)⟩⟩,⟨⟨⟨Z186,Z4536,Z186,Z186⟩,⟨(R u91 Z1383 91),Z6086,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2552,(R (R Z7694 u30 30) u94 94),Z2552,Z2552⟩,Z3268⟩,⟨⟨Z565,(R (R Z4839 u8 8) u36 36),Z565,Z565⟩,⟨(R (R Z1653 u80 80) u94 94),Z6556,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2690,(R Z7794 u99 99),Z2690,Z2690⟩,Z3546⟩,⟨⟨(R u82 Z916 82),Z5132,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),Z6845,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,Z2886,Z3787⟩,⟨⟨Z1148,(R Z5737 u48 48),Z1148,Z1148⟩,⟨Z2325,Z7028,Z2325,Z2325⟩,(R u44 Z3069 44),Z4104⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4608 u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u27 Z1402 27),Z6270,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2579,(R (R Z7718 u30 30) u94 94),Z2579,Z2579⟩,Z3304⟩,⟨⟨Z647,(R (R Z4876 u8 8) u48 48),Z647,Z647⟩,⟨Z1750,(R Z6596 u99 99),Z1750,Z1750⟩,(R u101 Z2734 101),Z3613⟩,⟨⟨(R u91 Z973 91),Z5184,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2128 44),Z6879,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2926 57),Z3833⟩,⟨⟨Z1212,Z5829,Z1212,Z1212⟩,⟨Z2367,(R (R Z7349 u30 30) u94 94),Z2367,Z2367⟩,(R u121 Z3132 121),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4360,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1245,Z5991,Z1245,Z1245⟩,⟨Z2415,(R (R Z7639 u30 30) u94 94),Z2415,Z2415⟩,Z3187⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4692,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R (R Z6503 u30 30) u94 94) u104 104),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2633,(R Z7739 u99 99),Z2633,Z2633⟩,Z3352⟩,⟨⟨(R u16 Z734 16),(R Z4917 u56 56),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6726,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2798,Z3670⟩,⟨⟨(R u82 Z1026 82),Z5459,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R Z2221 u99 99) u108 108),(R (R (R Z6984 u30 30) u94 94) u104 104),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u57 Z2951 57),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R Z6058 u30 30) u94 94),(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R (R Z1328 u10 10) u18 18) u30 30)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7658 u99 99),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3237⟩,⟨⟨Z512,(R Z4762 u8 8),Z512,Z512⟩,⟨(R u91 Z1592 91),(R (R Z6532 u30 30) u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2677,(R (R Z7772 u99 99) u104 104),Z2677,Z2677⟩,Z3470⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z5088,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R u101 Z1940 101),(R (R (R Z6830 u30 30) u94 94) u99 99),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2836,Z3749⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5544 u36 36) u48 48),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z2291 37),(R Z7003 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2998,(R (R Z4024 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4552,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1388 91),Z6092,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2562,(R (R (R Z7699 u30 30) u94 94) u99 99),Z2562,Z2562⟩,Z3291⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4856 u8 8),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R Z1657 u80 80),Z6564,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2694,Z7838,Z2694,Z2694⟩,Z3563⟩,⟨⟨(R u82 Z924 82),(R Z5149 u36 36),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z6852 u99 99),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,Z2892,Z3810⟩,⟨⟨(R Z1173 u7 7),(R (R Z5768 u36 36) u48 48),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2339,Z7032,Z2339,Z2339⟩,(R Z3099 u108 108),Z4120⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z4632,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1422 91),(R (R Z6451 u30 30) u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2584,(R (R Z7722 u30 30) u94 94),Z2584,Z2584⟩,Z3308⟩,⟨⟨(R Z669 u69 69),(R (R (R Z4885 u8 8) u48 48) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1762 u66 66),(R Z6616 u104 104),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2758,Z3619⟩,⟨⟨Z985,(R Z5261 u48 48),Z985,Z985⟩,⟨(R u74 Z2150 74),Z6922,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2932 121),Z3841⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z5848 u48 48) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2376,(R Z7353 u99 99),Z2376,Z2376⟩,(R u121 Z3142 121),Z4256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27668 ok27668)
