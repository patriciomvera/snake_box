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
private def s31166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962877084827676) (lf 57349) (lf 57349)) (node (lf 417827) (lf 8707854069482969071624) (lf 417827) (lf 417827)) (lf 141302345490653) (lf 70927023808577)) (node (node (lf 14295474329) (lf 9297996781644673400884) (lf 14295474329) (lf 14295474329)) (node (lf 68723839311901) (lf 792718200839471130) (lf 68723839311901) (lf 68723839311901)) (lf 128108608659657) (lf 3408183)) (node (node (lf 14966579355) (lf 990866692798906376) (lf 14966579355) (lf 14966579355)) (node (lf 127556839309448) (lf 9445732861622180626480) (lf 127556839309448) (lf 127556839309448)) (lf 140203907735727) (lf 3482023)) (node (node (lf 128105521160329) (lf 1112518863486812228) (lf 128105521160329) (lf 128105521160329)) (node (lf 189124053745688) (lf 1071984262045827152) (lf 189124053745688) (lf 189124053745688)) (lf 113643749955258445950943288) (lf 837768496401563700))) (node (node (node (lf 2617319431) (lf 1135039057962696732) (lf 2617319431) (lf 2617319431)) (node (lf 1515671) (lf 8707556834106585333772) (lf 1515671) (lf 1515671)) (lf 59930430972003) (lf 3547567)) (node (node (lf 1253401) (lf 123158725656640) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 882790194729222170) (lf 12953575583) (lf 12953575583)) (lf 909419) (lf 3227973)) (node (node (lf 811043) (lf 98415686582284) (lf 811043) (lf 811043)) (node (lf 15906480269) (lf 127550328799292) (lf 15906480269) (lf 15906480269)) (lf 141303419347121) (lf 3539325)) (node (node (lf 59927477755949) (lf 7231754255613330292744) (lf 59927477755949) (lf 59927477755949)) (lf 14967070931) (lf 17114833147) (lf 15034024080))) (node (node (node (lf 147337511018500) (lf 1117015864165466152) (lf 147337511018500) (lf 147337511018500)) (node (lf 16711622837) (lf 1044912086343712780) (lf 16711622837) (lf 16711622837)) (lf 134705812644037) (lf 3277083)) (node (node (lf 87421711769747) (lf 1035951073825439828) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197744817) (lf 8707863086577828479002) (lf 141300197744817) (lf 141300197744817)) (lf 1639378441399468076) (lf 3359063)) (node (node (lf 125356406571176) (lf 98418102337584) (lf 125356406571176) (lf 125356406571176)) (node (lf 14698586323) (lf 1071986461069115452) (lf 14698586323) (lf 14698586323)) (lf 2056419) (lf 138554572243011)) (node (node (lf 16040452263) (lf 8781343808202534502408) (lf 16040452263) (lf 16040452263)) (lf 121510733455517) (lf 68726792364093) (lf 1135043455203901560))) (node (node (node (lf 11879456905) (lf 9298023798844391161900) (lf 11879456905) (lf 11879456905)) (node (lf 137451504287898) (lf 1152998479011381260) (lf 137451504287898) (lf 137451504287898)) (lf 16040927463) (lf 3260715)) (node (node (lf 6241361933) (lf 1144050660901109880) (lf 6241361933) (lf 6241361933)) (node (lf 117111747322053) (lf 8707746005082144538672) (lf 117111747322053) (lf 117111747322053)) (lf 8855504637150434525356) (lf 3457381)) (node (node (lf 10920940896786848227366) (lf 16576544828) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16443416773) (lf 8781650085962545086532) (lf 16443416773) (lf 16443416773)) (lf 16980549861) (lf 1116978479159509020)) (node (node (lf 97318524493969) (lf 1071931485487333384) (lf 97318524493969) (lf 97318524493969)) (lf 12913288357382577635406) (lf 115457138711704186634747966) (lf 1008922874964770840)))) (node (node (node (node (lf 155655) (lf 1080966175619760156) (lf 155655) (lf 155655)) (node (lf 1466515) (lf 8707863076682223829000) (lf 1466515) (lf 1466515)) (lf 17181712606) (lf 141304359002337)) (node (node (lf 116558702772370) (lf 131956429193268) (lf 116558702772370) (lf 116558702772370)) (node (lf 68723570745373) (lf 8191147086930162090010) (lf 68723570745373) (lf 68723570745373)) (lf 132506789404841) (lf 3522871)) (node (node (lf 999903581552459926) (lf 1062947927477813256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 876611) (lf 8781713125362212110384) (lf 876611) (lf 876611)) (lf 1144046262788374758) (lf 3473779)) (node (node (lf 1342130966160048162) (lf 135804584968272) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6241869907) (lf 8707863122861712195676) (lf 6241869907) (lf 6241869907)) (lf 141303956185273) (lf 131953476108340))) (node (node (node (lf 1188972293469052934) (lf 1008900885805629480) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1564823) (lf 7231916387398939181068) (lf 1564823) (lf 1564823)) (lf 64328745918533) (lf 3260681)) (node (node (lf 10268893321) (lf 1135030264285593664) (lf 10268893321) (lf 10268893321)) (node (lf 17114325179) (lf 8781532969282489057306) (lf 17114325179) (lf 17114325179)) (lf 15906726115) (lf 3162443)) (node (node (lf 12148088995) (lf 990890333708189708) (lf 12148088995) (lf 12148088995)) (node (lf 7449862223) (lf 999920069864292412) (lf 7449862223) (lf 7449862223)) (lf 1153054011731837104) (lf 3441023)) (node (node (lf 15906250925) (lf 8559919828922833928200) (lf 15906250925) (lf 15906250925)) (lf 16846119067) (lf 17114816747) (lf 136352864796792))) (node (node (node (lf 112711552868493) (lf 1135039058768003112) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524441) (lf 882782498147827724) (lf 12416524441) (lf 12416524441)) (lf 16443613413) (lf 3178785)) (node (node (lf 981871590655615122) (lf 131956832206950) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 140750441922744) (lf 882802288551755824) (lf 140750441922744) (lf 140750441922744)) (lf 139104396091621) (lf 3195229)) (node (node (lf 11745435815) (lf 98418102501424) (lf 11745435815) (lf 11745435815)) (node (lf 1744981) (lf 999906875724660804) (lf 1744981) (lf 1744981)) (lf 1728691) (lf 131951597060120)) (node (node (lf 26941189365801) (lf 8117360100739585015816) (lf 26941189365801) (lf 26941189365801)) (lf 139103322218653) (lf 141304224719085) (lf 6862891440528599253016))) (node (node (node (lf 1237139) (lf 1135030262943416364) (lf 1237139) (lf 1237139)) (node (lf 68723839311931) (lf 8781641047976964751372) (lf 68723839311931) (lf 68723839311931)) (lf 16040911015) (lf 3440943)) (node (node (lf 14832345243) (lf 630578722608611336) (lf 14832345243) (lf 14832345243)) (node (lf 125358017413317) (lf 999895880608383024) (lf 125358017413317) (lf 125358017413317)) (lf 1957999) (lf 3309929)) (node (node (lf 15637749927) (lf 129754385449020) (lf 15637749927) (lf 15637749927)) (node (lf 12618104422856248672278) (lf 8781713136357328388164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443416757) (lf 123156577779752)) (node (node (lf 132503030849681) (lf 8191237149027105013768) (lf 132503030849681) (lf 132503030849681)) (lf 12913288357382309134366) (lf 141304358887647) (lf 1117024659184746520)))) (node (node (node (node (lf 548883) (lf 123158725361692) (lf 548883) (lf 548883)) (node (lf 1515701) (lf 8781713103371979554824) (lf 1515701) (lf 1515701)) (lf 6778806307) (lf 9482770506747171700960)) (node (node (lf 5838725143) (lf 900825491073138746) (lf 5838725143) (lf 5838725143)) (node (lf 4362592303) (lf 882790193923850266) (lf 4362592303) (lf 4362592303)) (lf 136904835670185) (lf 3277117)) (node (node (lf 4362313753) (lf 806241099718197260) (lf 4362313753) (lf 4362313753)) (node (lf 1925325) (lf 990899676335603772) (lf 1925325) (lf 1925325)) (lf 132507192107241) (lf 3408249)) (node (node (lf 1417261) (lf 130849266335795) (lf 1417261) (lf 1417261)) (node (lf 8255168603) (lf 8781713149551467921500) (lf 8255168603) (lf 8255168603)) (lf 1121531563521933496) (lf 1135009370343440442))) (node (node (node (lf 110512261177481) (lf 1008908582387138600) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653869361316282518) (lf 8560081960708442816524) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 128108474425541) (lf 3195149)) (node (node (lf 32437673631771) (lf 1144046259633373248) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581121) (lf 1062934181703188506) (lf 1581121) (lf 1581121)) (lf 1126030764565946594) (lf 3342667)) (node (node (lf 15369412771) (lf 1044933529236733964) (lf 15369412771) (lf 15369412771)) (node (lf 22549241934) (lf 1153042459476590652) (lf 22549241934) (lf 22549241934)) (lf 111830139851395718072385586) (lf 131951596429336)) (node (node (lf 1433647) (lf 6493947543058389352456) (lf 1433647) (lf 1433647)) (lf 51133398294557) (lf 16846119099) (lf 126458870759526))) (node (node (node (lf 112161730035853) (lf 1008905284120641580) (lf 112161730035853) (lf 112161730035853)) (node (lf 1531963) (lf 8707745985290935238668) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 3293473)) (node (node (lf 1286173) (lf 1135043460572610680) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1044931877553012784) (lf 565315) (lf 565315)) (lf 139104396091565) (lf 3342685)) (node (node (lf 15503581351) (lf 1112519961656279088) (lf 15503581351) (lf 15503581351)) (node (lf 7852499029) (lf 1153029265336959044) (lf 7852499029) (lf 7852499029)) (lf 8121131061) (lf 837755302262030364)) (node (node (lf 11215908654132681343016) (lf 8781442887394336833544) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9298167940976811344076) (lf 9445872513900345131228) (lf 6862963498122637312024))) (node (node (node (lf 14161240211) (lf 1008911881324724270) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 8781650055176219508748) (lf 33539064438813) (lf 33539064438813)) (lf 57731273498665) (lf 3244337)) (node (node (lf 1302559) (lf 882803942382665736) (lf 1302559) (lf 1302559)) (node (lf 1753288) (lf 1153018270220681264) (lf 1753288) (lf 1753288)) (lf 13503516619794991923246) (lf 3260781)) (node (node (lf 11879653513) (lf 140749501890620) (lf 11879653513) (lf 11879653513)) (node (lf 14967038103) (lf 1062970465587003472) (lf 14967038103) (lf 14967038103)) (lf 974951) (lf 1116985076229275688)) (node (node (lf 132503030800529) (lf 990866690986868744) (lf 132503030800529) (lf 132503030800529)) (lf 140202699612375) (lf 9445881521099734106334) (lf 6862963500321660567580)))) (node (node (node (node (lf 872488965) (lf 1117015863360159772) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123072213014) (lf 693631313797922828) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15504007331) (lf 9482770504547611443392)) (node (node (lf 10671546515) (lf 131956429242426) (lf 10671546515) (lf 10671546515)) (node (lf 8523341883) (lf 1044919782925107226) (lf 8523341883) (lf 8523341883)) (lf 7449976939) (lf 3375425)) (node (node (lf 158333969612824) (lf 882782497342382092) (lf 158333969612824) (lf 158333969612824)) (node (lf 15906480325) (lf 1071964470836232252) (lf 15906480325) (lf 15906480325)) (lf 132507192074417) (lf 3219847)) (node (node (lf 4094009357) (lf 1071986461673111660) (lf 4094009357) (lf 4094009357)) (node (lf 14967087323) (lf 8781713156148537688168) (lf 14967087323) (lf 14967087323)) (lf 8389615675) (lf 1116998270368809024))) (node (node (node (lf 109962438246537) (lf 131954818482216) (lf 109962438246537) (lf 109962438246537)) (node (lf 4362543145) (lf 882782497342455820) (lf 4362543145) (lf 4362543145)) (lf 15369789637) (lf 3326221)) (node (node (lf 10404368998033204142098) (lf 139653010751614) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 70922862567473) (lf 8560280126788628873242) (lf 70922862567473) (lf 70922862567473)) (lf 1639378441399517284) (lf 3244369)) (node (node (lf 98967590600866) (lf 1071933684510515212) (lf 98967590600866) (lf 98967590600866)) (node (lf 1728595) (lf 1153043558988234812) (lf 1728595) (lf 1728595)) (lf 2007251) (lf 131954280783936)) (node (node (lf 11142328850567662002214) (lf 8117261021547782684680) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1567320846287716380) (lf 70926889492573) (lf 131956697333860))) (node (node (node (lf 1425552) (lf 1080966176693501996) (lf 1425552) (lf 1425552)) (node (lf 94905178124558541550665754) (lf 999876089399083020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13208400238713586335782) (lf 3522857)) (node (node (lf 33537051025421) (lf 1117024664285020260) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459221260487139394) (lf 882802289357127728) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 130307497500845) (lf 3342687)) (node (node (lf 57727112241161) (lf 1153057306105086000) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916741) (lf 8781641078763290329156) (lf 14295916741) (lf 14295916741)) (lf 16980582645) (lf 123155772473372)) (node (node (lf 1369129474381430824) (lf 990866690986704904) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 9298154428528259072156) (lf 1139548161054703836) (lf 1008911879848329240))) (node (node (node (lf 12147990675) (lf 1117015864568119342) (lf 12147990675) (lf 12147990675)) (node (lf 35738221977629) (lf 9445777877827245113356) (lf 35738221977629) (lf 35738221977629)) (lf 1621353597059760168) (lf 3375413)) (node (node (lf 10551960982613777399830) (lf 74774777298952) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15638012101) (lf 8781641067768174051376) (lf 15638012101) (lf 15638012101)) (lf 140203907735787) (lf 3211631)) (node (node (lf 15637749897) (lf 135802840023108) (lf 15637749897) (lf 15637749897)) (node (lf 8120885273) (lf 1062971565098647632) (lf 8120885273) (lf 8120885273)) (lf 2023655) (lf 123156846215212)) (node (node (lf 8855301943827497287824) (lf 1071931485487497224) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1144037465621479638) (lf 9408965512754617893054) (lf 1008901984511967260))))) (node (node (node (node (node (lf 155653) (lf 7084387479601361141788) (lf 155653) (lf 155653)) (node (lf 1482931) (lf 8781641045777941495816) (lf 1482931) (lf 1482931)) (lf 140752589668572) (lf 70926889590849)) (node (node (lf 14295670937) (lf 1008911881727377460) (lf 14295670937) (lf 14295670937)) (node (lf 33538661785629) (lf 7231916395095520575514) (lf 33538661785629) (lf 33538661785629)) (lf 128108608659625) (lf 3424567)) (node (node (lf 122608365592731) (lf 1044909887320383496) (lf 122608365592731) (lf 122608365592731)) (node (lf 745551) (lf 8707908134668730171440) (lf 745551) (lf 745551)) (lf 140203773485287) (lf 3359091)) (node (node (lf 8560118009301034123400) (lf 120958292295760) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 189124053729304) (lf 1071986461069115472) (lf 189124053729304) (lf 189124053729304)) (lf 141303956283625) (lf 864790094165835828))) (node (node (node (lf 1122313) (lf 1080969474288910366) (lf 1122313) (lf 1122313)) (node (lf 2023609) (lf 8781343810401557757964) (lf 2023609) (lf 2023609)) (lf 59930162520133) (lf 3383707)) (node (node (lf 204823) (lf 1008922877649125440) (lf 204823) (lf 204823)) (node (lf 17114341567) (lf 8117450182627737239578) (lf 17114341567) (lf 17114341567)) (lf 876643) (lf 3260741)) (node (node (lf 1368227) (lf 76973800554508) (lf 1368227) (lf 1368227)) (node (lf 1062970472097415308) (lf 129749620490300) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419314353) (lf 3359103)) (node (node (lf 59926672416781) (lf 630578719991365640) (lf 59926672416781) (lf 59926672416781)) (lf 16846151899) (lf 16980599019) (lf 125357748519012))) (node (node (node (lf 147337511141389) (lf 1080989266169593896) (lf 147337511141389) (lf 147337511141389)) (node (lf 12953526441) (lf 1062926485121630220) (lf 12953526441) (lf 12953526441)) (lf 16443580645) (lf 3293467)) (node (node (lf 102815008792731) (lf 1117015867118256212) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695665) (lf 8781650062872800903194) (lf 141300197695665) (lf 141300197695665)) (lf 139104396091627) (lf 3211609)) (node (node (lf 1368103) (lf 135801497681968) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 1153051255569743932) (lf 14698602707) (lf 14698602707)) (lf 2056403) (lf 774702708455473176)) (node (node (lf 16040583343) (lf 792708305234821128) (lf 16040583343) (lf 16040583343)) (lf 123709890928845) (lf 114852675792889672658419772) (lf 1144050654458658936))) (node (node (node (lf 97316510998665) (lf 123158725492780) (lf 97316510998665) (lf 97316510998665)) (node (lf 35738222026805) (lf 8191345237617185357836) (lf 35738222026805) (lf 35738222026805)) (lf 131407277777063) (lf 3309867)) (node (node (lf 6241624093) (lf 1144052859924365436) (lf 6241624093) (lf 6241624093)) (node (lf 125907840344261) (lf 8781532981377116962864) (lf 125907840344261) (lf 125907840344261)) (lf 9298240007368015970476) (lf 3359079)) (node (node (lf 10920940896786378440712) (lf 120952453562419) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1098999269653364932) (lf 9445732872617296904260) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549845) (lf 1134992877669023772)) (node (node (lf 132503030849705) (lf 1152996279987961864) (lf 132503030849705) (lf 132503030849705)) (lf 12913148743045081579550) (lf 115457138711704186634616894) (lf 1008923974476415000)))) (node (node (node (node (lf 286727) (lf 9297996768450533867548) (lf 286727) (lf 286727)) (node (lf 1482805) (lf 8781650052977196253192) (lf 1482805) (lf 1482805)) (lf 17181712604) (lf 141304359002305)) (node (node (lf 116560313385106) (lf 1135030263480287284) (lf 116560313385106) (lf 116560313385106)) (node (lf 95509714830349899919622172) (lf 8707655920994969059354) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 136904835915977) (lf 3440955)) (node (node (lf 2080612377) (lf 1112519958971924488) (lf 2080612377) (lf 2080612377)) (node (lf 876635) (lf 9445795912016963928112) (lf 876635) (lf 876635)) (lf 1080995317913796782) (lf 3539315)) (node (node (lf 1342130966965370924) (lf 127555362160720) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8255152219) (lf 8781650099156684619868) (lf 8255152219) (lf 8255152219)) (lf 1153058410315284712) (lf 864793392700719162))) (node (node (node (lf 1188972293469052932) (lf 1008901985317273640) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 2023615) (lf 792710505600253964) (lf 2023615) (lf 2023615)) (lf 13134604257418583777378) (lf 3293449)) (node (node (lf 12416393353) (lf 1144037463540351040) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 990876586591518746) (lf 12819226783) (lf 12819226783)) (lf 16846266603) (lf 3195211)) (node (node (lf 15369314467) (lf 990868891822161932) (lf 15369314467) (lf 15369314467)) (node (lf 1504262754990161999) (lf 1044956066809086012) (lf 1504262754990161999) (lf 1504262754990161999)) (lf 1153054011731804336) (lf 3473791)) (node (node (lf 130304007577741) (lf 8707493781512778776584) (lf 130304007577741) (lf 130304007577741)) (lf 9224371956933029675162) (lf 17114816731) (lf 138551888052348))) (node (node (node (lf 94568470151309) (lf 1008901985585709100) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622825) (lf 8117450174931155845132) (lf 16711622825) (lf 16711622825)) (lf 15906676933) (lf 3211553)) (node (node (lf 981886983952629915) (lf 136355549806712) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 140750441922736) (lf 96762392444976) (lf 140750441922736) (lf 140750441922736)) (lf 132507057823949) (lf 3244381)) (node (node (lf 15503532199) (lf 96765009854512) (lf 15503532199) (lf 15503532199)) (node (lf 6241820755) (lf 1044942872669454404) (lf 6241820755) (lf 6241820755)) (lf 9224480056518695862450) (lf 756690508969213980)) (node (node (lf 35737416622125) (lf 8191147077034557440008) (lf 35737416622125) (lf 35737416622125)) (lf 121510330736797) (lf 141304224719069) (lf 900805697581842456))) (node (node (node (lf 1269907) (lf 1144037462198173740) (lf 1269907) (lf 1269907)) (node (lf 33539064504365) (lf 9445723834631716569100) (lf 33539064504365) (lf 33539064504365)) (lf 9076870068535266394278) (lf 3457327)) (node (node (lf 121506572230797) (lf 806241099449761800) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554284229) (lf 1044931877553176624) (lf 125358554284229) (lf 125358554284229)) (lf 69826438324271) (lf 3178861)) (node (node (lf 97318121824393) (lf 129750358917180) (lf 97318121824393) (lf 97318121824393)) (node (lf 14967038163) (lf 9445795923012080205892) (lf 14967038163) (lf 14967038163)) (lf 9298276040562678857908) (lf 1026913083681701928)) (node (node (lf 106114751766697) (lf 8707745983091911983112) (lf 106114751766697) (lf 106114751766697)) (lf 123710025195679) (lf 141304358887615) (lf 1135039057694261272)))) (node (node (node (node (lf 548899) (lf 1008923974744850460) (lf 548899) (lf 548899)) (node (lf 16443187381) (lf 6493947545257412608012) (lf 16443187381) (lf 16443187381)) (lf 15504023779) (lf 9482770506747171700928)) (node (node (lf 84023517438318590189256710) (lf 1008911882130030650) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592287) (lf 84667764539418) (lf 4362592287) (lf 4362592287)) (lf 9150666052579048063144) (lf 3309885)) (node (node (lf 1297071879068287000) (lf 792710508217499660) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1925339) (lf 999906875724562492) (lf 1925339) (lf 1925339)) (lf 141303419363565) (lf 3449251)) (node (node (lf 4094042157) (lf 130849870561360) (lf 4094042157) (lf 4094042157)) (node (lf 6376087579) (lf 8707908159957497610334) (lf 6376087579) (lf 6376087579)) (lf 1153058410315186360) (lf 109964048859200))) (node (node (node (lf 110512261243017) (lf 1080966176425066536) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 8707655913298387664908) (lf 1515577) (lf 1515577)) (lf 15638241507) (lf 3244301)) (node (node (lf 50031738724379) (lf 123159531028564) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592305) (lf 1071941381092147226) (lf 4362592305) (lf 4362592305)) (lf 1941613) (lf 3539279)) (node (node (lf 15369347241) (lf 1112516660705427468) (lf 15369347241) (lf 15369347241)) (node (lf 22549241934) (lf 1044957166320730172) (lf 22549241934) (lf 22549241934)) (lf 2023669) (lf 123155771842588)) (node (node (lf 3288719399) (lf 693629113432489992) (lf 3288719399) (lf 3288719399)) (lf 68725718605853) (lf 9372081034554964132026) (lf 16107962512))) (node (node (node (lf 11745353873) (lf 9297969755648862617644) (lf 11745353873) (lf 11745353873)) (node (lf 4094124059) (lf 8781532961585907662860) (lf 4094124059) (lf 4094124059)) (lf 61029942616163) (lf 3326241)) (node (node (lf 1946378253) (lf 1144050659827368056) (lf 1946378253) (lf 1946378253)) (node (lf 680003) (lf 1062946276330930224) (lf 680003) (lf 680003)) (lf 132507057627309) (lf 3162463)) (node (node (lf 1035923583082487970) (lf 1153018270220443696) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7852433477) (lf 8191345268403510935620) (lf 7852433477) (lf 7852433477)) (lf 8389566565) (lf 864776900026302492)) (node (node (lf 11215908654132681343016) (lf 9445525674049088651272) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8265136760400524181660) (lf 1153060609606975724) (lf 900814493674995736))) (node (node (node (lf 10537345171) (lf 1080969475362652206) (lf 10537345171) (lf 10537345171)) (node (lf 68723570860077) (lf 9445732841830971326476) (lf 68723570860077) (lf 68723570860077)) (lf 66527500754985) (lf 3260721)) (node (node (lf 2080595991) (lf 1112496869227397128) (lf 2080595991) (lf 2080595991)) (node (lf 1884360) (lf 8191345257408394657840) (lf 1884360) (lf 1884360)) (lf 13503584176538449985582) (lf 3309933)) (node (node (lf 15637815465) (lf 140746079264828) (lf 15637815465) (lf 15637815465)) (node (lf 1108007568553951382) (lf 1071977664975962192) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974935) (lf 810742500590780460)) (node (node (lf 132504104607889) (lf 999873890375827464) (lf 132504104607889) (lf 132504104607889)) (lf 122610245099679) (lf 9445881521099734106302) (lf 7084324429206577840156)))) (node (node (node (node (lf 4630585349) (lf 1135030261869674524) (lf 4630585349) (lf 4630585349)) (node (lf 1515699) (lf 8117261023746805940236) (lf 1515699) (lf 1515699)) (lf 15772442787) (lf 9482761497348356702400)) (node (node (lf 14429642899) (lf 1135030263882940474) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 1062934181703024666) (lf 8523341871) (lf 8523341871)) (lf 893035) (lf 3547567)) (node (node (lf 158333969596440) (lf 882782500765073420) (lf 158333969596440) (lf 158333969596440)) (node (lf 13758931085) (lf 1153029265336860732) (lf 13758931085) (lf 13758931085)) (lf 141303419363505) (lf 3375485)) (node (node (lf 7315365933) (lf 5682227753418909384712) (lf 7315365933) (lf 7315365933)) (lf 14832853203) (lf 8523833451) (lf 1135012668878323776))) (node (node (node (lf 109962438312073) (lf 1008922876038512680) (lf 109962438312073) (lf 109962438312073)) (node (lf 8120639529) (lf 76971183144972) (lf 8120639529) (lf 8120639529)) (lf 134706081112293) (lf 3277079)) (node (node (lf 10404369013426501156891) (lf 131956697792612) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8657575997) (lf 8707854079378573721626) (lf 8657575997) (lf 8657575997)) (lf 1639370194860933164) (lf 3260753)) (node (node (lf 125355869667490) (lf 1071933685114978316) (lf 125355869667490) (lf 125355869667490)) (node (lf 5839167571) (lf 1062977062656868412) (lf 5839167571) (lf 5839167571)) (lf 2007219) (lf 15034024003)) (node (node (lf 11879702695) (lf 8191047997842755108872) (lf 11879702695) (lf 11879702695)) (lf 12839492372788973043740) (lf 70926889492541) (lf 131956831551590))) (node (node (node (lf 1425566) (lf 9297996777246626889772) (lf 1425566) (lf 1425566)) (node (lf 138001528610971) (lf 1044912086343876620) (lf 138001528610971) (lf 138001528610971)) (lf 13208400242012188368934) (lf 3162411)) (node (node (lf 51129237069837) (lf 1135039062794535012) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463387459588) (lf 8117450194722365145136) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 139104127393965) (lf 3514795)) (node (node (lf 31339370061833) (lf 5369200691) (lf 31339370061833) (lf 31339370061833)) (node (lf 134705007206597) (lf 9445723865418042146884) (lf 134705007206597) (lf 134705007206597)) (lf 16712114405) (lf 1026906486611935260)) (node (node (lf 1369129474381414440) (lf 999873890375663624) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9298167940976408625308) (lf 1153060609204256988) (lf 1080969473886257176))) (node (node (node (lf 14295474323) (lf 1144046258425413678) (lf 14295474323) (lf 14295474323)) (node (lf 68723839311925) (lf 8781713105571002810380) (lf 68723839311925) (lf 68723839311925)) (lf 1621361843598311464) (lf 3391797)) (node (node (lf 10671579287) (lf 135798813491208) (lf 10671579287) (lf 10671579287)) (node (lf 13490495625) (lf 9445723854422925869104) (lf 13490495625) (lf 13490495625)) (lf 132507192090799) (lf 3285391)) (node (node (lf 101716705222793) (lf 990899676335603763) (lf 101716705222793) (lf 101716705222793)) (node (lf 8120868889) (lf 1071978764487606352) (lf 8120868889) (lf 8120868889)) (lf 2023639) (lf 131952939237420)) (node (node (lf 8855301943827363070096) (lf 1152996279988125704) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1008928926708973726) (lf 2105473) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 286725) (lf 900822190524940316) (lf 286725) (lf 286725)) (node (lf 1532083) (lf 9445723832432693313544) (lf 1532083) (lf 1532083)) (lf 15101313244) (lf 1729453183732744256)) (node (node (lf 14295670941) (lf 1080969475765305396) (lf 14295670941) (lf 14295670941)) (node (lf 68723570810925) (lf 792718202181648410) (lf 68723570810925) (lf 68723570810925)) (lf 136905372803303) (lf 3473719)) (node (node (lf 14966579351) (lf 1044933528968298504) (lf 14966579351) (lf 14966579351)) (node (lf 876623) (lf 8781695110963702595632) (lf 876623) (lf 876623)) (lf 131407411994799) (lf 3391859)) (node (node (lf 7181131821) (lf 135804450734160) (lf 7181131821) (lf 7181131821)) (node (lf 1794139) (lf 1153051255569743952) (lf 1794139) (lf 1794139)) (lf 141303956283577) (lf 109963243552820))) (node (node (node (lf 1188963496369373188) (lf 131956429013022) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466535) (lf 9445426597056309575692) (lf 1466535) (lf 1466535)) (lf 64328745951333) (lf 3211529)) (node (node (lf 204809) (lf 131956429291584) (lf 204809) (lf 204809)) (node (lf 12819325103) (lf 8560172040397571784730) (lf 12819325103) (lf 12819325103)) (lf 1007723) (lf 3293509)) (node (node (lf 1859747) (lf 135799081926668) (lf 1859747) (lf 1859747)) (node (lf 6376005711) (lf 130849266335804) (lf 6376005711) (lf 6376005711)) (lf 1153054011731837160) (lf 3383707)) (node (node (lf 59927477723149) (lf 8117197971152999383048) (lf 59927477723149) (lf 59927477723149)) (lf 14967070875) (lf 16980599003) (lf 126457260146790))) (node (node (node (lf 1206988891270258692) (lf 1080990365681238056) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12953526425) (lf 1071933684510588940) (lf 12953526425) (lf 12953526425)) (lf 15638241477) (lf 3326235)) (node (node (lf 120407194837147) (lf 1117015867252473942) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 8707908122574102265882) (lf 106115624272048) (lf 106115624272048)) (lf 139104127639781) (lf 3227993)) (node (node (lf 3154452519) (lf 1112496871911751728) (lf 3154452519) (lf 3154452519)) (node (lf 14430134419) (lf 1153052355081388092) (lf 14430134419) (lf 14430134419)) (lf 2056371) (lf 109961364504600)) (node (node (lf 1071961176731410598) (lf 7231916385199915925512) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 139103322218709) (lf 114852675792889672658288700) (lf 1144052853481914492))) (node (node (node (lf 96766755176584) (lf 131956429127724) (lf 96766755176584) (lf 96766755176584)) (node (lf 35738222026797) (lf 8560280119092047478796) (lf 35738222026797) (lf 35738222026797)) (lf 15638257831) (lf 3326251)) (node (node (lf 51131384569869) (lf 630578718045208584) (lf 51131384569869) (lf 51131384569869)) (node (lf 125908377215173) (lf 9445615768031868780592) (lf 125908377215173) (lf 125908377215173)) (lf 9298226494919463764140) (lf 3408231)) (node (node (lf 11879653543) (lf 122057803939900) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 8707908145663846449220) (lf 1761367) (lf 1761367)) (lf 16980549813) (lf 774711504548495400)) (node (node (lf 106114751783057) (lf 882780299124572168) (lf 106114751783057) (lf 106114751783057)) (lf 12913288357382577635358) (lf 115457138711701987074490430) (lf 131956428963864)))) (node (node (node (node (lf 548871) (lf 1008911880116764700) (lf 548871) (lf 548871)) (node (lf 11363716799950966136882) (lf 8707908112678497615880) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 6913040483) (lf 141303956250849)) (node (node (lf 116560313417874) (lf 1080989266974900276) (lf 116560313417874) (lf 116560313417874)) (node (lf 95509714816837451367415836) (lf 8781442897289941483546) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 136905372803301) (lf 3522875)) (node (node (lf 4362330141) (lf 693631311851765772) (lf 4362330141) (lf 4362330141)) (node (lf 1486246157188972610) (lf 9445804919216218685488) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1144046262788374702) (lf 3252619)) (node (node (lf 1342130966965354530) (lf 129754385449040) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241869851) (lf 8707908158857985982556) (lf 6241869851) (lf 6241869851)) (lf 9445854497302812360888) (lf 123157785739322))) (node (node (node (lf 92919001391241) (lf 1008905283852206120) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368215) (lf 8117360102938608271372) (lf 1368215) (lf 1368215)) (lf 13134604255219359170628) (lf 3326217)) (node (node (lf 101165338640520) (lf 1117024661869101120) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325167) (lf 999883785980477466) (lf 17114325167) (lf 17114325167)) (lf 16040943843) (lf 3260747)) (node (node (lf 12148121763) (lf 1112510063635562508) (lf 12148121763) (lf 12148121763)) (node (lf 22549241934) (lf 1062970465587003452) (lf 22549241934) (lf 22549241934)) (lf 1153054011597586608) (lf 3277185)) (node (node (lf 15906218125) (lf 8781280757807751200776) (lf 15906218125) (lf 15906218125)) (lf 1810525) (lf 17114816699) (lf 131955757809750))) (node (node (node (lf 112160656195725) (lf 6862999537914772619308) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622809) (lf 8191237151226128269324) (lf 16711622809) (lf 16711622809)) (lf 16443547845) (lf 3244321)) (node (node (lf 981886983818403986) (lf 138554573062268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1153027620231119024) (lf 990888681219260464) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132507057823917) (lf 3277149)) (node (node (lf 11745419427) (lf 135801497845808) (lf 11745419427) (lf 11745419427)) (node (lf 5704933445) (lf 1062957271447371844) (lf 5704933445) (lf 5704933445)) (lf 2007157) (lf 774704907478728732)) (node (node (lf 35737416622121) (lf 8560081958509419560968) (lf 35737416622121) (lf 35737416622121)) (lf 139103053717661) (lf 141304224653533) (lf 1008892088638734360))) (node (node (node (lf 1728659) (lf 1080990365949673516) (lf 1728659) (lf 1728659)) (node (lf 33539064504349) (lf 8560289126291302236172) (lf 33539064504349) (lf 33539064504349)) (lf 1908841) (lf 3178801)) (node (node (lf 14832345229) (lf 1112485874110955528) (lf 14832345229) (lf 14832345229)) (node (lf 125358554316997) (lf 1062946276331094064) (lf 125358554316997) (lf 125358554316997)) (lf 69826438291503) (lf 3195245)) (node (node (lf 128104984289447) (lf 135805524607036) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609976631447) (lf 999920069864292432) (lf 122609976631447) (lf 122609976631447)) (lf 991351) (lf 1035920282936459304)) (node (node (lf 106114751766673) (lf 8781532959386884407304) (lf 106114751766673) (lf 106114751766673)) (lf 123710025162911) (lf 140204578824415) (lf 1008898685977034780)))) (node (node (node (node (lf 1335443) (lf 1035951070067343388) (lf 1335443) (lf 1335443)) (node (lf 16443187381) (lf 693631312455745548) (lf 16443187381) (lf 16443187381)) (lf 15772459235) (lf 9482770506747171569856)) (node (node (lf 10671562903) (lf 1080969476167958586) (lf 10671562903) (lf 10671562903)) (node (lf 8523358271) (lf 990876586591354906) (lf 8523358271) (lf 8523358271)) (lf 9150666052578913616040) (lf 3326269)) (node (node (lf 158331687895064) (lf 1112485874379390988) (lf 158331687895064) (lf 158331687895064)) (node (lf 15705260236) (lf 1044942872669356092) (lf 15705260236) (lf 15705260236)) (lf 132507192107185) (lf 3473785)) (node (node (lf 3288702989) (lf 135805658841168) (lf 3288702989) (lf 3288702989)) (node (lf 6107586587) (lf 8781713150650979549278) (lf 6107586587) (lf 6107586587)) (lf 8523849851) (lf 123158188392512))) (node (node (node (lf 92369178460297) (lf 1008911880922071080) (lf 92369178460297) (lf 92369178460297)) (node (lf 4362543157) (lf 8781442889593360089100) (lf 4362543157) (lf 4362543157)) (lf 130307497681093) (lf 3260685)) (node (node (lf 50031738740763) (lf 16107962568) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575929) (lf 1153006175592775706) (lf 4362575929) (lf 4362575929)) (lf 68726792478821) (lf 3178833)) (node (node (lf 15369412777) (lf 1062926485121556492) (lf 15369412777) (lf 15369412777)) (node (lf 22549241934) (lf 1062971565098647612) (lf 22549241934) (lf 22549241934)) (lf 2056437) (lf 123156845584428)) (node (node (lf 4228259887) (lf 7231817306008113594376) (lf 4228259887) (lf 4228259887)) (lf 1567320846287716436) (lf 2072701) (lf 136354475409528))) (node (node (node (lf 11678236816) (lf 7084387488397454164012) (lf 11678236816) (lf 11678236816)) (node (lf 4228341787) (lf 9445615748240659480588) (lf 4228341787) (lf 4228341787)) (lf 61029942616103) (lf 3375401)) (node (node (lf 4093878299) (lf 1144052858850623612) (lf 4093878299) (lf 4093878299)) (node (lf 811075) (lf 1071953475719888944) (lf 811075) (lf 811075)) (lf 139104127590605) (lf 3211615)) (node (node (lf 1384489) (lf 1153019922709741616) (lf 1384489) (lf 1384489)) (node (lf 121510330785989) (lf 8560280149878373056580) (lf 121510330785989) (lf 121510330785989)) (lf 8389566517) (lf 109961632940060)) (node (node (lf 1369121227842879528) (lf 882780298319200264) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9298167940976811344028) (lf 1153060609606975708) (lf 1008901984243531800))) (node (node (node (lf 12147957907) (lf 123158725509166) (lf 12147957907) (lf 12147957907)) (node (lf 68723570860061) (lf 8707908114877520871436) (lf 68723570860061) (lf 68723570860061)) (lf 66527500738601) (lf 3309873)) (node (node (lf 4228112411) (lf 74772159815688) (lf 4228112411) (lf 4228112411)) (node (lf 15436792008) (lf 8560280138883256778800) (lf 15436792008) (lf 15436792008)) (lf 13503584176538181550126) (lf 3342701)) (node (node (lf 12416524425) (lf 140754065293372) (lf 12416524425) (lf 12416524425)) (node (lf 8120885333) (lf 1153042459476590672) (lf 8120885333) (lf 8120885333)) (lf 2040055) (lf 837764098355052588)) (node (node (lf 8855301943827497320616) (lf 1044909887320621064) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 140202699612319) (lf 9445881521099733975230) (lf 1008900885000323100)))) (node (node (node (node (lf 4630618117) (lf 1144037461124431900) (lf 4630618117) (lf 4630618117)) (node (lf 1564857) (lf 8191048000041778364428) (lf 1564857) (lf 1564857)) (lf 1053968771944571042) (lf 3252619)) (node (node (lf 14429708439) (lf 1080989267377553466) (lf 14429708439) (lf 14429708439)) (node (lf 12953575611) (lf 1071941381091983386) (lf 12953575611) (lf 12953575611)) (lf 7449960547) (lf 3178821)) (node (node (lf 1335331) (lf 1112496869495832588) (lf 1335331) (lf 1335331)) (node (lf 15906611405) (lf 120952453726268) (lf 15906611405) (lf 15906611405)) (lf 141303419347177) (lf 3391869)) (node (node (lf 7315234829) (lf 6493884492663606050824) (lf 7315234829) (lf 7315234829)) (lf 16846135515) (lf 8523833435) (lf 1144019868133081152))) (node (node (node (lf 1155085) (lf 1008923975550156840) (lf 1155085) (lf 1155085)) (node (lf 12953526453) (lf 990868890009960460) (lf 12953526453) (lf 12953526453)) (lf 130307766132933) (lf 3162395)) (node (node (lf 10404369013426366930962) (lf 136355549610104) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8657575985) (lf 8781641055673546145818) (lf 8657575985) (lf 8657575985)) (lf 1639378441399517228) (lf 3293521)) (node (node (lf 125356406538402) (lf 98416626106394) (lf 125356406538402) (lf 125356406538402)) (node (lf 6107603027) (lf 1071984262045827132) (lf 6107603027) (lf 6107603027)) (lf 2056439) (lf 16107962435)) (node (node (lf 12819243183) (lf 8559982879317617229832) (lf 12819243183) (lf 12819243183)) (lf 1567320846287667228) (lf 70926889361469) (lf 136355549151352))) (node (node (node (lf 9731940489) (lf 1008911881190506540) (lf 9731940489) (lf 9731940489)) (node (lf 104466155454618) (lf 1062926485121794060) (lf 104466155454618) (lf 104466155454618)) (lf 131407277777123) (lf 3195179)) (node (node (lf 51131384569883) (lf 1117024664419237990) (lf 51131384569883) (lf 51131384569883)) (node (lf 1459221259480481796) (lf 8191237171017337569328) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9298240007368016167116) (lf 3375461)) (node (node (lf 57727649128457) (lf 12013142076) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832804037) (lf 8560289157077627813956) (lf 14832804037) (lf 14832804037)) (lf 16712114389) (lf 1035913685866692636)) (node (node (lf 97318524526737) (lf 1044909887320457224) (lf 97318524526737) (lf 97318524526737)) (lf 1826911) (lf 2089087) (lf 123158725328920))) (node (node (node (lf 14295670931) (lf 7084387492795500675124) (lf 14295670931) (lf 14295670931)) (node (lf 35738221912093) (lf 9445795892225754628108) (lf 35738221912093) (lf 35738221912093)) (lf 132506789404901) (lf 3522869)) (node (node (lf 122606218076311) (lf 990866690986631176) (lf 122606218076311) (lf 122606218076311)) (node (lf 15638012041) (lf 8707863098672456384560) (lf 15638012041) (lf 15638012041)) (lf 140203907735783) (lf 3309935)) (node (node (lf 128105521225897) (lf 990899678147739716) (lf 128105521225897) (lf 128105521225897)) (node (lf 189124053745748) (lf 1153043558988234832) (lf 189124053745748) (lf 189124053745748)) (lf 2039929) (lf 1135001673762045996)) (node (node (lf 434227) (lf 8191345235418162102280) (lf 434227) (lf 434227)) (lf 1144037465621479582) (lf 70927023841401) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 548869) (lf 1008908581581832220) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 8560289124092278980616) (lf 1466531) (lf 1466531)) (lf 140752589668572) (lf 141304359002361)) (node (node (lf 98966516727954) (lf 9298023803242437673012) (lf 98966516727954) (lf 98966516727954)) (node (lf 68723570810909) (lf 8117360110635189665818) (lf 68723570810909) (lf 68723570810909)) (lf 132506789404873) (lf 3506487)) (node (node (lf 14966841503) (lf 1044909888327450632) (lf 14966841503) (lf 14966841503)) (node (lf 745539) (lf 9445777897618454413360) (lf 745539) (lf 745539)) (lf 140203773452463) (lf 3424627)) (node (node (lf 1342104577880981538) (lf 122057803939920) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376104027) (lf 1153052355081388112) (lf 6376104027) (lf 6376104027)) (lf 136905641238713) (lf 123157383086132))) (node (node (node (lf 1188972292462395396) (lf 1144037461258649630) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564839) (lf 792710504258076684) (lf 1564839) (lf 1564839)) (lf 59930430971973) (lf 3227913)) (node (node (lf 466969) (lf 1117015865776078912) (lf 466969) (lf 466969)) (node (lf 12819325087) (lf 8707745992987516633114) (lf 12819325087) (lf 12819325087)) (lf 16040960235) (lf 3342661)) (node (node (lf 11611218083) (lf 990868890009886732) (lf 11611218083) (lf 11611218083)) (node (lf 7449747535) (lf 140746078945340) (lf 7449747535) (lf 7449747535)) (lf 1085498367919587504) (lf 3408255)) (node (node (lf 11879686285) (lf 8190984947447971807240) (lf 11879686285) (lf 11879686285)) (lf 14698569883) (lf 16980598971) (lf 16107765904))) (node (node (node (lf 95118293082253) (lf 1117024660258488360) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711688377) (lf 1152998479011217420) (lf 16711688377) (lf 16711688377)) (lf 134706081079493) (lf 3490079)) (node (node (lf 837756402579759250) (lf 131956697989220) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1153027620231119024) (lf 8781713113267584204826) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 139104127639725) (lf 3178845)) (node (node (lf 6912548903) (lf 96762392371248) (lf 6912548903) (lf 6912548903)) (node (lf 981902380739747986) (lf 990899676335702084) (lf 981902380739747986) (lf 981902380739747986)) (lf 1859795) (lf 123155504037912)) (node (node (lf 1450033) (lf 792708306576998408) (lf 1450033) (lf 1450033)) (lf 123709890928797) (lf 141304224768237) (lf 6346382606463792283672))) (node (node (node (lf 1204243) (lf 1117015864433901612) (lf 1204243) (lf 1204243)) (node (lf 35738222026781) (lf 8707854071681992327180) (lf 35738222026781) (lf 35738222026781)) (lf 16040911075) (lf 3359023)) (node (node (lf 10537361549) (lf 806221308240166920) (lf 10537361549) (lf 10537361549)) (node (lf 116561924391109) (lf 990888681219424304) (lf 116561924391109) (lf 116561924391109)) (lf 9298240007367613317292) (lf 3457383)) (node (node (lf 11342766217) (lf 129749620326451) (lf 11342766217) (lf 11342766217)) (node (lf 6376054807) (lf 8781695121958818873412) (lf 6376054807) (lf 6376054807)) (lf 16443547861) (lf 109962438246440)) (node (node (lf 132504104607919) (lf 8117450172732132589576) (lf 132504104607919) (lf 132504104607919)) (lf 12913288357382577569822) (lf 141304358985967) (lf 1117015863091724312)))) (node (node (node (node (lf 286739) (lf 9298023790048298139676) (lf 286739) (lf 286739)) (node (lf 1387172460663054386) (lf 8781695088973470040072) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 7181475939) (lf 141303419248833)) (node (node (lf 116560313417880) (lf 1117024661063794740) (lf 116560313417880) (lf 116560313417880)) (node (lf 95509714830349899516968988) (lf 9445525683944693301274) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 136904835899561) (lf 3178813)) (node (node (lf 4362330137) (lf 792710503654096908) (lf 4362330137) (lf 4362330137)) (node (lf 1794253) (lf 107757508788284) (lf 1794253) (lf 1794253)) (lf 1144046262788341934) (lf 3375481)) (node (node (lf 1342130966965370914) (lf 135805524607056) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6376087635) (lf 8781695135152958406748) (lf 6376087635) (lf 6376087635)) (lf 1153058410315284664) (lf 131953878761530))) (node (node (node (lf 110511187435657) (lf 1080962877890134056) (lf 110511187435657) (lf 110511187435657)) (node (lf 2023591) (lf 8191147079233580695564) (lf 2023591) (lf 2023591)) (lf 130307766132963) (lf 3178765)) (node (node (lf 1269787) (lf 1135039060378615872) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1044919782925271066) (lf 17114325151) (lf 17114325151)) (lf 16846282987) (lf 3293515)) (node (node (lf 15369347235) (lf 1044912086343639052) (lf 15369347235) (lf 15369347235)) (node (lf 22549241934) (lf 1071977664975962172) (lf 22549241934) (lf 22549241934)) (lf 811091) (lf 102264245608506)) (node (node (lf 129754184654988) (lf 9445363544462503018504) (lf 129754184654988) (lf 129754184654988)) (lf 68725718605909) (lf 16846250171) (lf 125359359131748))) (node (node (node (lf 112161729937549) (lf 7084360466799689891884) (lf 112161729937549) (lf 112161729937549)) (node (lf 9150449853405299277976) (lf 8560172032700990390284) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9003074085041039229124) (lf 3277089)) (node (node (lf 981886983952621714) (lf 139654084690046) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140750441873584) (lf 999895880608219184) (lf 140750441873584) (lf 140750441873584)) (lf 139104396091597) (lf 3293533)) (node (node (lf 15503515811) (lf 1112511165563125808) (lf 15503515811) (lf 15503515811)) (node (lf 6241820741) (lf 1071964470836330564) (lf 6241820741) (lf 6241820741)) (lf 8121131109) (lf 810733704497758236)) (node (node (lf 35737416605737) (lf 8707655911099364409352) (lf 35737416605737) (lf 35737416605737)) (lf 139103053652125) (lf 139104664527069) (lf 1080950782188306456))) (node (node (node (lf 10403111059) (lf 1135039059036438572) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 8707863078881247084556) (lf 68723570860085) (lf 68723570860085)) (lf 66527500755045) (lf 3211569)) (node (node (lf 120956816408716) (lf 98415417982984) (lf 120956816408716) (lf 120956816408716)) (node (lf 15503909065) (lf 1071953475720052784) (lf 15503909065) (lf 15503909065)) (lf 13503584176538450182222) (lf 3244397)) (node (node (lf 12416589993) (lf 140746078781491) (lf 12416589993) (lf 12416589993)) (node (lf 14430134423) (lf 1044956066809086032) (lf 14430134423) (lf 14430134423)) (lf 1040503) (lf 131952670801960)) (node (node (lf 132503030833297) (lf 9445615746041636225032) (lf 132503030833297) (lf 132503030833297)) (lf 140202833862815) (lf 140204578824383) (lf 6641602571436743295004)))) (node (node (node (node (lf 1327250) (lf 131956428996636) (lf 1327250) (lf 1327250)) (node (lf 2007221) (lf 7231817308207136849932) (lf 2007221) (lf 2007221)) (lf 15772475619) (lf 9482770506746634698944)) (node (node (lf 14429659287) (lf 9298023806540972556346) (lf 14429659287) (lf 14429659287)) (node (lf 4228341807) (lf 999883785980313626) (lf 4228341807) (lf 4228341807)) (lf 1925227) (lf 3350935)) (node (node (lf 158333969612828) (lf 76969840893964) (lf 158333969612828) (lf 158333969612828)) (node (lf 14832738501) (lf 1062957271447273532) (lf 14832738501) (lf 14832738501)) (lf 141303419363561) (lf 3187075)) (node (node (lf 7315267629) (lf 1071986461069115443) (lf 7315267629) (lf 7315267629)) (node (lf 8255135771) (lf 9445804944504986124382) (lf 8255135771) (lf 8255135771)) (lf 8389615707) (lf 131954281414720))) (node (node (node (lf 109961364504713) (lf 123158725460008) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639541) (lf 9445525676248111906828) (lf 8120639541) (lf 8120639541)) (lf 15906676963) (lf 3293453)) (node (node (lf 10404224882845128286226) (lf 136354475868280) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362575921) (lf 8191345245313766752282) (lf 4362575921) (lf 4362575921)) (lf 68726792429613) (lf 3211601)) (node (node (lf 15369412781) (lf 1062926485860220940) (lf 15369412781) (lf 15369412781)) (node (lf 2752593) (lf 1071978764487606332) (lf 2752593) (lf 2752593)) (lf 2007267) (lf 123156979802158)) (node (node (lf 7449485359) (lf 693629114774667272) (lf 7449485359) (lf 7449485359)) (lf 1567303803656110108) (lf 68727732019293) (lf 138553498665084))) (node (node (node (lf 1294480) (lf 1008908582655574060) (lf 1294480) (lf 1294480)) (node (lf 8254873627) (lf 990868890010124300) (lf 8254873627) (lf 8254873627)) (lf 108203214782563847118798886) (lf 3457321)) (node (node (lf 6241361947) (lf 1080990369707769956) (lf 6241361947) (lf 6241361947)) (node (lf 1613893) (lf 1153018270220517424) (lf 1613893) (lf 1613893)) (lf 139104127590573) (lf 3318163)) (node (node (lf 26940786663433) (lf 1153018270221000752) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832804051) (lf 8707854102468317904964) (lf 14832804051) (lf 14832804051)) (lf 7852564565) (lf 954848892573876252)) (node (node (lf 1369129474381430828) (lf 74772159889416) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9298167940976811278492) (lf 1153060609606910172) (lf 1080966175351324696))) (node (node (node (lf 14295441555) (lf 131956429144110) (lf 14295441555) (lf 14295441555)) (node (lf 35738221977645) (lf 8781695091172493295628) (lf 35738221977645) (lf 35738221977645)) (lf 1621361843598311524) (lf 3326257)) (node (node (lf 6375596059) (lf 98415418146824) (lf 6375596059) (lf 6375596059)) (node (lf 1884374) (lf 8707854091473201627184) (lf 1884374) (lf 1884374)) (lf 132507192090855) (lf 3162479)) (node (node (lf 15637881001) (lf 107760126132292) (lf 15637881001) (lf 15637881001)) (node (lf 5839167513) (lf 1044957166320730192) (lf 5839167513) (lf 5839167513)) (lf 2089207) (lf 864785696119324716)) (node (node (lf 8855234388183685070992) (lf 1062924286098538504) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 140202699579551) (lf 9445881518900173848766) (lf 1080958479038251036)))) (node (node (node (node (lf 1543577607) (lf 1117024659453181980) (lf 1543577607) (lf 1543577607)) (node (lf 1515687) (lf 8559982881516640485388) (lf 1515687) (lf 1515687)) (lf 1876069) (lf 3318163)) (node (node (lf 963857191877664914) (lf 1117024661466447930) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953575599) (lf 1153006175592611866) (lf 12953575599) (lf 12953575599)) (lf 8255299691) (lf 3195205)) (node (node (lf 319523) (lf 76971183071244) (lf 319523) (lf 319523)) (node (lf 14832738445) (lf 122052099571772) (lf 14832738445) (lf 14832738445)) (lf 132507057856689) (lf 3416479)) (node (node (lf 33538393350157) (lf 630578718649188360) (lf 33538393350157) (lf 33538393350157)) (lf 14832853147) (lf 8523833403) (lf 116561655496788))) (node (node (node (lf 147336437276676) (lf 131956429094952) (lf 147336437276676) (lf 147336437276676)) (node (lf 12416622745) (lf 999876089398919180) (lf 12416622745) (lf 12416622745)) (lf 15906709733) (lf 3195163)) (node (node (lf 10404369013426501148690) (lf 1008923978502946900) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 96718788228421268288241712) (lf 9445723842328297963546) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13429788191944845590572) (lf 3342673)) (node (node (lf 125356406571170) (lf 135800021450778) (lf 125356406571170) (lf 125356406571170)) (node (lf 14430150867) (lf 1153049056546455612) (lf 14430150867) (lf 14430150867)) (lf 2023635) (lf 136355548954691)) (node (node (lf 16040468655) (lf 8707556831907562078216) (lf 16040468655) (lf 16040468655)) (lf 123709890978005) (lf 68727329366109) (lf 138554572406908))) (node (node (node (lf 11879456909) (lf 1080969475228434476) (lf 11879456909) (lf 11879456909)) (node (lf 137451705688242) (lf 1071933684510752780) (lf 137451705688242) (lf 137451705688242)) (lf 15638257891) (lf 3244331)) (node (node (lf 4093878285) (lf 1135043461646352504) (lf 4093878285) (lf 4093878285)) (node (lf 11953940565910645915652) (lf 8560172052492199690288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9298240007368016167084) (lf 3391845)) (node (node (lf 57728185999369) (lf 7986610236) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482325) (lf 8707863109667572662340) (lf 16443482325) (lf 16443482325)) (lf 16712114357) (lf 131951865495580)) (node (node (lf 132503030849709) (lf 1062924286098374664) (lf 132503030849709) (lf 132503030849709)) (lf 69825364451415) (lf 70927023726687) (lf 131954818351128))) (node (node (node (lf 12147990681) (lf 1008908583192444980) (lf 12147990681) (lf 12147990681)) (node (lf 68723839311917) (lf 9445804899425009385484) (lf 68723839311917) (lf 68723839311917)) (lf 136904835916005) (lf 3359031)) (node (node (lf 12819095707) (lf 990890333439754248) (lf 12819095707) (lf 12819095707)) (node (lf 128106595131529) (lf 8781650074967428808752) (lf 128106595131529) (lf 128106595131529)) (lf 132507192058031) (lf 3342703)) (node (node (lf 128104984289417) (lf 1062957276212330564) (lf 128104984289417) (lf 128104984289417)) (node (lf 189121772027928) (lf 1062977062656868432) (lf 189121772027928) (lf 189121772027928)) (lf 8658034793) (lf 131953073455150)) (node (node (lf 483379) (lf 8560280116893024223240) (lf 483379) (lf 483379)) (lf 1144036915530088606) (lf 70927023841345) (lf 1008905283046899740))))))
set_option maxRecDepth 524288 in
private def p31166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37450e4d2781b2039455b4d258b5617d2691c5c10979348610e81c49a3f2f3c0eb4d1d8c621c643128d1b814a009268cc0df01aa038c50d4c77860a0c0c2e08c769a2f19bc0ed4d15800a0622689c21f0389344615b81d68cef1a5c33b4d0f842204e2686cba713e1342e19f854a9a1308c4683c1751a0b02ac01a4c7798ee12f2681cc87164d1c16382853099eb0c0c67a4c5998b2203a67dccfb01793406073806b011933fe06a80e3155533f612989b68db7094c55a46478db6191a67dc00f031933e6002818c99ef035450c4cf5851602ec5d4868e99e70bfc6184cf1883e12ea677c6fb0c5133b600e84270c3933ae1a483b699d3049c01a4ce782ba3396052800099c703dc670c0a50229337e181834f19bb0cdc66dc3b719b331ec35b4c6182023182376c6ed0e321ada66bc0e118bd33561a483d899a700740154cc1803200ae62e804080530c5c6604001805600040144cd181ca333e1a78c0c999b23741228ccb84520b12313c6270e1a19c2609cbc7084e304a664c35d05d9330666083d0998f0d6c1aa8cb0998b025446e4cc38c6a320408d4cc186b60d546594cbf8292071265ec69f0c95097e102825e9977002c012463d8c7a1c5c3244cb980ba016265bc05d17b9316e02e80388ca7316c3294cb58d2e194a659c315196312bc256854a995f0adc08b4cad992a094c3308641017532ae0d8818a8ef306bc3bc4ca9842208c2653c1b118c703c402d467598c618dc31886d70e3219d43258ca583ae06c4644cc8900b5328e0cb84bc976b2ed43764ca18142022264fc5e90a19169e2d3825e993b029408d4c998e32326264dcc930979326637684bc992f0914162465b8516196c38b868e992b0c1463a4c9397961baa648c0ab0461323e0d7877a991b1bc414586918df61a4231cc6970c71322e06c8042991303c408b4c87857a045a642c5170bce1432641c11719031bec3274c7f8cde075a63ec65b0e2e19b263dc7190d9131e606e83b898ef1bc45e183b898eb094c0c54c71873217a46384c73873231c620083fc98df017402b4c6d81c60ee2635c31b18d311141744c6780d6176a632c6ed0e32314a631c0df0085318603583a50191317e0218c5d8c72316e34b86bf066d316643080470f35315e00c804098ab30ec35e4c538d6e0cda628c31108c214642854c4f82ea00ea2c3c5870a953136105813c8c831bec3204c4b85f60bca5d3c5c1034a039425e8ba70085312625e8c478de61b3a622c209040e005a621cba7097931060ae883897a300640ae8bd0987f118417c82f2987b16d425e4c3b8dae19d261cc6bf0da230de1978303076d30d65d182f283030604619c0ab007530c618b835d05cd2e6e0a38b9a8de71b5c3794c2f86360142124c24901590fee18983fa985b026c1b945f58aee17d2615c06b002d30a6125818284bb081412e46b18d620c32613c69f0d6d309600e8c23808230861978c1f8c721a5c35f425d854e09722c7c5750b1d12462ba8490983b009c60dc70d0c4d164e2ba859298331c643764c1781c22a1a12cc1ff04b11c8e3928722982b302c020469f8e321a7a609cbe105b930465d4862e981b0b4427cc01d181a00fa248c49109f1303e1688041181b0b6c605c6390d2e1a9a604c6d30e2e1ad2603c575091e16325d8c2ad0a1519f60b0821917621952310c6210cf908360fe820c980b15dc2d085f08caf1c0432b47118ac2175233dc67b0e21300e08a8c018c622ffe38c864a97fb15942ea4bfb9572034c532444f8826113a373c7010dcd1c0e2ba855f04821632311c6230e0614c233dc71f0cf519fe311867f043115162a282308dc71b8c392865497f3067424d84bc8d831c943604bf78246054a2edc39f0191175e2ed85350bad2fd610285a704c12fce2bd8097067e0dca3f3c5750ab61f9a5f8c20504b92fbe2ba8bee9077158c2ec42cf8aea20ea0a7c579029e106423542cb859e08741654bef849615742c848e1915a237c2ff88e097db01ac0644beb8ace113a5f4c24903052f9e040804c85830b0c16082308dd32f2421386a508f2187e30f86e897cb06b4190804e97c72f1c5e48be18dde2f7e38686a0858f089c1634bdd863e03b40264bdb848e164a361c00d00020b6c1c186838d3e1c6436146698372086433487130d052f662ba84f88e570c6c02744f98496164a1f8c57b09f20c541a183f10b560dcc11485f48cd714d42a183628bcb069c027429b8ade0a6c2f281b90e561c043354841812e02b23f3c24b0b211f863f087e6907b09342c9483b849a16423f1c841107a0dd441d47e18fc60dd43f04bd782a2104c2354bd58ab6162a5e9c09d07ee0abc1b985430be92f4602081d5179f18c438c866e979b015c02c8039006e0274155824917452f2e38b865a97930b44213801b05b9187602086330c3a1a8416e4bc7884e12ea5e2c63517871bec3664bc18ac2152a331c61f0cc52efe2538314977b0e842a5465d8e3219725ddc3a506292ee625081b703110b3612282cc976f1c7c3824bb58e3218925d9c49b09752ec6392867e975f196c38b862e975b05e401c4bab860a06225d4c7170c792e9e37986d70c6d2e960398016974715e40a58230974304ac00b4b9f86360ba246ec2450159211e46e8471108d2e760a5846a82fb025c1b9416d82fa05b41184b9b881a115a093c127002d) (ReplayFast.packedGroup 6 0x97a702cdf701191a8651d89d7003225744b08e05161e0db4549839f01d201ac5f680cd002e03ec07f81230462097c10885af011a0c541a4831d0d420b6a71dc19d0c7201021b6ca3b13ae029400c895b12be034c606803f06a60d3431b862f0c6618d43318ba918362f7c6408d1b00020b740058009003e00847128b1f06da0c74591849b1c750db61cc841f02aa28ec4eb801901a600fc31a8c810c6e198c606834d06a60d24052895d12b6257c4b08315092e38c471d8b2306da38f6078811486db005c091805700b601940de81a90282084410b82311bce0db41a34e3b81a6108c708819d1be6062411c81b11c6b318c0894e3187320054036813d042e01e46f383d31c620f62702ce35073e03a47024e359ace0c5c51d89d7003225744b08a9301a61c3421c8d3b062a00fc31b86f31c6938e60368e3786d60d1a71ac49708962c8c20f8e33833a12ea718c4010b46174a717c0a1022938b602b805b00ca06fc5ce4e2b8262005a650c067194138a603380b89c4f08740844e2581ee0e4c05c4e23836206fc59284a1031137f618c8dfc9c430c3c1d483a71c3f11341764d3d81fe34f270ec06b1c37380c5f64e198352050270bcde70629385637d83fe9c27102c3db4e11893606740c68baf975e010a707c0a904613836153825e9c17126425d4e09863a173c1af83d89c0f0c542538b249c0b01ac6fd8bec9c070f640668e01854e08126ffcdd70a9537f62258d9e9bf70bec1ae8df98112023404a8df7847e02b26fac01d084e37a66f4803e9b1b107c6c64df384aa095c5db4df1864206b40284dd98abe37626f7c0871bdb04a400b4deb810e15a40444de998160b726f3c4ab1bcb12a42a54de39a76152c25583149bc31aa436a4ddf86320c526eec4a10d5136d618c8db49bb7129c28887049bb309042c74dd780da0d1a6eac0150275374e6958dd1832a01026e7c319086a111c1728d3b07b2131418a4dcd874e152a6e5c6e50dae10aa6e4c31d09ba371e2e78d3b0629371609d80150111370e15282049b3f129c0d48d9e9b83112c3864dbf82ea00d26dec5c90a9536ee18e8db98b9a13726dbc31905f636d622582e89b6706ac3954db1870a0e643588329163d36be61d81d49b5b18bc02245f988960bb22d6c61b0c3216842fc42a9855216b42fc4dab882611aa6d4c42b0dc21aaa6d3c6e70d01369619f83729b4705546d0c0850281367e28a84e09b3b19041864d9b894e14442704d99870e0eda6cbc639007d36562b185d49b2713941e682ec9b2305e401a4d8f8132005a6c6c5b5097d362e18f80509b1316e425e4d8785ce00dc6c2cbf305e135fe6bf81889b071b1c1db4d81834e012a6bfc6650d6135f629181a702e607ea6bdc31b009935e620f8427161e0bec1754d77999e2c3a6bac0db008510ce09284329ae70b940454d71837a097a6b7cb0f1adb0074676c34f05b533260918016990b0e3405d4c2d86b2152a5cdc4bd0e5b0c2c1dc444d887211342a5472588d22fda38fc44109e11c665d4838d0e3202e238ecba9071a02f438cc0110d091c5e128818c8e27006401f470d862e3322385c01d05b507e60b681f88e13126c342470785f230c2382c4610a1511760d18c56886710cc22e841c8e0305e401d46fb8b5a0aa412f46ad88c20bca0b5c16b02f608c234dc31705d1178e04a80ac8bc30b446764581895e32122b9c571173511662b8845888b715c422d44578ae2115a16dc2d105b50b7e16882de85b30b4416c42dd85a20b721b4c57306d115b62b685808b4f15bc2f1420f8ade17820fec1fd041d081610285a68d1b1a6c34646598d36196234bc7130d591a5634b86948ccb1a5c33246458d2e1912354c7190d511b8638086e08def1c7c38246df8e3e1c7236bc71f0dbd199e39286668d271b5c34940938df6024a369c6fb0e591b1638686c48d0b1c5c34246b38e2e1bda357c7170da514c638585308d5b1c1c29846ab8e1214c2195c6b306550c36356830c8d531aac18646878d5e0c32342c6a90619086634382188d031a1410c463b8d020862049c63b0125301e1a28c2c97b7092c6034bd38aee2f4a41ec57510792f562ba8bd497af15d45ed4b9d8af22f5a2f8c5770be1098610282608bf315dc2fc45f38aee17ca2c8c5750b2116362ba858c8b1715d42c545f78aee17da3f3c579173911ae2bc846a82fb15ec0be43738af60dca247c48f0fcd35ae10880869ad31a7c3124d67862e0d6c6b2c44d05d934ee1ce8d3a82e305c401a4d6383762fda37ec1bb0461110636b86fc886310c4220854a9ac3177c2794d5f837e142a318c7190c611a86350870d0c66357a318c6311ab9357e5918d5d833a01026adc49909e5356620f84c09aaf06740214d5585ba354e5f084ba9aa300646a7462d8d2e18b26a7cc21007d35362d18d4b8ac2174a6a4c3031a8f17041dc4bb7843214c45db8680995b0c0c6564d4582ee08c26a1c1af028135060e080589a7f15842ec4d3d81f608c269dc39b0a9534e600780bc8c3b007430e4d3799621422623cc47097d33de06f8cf699df198c321468984321a6c344463f8e3218fa327c00119de193a69ac01501152ffe08d86c997fe1b22366ccef0d9934ce08080569a6334bc50a80d7147934be06980e1152934b60ae80009a571c643184d1d9a3a00fa694c6cd0df61a8a693cd2714c6)) (q (ReplayFast.packedGroup 6 0x3a045908e9385f231aa740c15d000218ac3148c3b1902075465381149b0f097c2d783148d9b0db407680e7163a2a4c3668b1f1b0e3a045874e559bc20f8a6c3c6cd06da0c6c72a89d700ba361a72ac36d01ce2a4c3668b1f01ee03b458e838d014a0454325864d0c7e306c05c80031ca93a462da84e49d1f02840454e7d8d0a39f2366c36d12ba2584366805d1cda31bc65c81051a1205340a48e8d974a00d2366c36d01da2c740738a93071a275c3668e87161d3a2e00b8079027d3a260cb8dee9d0f006c733c34f1a5335ac69482da976b1bf43e9c10500ad1b364eb87d316460db40768b1d014a0c6c0738a93071a36d422582f905da2c841a48e4d076e1b3400047d393ae0db4733805f008e2b2c052819706da0c6c0768b1d01ce2a4c1c68bb5069202041db87d30d960be460d8b211c9a00025dac19709360db418d82e705da0be420f8b211c9a2ed40004e6793ae029402c81b100ae03c41b6872b032203b458e80e715260e3424d8e670c960452733c63f0cba399c05c4e8587460e846b74e83871a35aa740c34f1cff398c00184f89cfb1b1c6b54e7b978635aa681cd6b0d8e1b2c5d48bdf0172000c16d4c99892e0db4076805103220e641e983d91a0616d4263864b19322c8a73ccdf11645340e2008d029cef340409b8c2e9b9f126c3544d4d98620d74386839901da0f4c1ec8dcf062a10046a64e7581ce39c2739c6eb097539c60d38c2e9cdf31bc1558cb89cdb041c6374e6b8936065c0c44e6989360622700c0cd1c020322731ce6305b52f361798bcd05e1399e00781889ccb0c7c075804c9cc734a46cc4e61846e15b272fc22d038938fe07f8e3e9cbb0f5c1e985630b46152a72ac009004939361b6815d1596391602f85e49c0f0a9c0664df58d5e0f8a6c3c2fb1b0d360e0808c6e80c7018c6bcc1ab009d35de1d483a71add2ed65da84ba9adf10d4223854a9ad70d3c1db4d0585f630c251dc0610dfa05ac682468385b61a0c1bf44f9871a38945d48d8286db0db451d895d12c235dc0358017024613e406880e1163a176c07d80ff04621f2e0558d6a89f328ec4b0895d06da05c45658d77032a13e417887cb163a010c3198bdf1af235ba6f7c49b178d35e627c836d12c225740b88acb147635dc0358195002e047417880430c6e198c5dc8b250d5a2c843798db71646126c0c484bb036235e402d8359020203ec1b947cb80d60e7c07480cd17da040407d80ff0f9513e651d896112ba0db40b88acb1aee01ac0ca8017023a0bf417d8b21161e37d4168801d1646011427c8637069e198c58e8bb9073e0c747034d7786da28ec4ae89611526034c0b88acb1aee18d401f8043003a068c5878db7164535de7268b1d06da35dc05480ab01422a4c1c68a3b1c8a0bcc4b0895d01a632045e18115076e03c41a4834f00b62c3c0a882eb046211140e18b9c9aef2a4c7268b1d071a28ec0778e4512c225741b681711596034c01d81551bde019c72a8b231b6a35da72ac1a3008618dc3178c3b1752075465380b89c9b391451d8a9301a630c4587801d007e18d46408e5d0142393458f80f70229393672e8a3b12c225741b68171159639345918195063a2a4c0698e4518622c3c00e803f0c6e198c178839906d62efc18a8b251bce39540398e089cbb3934591831d147639146188b0f05a20db417982f112c22a4c069803b02f213e41a48e5f0732301c72e4e5f977e0c5425487e69cbb005c094808a9c9b28ec4b0895d06da05c45658a9301a639146188b0f003a00fc31b8c3b0c5e0b4417981a31bea2c84356817903021194592803b093202a41188e4d163e396e1c98e5986521a12726c10700b606c415681d718e60af45934e45947625844ae836d02e22b2c54980d305fa0bec5908b0f05a200746fa803f09f22c8c31b862f0c660d241a7866317522f7c58e82dd063a065420f8e45005e00c4726838507262efc18a8b1f164a38c472a4e4594760db417d8b0f1526034c00e803f0c6a320402b80f11c5e015c1b6805905560bec5878a3b003a2a4c069896112ba05c4565803f0c662f7c16e841f05fa2c846fa8b2305a213e41a78b1d032a0c743178ba90c6e198c1a480351c9a059c1c28bbf038905c60308e4502e11bf602b86fd00b10d1e1a3854a9caf0a9412f4e55802e394e08e8bb89ca307040e182309c9f0d5c6f34e4d95260c744ae89611c9a005c045811d024a085c5dc8d3b1c0d39361b6895d12c2019c71280b9163e03c41cc8057062a00c4718417180c205c2725c05b1c930414723c1070461391602b8059015602a437ec2ab0df9390e1a48d989c5b152c1d483149c4707344144df781d21a8603580cc86db28ec4eb801906da2c74070803f014a18d4640811501e2015c032805b03ba078431b8663199e2c3c35082f31b6a2c8c0ce8e23023a04ec2228e2c8d4328ec4eb801906da2c74070803f0c66306c052863519020454078805700ca016c0e381dd03c207a408d82930c6e198c6678b0f12b6257c17c8d1b00022c84005801f004208e4711867f033a1a6459182bf089617ec2bf814108161c0c465436d8d4228ec1b680d101a62a4c1cf806b17da033408080fb01fe0bc43e5c3730a86097a1b6c6a113ae029451d8e43161e30341a4836d15260e7c074806b17da1f2c04680fb1bed390e3508c309c830c540668e3f8b5e) (ReplayFast.packedGroup 6 0x22fa45dc08f0112080c71a4839907222ec23a88bc9ddb126419386849dd712645d34ee981e20d941f44b25964a0cca773cbc5076d37d61c980f71bea18ba772c32519da3b8e1c383250d513b861c683db81ae35aa1eac3d5061e0f6a76fc2ab03893b7606981a300853b6e04a80369db300746f74ed797860ef2621cc4300893b5617d8bcc9da70c840264ed189360632767c34f1d9b0cbc61382da9d97007401f4ec98cae1aaa763ccd90665018e19080629d8b051c238816289cf17dc2f8821d0a6a163a26fc4df0622139a761c4ff1d8305442354ebf874a032a75ec017188a05341184ebb8b46169418a4eb9849a02b275bc1b703153ad617e86ac9d670c5c18a461d85a21872107c595041d3ac613d820c9d5f2f245f18bdf060a1ae41984ead8b4217d2755c38707713aa61cc83149d4f14542854ea586620c1425d4ea3864e0cc2750c5e90a1d3a7e0d380509d3b03846a74e9b8b6a0f422f9c4970b6a138a1fdc6850dd612f21fcc3fb07f20abc2f94e079c0e2fb274cc31309c13a5e1ac8de69d0303b40284e7986c230b2726c0e717d938c6078825f019d2c865908d1a9c5b308470cc0191bdf038401f4b2196420cba38bc65d1a56126c0ce86a900820e140028717019933e632e8d2b093606743548043008202cc67c4de5861a2f0c1da4db189ce13842d18de49aab11141764d4d81e231c2676c6b7065d313e25584a906b60d542a54c138de612ea592c6850d692c8e35a832c964318b435f4b1d8b9a0f42587c44b1c312b2e10280ce9527307c01f49d79bae32c24b0c6f30d7a0cc24aec38d0d511b0e20982f286db02ac62740bf88020f5a05ac0bf13ae0db405a80d112ba25845928b0f18260c3c18f8321163a2c8c06b849b152601ac5f68017019a047412882a70d862b2c0cb818d17961bac6f78b2105fa060417882f3013a326e2328230982702fc4eb836d016a03445dbc05d00992c9605f89d706da02d40688c2f05f630c45cf8b1d01ae2a4c58fc06b025e005a4afc2d11825256e09b808e817f0db405f80b501a20c7c58e830f01ae2a4c5f6806b019a0a9c12f831b12ba258407d8017024619ac11882111a011b3600d8cec8d870db405a832b81a23a5205fc6cd161e02fc549836d016a03440358051002e0474630804d00be2b2c0c8801b1be204b45918d01010e126c5f1834917e62c8416d82f70d4a11845924257894e143205fc0b501ae2c741b680d1009a017c565805103221b34587801b12b6257c6f88b2309362f8c59080a50656346c000800b003e00840ad80bf0c96197434f8e6b031a0b7416d81b504ae108c214834d176d02fe004800b016a03441b68df11646126c06b8b1d00a20644168895b12be326c1c28399163e03dc08c82bd0566073433f8e6b1aaa1c3c3308423085215b432086c3017e0d346f94c9b82aa02d4068836d1be22c8c24d80d7163a01440c8895d12c20c546d883d91a9a16d458f80f70232073464d8e6a9b6325744b0834906be0d5c16d8cb10d4a2c965928663177135361e983d90802168c2e985610aca38c4046432b816a03441b6805105a225744b086250c5a306434f82db06920cac1898399073636c4592846108660bdc69d817d180e37aa195c0b501a20db46f88b2303220caa366c0b501a202946a68b1d01ae2a4c63084050d9a0be41738d850fb91b3605a86cd1a9a2c7406b8a9300d6005c0528b211c9a0004312865d159604741b680b501a230bc0c8895d12c22ee4592812f024a0bb41b08359196238b26a6c0a506da02d406886cd159630bc0c8895d12c230c43868d4d05f2107c5908e4d000218ac61d861f03aa11e40d8845100b60bdc6038dfa9ce30d241bf46cd86da02d40688e70816b0db44ae89610d9a02d44eb805d009639bc73c8e3f006939e605a89d706da1b3402e804d18de03c47378cb917ba2c746bd8b0f1d2e25744b080ab015208c46b5814d0d8e005c5d4806700d602e45494e3f82ea059c0938e3580d208c205ac6cd06da39e47408b0f06da02d418f8e971d0e2c7264cc71f0d0d02d61b686cd009a017c56580511d022c3c00d80b5152601ac00b811d025a0234043834901420b6c35286a30d4e198c640862d1cd600040d881cd1c6902d67408b0f0036029405a8b1f01ee0454325864d0c7e306c71282558012346a05ac0b51d022c3c7438b1d09360db436680510322006c1cc82550c4a306434f82db06920cae61e83d884ab0f7405a8e81161e3a1c58e80a509360db4366804d00be2b2c028819100360b444ad895f1a360004005801f0042056c64c825504ae1a2471f86a50d3a198c3428bb9065538fe1cc83151d022c3c00d82db069a3a6264cc0090016063467780bc816b1b341c28315016a2a4c0358bed1c7e033205ac36d070a0c5424d86cd009a017c565805103223a04587801b07260e3458f8b1d1d36189432e869f05b60d2464c80f1016a32ae655805a9d370e3458e8393163e0e5c1ca80a506da0e1418a849b0d9a013402f8acb00a206447408b0f0036346c000800b003e00840ad8e990d4a1a8c3318c811cd606340e680b502253a661b686cd009a017c5658e81161e006c4ad895f05ba0b6c211842906921bdc64c80f50c753a5e1b6831f163a0c3c366838d070e2a4c58f810117d93a5602f8d809d030db405286cd1af6017c5658c2f0322))) (q (q (ReplayFast.packedGroup 6 0x15b603580c68aa33464698454f8a9e11d411d856c841b154410645a78ab2162a156c2ad0bed16562ff85950b4d34e6152850c830f2f2c5d4818b030e0c2c69c459f87b2107c1a482de8abf167c2d342418abe0902391c2a10591090612085908cab03641298045051a1a4431a40398e46195201bc2ab006e00e476d80ab029208c2088c0e10085012e025811113d53df60ea823903ad3dee07580509ef3067c0728042879f374c35b404b879e29445a6804b15c23dbe00c8f5f98ba374278cc0191d6f0104738cd2b186b1adc751497f81ce01321e7cb1700962b8415b897f01a20f3c5b5c6bf196a32724bfc04b15c22dac18f8b17169a0adc19b86bf196a327458b80d512fe2a9c1cf8beb81fe01ac7204b6b80962b845ab83cf0d7e32d458b8981856e038c64e497f962e03547b7472589423ada38fcc1b19c90f3e19b8b4c8223012c5708b6b00ba2d3452883cf03621c9438f897f09fe0bcc17b802f06ca065419b86b70d7a1ae46958c3b0d8a010c0eb80d102220844738808e92ff012c29382fd06d91c961e7804b045208b40e28b6b079e014c0d88b4d00ba29440258ae109fe0bdc04d8195066e005c35b811d1a5619740c3804304a2034406980c7154d1c7e1e7897f130239441e781b1169a012c5b48527064e128417e833305e61af4228871e879f2dac5a6805d14a225fc4c0805b17d63c641e7823101fe041c61a43cf879e012c39282f308ca11a4293472580960bf439285269e3303ec0828c35954e2d7c06983370d6e30ce695863f007e000c7124beb96d62d341e7805d14a2012c570822118660bf401783370a4e1adc69582111ebe303c61a802f00d6022c5f58f189ebf016c4c08f5f06e6301c19f808a9ebf040461acaa701a6065402143cf96d601745288b4d009625fc01882f105e60d94244814b0a4e14b427f84fd09ee016c04e8f5f16be041c08083ed07e630d455383150486092c069832310220f3c30a4f5f81e225fc4c0832506661ad435783e3072605d455380ff04612dae02c80570556012c4bf898116d60bf42938d4109fe0bdc04e8d0896d725fc5e6460d8d7a3d7c220830b09dd05c6129818c80972d340b88a510c1a012c198460d864e2da4195c1bf00be0162025c60d00960cac5b5852306010cae0b88a5100be0cac35f8cb5162e0aec08b80f100ad012e58b832b02e229445a6804b01ce03b45538b57071a0cdc35b86b518f60ee42de8b6b0a362da41938f7384a6128438e404b82e2294402581df1971336666c83b8865705c41958a508097017c0254f6f98ce2a9a0b8cb4d02e201844f58c5d1edd05c65a6897f13023dcc35b8d2b1ede05c44f54f7386620c9c3d1cf7716d11836306805f0c1a2d3452887a31ee60c9c5b4851b0d5a0bc45b58b6506ca15fc052833707021b1435c4f7386621adc6958f6e8f4701844f5460d8f422d3419b86b71a561e8c3068b650a462dac7b9879305762c5a7b9cb4d066e1adc69587a303ce01623d1c06100be3dcc4f5460d8f4627ac0f180610c1a3dde0df80588f4b1e945284f759bd60d8c04447a3969a029419b86b71a561e8c02f8f7394a23dbe00c80410f4b066458b47a388da078c30687450a3620f47b78b6a8c1b11b4292860d08da1d9c3d4847508e61e8c3d28b9d00b13dc60a782f29edf15fc3d441e383c607c402c4643852219a2184c19514a10c1e183801106123dac12986431edb198c0c64f6b84a6037405e4f6981c632ba7b3c167024604e27b2c0690152022a7b1cbc500853d8622484370a953d7e35e86b508821abc1f383e101e20d9402d82f70362114427a4f5d864e0c945b04e99861e3a627adc5c10932310a7acc14708b3103422c4f5788ce0bca7aac49b17c53d4e24c849f1b513d4646d8e608d0f126c0cd8253061a1a1c3208663017a003c7684f4f856e076a7a6c38d01ae02e27a5c0e3070e351a7a4c0df00893d1e0cb849b06663d1637684ba9e87006c16d44c3863a0c4c26183d89e8316d425c4f3f8346010266ac5b519a93cf619f8f3b813a0dca79cc43f09bd365e1dc8d970da13cde0528f0e98d30be46344f35814a1d0a799cc11007d3cc61288f2f8362063a58ec39908022c72796c05707da1e82795c0e11dcf3b9c0214f2987da1f726dac2f91b693c9e18d82e69e4b094c4034f23832a334a3ffc807101a098c3ff4f219a6a04fa78fc25f01993c7662e8eca9e370a84084822105913c660188d429e2f002c0c64f1581a63b2a789c24505913c46114821d01593c3e0008f0d98361ae419b4f0b9e0a0232784c1ed059538360668e0d01913c1e0458f05802a04f2781c2cb049d1e0e13287829e030c5c1764eff87de3bf615785f680ef01dc00b4efb86e61f82426c27d050609c443e47ef909a09b43f782630fe509b6426826704da213a77cc1990336288242ac46106e60bda426c7f1109a09e442a4ef793be03644df485b9dee2184429826310b53bde77b885504de213a77bc26904f6213277ac8db05b93bce00e80409de3080c104808c9ddf190435d4e61884e0b726f4c01d1bd138d604d80168dbf165410785c50dbe1c9a607c46705ed0cd6192833491b7309c19848c5984e0b62390c5511cc1188631087209187007460748bf8af215dc284489d8d3e19ba446c8db113a09bc44647e18fc222f645e88c506ee230a45ec37b06f2) (ReplayFast.packedGroup 6 0xee27dec10100b53eee0cc89e09f730c3c18984e298cf15e42bd82f69817034406f8d2f18c22ca251dc33f06c51c860228c0b05b505fe00e80d904a6319c022417b871a0e1c4dd416b864e0c945c5406182d6018402c81bd0376015c7878035188a02ac51d8e3d0af20bda0b5c17b02fe018402c81bd0376015c3908c451c7a0bdc2bc814f02d5378e18e8de29f6f03846cc4fb585e23ba402d4fb3833227627d8c06b1c013ebe1928fad87261a120f1c1e302813eae4f989f91cb30e1c2508e589f53147c79c4fa7871a0e1c5564fa5872603dc05d4fa3813202540434d69828204fc0aa8015010e02340508349000235a47a14fa180ae03ec37e4f9f869e230a7cec1011f33015c0ee805a9b9b0ea46e64f958202278a7c8c2db184f309c19b4f85864a3b3a7bac30f062613927b9ced901c234ac35b8cdf065d3db61928c2097d7278c0748bea9ed7048c09d4f5b86020bca7acc0571eab38f417b4f4988120f5a71ec57b013a08c26c7c4611c7935861948d6082d7363c0b54f0f815200d2786c0e11bd12c6e16e8c2706691c2e193870a8137026c58d465583321952770c0dd1ee537ee0d28f5a909b37ec618426d909a09b273bce7717b513e606b84f8846f006c68d420d846e0832748c38d1ed50c1e00983069d0300647a44e75832e3d52645c1a5191538f60df8ea68837106c5984595852a16522afc2990abd380e2388f589ba7025c75c457388e215ca6a9cd5305b9301e18f8e8097b70c6c1764433895a10ca3e2c57b180d156e2ad8bda840307fc10087c3894206323cec7c30f3a180c3e24dc5873e0c52633c637183f12847b64bb1832a230a5a2c2dd184e3a8a5a1c3a706c52ce61c383e2966316bc2584b2798120f9a58dc09706de3dd256bcbb10a112a7e20984830fcd291e22282ea93c703a4633497585f60ba21edc3db164d25c61978c1f02211c2e00e8ece87b70f6c523870b16620cdc35b8d2b12e23e44088497187b6291c070897512e234ac63d81111db2064458d83190bf2112c1a4836106b20ef46f38e908e170f6c523870b1686278c58d84b7803a12dc19b49e3829634144f144b78d6e34ac60c869f008212dc16e470b95ae1adc695869f063a052c4f1870b1a0a2c6a385c3db148e007401f870b01a2034c1a48a9f073e318420483d295af2ce456b8dc51d462d126e2c14b0e42278a59ccc5307b6291c6e08b1b003a374a1edcb271c06371459c8a9f0296278c71e830305f62c6c19b86b718f62f741ed8b309c7b380c71e8bdd166138f619786b718f637140a589e31c7a0bec58d4e3d96723b8454f4e03829601744f14dc58296278c02e87a117ba102a59cc14b13c601746c18b3901ce013418f80b516620c941c3814b13c601746bd8b1b05a201341908b43195202d266aceed164532a61978bf99b9e1ada25bc4b717f125ce18e83d292df01d400b45e3999232a20a5c5e302962c6c0ad8a47016a006c16e8de917be034406986b9153e3c3c19745e3883e052c58d815b148e02d4052801b004625bc0008155066e334c35b81911a561a7c01f8e191e86050409d80d101a62cc41a48211002a371454f85e30bb525be78680b48e3f0d941c0471b8016346a344c0e1199d17560ca8bd08b8b188c38d85c48b371c7c319415b82b62c9a207c0d11c79056e2ea8b31063e052c58d8e75065e1adc34f8f43069203b474082b3153e056c59c839907b20c5424b84c719a90ace18f80ed00d60e7c7018e4c82b7052c58d8e75065e17545988bdd0d6e1a7c7a1801b05ba155c35f8cb50d72306c35a86af05a225bc4b9839301ee1aa41f183e700be103c19d859b15ae14c40528d1b06ce000408c802102b60acc3444e758baa2cc418f814b16360c14192832716722d141cc8bbf19ab2d0c18f80ed1d02064419b86b718321a7c25e8cd51e8517562ea80d101ae2a7c73a8f0f864a3e1273ac14b163630de00d8ece8bab052c58d834f0ba92cfe0d684e48bab3d0c3518bdf17861ae461b414b9f2a2cfc56b814b0baa39d454f4b3f8296029405a8f9506621ae460d800102ba3a4c59f47b981ce31820a5c14b016a3e541938b4500be2b5c61f80a5167e057478745d59f322cc41c687b90d6e31ec0a585d5168602d47ca831b01ae0edc1a4805f05da2b5c7cdc41f1e8d3e663dc86b70baa2d0c7cd849b1f313e6e0768f949f3330642ea8b431f2a0c6c02881910cf612ea3dcc3310169052e7ca814b173e1ee422285d5029614b43d347b99f2a124618d85e482973e5418d85e50baa0be459f8f950e56008c56b852d02ba1dbc09984910f721ef423787bb05de052c3d68be906f21d227cbc55d0b150efe1aa83bf19653e562ea8b43148e00646ae8f9398ba02d27c8c19d16853e3e1938631866218c435b4f8d97a23e2e0d880589b4306b46d08df09f130c641764f87876e0c9476345d58bf217545238dc1166202d41a48f89187218b47c38081010a102c052874700021f74023815505ca05027c4c0d11f0f17546f88a468bab370459880b5063225d44b880190bf20d641b083491bce0c547c380410e26064406d8a9f075217546b784e49f0f34ac31c86b718720cbc06880db064a2a7c7c2cc61167117e618c85f89f070bec1734f818cba39aa7bfc06b019d3b6e1c38e588e4301847bb467b883e1c32106c20d0cf61c82698c32100a1)) (q (ReplayFast.packedGroup 6 0x8a472f5037893616546a986eb000a2f2c7355035869e1a0a804c05d197231bc6a08d07203902ae05581c509364022690c21f1a4140ce13d820ca05732e4637805d0fa639b48158d08a0630474734502f80de005a816c6b50d5e0f8a815c0ab029a04f266fc0d719bd40a615e8118a04f048c0e240ab815601d475e50258406081c09e502387263f5a810c05d006a0c7c027804d01d631bc80e8099024d407e0018f4ca03b39bc0848c6e9a0f31146834c55866231540ea501b80ba39b43e9900ca03318fc7a65017815201a4044501588a214a2809c227021140460c98f4ea01f0d2406883b6a01b05d40b38230a0171afc65a8ffca013048c7b3813d032233c2649c0531a12341c649482b883e16520e5c1cf039620aa803c275195d34460d08d10a00b06bc09d46e398760c9c37180389fff02a4034809e9ff303dc7fe4d5b8bba356a49dc4270936065c49d80051aa53fde75184511e1f1af4220852888ab34f44f1433988aa0ce2730c34f071a035c6814939988a24e26ccc4050f65324e787810888ab32e40d88c45006e0bf46378e6f00ba11547fc8d090a4e05447fb82f692773a246498e6a88ab32e46378c45006e0bf4737805d17ba101422a87b2927301ac6648d0688ab311429384ff1a820bdc6838453813a042219cc3391466366449d8a2f146a0c9c19686b70d3e1ae436286bd0882197460c86b50932244c48782d11dda0e147e98a13072a0e34516893900b606c427884f308a2177417982f718e60bf41b28a37146215fc730845308aa0df41c0800506a6029c0518df3031d24e66228107020a326c49c8a3099370bf40c08c9b05e524ee19c8a331b3228d424c8327188a0b4419a86b70d6a1a7c7d68a1300d633247718a2d0bc6278c1a48d3d1a0e0b641b6841f1275366619c83371b321ada7fccfe5188a015c02c8d411a11366675a8a311466306449cc49b178e066c51343758692178a19cc2d106720dd453d83271d461adc35e86b5088224e453d84a1036e1aa41c28fd31b3228827fbc3ed0f66014c43b4fd3820201ac0678fb580b633245a1c2a5038924e66228a6f064e12842948fad1dc611445108a6705ee178c79e89e286eb0ce419b86bf196a0b5c1ba8fe5127228845a181b11b33290c6a1c1931d91342608280531a112d0e02d80f1168524e608089e31efe0c8c12f84af17750dd619c8eb514ea0cdc35b869f0d6a1abc35e861f188a29bc192893905b20d241a78a670bc628841f1836506ea0bdc228847692730ce453783370d6e1afc65a8c7b083e24e451080f716873ff4521493994de311416b806b199224e449d8d0700ae278c0178a67069e36640688bed1bd62d0c0444d0780a6341c69e493b80d63324622805900b600c469e82111a8524e60358cc9188a0bcc1b68d3d00b6278c27f868d880a22d2294c4a11fa50ce619c86bd066d0ce662286f30cc63fe47fb82fd02f200ec19c82f1012e0bcc232849b032e165425e841f0b6a14a4118810700b606c4735811d002e01d409e4529843a093412281c5092a016c29483ed07ee185219ccff705fa0bc40bc803b012e3fe433186f306e60ce417887c5002e0474168849b032e16545dc818d097a10a4211893b127229c42cc86f70a620c9419a87270d1a1ad43578faf1f693fde7fc8ff700460f747ff4d0f82ea343a801cca703ad400600a81389fff1bcc7448a77064e00e27fccff91d6a198c3798e89032e0cdc35f8cb51fe6287c7ff805b03623b245204fff81e229047fec0d5195d3fee0e1805a9fe704040358ff300b53fe675a8ff68bc703a44f1806b011a03ec07f85e29fef198c37982d109363a240cb8a6d066a1adc35a8ee31f5e299450f806b1bee005c128811d1da13ed60cb849b05e21f1400b811d1cd606340d881b51f6a09642dd820e9feb06846914ff3802e06c47f8c11d1cd53df62dd84bc9d8b1f1400b4595832e2eca01cc499088230ec3798197036e382c25e84f309e207540eb8f7d0b2a00e47624fed871a3fb27f7c11b0d920ef21fdc49907f532360d085bb191a12f27f6c0d7076d3fae1d48e4c9fd301ac18780171c9a3f9e0918d3c9ef70c7c7bd4fe58386041c02d4bf79a7a014c5fb4cd5871a33527f1ceed0d6935160b48d449fc30cbc38c86b48df301bc06746e3832e06dc37c8f4703aa3df470186e31d893f7e1cf83d89fbb118c5fb4fdb936e065c0db8ec9016933be0c980d504a61c946778fa487c703dc1c983e298933d2c2e08c489faf03543434ec9856e035412981d7030e19b272ac06b01ce022264ac3871ca91bfe356803714be1264515891f1246008c179846508a20bc423681b70df229641b886ff09e200dc5158a5f036e065c7eb805b038a0a947bf8a19192a19bc7644c95836e065c32e8c9501693dfe1d28f7e8dff06dc0cb86ff0cee3b260eb8c99856e02d237cc1b7032e12641688329193213c41c783910df21bfc60c865d0cee12ec5dc8f7d03aa10a4211811f1d92058a7ecce5d06293b7e02b8edf00b13f5e0838fd586da08c27e9c1b709e13f4608480c1002d00de02e8c6f006e32e27e7c0e70ad93f361298ed09e8b3d1419a4fcb81c63d2c3648cae9b8b0c7c6e24fc981be045a6c7c4a71b1d2fae1cf8bea9bef0e7c6fb4fc78576045a7e2c16f1f8708440a04d2f807a34646974fc19efe03ba7dfc38d01b6) (ReplayFast.packedGroup 6 0x2c600d86b70d3e0b747a186bf196a1ae460d86b50d7a30ec32e82d101620adc603819103ae06c419dc6bf196a029463181188163155c1a486af12ce25ac1598a9b01620c1424b84a3094a056c59a83e30676188c36e8ce70855056e18f8ea881630acc54d8c07032203b418f8faf166a0e641e98401014a346c0ad800b057a40a40c680b1023500e66338038817f0e6405f480984a20a2a377c1cd0231058e23082f680731bbc0b183370d6e19744048039064e280c193832514163fcc66f89c08073202435e80390d6d23be0d085c10dc7126425e403985a2126c35486e31dc60e3401c8a0b0f722702371cc191d12280c48088fd0dc5202635f8cb50d7a30ec4048327064a27845058d110362016c07881011ffa2702404c6b70d3e19740cb880906920b6c0028bb91da2278412882531bee2702404c49b0d6e30640cb84bd0b6a0b4435483851225058e0b183368a6306c46a141638dde14c40b1465981c63522298c325060a1afc65a86bd18761adc34f865d0c7e30640cb8e89097a14c432c82db000a000c7358ed10362016c078900713b2276c7a68ff31365196632c8d110b8216ec0d889ff13fa281423085171d4119661a789d88a630c1435b8c19032e12f474483250d3e1974168865906920b6c0028e6b1da206c42988399073e276c12989ba8cb30c7c2da80ed17d6244c1ea8399073a276c4dd8261056e094c06a88030812183c404459788020f420b1c163000a165a2f5c1a10b82038c5cd44b586161a7c63d82d9096a0ed22cbc6b70cba3064168849b032e3a247358ed1097a1aa40d88251070a14c42cb82530b821a844dc459793b23b8c1c689db1f7a26ca298c1970d6e306424d84bd0b6a094435f8cb50d6a14c415b8275191114c64ee88ef1bee244c21989b306be0d5c7d78cb10a96276c1d7c5ed0b65058e35b869f05ba108c16d855706923d4435e8c3b18320b4424d81970d5212f41c2833d0b6a165c1d7891311fe27fc4ec890111fa40442dd853102aa281432c85171a2206c40d9846100b6058c7ee82f70a1e08cc2f58e3c92270c7c07683d892230054046490f856e24260db87438326075a377c3370d7a30ec35b865d121200143778305064a28244ef82b70326075c0c681b104a6016c08089be8ddf242400286bf196a1af461d86b705a2277c15b819303ae06c402d80f10dde125c80589bf1b8a1d0a377c65d031a1bbc1288253140237dc4df49098d6e1a7c16d83490d7e32d435e8c3b1212277c15b819303ae06c402d80f1201626fc2f187439ed22802377c6a91dc60e141c68a09137e040472646a181ce1a8222bc40d1b96115a14acc6700661d0c4ce86ef00ca244451a849900360c9c19886b70d3e0b7435f8cb50d721b1460d86bd0882244c487805900ae06c407884f109e6114417b8365014a346c1c080010232007c010823b1c060a546d34911806601943a1899d0dde350402c805703860cdc078801b12221adc35f869f196a2f2416e8a31083e118417b8e3d014a04540688211035e35a249ac3ed08111d0e49b86ef0066019449d89351cbe065c76f821f015a02940d78742927724dc377803311d223944d6877f03623a8c35e893b0dc515ce37b86e50ae524de01980650dde24d40d881c3126e0cdc00d86b70d72306c32e871b1cd524de4738197127640dc4d4841f00ae118417b809d066e351435b865d1fe2401249ac0330eff019402c4765996a045a377c0331356006c03282d10dde29ec1938ea30d6e1af435a869f08820b6c16e855714f628cc49a8937094206dc294868509e6103419e859d0c461b74215846d02ba149c3b7877f02923b7a377c033135601943774245858a091479a46ef946601640e18a43035e0adc0c9877b0eee0b1416582430a2e1d940ae8a748673019c74741d3825e2e92055c5d90c2500ce6338339006628ac57681d31316074c02e8949203600d46c18a8519721f4c7368bdd15ce0e3406b80ab1cf61bc20e9ccb918de03c40d881d315d2402404a80fb150a1bbc8108ae68ddf0e4c16880d7016a066c6568fd683a739bc02e8d4118de32e44a48d0880670ce401981d30ddd1bfe0bc82fd18b5074e37f81d3131732e472f8e6f1a263fa244ec22d044e048c7e846ff997201747368d8303a6071410f8149029a00d45ee8ba5016a0b1415b8cff0ea5074e4c581d300ba40240548d9083a7262c02e8bdd197206c437f8e6f1a8231bc6839009192602640aa8ded1eca3e8c1a480d1016a068415b8aaf084e0b6444e81d2955f2ddc5b78e7f155d262e65c8e6f00ba35046378eb50362342437fc93b13151bbe19c80330dde297c49081b71276296c17e86fe979b01e400b46ef867200cc75a8a5b084e126c0cb8e8912be1bac377800517962f7c76882d904a20d3c52b8df71432126c0cb8e8912be1bac0028bcb1da2094c05a4939872637841f140739ca2016c7ee8e4680670ce452e805d1cde016402b803300e6397c49c901c80e7263402e8bcd05fa149c737805900ae360c3e9901b156200d48158d21173a3af45ee82f700e62dc41f680d7102d00ce02e898d1a8200cc01a81752036403469e8b7901322ac46f69038806701744c68032a0732f747b28fa316e20d240688e7e806f0e347764033997231bc6a08e6f006e00cc6494fe980ba39bc80e81c501ce08947f4804c9cbf)))) (q (q (q (ReplayFast.packedGroup 6 0x19ce004800b01aa06841298ed10cc2190405b80f10a62016a0d9c0a303661ee455841b383662dc427cc0d7071a3a1a0d9c0af131e263418f8c07016a064415b80d504a605c41ab835f03662e0c0db8ec883670e64659417181da0e6418f83d3122610045fa82cb1005028e16889f7138e028c4fc817113e60ca427c89f1070e0d3c0d944f9938e028c4fc831f17d63f6a0b8c0a313f21ee47ed40a798762422051c2d70146001400180a713e605c44f8834f09f226dc073845b9a26210404d8da48367126c6f285c1016905c64f98197063e02d45f589b704a63fe4768865d0c95029e3dc89b7014e27c41c6869d0d8e2ea474880b4814f065c24d8a890d1e02d45e5817081470b5c3398303126e344c1b28c3d05b61a0c35280a3014e1bcc33182d71a2630f43e28017023a13a447a88f91d1239ac4fa81b1036606d4230805b0d020274373837308b60cfc4608659080930f61a4834f0cb227c249bc9370d4a1a8c3498bc30d3a2a244f8469d9ad6035c61e4673991a27cc168849b032e257c4fa86730d3a1a147d68385070e26dc4f88e6501d60c7c4f18df71f62014c07f825f07ae1604204467385a20b6c1a4834f0ce627c2646c2d1093624dc352869d0d261a1454489f1071a30f2544c0b5151230f63dc89b695130adc18f8197093603541298c8d051603b44fd85b5017d24de24d82db06920d3c4f887b9016a0c7c1cc80ed126e26dc15b80d507a6323420089fa939b03547124937856633f405a4673856602d481189b6852b00e452e8a2b0066268c00d8065052a268c3668a5700360b6c1a489251242016402b85e3036203c450c80b51a223ff46408672900f0a8c2fb42958d4a1a9c331862d1a36002c02c8073836239aa01cc033052a00e4403807315120c9c49b832515fe0c0c4e68af90f722a3406b8e86939b0cdc193832515fe0e6449b830500361adc35c865d1836346c00589cc951300e44038073187a24dc16883310d6e1ad46768c7b0d3e3d0c1a48d21151201ac0738d011de2084477683851c9a033407f825f0a7a37866648d3c951312646f0803715123d2c5404de195e63eb45434d2195f22bfc7a58ad499db201c01c8073126e30f416886b70d6a1a7c7a1834919da126460c8a31070a3bb2676c6b70d3e3d0c1a486b505a22bfc1598a8d09363eb261ecc3d126e006c19886b70d72197434f8c1b0d9a346c00587b9159a2a1c0cd8fcc987b24dc1978399063e1adc60c869f1e860d2461e8314939b2b547e9819b031a094c546493785a227441938499126e272c19a86b70d6a197434f8fad1362273476d89c8939b301c1598df703220d2412882db000a1f0a49bc327126e272467684990732270c60c865d0d3e28c460380ed0692064463082db136200146904937864e0b4419686b5006e1ee44d8437d80363d42039c039100e0df4039801b05ae27346f0832515e624dc6894de180360b5c1688d13065e0d9424d86b70d6a1a7c3578f430692372c1f18ee3150e039c4204dcb9d9e2bca4e6c37d00e6006c16b8d1306ca0294475c683100b0d2432cc0ed10811586052868280e70df4403803905ae344c1b888eb0ac20cdc6228fe518ce006c35b865d0d3e19647a182dd1a8a0d2420f80730422050409e8191002a04740468e69008e3e2a2b0c36b06e20d946228c67063e0e64659801b014a1a0c1a488050ac2244a475c36511d60cbc35b869f00360b7420f86b90d8a306c60c8f5109360294767800107022bd40aa857d08c2124c566851703363df457d48eb86d60dc46228c67063e0e64659832f00361adc34f8f4305ba0d2420f880581da085c046808f002a092409e465998f61a7c5e48af50cb22b421bec807007223ac47682d705a2126c1be89cb064a344c1b287c5127233244d880e710820cfc1b9822108aa026a1bec2d71a260d941b8880513920d3c19b8fe511d623b435b86b90d3e1b1416c837d06fe107c213857d014227342308d45092601cc28b82111e052016689836b06e23f9447588ed063e0e64076880519660c0410b835f088635147854d919dae1a8a402c31f01da270c63089b104a603544028d69862a35262d78260900f00e44e7801b100e2c241938ecf065e2bdc35b86b90cba1a7c60d8f431a360d2400582b3180e2a2c0c88ad31a43094c3e143e781ee0e4c1f348078072201c4e74d1385e20bdc2308300900f344c19a832f15fa0c0c7f2880715ee3a1c06880d718c22a2a403c31f1d522b4c257825f1bee03b454580d504a6201c2008b0b05960aec4014d1380361adc35c863f0cba1a7c60d8f430d9a346c1a48af70016002418f8c0705662b4c0c88a8b01aa38941298afd031a125c7544d09825a005a683c46905ed337e06a8cad84a63e92651c06b0211322619b8c5b8d6e1a7c3664a0587322812420c7c5011a022411f8840987b125c5184b9b856e2abe6888ca7023128c66038913032230f2502c40107a50cee0d08f4e8163049420e4039816200e419b801b0d72306c35b865d014a346c000800b1cd606c40e6833a93171624249496b86ca0f8a4b3c49b194524ee0db8d428e87064460340b1807202c43a1493786ca23fe05290348e870cdc35b869f0e8623fa480d0031ed11d0e15b86bd18760cec0d8874291ff1b3459640b1807202c419b48fd84a6035440144a386ca1a0a215c0d50235) (ReplayFast.packedGroup 6 0x8c23a5c74b08e21d7281ec0df01c22cb281dc199016940e6129903786060c1467d5035a02e02341048230a05716f47555023863a37dc4f182a72043097c10284ab09b91d163d4837b0e89407618983d8a03716f41de50119d32380426f500b840a137a804c2fd05e1401e61382dca00b171c2a5453f8a7e0d8a7f9cf810dda3a8a7f8c52319da2dd20b8c06102e13f4e151850c9fa3080c10381389f57037c07089d8989b080c6264d6382ca11a46b144b78e3606220b8c17100b603c47e884b7033a3fc44f9801d016a037c02286370c5e18cc31a866317522f7c5e18fd305b63d2c4db834913e201ac702c0e901f6381404441719fa212dc0ce849b1fe2007416881b1037e05c402280df016905c64fc89f30c6e18bc3318fab1cb6062c4f88171136d3fc67f8805b1fa212dc0ce801d01e204044db80d3008a18dc317866317523f3405a4ff1896e3f440ce8ff30362126c00e80410c6e198c0c582511efe3fc27f9c1b1003a04047f8c9b7190e02d27e8c4b7033a3fc402d819d1fa13fc605a80f1003a01047f4c6351902037c6704fe381a604547efcc01007d3f6e08089b29fa703647e64b9b8c66306c31b866303622e6a7e8c01d008218cc60d86370cc606c4734800b046d3f361298ed1001e02da785cba91e16016a7c5c7950c021ed2055c5330a7a15dc0554f818b761b8a7bec9471ea7110435e8ea29e9f150c2e84f3586e20bda799c5770a1d0ed61c383b49e1703c405b4f039fc63a8a76bc1f5092606c4764c451128d3a864f18ab29d1f0c2c1da4e89870e276a70ec6b718321b8a6ffc19d18ad37ee66482309bcb09ec3b94dad9b9a033a690c2050df6185a676c0e51bf5326669d8dfe990f094c06c81871b59316e06980f7190d2bae2dc83b8931b15bc2b884ee929303a41cf8e1c8bc303a47ef4033929226342f08c5b006525264c685e11bca2bb22f0c033033a00cc6698033033a1784019801d007a010431b86330cc6306c01180651a36002c74480588bc326344e3894d129200cc00e803d033a0104461861d0bc218dc1a7841f15d6198c5738179200a06bc05a811d02460504768821104a633b25cdcb9b1a35263e06f8cae87ab2f341ea498d931a00cc00e8f3f0c6a320431b8c3b1a4202d415b8d110362016c0788fc8931b00cc00e8195008218cc5ef82dd083e00cc00e8d21032a010431a8c810c6e30ec4c7898d007a326405a82b703ae06bc0d890050282016c091821101e234f47fe8ab09933055464c81da9d1306c47344e7f84a6061a73dc3251ceb06546124e4781d20f526f6cc5d1e7d379666980329a433c8c0194ced88aa2a12651c069194532b669e805a9943034c7998c78991b049400b449f893e0e443424c7981a638924a3c327128d31d61938c2498b70664569449d893a3d4a1e7c3cf1d45313611e8230891312242934c3d864a2e525ffd02d06692fe61798be180b2054476f4b9b801639a2591c06d06c52a261298724929714042838492928f12642784937864e3b3a47cc36501e22ce2475cc5b06692306108808e8d3b00dc1938b228cb3377435b463b89422c92312c2d11951161e5fc8334836706840d944b58b72259a1cbc2311a8a161c24943538b8231e215ac34f05a20cd435b84b51dc50a560028f810d6d028e3e282f680730a7c0e24033806600e405182948367170424d84be82e309446fb40a383662bb4051817115d20ad45738387126e02d215acae900360b5c168831f016a02944758d1317d62bbc5428329204505c60d980a302e22b9c3dc84f9150905c60d98aed128e252c051801b063e0e6405a87b901da2a1406a8253056a346c312869f05b60d241e9817108020aec57842b584a6035460381910036002c004801f00423b4432f866117be190416d82dd016e02f41a48353069a108c07a839702e21bdc15a863a88b70b745f084be851b0a3408e8c4c836706cc05188f9016a196422d862b0c5230ec6408673814a2e6a22dca89016a0adc00d82d70ce6029468d88f500162aac073869d08b62dca339c2b7014a230232cca89016a0adc00d82d701da2ffc312862b0c5218fc34f8c3b19020b6c1a48659056619cc4848d1315652ffe0528a89016a0adc00d82d7004a230400588eb17fe278c15980f10692046465e82da97ff344c34e8ab291d70d944754a89816a0adc0528a8916da0d3c07185c11fdd2a2605280b5056e006c16b8e7516ee2a2431286290d3e320416d8349056610ac5564a8981da0c7c4c38989056e346c005869d16f6344c21987c50cb22fcc19f8deb1a7632ca460c0d5118123e647c8b78927f03c44f1493d867e05f404348f9816a23e45b88387126f038c74348f9816a0c7c5f58ab10c7b0354656863d1ff119ce07b80d50ce6389247acf4b01c62ffa34ec1a10d39230607b802502260024325863f1c491a765dc8c7d121119ce6508112836706cc05186730f721a7455586cd0d4a1a8c3798bc30bd602d234ec7b9127a24fc00d831f0732301c0c880b5056e1a741a4835706be0b6c35286a70cc618b468d800b19662ee4559469d8732029418f8c0703220c5424b8a310de21bd4640867720060462339c0a30ce606ca039c0f100e6016a347c36b05e2120417b4673816a068433986250c5219746408ffd01e2016c0d8849b18e919ce00d80b50ce6346a340cc811939)) (q (ReplayFast.packedGroup 6 0x12cc50a8ef919561b8a0b0c0a5046e0d34000802102c1168e160861887ab01847ca8ea30d6e34ac1ea80df01a626ca227c0df01a62a421efc3c91d461adc695806107aa037c0b889d487ab3b2c02181a513a90f2600c8f8e83df18dc609870c83a73204670402580c200944d18c670932018405a81d302e227940f789f51a1a23dc1ae870d062e0e6471c841f1d6641e420a86f10b961b4c4fd82bb0b7615fc30241ef80c205c44f282f9093e30c44db89f10b823efc36886391915074e0d280df093201844f981d303de27c41ae870d083e38144db80111ce507be0d280df09323d2c36386d11db618e4003804483a70184846416598ce05940b7904c804b07bc01284e9016a0f540e98a5701c617041e48a5907be02d40808f9d1efe016c3ed81bd040a066c43743c98932418a0e9c0b51242319c030835d0e1a0c5c7028cf70792074c1cc8e391d6610542e541d3816a1c34030835d1c0a33dc1e480a5062e1c341ae80b51242319c2598d67087234ec759844f0b46066c0e9444f887212c20e9c0611c0a02d41e883d903a6183c3ed889d1b560bdc3e280171c5604bc20d885a83a7286405a82531a921f5c0e988588793296c2598a610a4a2f542dd857f11be232c1e4881e80232ea472d80111c490f560f7802505f230c452b80e30b820f5424f83df94320e341dc86cf0d8e198c5d4819b20723b821eac1ef004a0be46188a5705e611441788365093213a452c84050f8a0ca432b83d514c2286429183de87ab03dc49c83e30022406436a402583de126425984e900c229240128a5b06022f8c1798f71032211443748155027204ec10b844e804b07bc524802514ae1b341a786a3178602d4146c0e320cd00960f78a4900361f1c05a819b1492029405a8f95143203540b9846d0036248c48f8499038e354c20f82530d4a0b6c1a480250de6198c1468f810f8616d4530811d08020f52012c6510c5600040128021003e19f21eac3d502790a363318693051a1f0a352c6a50d4e198c3168cbb0f851f1e52482d114b20ca43e38a1907263f5c05a47c7949202d46fb825100d6248463385e3002e0d2408e82db0d4a066c60f41ef80321f1c71d81ef212633b405a504d9c920782676c019209a00fc3198c1b19da2aac68d800b04a63842849c06b020231847bf801701a24246128811d1c21127e17c82f106e2311463381011f3a0784222905883df00643e38e3b080a127c848904d016a03bc0d288170eb207bc3fa5091803201846ae84e900d6005c0a782f706ca18dc31986350cc61b14640909101a221041a480a506fd424605a8019093206946558c429fe3003468d449f80321f1c71d840505f20bc43e28ff1209a127a7f8c0b501be00fc05a84e90c6e18d43798bc3212a3fc41ef9096893f101403080b501de069442087590fea0d640ee909087bf0be4179845f08ca0bc46228c67093e0884114809d1f42016c0f283df0b0634846d650798976069405a45cb873210041e885cb20f138ee8498e3b0de9424e386841f1c67126471947c7a12605c45a380a51c32038431b86350cc6320408a80f100ae016c0f081b103ba0674734811d0272005c03a80790f8d2cc61d281011efe2cc418a5093a1263e5484e801901a600fc05a82532131426e07887db8fb6015a849c01921364274069803f212618ba84ec1711541424e24c81711692424c550509b9bee094400c8d5d213318cc60d86370cc6006468d819d00161f0a849cba92126396a84bcb751e962df284ac1a51f01424e16880111c4a2a82794c00d1dc51f6e0f4805a8f9f3ca4178471f88a211cc38f82f6821b015c02d81e903ca1f3c08687daa1233cec02d46e79d461af435f8cb50882045465389468d57105c235469b822a2ce435786488caf0e1c19484990bbe2bac27786b30d8d16b6222869a893f319c16090890b120f7e2d68619037a08ee157805a82c31a144c6849f0d561b9c32b845902c213bc11d83df070119f608d811504720a4c33e508f81e23382846c17113c9422e1098443028132ae6708c9d01e209a465550899a7a08c40de805aa10f0d74702c06b1c0a278a842c0e71d29420e75186b71a560674840cfab0085236e06f86239842010a1c5c9a111b60b621c4c49901c617041dc84b9077a0e241c585570c4541fe03580ee9c3b066c70e50599f8a04ec6ea812320b2392a83ec6bd066938762e08e1d06593a6e29090768dbb0c5c6b38f01083e10e425c8d3b1d35188e31186dd085941ee2da83bc9e83107c7a050799d76152a83bc5cd09bd165e1cc859683c3016c0f08056a0eb1484205507384a2033a838c05f17b941be02f8d79864235e20fdc155056207ea836c1011efd41ae1c680d715d541a67888f12a08316ec82050678b820ef2832ce590d8e3aaa345cc451da909663458258a0c7066c624471781a201ac38b506181ce35ea36cc0450c721b6282fc38d060e3f5a82ecee10d69416e0698f6d007d304e20f8c128ba7150c2e943e998120fa2376c6ed1c1541660de8ebca0af066c7e65055864e0c94538505381aa2902828c4c70629413e1a18372a09b034c0708aaaa09703846055049812a04222a2c3ed06e514f629e8544a08f038406989b8817702dc05d800f06160632822d04501b2039455d50459536036c596504381a6037c54d504185760a2a81fc16f02ca) (ReplayFast.packedGroup 6 0xedc57583b90e3a1c641a885b701e21a5c02d87290362157c279414791ce0d743868317073238e420f8eb3133e12e420a85bb0b9626ba087c061135226842138327093213a4180838b05e63dc42288ea30d6e1af460c84410c3e2f1c4a3847908ee06440d8815506f604e400b805b00ea1f3a086c10b002202cc012810d05ae051c0b081e11d461ae43628c1b021e093c15ac0a50cf9093e19384991d461af4220898d0d6e306463d8a65125e29041c482d519a9043e0878a3d014a346437341e182c23a8c35c86c51836287c05280010e3e1b9c68c8a1482c33a8c35b865d0932052e03581011efe005c02d8251023a3cba0a3c02501660044085810d188a319c1938499096613a41ae870d062e3e541cc8e39083e3acc19884150d6e1af435f85cb1832110465a852517aa12e470585b503220f441ec80d1028e058417b8371126a015c02d81e1036206ec0de81e509e608c4108824f0142046c21485ff029505865ce8a9f1b5607d410f82270591051e50a85bb1449043625984e900c2051c191860f06023a8c17984510d6e1a7c086810f14962f245324147864e01847ca830105e6114419886b70d3e04340b080a5028e1b9a0b0cbc90569043650b8bc9143d042e00880b3004a0184085810d02c23a8c35b86b51a56108c823803f0086001c0d283d5006e2762211c06100d604047bf80171f5642421eac061136505860b0810d864e1c3420f83310d6e3064719410b896613a403083c907aa0c8c307830105e605c422889b5021e279a008c0b3004a0c9c24c8061021618e4086832d134e1adc35a8c7b002226941a6cf4b133d00464d3835d1c0a267c4cd80d5002104360598025021618e4030810d080a108c030810d0c0a0d2475186b918361adc63d86b5069a298c1468a3e869b0d3450d8f4b142918162118061021a3a8c35e84410c0919f638f80008c0b13a4077884105ee11440a78947002e06c4036806900b60424788808f04823bea211c4e91d461afc65a86b70cba126403580171ee2053c17b806b002e311463384b3191a108c1ac836105c2152c1b983a9013a0c5420d80ce884701ac00b8cc9023a31146338e210846016c79880ce821b0d74702810c869b0c9c24c83930c0a3eb2086c4991d461adc60c870d083e12e42da8e0b062e0d7435f8cb50cba1ad46228c671ace10e469d83d901a20d340088a3f014a10a2085c0610c720f2475186b71a560434202810b208e355a085c4e91d461adc695806b002e053c17b810b1aad195e74489d8821b3a8c35b8c190d6a12641ae870d1c0a107c70581a513b626cc069801082170344030884106b22fcc1b9809d0fb6043408588248c7313a4277c061093f0c041efc2f101eb3dc476240b3804a018405982f918620bcc22880f507be127c27789a51336043e06b83270932194466a86e701e2043c02b805b0fb6079439c44ef85e611441788365064e126475186bd0d721afc22086c5196a251c27781b100b603c41f686390ca202941c08119116a18042918a6a8ca3035c7f046399d461afc65a86b90d8a1ad450d80a5022a1cec1bf83b11dd90f7e01280b305f20bcc22882f118623a8c35e8441128e06c402d809d080a0dcc1ac82eb08fa22d207ac2f91862018407a908302c30f741938e2d1d461adc6958c0b0e2503d617c8c3100c2420c17c82f308a20bc40308ea30d6e1af469584410e26251c06881b11082016c1ac8f3a8167009419384b309d201841ef816101662684168832d0d6a03d419189a50c1e00dc4cd40f580c20c9c19686b70cba18fc24c8f951336267c06a819b04a6062c6538fcc81670c9c25984e901ea0c8c75186b50d72306c30780b31496285c1c68cd50c0b18140038d1a81673a8c35e84410d7e32d435c8c1b0d6e1a7c32e86b500360b7420f80a50d9a08dc00089291436002c30281550165183e0808f7f1662016c2a08d7081eb11b41938f95056a246c48c8a17014a0cbc35b86b90d7e306460d8cb50002183c07a814781aa28e207ac11502361b9c07a80f30472380c0a38da68c1f3e5450b84991c1612e451c842981aa09fc08d42b59f2a0c9c00d83310d6e1af435a86b90d7e306432e869f0882306c65a82dd083e029468d80010016008400f8605188a05541938499131a0ad4059cc670166015c02d81b103ba251c82c84511e6902ce63380f1020a045482c80b303221f0a15ac4990966071c4868a150cfa3be437182750319058601283df00c205844d089a708520ad44d2442980c2269c4d082d1064e126419786b70d6a197472d899b00d637dc00b8251133e04740cd87c282c300941ef8ea30d6a1ae460d8161080a10a45268a4b070e181468d80071dd918160068eec88531afc65a86bd08821adc34f832700363d0c16e8349083e18142148ecf143510a6622817318ce01ac664842300ae016c3ed882503ca06f40ee88a5116a3b5c7e2810f091608c43f2809705ed108e03580f11a7a0844046808b01a238ba0b0cea30d72306c35a849902c229342118a171f5e001c7f844239d46029435f8cb50d6e30644f180f1022a046451c827d05021b8a0b0c6b90d8a306c35e84410d6e1a7c35a846d18ce0c9c24c81c705a2006c7a182dd0692108c2148c450bc6181450e890d02c1181635b82d10d72306c32e86b509323ebc51f82370336094c78b434d8932))) (q (q (ReplayFast.packedGroup 6 0x17439544f986ea2c5c4ba8c5d0086276c27c89de93b7276c19b4a3f98061c4a4edc02306ea2c5c35b8d2b147e2cb44ed8a430e26421c82149db86ea2c5c35b8d2b014a1ae460d800113b612445694a3f86ea2c5c35b8d2b014a1ae460d800113b62b4c70c8a4306ea124458b49db82ba2cec17c870718d62cb470c8a42830b00fc021838d00061aa40c280bc92eb03444ba903d0e1a0d74715808c89f3018447b43758dc6277c01984f91486276c5a081bf00b603c41ba8303064a009c0808a9b20861c4c31786331752306c05c8009046d0dd637189df09f2290c6a884f906ea290a4edc4f914860c9c75186b71a563b2c1bad0430dc6277c27c8a431c5a2cb44b6896901a2318401383350d6e1a7c1ba8f4289f31b8c4ef89db153607dc5ee84f91659276e073803300be276c19a8d33004d276e37189df006625b44b486b70d3e3d0c1a4806b1a02022411f8fa092eb01ac821496589320ca427848f7833a065456948c38df61432332cec7076d152647b833689070ccc1a48cda804f02d42a48b2918ba009c0308acf0906199451f4549804e018456788c3162607ec35b8c190e1a107c2258548918702d42418a3f003a009c0308f5f159d1f5e17d8179088a00ec3ddcd8505d5187602e8c6f1cde25d402781090132203c6744483804e25942418b1300ba3b522a4c5951669130e17f8c6a8907009c125c6e3008301745f24027804e092c51f805f159e276c05a80411666093e0ae8f368083010412740b3885e02ca020c24b147e010459a83b1835a301a127c0b51652276c0208b351b6a3224589424b93b600647c9824b1bde2ca2125c9db1f261c4c0208b35063a034c5f58a9683f70cdc05a4157824a119c3eb4041804e12cc0208a3f02ae2c4c0fbc05f0065055e0208a3f004e276c05a805f159e3cdc0ae8e93166501060ce89db198202d201bc03d00c9009e4ed8027006e2cdc020831d06420c645948a3f16263ddc2a48ace808300dc59b8b35008228fc0ab80b5003237b2020c037166e0c6c5898f77006500de01b81f7147d00de0208b3506360c7c5898b2900660b4405a832706621ad474a803701ce2a5a0fbc0b500820f2459a4041816a0c9c18e8321165238b451f4027816a25940138acf049e01045898f77166e0c9c75186bd088201640d881bd0376128427884510bf23d6417b82211b49010602089db004e2b3c12780b51666179451f801b05a225947bb8b37064e3a8c5a284a10d6e1af435a86851a561a7c2208059070a1c4c16d81b1037a06ec18a80d107620d2427886ab165211c42378f5909861dbc12587bc8083276c0138acf049e01040c881fb166e366c28f8389037e120c0fb41fb816a0c9c28f8191014a0cbc02b86b90d7e03c460d8cb5023207ec0004041804e276c30e8a3f159e02d400c80411a561adc7bb8ea3166d18760138acf1af2093e05a8b35004e2b3c4ed824f166e3a8c35b8d2b0bca37fc51f424f804e055e7bb8ace804f071c1278b1300662c744ed824f16262f9451f8059036212cc599801b016a06544618c23004e18742ab832702ae115c59b851108c21eea58ec9db049e2c4c0e3803300b206c42ea8be5147d093e4ed824f147e2ec458e8b32976328fc0ca82f917621ab459b4bb19e3202d2127c9db17620574599844517b602945ee8be7049d2ec605a8f3713b52eae15e83da96632f547cb82ec963b01640d885d491c706940cf8b0a8a930d3c5d8453f8a7e152480648e191c2180430188e28bfb17f44544aeb86ba0aca50dc63317be35b24fac50502a21aaa4c6c06b109925d602e8e6492730e1c7c34935883e2f6a497cbdb185e135c1ec467b8cf61652494cfc11d7d248e15b8112923f1914358491b9d7620ea48cccc70f8523de35b8d2b0cc9227619786b718f630642f5485988160b2c3ca482598ba386240fc2f709fe1eca401c01900891ff618e8b1c8e5b1cb425f47fb8c0640ca242c4850b16164c29b821f08d512362468bd48ae715c420685728fdf01ac3e5853f0a921fbc0548dfa8fdf01ac3358deb06c60d0478f453f8a6614fa2a4c5490a760d8a136c7ef04da200c3fd82650ff9200e13b826b1005203e04a80568f3717f43cd47d7895210723e3cd6f12e91f0e18b8ea88f1b016415580568f0f112c09d474781b600fa332c19502211916322866519f51cee31f865d206e1aa2375c6eb000a2f2c76847399a5635740038cf88e533a8c35b8c230cba1c760028bb88dd306a40b9843f0281163e2c78492804f075433786711876197460d86bd004e0cc40058baa8dcf129c18e8ea88dc7018401946d38f1a1e1c13787b68d4f2ee40db8c7d03a91a9605287468cfb0c6421e84dc8c730314077460f860634a2302c1c70065081e0d682068057067401545cb8032308a2afc19d12e1081e1038203089604fa248c05f092111e618e8bbe88ef317438944298032328406980091a39108e0df805a87ab066c82f438b869217e21c4c1bf094e3a9a127c4050e8d07860768ef082c3203c137880282971d443a782630ea5051e00e8199008a05fc317800f021f2ea4748410d811208fc046410b863a36c42e784de816710ec6f14025864e3872008c025064e12640308c67016600441ee810b021a2394474810f1d461adc35e86b518f6306432e8441028e26940a5899b006e0e3406b82d505a6) (ReplayFast.packedGroup 6 0x140a15ac037159a0c9419a86b50d5e0f8c59c8a8101e23faa0fbc9c303ee2b2401b8acd016a029418d894312820be4568800d056a140c193832515aa009c3dc833715021adc06b8c7b076e15841a484af13be387a281c037159a0ad400380b5065e1adc35c8c1b000205546e783750bf2112c6d042b5870e0e3401387b91501003601b8acd016a140c1978b210d6e1af435c800d0882306c36282b50d0a2b546ee830b070e0e342788027150206c47de4685806e2b3405a832f0d6e31ec18d8685062a0e146e783750bf2403c6f84685806e2b3419786b50d6e125c18984af0d0a3b8c430838d004e0dac54082f70202141402d4503806e2b3405a831b06060c9c1928ad5004e0cdc35b86b918f618fc60d8d1b0012158418984af10c20dac17b85030a0a0ffc7de80f11e9a2a02430c943128232cc34cc3611c3d15864a1894117760c5454083a10746035c6758e1e83ef270c01b8acd05ae006c366834f17be1ae405a832f064e2b5468983650ac100de34c8ad5006e289c0fb8ac9016a37041ba870d083e1d0c3764699806e289c0fb8ac9016a1a640138325063e21841ba83310d6e1ad460c86af064a0c7c4a189410936359c43e8cb306aa28c243ec94312820e7c69d8a8112d6303a430c94312822efc1ce839b1ade1c32396c05d144d1a6601b8a2703ee2b241e9c399063e03b4386835d125e0f4c48984010d3107de01b8a27076207da01bc72d18620bec01b4845804e0c9442289c3065e1adc02b8d2b0f1a1c4c06887c31592328c42648458d161cb63968ac89087006c052834f0d060d9417847c38d122b34396c0b500660c7439680d317d62a02396cecb1a561adc7518335004e1b9c56a46478cba373c0db80131cd5013e02e804e8c1f16a42f845e5869e183c76743d7863a0e642e687fd07ae0d2432345c985a23962217c51d085d10ee02f85c9016a10ec24d805f00ae12444ea82d10e5a03c421d849b00be36042f287c301a20c7c35a89d90cae1c647ed47c388760cba396cb25016917266bc837488770c9c19589e0885f10bc6f385c90876137a217c4e109c610ec21790048a8f0d845ed45419116098c45443ab8a8e15041d5453798f6306439643638a8e14dc1b1447388e6210c237884488e711d423988d68d432fc412f806b0752390233fc6450de90e2e7428e1681f303e457842938c8a1b42081c3a51c9a1a840818d86850f0d641b08db081f303e41438b0105262b9418d867f07162bec076835d073224ba1c5c67f01f206b41498ae501f230bc1c583368d5b3a1474c438b81f2039c547838d01a219fc1498ae50d6e31ec1c583b68cff2c2c07c829315ca0c6c1438b010cfe2bec076835d0e1a0e641ec86999d76352a33fc0f9050e2c043dc8a8f01ae0e3419b86b718f60ee42e083da852703e41438b010f722a3c1498afb071a035c4308e8713a50a4e07c803306420a1c580895512b2301c076839920a2382448983571c2d03e651b80f905262bea07cc0f915ca19fc18e80328cff2bc451b828716020e6407c8ae51f2a00cc5478bbf1e2a39c4586464781a23032149c0f915ca286c51b80e101f23b2c57240f981f21f0c51b82f91b6a1ab45858b0d09322bec5d383da81f31f0c51b80f9161636dc14942bf869241ea149ca370f862bec07089d31c3218d464080a5022a0866078806500ad03e65838afb050e255c4a9887d13a6386431a8bc3190218cc60d801901c2029468d8ce5193a0454010801f02be0a4c33f82190d32191c15f80f90b823efa43ec2fb096614b420588b48f8728dc6e08b0b050e2c04386841f07b6037c47180430c6e1bcc3e1849709750a1e5788325050e2bec43e8a3710c2274c19786bf196a23ac5478b2981ae338a475c28715f62bc4192887d146e23ac572832f0d6e31ec1ed8a9701c6390a4b4c00d164123ae43e8a3715e20a1c57d886111d6274a430c05d18de218434580f101a2039c5728969151d21f643e8b2913a60a1c57d8b2d0c6a2f0c7db8349069e2b9418c8f82965b3b646db8ae490fb0a1c57d8b0b10fa1adc63d8f4b07b52ca65788325050e38b457d41d383a618d258fcd6f05d11c0617e8700850f2bc458f8a8f01ee0cd435f8cb5050e2b9468289d319c203541ed4287963e2a3c19a86b71a563c5451b80ed066a1adc1688393064a0a1c19a86b71a563c546f88a36963f03a403589e3109a2b940198b1d863a2faa58bcf1120912c4e00e905a90fb0cd457848619da600cc6bd8ae490a7037c1ed47b78bae1eda376c6ed1d45213e65887c2850f373c585428381ce37c213cc279050e0a241418886850f09e44308287109d09e613e828104f2214a139c28504e621f2440c26504fe09dc4404ad3843e08b40564acf86362eda3e3c3190f8d2a6e17d803a91ef066447b45fd8c0217f20b4c1691fb92a5e0738e7682af10dc0ab4a4380d6381a0bbc1772115277e1d08e3893b7157451d43c383523ea21dfc3c3077d07fe0ff8df28c1b0ca43064975862639724b6c5a9062925a61a7838d1a051b0e0358e070fdd13e66008eca86eb02d41ba8b1713b6277c17d8c3106ea2c5c4ed89df05f62cb427c8a43173e25d419b86b718f61b0c06b8b1f15351b0e17d8b9f1e4e159c1a486c306362cb44b68969076e0e141c6831515360bc419f854b0b5e1a824bac375162e276c4ef84f91486)) (q (ReplayFast.packedGroup 6 0x3e415d800c9827131c60941eb80aa07aa6ffc65d13850ba624d819b05d137ce7638f4a988f018457042e98b820c6c79382e90692107c623828c98db17046364ded9e9600326f5c06b14863902616cbdb0a8e30b2215c2b7085537760db8e6a894b12943544da7866e368615b80a691670d3c4594bab856e2eaa6cdc0e301ae26ca6c8c1990085361e2f484049b0b3a8c35b871d9a56197438e4d8183622112358c6450d6135ee18f80eb00e2386a6b8c1ad1ef509862d882609adf14746dd4bc79ace0c5c17482e7087200a41df8bc69adb15e47994d53800202846a5cc0706ba03b44ad870c9a8f03946a349618b8212f463b89609a7f049409f4d2986621adc60c83c08ad304ec0a081250ad2152a693cc2f010a2f6a1b1c4a91bbe0d8a685c3a91965159e2b38d0a9a4701746cc4d1d8b82003268cc5fb081134560198adc8f8317fc30087c08c9f02943278c9c9a1f0c744a44a9395260cda4b9c39f12e525b6692896d0be9305e0698c169a1b01640d88ec905ed340e17d82f09a0309ec11a4ccb83360032310c0df034a010a2e1c1e50c25142e19a85c90d6905260a4850a8b0f08846654555870e0c942c342358aaa08d431085c299ff33fc05a422b84a62a12111c22304560b1267dc199001933e6110822d03052a2651c85c114950fe618983f89387064c5444207840e270a4a9c57712a52cfe1908b3e8877018421d427384fe09ca470c2b111c105a60e08168961b0d0c5864cf787363d22676cf2d05e125d61888974828f03640a34ceb863a4082055c5750155255e0718fc682ff06640bf430992ae0c245704cdb853e3f4a3d2c1f3059515863d2819d0ac1029e05386bc944f02d41298aa0858f087c1634235846a289a66ac63f0cba415a405c253017507ee1d181fa82c30584131827b10152c8e1cf84788ba714e42e9420984123832499c08f1646021a498c43f126610dc2248931083e112c66a8a651a76296c66d843f0896293c4998437089224c420f8cd514ca34ec18e82d10d6e1ad434f82d9069211e453b85e31bc60c5450f89df092e396c5364cdb9d4611e453b4cd5949e296c1a78c2705b1331e071902a9977006c58d4209841201c47b0479f87423d823a2c7450f3d1ac616886b0995700b41244ca19a1e00543e54c9f833a34546ae4545813a1512645c4d71a7d32261e6883a83d7090c0f582c4990f15e40a88230963f0c6458f4c4d894e14442844c2186ae0d7c6594c1f8a3a41da60ac4a7063a22fc69d8bbe98272bc43c84c0b873a3aec1ec4bfb81be26ca5f3c8cb119a180c4524be397aa3e5c7804bcb98423cfa16fc34905bd2f1e1aa8d3b1fb12ef62bf838091ab0d241c148d391a6235430188aa9763119c0584b419a760d546588eb2898b131426a83149677006c77a4b37861612e259ac227043a060a599c41f200d2cb612e87f0961b0fcc79d45f398f61aa42f983b8961709fc1dc4b0786d60bda580c81915f7180440e4af18626382472743d788020f5a572c78d02112b5623482f295a301947c64acd835a013a564c5c10d9a0d3c6c843c18936066c6914029878e0f041e6802895730c9c61b4a998356301a1dfc35b077d0a1e22582870bf11c760ca871d1ba11f1e18c87c706b23e0a1c5c3191f12277c1c54a8f8b82365a2d2c5a51c012a0618082f0946f0c940ca8c228e47129c202840b0a26327a23dc00106f211ea303c6071d590b261518d2481970b24391829d0195289e2aa8eb09437030c12e49d38c1e301427149c39be20c7c22585f9189e0f3459f4935869224d2044c0ef011125ae2da8d9685bf107c16f495982e60502372c2250436060c7e8448785e2121c17b46d7881a1b9436b842c8ee3180c1ed476d830640923b5c7710eda11bc3b5438b888e0e2a4abc197033a28a216fc01d182a0b7a36fc3ed08090a6614c86de92ab0a8c2fa49538b562ef24a1c6e300c90156150829f00a925060198ae0925f059c7b5491397f6244c0708a1e9227035c5fd422f845e1bf2475c5430bb1204620288108b7316e41ba48d991b2238e071837491b30dd406a8aba91af235c07180d51545235e58880d7152121f600680e501ba284a430c30f07f9211e6938026908b06646434843854204222dcd0430b711e46188901c85130a243c882710ef90a2614482750ee91f0e67b80b4892b05b424a472d8e5a414c50f472d81a6037c54c468b887e1252342c6851532035c595468581c6035455c46538aee0a8c62645b981aa28822b0c19b147111de0b8837488e711cc42388d888270c240d081a3147100de02e868a801b00dc0138413144e11dc564800d00ae1a2c078810113862a04052850380323f8a01bc413144e02d401b8acd001a0f744224477806e2b3400687c317ba289a209c037159a00345ee4037806e02d20fdc4af062900de01b8ac903f63dcc51341fb806e2b24019800d17c900de006868b001a00dc6bd80d11386029402b80f10ca6045201bca2701c200dc23b89c2806f1a2c006c00d0e5a02d40fd8ac9003a00dc56682b581c217920fdc00d00ba289c01b8acd03f61adc69581111b6e23da006c00d00c907de2dc8eaa801b003456489c303ee00dc4218acc801b00340fb8c6a801b02d40fb8b9f1e4e159c18d89c31286250456882f305e2104c1b2833f0a960ad401383a3196602940068ad5064e) (q (ReplayFast.packedGroup 6 0x64426d81430e8a22343ad8475109220bc13788328eb7223c46f826f113d1d1605a8027064a24e43118a3c8287050c5a58a5b1f3e2dba161c4a710260b0a234c3010e89115e6d68fc10ac63bb2161c25708d2027c25388bf02ae115c16180790eb603ba3aecd0909bd1d6e10b8dad1a12402a2b6c1951479115e12b809f058611a410880790ada332422b4469844a11a23abc37315011d2e30d85e71b790b0e12b806500ae095c04f80ef00d6332403284a7018a377c5df82c317d2325c04a8141060202b426d824d10721e143d487930ff61eaa234c21b0ed9115e18085148587129c45f809f01de01ac6648ed3018a377c12b80651a6603ec1808da505e1027e2538813013d050e0a18c0d16ba24e45aa414394da24e4532409f813e080c0a18211094e22fc161801500d208c4728900d08d2054a161c09f0422080c25388bf0ada050c0ab80171a12332444381290586324c2a88723102d050e2538257013e080c108814900ca050a0a4ccf90292060a0a1c09f0422080c25388bf02ae12cc274888100d201ac03e82310aa21d5c0a184690eb61d742ab874b08ad22061018017025a0b0c351453f9b6e20640b38175206a026c29f4819a04a04f400a8123010e1f2c707409f894e027c409c6531ff508d661586a282c31d3c3a887630ea605842cc82348297052c1ed475f902620641bc87cc8d4715443af4653855e0aac286456d894e22fc0ab8d8e82932e8c0a440dd8ada0374535456d81ca036455f40a98c362f9c1ed409f988a129c45f81571b1e311425388bf0ada194c806809b80d2026c0548fa3013d194e12b80650ebe1544035808719922fa22b6cc45094e22fc12b813d002a048c488866b1e76194c2b687ef019a0c0458682f08ca71544351865311011a8e7d182310ca71f2c032865285b30b6464186a29e2737340644dfd8cd6159c5404c919476027a44bc4d50e233aec388480d919e232c30088a481bb03745124509901a0f6a1ffc50905de0ffa443ccc9110308c442dc09b05e23ffc18042739102216c139888704d6225a445ca3b05e1082603582c3041219ac046428599220a14445827711510a16142827f11053246428886904f621723b2cd351eca32423aac8bf069219ac79d8dad01e222043aa8325065e1d9435f47558eaa045a440c2b11102216a3aac64b196a1a7c61c82d916a51b0e03586c30119194e18087548a2b38f417842c380d6085c6e68e011c56137a12bcdfd0a2a01840df805b04ae0abc1618f310a2a06fc12b805b00c237f479742c39ac6129c28a88bf188a06fc02d8d3d035205bc0fa82c304ae0abc78980fb0ca604042fa8dfd0cd63b4a777c3351dde337a2d8c5b104bd0ed61da8334835706ac7784f3b8df634e412f4f3398ce11a427f8e4a9de3039c6984dc99b9a2efa131c7730eea098c3bb4389988a0e226c7c3191de213724abcb0d1bbd0fd62de8957057603c4839828a8713129c28a88bf16460c741c481bf1b1e0fd45df846700b6095c1cd8de31b920abc2238f318212027454043f58a2a0fd2593c325164e0cba1fac1bf177e016c1fa82569e5f0fdc5404f2d87ee0bda1f0c36507c13c7e62e8f1495cb2b9402b4861874a218437d89289c6b0b2c2048e349e33341c1184f1781ba043e1c6810e876b1adc63d83b49df73aec5fe4d6b883e408a565c4df1d322b2a087cd6b1cce1b1c001810e85930b2428642df863a137416f83d09df318f45504c1595be144c21b8449182930466088cde9de30bb475d8e789ddb0c3c26e4ee3857a2292652c2bd19493b6e1a48f2a9daf0eac18a4ed5985603ba304c6091d59235646a8bda8c9f057407182b70c9d22ee0928c8d027a25bc03c807d11753b4e045907f11753b260c98ad88f3f2efc0fd879e9d8f302c70f4ebf866a28220c2c63f1a56036c0c24cfb832a33ea758c19906e93a9e7cd870c9d2323dc6114e8f99f6308a394c1950e513a2673283749d0b037c0064e7781be0dd26c8c0e51b212c0607080df165d2036580880c9ce70c240884e718ed2073c3ca4e658332188a72ec0df1621393e66f8a229b5f1ff44ebc35f1c9d171620685c48f6b0d7469d89d71d651ebe4d38cdf133512e61d48e7888df1ebc23787b4884b16fc21284b8894b0e442524adf863a144c56f48c5869e23126c9c3550bf121c62558870816312a405846158a3a3ce22bbc061135915d603089e0879b100c3d9407180e2033a1e3c15d0675088e18f8df10bf2112c0d68207078e0f346c985750aee088c26f84a70c2a1c1c295462b9b5e18aa6a5ce9106e930c65ee8c31005e352a726c2e5152d2ece20f8bb2918331ec60c8b369177230445d4353871a0d4a721c349152d38ee2e08e8f1fe921c61d18314839307244384e15a0da0e940808e149c7315dc03586fb1b5938d6701880c9c6701ac0788d3d022e03443e54e2f9c6a3ffa712c4ad095e30b2710ccb513012cde59b828d926a0a3270ec89d004d356e0d88d5a9c37243c51c4e17820241b40358fb49c1b048c5a1495d8942257259bc5c1166e31b2705c7b913653826190831b16ad381e19986bd1876243c4ea4e058b6a2cfa4decfed0f7226f26dcc90f1365363635b8c191843125c0768c0706ba1c343c881911b1902ee31f865d017528c635b8c19184228c256fc4a71b712a9656f8b5d162a18f45524e039756) (ReplayFast.packedGroup 6 0x1c44016809b094e319c101813118560a9c03685c7015101b610881370406319c2538fb91c5601b40348f61011e16cc3e285ef1e31026e04d802d0892055c06e84cb01fa03ba06ec0c101ba3d9c04d80d118ce00b4224844b04ae055c25380ef185603f462288130eca13541a48a3b0cd6385479d827304c5037604d802d025e3b52054cf6100da005a04dc0c1005a112404d8513099a32842c681570892319c2658c451b9213342898551177e1e7c1f88261080e09b4284409b805a112c06080dd01362f542058135112e129c7dc86c3054e09b40544135825e08d204dc44b02923d9c6508c450136319c25381348293319c224844b025e1364499802f05e231143cf8ec481bb00b4224844b02ae037449982cf0272135407e86a28273186c6c3861281bb00b422580c10136319c25380dd1ece32846228135902608c207ecc67188a372206ec4490896135c49982cf005e186c30987230a0e0bca060c2570182144c1658c67005a030406e84cb188a11240ab816681bb319c26d802d0182132426584cd0a263114224825702ae372406e806d177e3d842d580fd0e06052207ed0010ab603f206ec157005a112406084cb188a372426d84c9099a144c225825702721c0c09a8265099e1bec0a980dc826b132428983db02a604d426584cd188a11240ab8bbf12a6100c0a541498aa2133c3b187530ee21d8209cc08d0602222a060c13904ce129c12b80c10dca052413c802d1c5604e413384a704ae0304372814904f2336c64b88bf005a112c0ab827684df1df43b9826f0ee909e603c900084ef37f404540c189b604e4060821100fe021401684490896164423440c18182099c12b86e50272055c0168449094e22fc26a81668183099c060827309b604e413b80ee8183099c7dc84db0272129c06082a704ef030c02b40c181a2129c45f802d0892095c7e080ef0ca60304664906d04c610141a480a9059e3b4a138c0791c55099e09c84a7117e00b4224815709b231140b3cdc901dd04e612b813902ce082610884a719b60b120b3c02d027204d427e82570dca082426d827717ea059c132c26504ce09f4138878a84cf1dd4133877684cb1d443a682650ea509de0168139026a13f412b86e50412136c25382a702ce0a243a8875304d21d8a0b3c515001904e627e82570dca129c45f802d0896055c0b38149027237f44884149966a090c0a44167805a13f412b86e5094e22fc0b384d504ee3aec7b0427780da02341a084c482cf00b427e825709b6059c22b827909a21d4c13b874e88af003422b855b0a2b1e5c3bd81cf0edd059e12b84fd09b600b43728209094e12cc2fd82a702cd082625388bf0892112c0ab8dcd041113f601681570892129c45f84d9188a372426d86a282cf1e5c3c7878902ce1efa26dc25700c9134e02b878d09b503f60a980fc87e313f41f882f681fb0f6c07e84d18eee37943be44cf8ea61d8c13f874c88af0f6c3df87bd0c061e5a0a5c00d07b639c40a543ff89a2133c77d8140875f1f14178437b912a221413788ae858700746cb4263816a098c3a242a78df634e45f841678b3234020b0c4a7080a1c8c2f4805307fd054e3ce87c10f361e620a5c86910ce180c42e414390d22144137885681fb03e40c983da819b007439040c581fa0f6a047c3a3075d00b6047802d01de027e07f8ffa805b023c04f8c450a2600b412b81571ff6085c63382a7019a15447f28e34811f027c289802d0e06095c047808500fe102c06240fd91a617f446885ff114d03161658e031146229c1bd87d8811f0314633809f0a2600b438182111b6e3114047805b10b63942047cc451b6e023c2a882110a26136c1088c4501fa059c018851481fb014c1088c4501fa00540348ca304623ccc0a940fd881608446228cc90a2a38f4017875e811f08440358cc918ce08c43f79016805b03f47fd80fd005a03fc077402d81fa0a9c1578257018a027c28982cb01fe15440a1802d17b2102c3b0875315f6052a016c51301fe154415382af1b6e0b2c018802d1fca0bc4043808f080e276c00a813f09a215042844143854e0abc10e85130966050409e840b0b26134c2688015177e021c58682f1005e115c0b040fd894e095c63380c51b6e027c28982cb188a14fc06880ef00d630ac6648765010203f416184070286049c8068c910cd6158c12f8f751f81050e1a48db7028219ac0c884d104be1d6a07ec09f188a0314253825718ce14fc077806b199230ac3b2834901a2144c1658a1b0c720c54269814102ea403428a80fd0062050a066c06b1b9a033226dcc4500b2350427f8f54818b095c03280c500ad115e7c5879c8587102c4308bba840b01ac78940c5813e095c03284a700b213fc17b89571eb5027e2538813013e129c45f8157018a080c10b821100f21d7410280ef1bc236b20a1ce3f02860b0c13180b485870b0c135878285871e0413b878a84c7003401389390ad9050e1318744818b0b0c04f80d1094e22fc077806b1856311466487650692020422b8a1b018a050c5df855d17de164401a8141048e014c0c884db02021c8c3adc7450a831d6c2a0889a8eb71d6c13d826f11251d6e43f82691105115e0778c4500d636dc25388bf02ae19ac79d84568287027c07780c5177e286c1618c45094e22fc0358cc918561d941a48db701a203ec836900d0282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c1c4803e815300e40168027057602a413182a901be035450e42a9864e009c15d8f1d00c2269c5b5832e84c729c4561801d1e2a18d46408fc9047703c46c0805a8153293406f80a8845741bc01c822b04762d245b68a59003a038476c86370c6a1a4c64080270b7a365c1c2806b03320fd211dc5fb080e00e401382bb114a08ec5318a4d01c60cdc35b8c7b069e406a11dc7b303da0664432422b8bf6101c01c884701de205a054ca93003201844f440398bf608ec161836d00720b2c6b880a8817703ac69840a98bf6380c05a831d005a301c0c882630bbe0ca40548a850456035407b83e701761b52131caef0c7a2aca01cc2c706da0b0c18e823b0bf600b41bd85df007202d41658e0304c602a416f8a2a815317ec45882a90c1e02a216fc1910bf6380c165839f1a3200b416f4263863a17ec01689d3116100e611d82c306da0b1c1bd85df0bf600b41658e030072286407b8263068222c201cc23b05860db4163837b07361f0c2fd8e0303220ca42ef802d003a011431786af07ce00e4542439b86f6177c18e85fb005a274c1658e0311610dee016837b14bd0b7e455860f180a0b7a1bdc02d15de0e6c55982bd073a0644779863519020dec05a439d857a17ec05a82cb033e217a1cdcc5b18023c521b6c2c315320db21c4c63519020dee49f8fc886db0b0c11d82c7163a06a401680b506f6177c15d831d0bf6346401689d3016a0db44558f1b104e03dc0cc8a1886f70aec52f80df1d9618d46408fc901e203dc75042c78bf6102411d85fb005a2d3c2ef80b50576098a161c5fb080e0b1c837837b047602d415d82c314ae037c03089f11d961a0431a42c385860b4407185bd20c90b0e0168b7314be0e1c07185bd05850dee11d80b5057617ec203802d169e177c131436d93a621aa16cc60f0be216ac18a423b85b208ea1a3c31d003a3bcc765819101a2137c7dc859e85b3071c156c5fb081217ec163427995e20c52138c5fb080e0b1a11dc279047609c41d8802d146a0a9e19282ac84e308ec54c827904760a9c16c85fb005a177c20485fb04e10d0e7158086854f00b413c85fb08120a9a1a0ceff10450b6601685771976107c5228eef2046288a11dc2790bf600b4203823b058f0b2c70188a4847717ec11d82c6854f17ec1538ae30bbe380c13142a78bf608ec1538a52858f0c9419786b718f60a9c5348cc714890a9e02f87b284f30c9413c82a7058e0b2600e8e8e858f0c9401682ad058d09ce2ef832504e50b1e00e83251a9e037c0698575153a35ac65d42a7864a00b415382ad15c50a9e192802d00c20a9c156c5df04e60cca155c0df0e2509ce35a82730c1a1abc0d8845100b63ba417b42a793da00646a7828981be2c6213ecbeb153909e62fd802d080e09e411dc5df119e17dc156823a84f30c940168279003a0c945808d4e84f32b8c5ac806101c235444f642779eba1ca45b0426585a218ea054cc05015204dc26e4039838e06dc13282ad11620b1c0e381b7007221ea139c3290bbe1af435a860d08821abc2288d6105ee0c2c1f0427184c6233c1588c0509ce2f9a133c5fb0799099643d880710e5098e46788071149055e2de815684af100c40642478b620c5211acc67195908be18982c8844b0e6c6bd421b8af6159a0b3c22502cd08261d08e3684070c7c70440b1886e02c20e7c2ab1925072e63385e28393126c64f4167845a08ba0b0ce2b0115055e0728d9682a70b3401d414b916e228430088b88293072c0e48834826b323473c40fd80fa3c1206ecc8d068d02a615c837a81370c94311402d805a026c6228461189a168428884a715ae22fc21f815701523cd46a284930ab22c1c2a540a98a22129c2308ad7189a22fc21f8ddb02ae3ab430486070c16252c3a58d4506de0bda04dcc45005a1444253843f08c2313456b88bf02ae026c79a85e90bda35142498dd91e0a0bdc1b58cc9072d026e0168511094e10fc79c8461189a2b5c45f81570136179c05440c59a0e1f1466440a988c205a417b87c5024e124c2c4858304620dbc2a5409b88c22b5c2fa85430a6a118417b88550f8a0884093858e805b00b43738c450136319c0168b23063a055c2538dc7062a0e741cd8d3b1ec22b7c27284dd01522b9411084d28153085c054835f1e0e20f42b540a9824e00c41d7409b805a1b9c622802d182a00b418e8157094e319c6e3802d18ce02a40ab84a701362cfc03284791a76359c060c40906021e8204dcc6702ae112404d40a9871200b204dcd3b08f1023e4528865039e20fa036c8cf119a17fc452402d805a01040368449005a0c845df81ad1be22f940ab8c4518ce1e7c6e48261011e144c26487a5013609c42038273091a031204dc50104763492047c32118ce112c5df81ad094e138c75d8f6106862a02036c02d064206b42538b3f1b3e138475d851307fe36545fe813f02462fa4790402d818200b40368257011e129c66d82c5192e36fa016c06d04ae00b40478208805b01b412b802d011f144c165402d80da0ac40608c67005a1124225841f04ae055c2538cdb192e24cc06882cb058a03bc10d821f06da091c615806b01fa37340b08ed3025e135430883491c721bec2f4826301e21d5416c8ec9028501b604d802d026230ac101825700da2f34265851318ce15443cf8e3480db00b404d84a7026230ac153806d09aa) (ReplayFast.packedGroup 6 0x65c62480b484eb00cc13a8029011e0efc5258411866a1adc19284ca877f09d4014808f0992068c192833517961adc00180071a5618fc63c80430e2e2a8a13ac08f005200cc5248b470346044431a8bc31e9602d2047c449077e09d404742259b8a12b418d839f1ace32cc5a0822484eb3114633809186ba0242047c3bf1d260efc13a8029011e10142088a0d014a1f947888375192e0adc4524411880a0dd41278a01066a038c35f8817196a039c7fc89be87e330bc4ad8bda877f0fc468283f10e0e023c13a83bf1356093c53a43bf87e2019462287b3077e028e76f8be1014633221dfcc671ace0c5c1df8f01087211a409788f70ef50fc61f8841084eb09d42628c31098a348c13a448d800e3b92140c48317b509ee140827b100106ce0d989351c7509d613a8029091a023a13ac08f098a311463380291b321014266831b18d20c94199873d0d7a30ec35b8c190d6a126c0cb8ca912ce3ebc43284cf070a011c40b84d104ea243c44c8abd14861a82268c657049e2caa267c31b0e7a3d1c654841f070a389418a44cd8e7a1552265c3871b9e101439e44c588921312264c325070e0cd45e586b7000e373a262c08f005201946cc848d864a3a9a1fac2f111f2016a047c029011e0fd401b848c891f0cfc178448d93ee0c6c6348b7f02ba02940008629190212345b880b51ff22bac558448d930202d221bd08f00ad0fd6047843707e911e61ae8317129110de52e8c450e0e2dfc68289f700ca0574672862900ae32040788ce101a62ac41ae81ca87eb023c20882fb14ba340c2028ec5032a219421b812f05d50e261c486ce811b1f1449e808c86d303947b18d46811f023c1ae8479011e0da46338c450123359c5ed84391a760c6c07688411bae3b1a047c09108f20da418d840518ce31142628d99011e0b941fa80a50fca3c445698bf317d201dc1ac8361010222ec17b883f029e152c40b815d1a161a12047c40517b60fd4047815d107e33e4655848f17421f943e288bc811f2dbc052848d0fca3c445698be9192e023a1fac3f513e113165cf8f2705e21f1419f83731d8a2e841108229025e0b1404744a780aa325a1b4c36908f10fd61fa848d808e02d4071881688f30244224806508f2296c4d1815d0ede33e44d18249014a1d2223cc47906ba104223cc1a300ca1dec2088d67062e3c0421c812f08d3319c02c8c45002e34ec3e28457862a27d417b443790ca340c5f987c5024e2a6a048ce93012110b615b88f481230244383841180ca366213bc3871e55024617f85ad080a0bfc45a402981223454014809115fa09dc208842d086e0cdc35b8c19180e1c340c88bb2886f2bcc19b86b718f6306459b8026885b272c62280651b3202943a4835d101e072c572441185f6253c62283f1178e03d21f8c2fb0d190f866588bb081230f8413b802901222e4c1b48456812309dc04883f1086e00a4019824f13d10fc61f0836980ba32dc6cc409180520f840488449066e1af435f8c3b196a0da401383c71a2206c402d80f115d63ff44dd4369866e1af461d84051b320fd40238817004e038c1e389fc81230f840148277006e281c0528f37066e1adc35c86bf183219743628cb505ae16544b3841f0aa62f6c1a4838306fe153c38787150d821b84216852f08220da473580910ddd0f861f083f1005209dc1f08b930892115e1278a0888930bec45a8d05080910de0198b5c87c310dc01483e1066e1adc6958621004d10de014843704ee1124536824f134d112603281a3191d10de13b80f505f6319c6228bc70d190ffe5f982ea87e300cc5af43e18066293213bc27707c23a4c68a43e184ee00a401983e10e0e2d7c37f8027056e27a405283370d7a1afc61d8cb5155d0f86019827700520f845af8b5307e23d7470e43f5832e21921f8c6ff13d2118420282f7014a3cdc3e281970fca055400b88651ba604bc24943e19d2609da1a1c0e3004d09de0148277145e2bf468a8c3f05f22bfc193855f15e633cc0328bf884ef00a413b834287430bf45d6434394de00cc5af8c3f172a0c9c1a1870717110d0e0708d4f00321f5c504427780520d0c0198a4d034609dc03289e900b200645cd845c84ef293475a8276858f019416343438fae019461f82c785f22fe2014c34300521c1c16343898de60f02014c34307122de40148b7b07422ba401381b71a862bac55643af856e08aa1d0cae914b22ddc5bd81a3036e2f444f980f585f603d4681402987122ba45bb802916f2009c0d08317056e18744f9815d03b619c460d8d5280530e240138b7915d229640d18989130e037c0d780430fee18dc01486f310563c021cec1b10efd0e6e47786f50cee243a1c4c2c7068700cc5a442c7858e2ba40138b6d16f20d0c52c831b06f73aec1b6c5d9107635921a1c1a1068304445d3863506162f0c63642df8de6259a163cb7916da009c2e08ae901c620840d0886f035e011c3df42c3988a06a46b383190896364c6d84263857a08ae0db81950e3a31fa01cc039055902a606f8f1c807308ac54c822b007202a452c802705760b0c1318b48858700e40548a591692009c06f8ecb0c5e2ea431b8663003a2ab411d82a98332202a054c22b007202a415480d100d6408c4f180f1004e0aec19b86bf196a04640508342855300e411580a9004e0aec19b86bf196a24fc08b4263803a)) (q (ReplayFast.packedGroup 6 0x16c19580f1104a11ec1a183370d7e32d4052855102290d0e0788101066e029435f8cb50686045223dc1bf00b603c41958c3f18ce0eb41ee8325070e10141978b270d6e1af435a86b90d7e15bc30f86af183632d459c83651a0e0bdc228852d0a5e0294594836708f60464486815f02b21452297c91319c114b622880f1064a0cac19786bf196a1ad43578b390d6e31ec7a586b918361af430f8387164e15bc1ee83ad080a06fc6228d3d04662904052836708f604640ac89170a2b190c39b8dce8a27029408a82558c96193431f8c1b04aa02e2288c1bf005a3114633805b065603c42888d630a2629bc0808e491442084419c83368a2700b40df805b01e20cd435f8cb511c63382288c1bf1c320384284c635190214060528c630229139e1928b3889c71cf4772441389ce31b21b4c3690606308a0d5c8c10d6d026e04d84e30826017c0d585011af227aa280c05f00ae03c419384a1136a035c38c86c706a627520d5c05f1a6627a428081ab13d5140625090630875104e271809b210a017c19383ad11ae35e4280838d08260dd402b84a104a603c412e872f1b3a3212280ca91004a2a9a209c32708261a72271c4e3013513f61978b211e521ada273c2530525138e271832b13d9138e02f8be51d2a034427187a30656015c69980f1014a04543258c7b089104ee5ce813a89c7017c5f287a300be3ddc7ae8d2916310cb628c84611e5a143a04dcc45013628e41968a53064e038c0088a510352138c0b986e9087e0f0c1088f6b0b6a139c35b86b518f63b847558a17149a08d46e1906c89cf3a8c52944e394a60c9c75186b51dc2285c61583011ee10cb651c83ad005a29442b08a8901c60cb204dc82513aa026c4f68327094f06644b8409b93aa00b40df805b13d6158404d836913d20e3408089b4879b06642e543398d7e32d435b863f18f6035c7f68f4d022a0d2419c41eb89aa0f3201ac1eb094e00d2265c5fb0a2e132a270c19f034229720a6c32100ba39b465c8bb7038a32fc01a814d174913761d2892889b70e1c1404341833a0d0226cd00d0069135e3318ba9206d1356296802d0a5513460cf8d1f00850cb64b08c770616336419644cf884e401a264c0a10e0110de1138daa83a32f3c0e84275833e0332014c029011e311413a8429086e132426544cd84ea023c0148429086e2bac265c08f04ea250221bcaed064a2bdc1c38941086e273c19786b70d7e31ec65a8b29151600340718e43076d10de01b8940885300a40478275146610dc26589cf00ca10a4545894100ae03a44c644cb9a0a250221bc08f04ea2bb45198029064a2bdc21b8e2d139d10de13a808f080a10dc4a043e387c630cc36a443794660bec47b81af10c50a660978bda84eb09d414c8437188a13266338037012110de13a8299011e31140148437064a101401b8c67099a2724052832f0d7e1f9465a8f11001a12e454380d519c512e618d80e700d62a5c64684b91c8111a619784690d6d131668e83b4886f09d414c808f00522b9c2028037138e10dc5428b290c9611a663d8dec886f039c54b8ae7063600342e080e31236206a14cc029011e09d421b8299064a31140198adb196e271419786bf196a0d7c5418ce308370354006435f863e25141cf8315073e0c7c1598df718560d5c1af8cb3083510de13a808f005200cc56c8325070e0eb469189c5065e1ad43848413800e25a21dac3350d6e306463d838707720ed40688349185e2f6c0c88d5888230cd435b8d2b093612346ae429980662b6213ac08f00520034019827508220a64032819b191d0a660068d05053228a217ac57905e9104613a800d15b228ac0ce80df1a0a271c0328e81077f18d4640843684eb003413a8325077e37cc51643bf801a0a667b6862084eb0034573818d1455080e0ce8368831b067404dc38706d1023e014808f04ea00cc0c68375013618f4553409b81360eb41018bea81372d3452883750826037c04d418d877e023c0198469005209d420884c5066a1afc65a84c901da0cd435b86bf196a1ad435786bd1876306419283ad1b16064479b815d154a132c5488f4712ce0e4c1f38553031a191c14c44cb9ff234440d881b708a62aa2264c9d51ff226d20c6c49b064a0cd435b8ca90cba004c0c644c58822113c13a44a5873e0c7c075809f1c821f1468944698052023c13a803308d21042229c46100b60bdc28782af08a511a605a8ef9089f0c7c5f54411877e00cc04780650826323a1dfc275078e0efc0148325006609d4047841308220ccc35b86bf1a5632d42278a391ff2285a227c44f00851046622839f18ce03a44f1806b148603ec3e58dfa877f09d41df83c7863e18721dfc08f006600a413a8a49034602d406f80430c5e2ea40d78cdf1542068c06f80e90fed0e3e17e88b484eb023c014827500662d5c5a68325071e27ac1df8405065e1afc65a8b29154e039c4718816877f2d344f583251c5a29421c8c24f16c90e3e5a68b57066e366435b805d1a5639cc5284275811e00a413a83bf064a00cc208897d12f60cd435b86bd183230ec2208f4712ce154c69189e7078e2d5423486470a52243c1c8838f0b8911a61928f47066a1adc60c89670aa625ec5ac8461080a232439e8f371b9e12941c78572878f0f1c5884411877e1044014444995520d4c58c43bf811e00a40198b470936) (ReplayFast.packedGroup 6 0x25c123808d0a8209ee0458ebb1911091e6848e2b1a4d08d611082350422091c1b98c97050a14e4475412d98ce027c25c404d875a10140e28051188a0c6c02680570e56286c3c68c6720c2328c5728017001a02746078587025e04b42a08ebb18590716028802d00ca016402b80f104f634cc0e2427b875a101419b86b50d5e09ec1b2881e84f7139c4128a2e848f1f141b98017067e0a620e2cc5318f634ac006887d0e2628cc1a98a12837728d41398a2e80a3014417c8c6b00a236d417c82f308a20bc4032805900ae06c404e8ced03760cdc06886b70d7a34ac2208713146a251c519405188320d340e282470a22003429380e300a209ec02383370d6e1ae435f8c7b1832306c3628cb5166e2a2c5818b09193a02941c683270002045414083b90e3e03c421c827f00b63b04436427b8a4e0c6c3d9813780ae01641f5854508ad014607185270636014419b86b70d7e31ec60c8cb5166e2a2c5848c9d071a0c9c14083b9026e09ea20cc2470757319c1d68c45071607a40068349070a038c66e434d848e019402b8511069a149c3d98545055d0d3602b8c67075a31140f48b0d055f2f8417b4247875a1014123831b055e149c01485fb05b201b612b8bd70b4e01b212bc0290bf60b2c12b42af875a07141238229988a0c6c63381e5855e016c0f28109044e08a41b983590bf1091e1d68405038a019443e80ef0eb10716063834c82a3397c63381c5043e054412340c781ce031a1a6c0650f1a1dfc8138c2a867303f46464307966a32fa157ce5f055e377c1d58ec1209e0bda157c4ab095239e42fc424785ee1f1475e416f84e610a209cce0d1855048e4cf899b07aa26aa04dc0db071a0c1a041c09b0922026c041812302de06fc02d80f1187e04e410281bf00b603c401689bf18a634ac31f901f1bdd04e601683ad133626ac1c680d7066e1adc35f833918f632d4120906b0772045c4d785b5056204e20b7c1bf00b60404016816f075a091c1858657070e2e9c5044247848e080c2088026848f28241ba8f6d1b2105be01689a713560c9419986b718f60d32091c09b0106048c622816e840b067466b418d855e1064199417b802226aa0b7c16f075a1544633817b135a27044f0838d040628441c583491f763b9a0bdc3ad0aa2319c193817b002226fc1c6843082f70c9c1d6820482df05bc4e089e11dde282a0b7c17b075a1544077816f00220c9c0bd843082df0c9c1d683191b6a1014123873302de0cbc3ed805b0d6e07742f94123988a026c0418123075a26b4580806b185604740c68d33020241b4630825108f63844508418d93c20eb407f818c8247004419383ad01fe0dd425389aa81ff30ac0358c671b6a053c06382f708d63e8423d80ff024638f223dc31918ce1f6c02d81bd03ba021c5658d771f8111ae18c8c670352112c143821103c510c61d689ab06ea26fc8238307894206641298307123d04e628d813888331adc003818486c70f044d5418d935a28440c68a0a835706ac19943439dc226fa173c333000e1962157c3330d6e34ac3a38bfb1a9d09b61d281e88107026c2488082848f091c02b408381360d0c622808284bf3024273425b8d7e32d4670422984520bda123c1e515c908d63e28373002e0d641088d3481070044041422988d61aac1d58dde82df13a4202875900a61fe40f28109044e0abc40e84ed02de20520f2c22d013a0bdc0b7c46b0d563b5a043c25f0b5e091a041cc67075a05bc077855101060be46da82f305e21194408837106d6079412e8107161a0fb41fb8e4902da021c00b8229088a03f2114c2e705d60c4423f847d086216cc2d185d6810f0fdc586837108be36d417c80151bf231a422282111cf20c4404385b31ba6175c291849483cb0dd4179805700b606f40f281dd190e2fc4108826c810705bc041822906ea0c9c716832f20ba2882114c3ad0aa2319c1938205871607a41a483850cc907a618c887107160d8c73c4083875a1544077832709d2101404187590e66005c3e2832f05ee1adc695871303d2014c65187f9044e0abc23586ab103a0eac6ef84eb1dca29ba0f4c7db102d06ee420835906e505be274816f01a2031c6da88e2818f31840358c2b029e3dc417b884105c20d641b9822901f61a84063416f89d2319c102816f05f20bcc1788465148e11141ac808512b23e741b982211f42077411a416f985613a40a78f7105ee05bc080847b1f3a41b41b8805b0b5e096c0dd8bbb0a7a0b8c7e2416f985613a4193832f0d6e34ac38986b5029e0bdc0358c67024605bc7d082351a7a42240de81dd03d2025c20c8a6f014a1cc472c441988962b2a0b7cc2b029e0bdc0358221043a08440b78373161e150c1d38e310a5908166158c6718c2020c17c82f305e2119420c8841011a08441b08d3d0409020e1d68405029e0bdc420808d010602943e6452d829e0bdc19783650d6e1ad469586af0e262ce4537451186b2277a1a1c09b068614444128491066e1adc60c83c1148913f6192849b091a13f228ac0d101ae31845114369834a0da2288cc67188a2094296851506321444538887108f6288c1c680d707160d2466e452d98ce145418c8511014a0cd435c86bf183632d40008b2902aa288c22581a9050e3f147b58d3d0fb514562488a7a8a23017c6d9447b820241b472b805a8687026c1d681bf0a22))) (q (q (ReplayFast.packedGroup 6 0x6fc28c8c5117d6114a049c5090e2501c60388093037e00b402d80f1031a39dc123c0a5147d0636015809380e2002404981bf00b600b452880a5031a293c18082f1066e0d9435b86b91832306c3628001070211d424d856109750636078851908c2143c17b85dd06ca0fdc526832507d20cd2049c093188a036e06d81bf00b6319c1ae870d08f2359c21c87b50f8a027409dc0171c5604247888d3481b70c5c0fd8c67011b0c5c0464093987e29940df805b01e2249c49584e9014a0cdc35c86bf0d76306c65a8001022a04640ac815f01b6298c20283250006024c32188770faa146c41e8a6b0afe21e2049c01f06ce024a06dc1bf00b604042a840718012311406d813b031a01c41238c67060209ec17982f104d22da2123cc6706020bcc178824704d30f7c12bc31d07320c5425489f500b6275c1144247864e006412b407182760634123827b16d201c47ae826880e3319c13d8b690a3e00641cc80b304da015c02d8b19036206f40ee884519d6042c0388aa884f7006413d826d1eba18c213dc01900b606c424d819d1aba18dc3198663183612da136c0a501e204042818aa8848f04ec123832704d3147c00c8c23032210fc74c851f00320cbc61186b7032234ac26f81730e26375406880d301be380454840b38d1e02ca123c2470275095e2b08c22848f0c9c1e4832f0d6e34ac73b8712831b2d6419383310d6e34ac72e87128277292c529801114a204ec24f831d07323d6c18a89f50d56016c1808ad3014a1f3a09dca530022294409d8a4d063a0c9c0c6832e846b03dc06a8512831b28e435b863f19be2fac50b413b814a004452883370d7e32d451c83990262295415d811b0232034406a80f117da285a098c5cd0785036e0048c450262036c383813b031a370411a422d845a404a11ac1c5065e1adc695871301a206ae1ae870d108206ac17b8b9d00b506ae1ae8841109a06ac17b41c5864e30f20c6cc4502761c1c6e08a7b14ea29bc622833704e629f435c86c518361af42209055014a063400082f70e3e053c2508017038a13c209dc70718ce0e64759813b046a095c00c8f95048e2b1c1ba904306062114653851284af0c9c123cf952086354209dc3991d66319c09d8235989e0e2a114c39906d60fb46f182198b9e0f4209dc3991d66125c53d8a75014a0c9c19b86bd0d721afc2208c1b0d8a32d4000871f09e206c402d80f1020216e408a40db8262319c62284b30e0e036c09d8d6706ba1c3410c843900b634ec75984b10a8605442a282f7029e06ac00b42199ace319c1ae870d08722e7469d82f71d66063425884090a8605420f7cf531a1904ee00c83991d66125c6ae819d03dd036e25980db20aa004419880a50d72306c362800102aa086417b814f002e06ac02b805b03ba04ea10cca7706ca06345de8a7e838b06c402d81ab8e1a10dc651418d9ace0c5c63387c5191a34ec75984b10a863aec2d48373044202742c887db00ae170c02d40db98ce0e647598497002229dc05283370d6e1ae435f8c190d8a32d40c6836505ee27d402d80f101b604520c6c38106fe15fc1a48a7f08021b720a8c3171c3e3aec1e84131988a04c40c68151035605ac19786b71a561c4c07fc0ff1a5d06ae0b58019043105460c6801918ce05940e281ab063221c40a84219a07a353a0e2c0191b6a06ae1ba8b9103323ada0c6ca6914ce06345318db514ca17e42258349080a029419b86b904e6306c3628a6b00020e0c2908475118d063618c8c6710e202946da83370d7e18b4000815502a306a42fc844b0f0e15a40a78b06826304c4015c019005504c60088a6881b7034418b835d0e1a3d041ec40bd8af60bd2041c4e518ce379a004c0830012271405e80db188a23b4098831b027307ec0464131939600b426289ce81b7002404180bd133a00b44e7849b174e003205ec0830012271405e89d1064e036c4e781ab0019036e1d589d11b6a036c1d6822881b7036c4e78ea30d6e31ec60c8b370019036e00680db0f72272a06dc0e3064e112c26d40bd8106002405e89cf13a22674775800c817b020c00489c5133a274419388ed075a311405e89cb026226c41c680db09060e2a098c8ed188a09b205ec99d13a20c9c75186b50d5e02f46da8c2b029e0bdc1b2821909cd02f60c689b081330c14026c0d7071a066c20940098106013404c80bd0f722a0c1c68009005a2b8419b86b718f631b400640bd81060134004802d15c213f456e4099809a020c5148019001200b457083690019014609c8fce801301340418ae3064e014419786b70d7e31ec31f8cb501321ee4541838d01ae32741dc8003017a09a40064003800600245904099809a020c571832700a20cbc35f8cb515ba2ca4541809701e23384071800c812f016c7e782a502a1014602680831c5a28a2026c083038a0c6c028804d012b07ec6338c45011b144403cce1f089a0d841f08e78809b01341d68405038a014461f802d188a04b404682f105ee025c02d831b001a0974071807500f2011c04a810910862cd47888541200209ea04accf9012a02646b9814080f33e8c42187fe80eb091c03c807500fa0fc204bc31b005a13fc28380290bf62cc412b408d825a0c6c63387c5002e0234586809d062a04241b984af095a3c441ac8c2d0262022a046c7c50636319c02d8ffb001a2fc411a8e51058a) (ReplayFast.packedGroup 6 0x544004800120de07bc00d8173038a3b3a0f7c17300be0b440f78e9517ca2e2419a84a10d6a396c0738aba83df35e45c8417382e6017c699801b1af223642f2417380be015c0788e9517ca03445c8832704b60cba0a8c00906560542026c49b00990546000800902a20a0402f82d11d2a069c06880e702d605cc13f8abd00ae07bc04e8ae482a3002400081510503006c09f8e9482a30024000805f0f7231140d38c6705022af40a88b2e85030c9c59d841f1f8a2ed213fc3931e061a1c5974173956e009c0a8c25300ae066c12e8774827f03442f2409381e22c9a004c001001205447b9802d02e2024c09f83251711024e0b8802d037e016c0809045012505460008009188a00b400d815102e609fc1408f8514dd0a0600d84cf05a21554536427f88c20bdc1b2801b11fd05ce0df802d003624b45338a631eee016c1928b1b1ea2107c53281730a3211842298bf70e0a124c287809f095e16242fa415181ba06fc02d82d71eb600b4191830105e20fb41f9831509ee22d206ec1bf065a016a004c009000231140a880dc844b094c0cc903682a30544105c01b05690546112828104160a1420f827f03520b5c0a842859bd232ec06880d31716318455e420b841609fe0b58c2503322cba105c3c30b6a1ba4105843f003609fc55e8655165d0a060d482811d46107c35b8d2b1d96154406f80d120960a9c03583db0a424042140c01b168909fe08087db017d08965c88327027f0cbc35b8d2b207a3b2a06ec0090002006c62280dd157204fc00d82238a2a179209fd0551d9d037600d82d714d2299c06e846d1d462d1420f81a9027e29ac1398a6302a305947ad8dd5029e005a09fca69003603740d48b45083e11b429082d7060202947b887df12de04fa06eca69064e24b400d82d714ca147c19781a9126205cc37483c30d6e3a646ea85650d3e0b6c1a48fc51ed603742e385a114d6102c01c8e4907f90376646854b01ba277c1b78841211203ba05fc1011f3a137402d8dc309bd01c619a8a70801300040b8801b002229a4004830320aa1454733402b984e2f22004c171186e29a2000c00100e200244e4802b138a02fc62288ed044a26c40068eef07a6272a05fc00100e200244e4802b04462712015c0710002271400489c9188a00ac01689cf1ace03fc0a889ca805701c400089c5001227244e883271b82273c19886b71a5619744ce877f03620722000c07104fe000405f8add0056002456d800d066a1adc31f8cdf094a2a0a05fc00100e209fc0168ae100122b6c015831f02b6125c052800d03360cdc35b86bf183232d425e85b50b7603e4638840f017d09fe000807100122b6c015800d04fe0ec4570427f814a2b8c1938c4509663a8c00186b70c7e09fc1af82811506273456e427f9d461afc65a80f904fe3fcc0c88d8a85033a8c35f8cb50d7a110425980a5064e31141af8a8301aa0454078805b1ab631ca13fc0d11c06046a015c00100e200ac0168a2902df0c24660402b80e20034000807115c60c9c1e68a28800300ac0008c4518ce04de1e98090800301c40b78009005630fc57a802d15ee126c05283370d6e1ae460c8c1b0d8a000409b841f08ea23520b7c02b00e205bc111c223063631a413dc3d30357149c01485fb17c60b6420482cb101905be0158071001205bc57b81ad089617e46f88337014a1ae460d8da3000105be57c831b18d212cc751852702de2bcc139802882df0c6c6348af51d461afc65a86b90d8a306c05280010e3e3df40d8805b01e2040408a841b150d036e1538028805701c401580db005a31140b78a330032359c07f8afd064a3a420b7c16f033a315c69586b70c6e1bcc386841f1d4905be6228d6701fe28bc0a8c3350d6e306424d870d083e04de66584ba81ff319c18b8ea90efe213c2828b0681b701c40158dc10e0e03fc06d8b090a4e2bf40b78ea281ff01c401587070966149c07f8429026e1c1c6b385fb0b1612cc2938c67188a0d7438681cb087234ec759849707922c1457f8a8d0afe0c941c9873f164904de51a81bb1d4503fe038802b01b73114383877f07323acc4fa82f706d6319c18b835d02a2019409b402b801201c451680db005a00ac57b40db80e200245168af91d461adc6958e850e2501c606d80710012279c83880db00e2268400489e7188a03fc01689eb037e016c0d589e9066a1adc695862113a906ae0ce8101136a034c62f40ff91e606ac07f89eb093e095e7ad830104ae0bc20d5c9a101fe27ac37483c3041616d42e689d513de066415d80df066e0a3c34a86be81ff00444f640db892201c40048c4501fe036c0d5413b9ace319c18b835d0e1a072c21c8d3b0f6a32cc1b783450a2204ea136c66317520aa20d5cc4500e2002407f81ab08f209b413d8dc1142226fc0e28a0920b60e4c173427b86ba09ec633838a84f711e450889bf064e034c74441ab896605ec13d870d083e1c1c0d580d1033a1bb43118325141509ee1cc870d083e3acc24b819d18ca12ea0bdc17b135909b61ae85f9135503fe07f802d140226940df805b033a09b44fe83350d6e34ac840426d8202411c62f40ff84da28045018327134a3ecc07f862284db0044501407180e20cac1364235872608d2130c2611ad109b60388009092241c45ac805f00ae03c475186bf196a3a540688ce084d30dcc19f81ca831b)) (q (ReplayFast.packedGroup 6 0x282c087809880570c9c19786b7005634ac0878eca8057266c77789a6804b003c054800900020b5c622802513c200440158374804b003c05480090002311416b802b02f6043c7658d2b0d6e05c4012402b98ce0e6418e8257062a02cc28f84a913ae277c0858de31f32131c11482f105ee122c232856b042a3922012cea31421003e012800f210a02a2012c0a90012000401289a5005600b4091402b934a27640b98a02804b003c0548009000200940df802b133e3b647b68fbd004d00ae0df802d00563ef44d38325018100ae07181bf005a3ef40f8402581520024015802513c202fe0088374804b00040548009004a05ea015c009000200ac4cf801d1f561792015c00f01520024000802b017e15dc82a89a7070e099205fccd1000100ae0718101199e15dc19387db017e0cbc20f88c4804b0074015400f81520024007802513722764129805f1af2015c02c8a0104ba066c3c781df0ee900960078009015200040c7805f087635e4195817f138200944df417f82fe0134508417f871a0b441938f030686094c25080570c921b1c35880f11616045a04ccc111d95003e05480090002003c0168099134a048e0b88a008133000400480a9001e00b40c78099133605c44df409982fe267c0918099135505fe00e8ecb02e23a7431b862f06ea198c5d48224801f063c10489d913722694501801d1d96094c0bf88450c5e003c0d88f0a841308244cd870b1381082610489ad13c20074765825303323a7431b84d70c5d08261688327065e257435b41f182e23b2c7b68a08831f366c4ec80d51371043e06c8bfa81830e1c31289aa8153000401980090182043c4d88d710151043e00080330012003405480c111da31140e2815b1dde272a054c001006600244e4810f1396002401680a913a1043e00489c90012030419080011be2040c068800d021e26c2060c0c1001200044ce802d13a2052e1938cfb184902a628580008013002400080a9006502de1b584611a6d02a6004802d0296000416b818f01f200e42958487016e02a400d8131100a3b320a5c0a9001200b40c78131016e000416b8c450296147424f414b8036319c0e28dbb083e3bd2054c009031e02dc000806503e200b409880f90152052c51a40a9805a3a8c0dd80a9001907c602c8c67031e00b405b8009188a17340ee8e5f15c9077618e839f01d209e42f0418f816e063c0ad8c4518ce07160768c13180d063e0048065016e00b4622810987320c7418a84a918ce015c5f089d704520bda05bc009000200cc08480090002006c0e280b715e6003411a8283150d02de00481c502120004006802d15f20c9c00d87b9150e0354250825300062c84197800b0d6e18fc32e818f016d07160048001001a006c0a2c0e30bc904260048001021205145168a2f00660cd401686b50b9228d20a2c009021200040a28af3066a1adc6958e851d9505160a281311c59042600480650002071451680330012000400d802d02110716105814515f20c9c19786b71a6634ac60b8eca82cb0c9468a4145805a00ca098c327064a2bfa084c937146903060198000805703942f24009801241c40048001188a00ac0a2802d00360b5c06081090262052c192816500721f6c7c880f1069209346878ac282970c74016832f0d6e34ac7658f1501be09f2098c131054e02a40134131986a34ac4298eca821300b416b8131093d03060a2831d005a0b5c82a81c502120b6459d84090602030417988b503e207cc2428837116e052c23a8a78821305140e28521005a415400d82d706020bcc178832f0d6e1a7c16e841f1d3636ec7cc86ab013a089c8118108838b00b482a82d705a2147c01c81c514e629fc1978cbb09421ad420f8fad204628920e2c02d20aa006c2e6832f0d6e1afc34f8cb505b60b741a4841f1ade3a6c3c880d1211e3e620b2c327064a2e5a0a2c02d05ae319c12b851f18ce02cc18e8399062a21c40d4816507863a6c0858dd506d608241e283f8805731140008009028a00ac0ee8247038a08e419a41c58012000462282d7038a06fc02d80f1049a2b040e580fb06ae1d5a126cf1501a618dc317866317520aa401341c5803607146118199004d091e0ee818d038a096a11cc6b71a5639dc76541dd803629bc19a86b70d3e0b6c1a481cb14423bbc1ba402b988a05c400d82d103ba06340158325066a0df435b86b50d3e0b6c24d83491f5e072c50f402b82e200ac53641dd802205c400d82d114e20cd435b86b50d3e126c16d8faf0692072c511414583ba00040a2827f0002002411c8c4502ca3e54633824d1e3e2b1a11ccf95003603744cc8997158e029478a80d30c6618d41238c1b190203cc11b8ce5023600841ba82390c86211213fc32704b73ac4612414583ba31140b28c670012000412d814514f5096e7ca84a1064e288400d80a5065e2c8435b86bf0016197465a83750b72094c08a818f994e063a0a2c1bf1ac603740a241dd802200040b88c4502ca319c00481dd04b609360df8d63028b392c02d83dd00020b5c052830105e20fb41fb87dd106e21d445c824d198a05140a5829a84b729dc757819b148907760b28f95002205c400d80dd014a2ccc5118a4501aa094c0cd81dd01e207be08a8cd50c95077602b805b037a07745f881410fe201fc3e84173833231d20a8cb8b005a2e22004c0090656) (ReplayFast.packedGroup 6 0x26846c289ec8007003c6228c6700f2000c048800f00f20f4c001c0090002003c02580790006023c18d8c69188a071c062840501320574096837500ea236413080b70306090c1bd8540816f1da441687ed1062011c1358828813331140048001001e01e4001804b011e0c6c63483370d7e32d45c98b8d165204b4562408f863631a40e38527011e0c6c2fd82d918d2149c036c40300d9000e00780790636319c62281390096003c03c831b18d20024000824f17322e34193833700061adc3dc863f1a962b1203cc04b001e00240008c45038e019402b8059013204ec00780090002012c0e3806500b2026461f81c100f207ac2fd808f09fe0bdc3e280b7080a005c0ae87b10ed204ac614846e81bb359c63384ff09f60bdc75987c5191a34ea05bca751726006451b4079801e00240008c45038e02dc03c80c79ace03fa03cc0090002012c00780b7187e3114063815d18ce002400081c70efe070403280571c921f4c7f28c3f00f2084406e8249185203ac17982f707da1ecc27d831505c23b4a075c4ff0f4e1d243de837905de1eb206ec76f0ece13fc27d82f7062a0b8c170876b1ba63c1a03cc511061e0e8c03c40c79ede29d205bc0090002071c3bf800f0096019404cc1b1038e1e345fc8cbf05f2149c05b876f02ba026205bca7b0baa2e6204cca7500320f3a025c00f188a012c04c80b718ce081a05bc0090002071c01680a79b6a0c6463380c703c902660258097805a002400081c700ca028a025c00f0632319c6228871009617e46f8807180f604d2025c00f063221c40168009000231140e3877f089617e4634802b860e319c19c8e78801f003c01580090002012c0e3808f057a17ec20480a50fca229478882cc8057003c004800107220cdc35c86c50012003c0158b690096319c622843308c2058c79b836506d6055405283810afa124c221854b0bda02da015c009001e000419b86bd1876243c1ba400f801e00ac0048001005a37c406880a5066e1afc65a811b056e2c62015cc45001e00b4015849f005612840048001036e0c9c6f880d1066e1adc35e86bf0cba110465a852908a20bdc3e28017023a06240c9807101d6009c6718a9080e3101458884a11be20344038851d09c6009a015c00900020c9c015800900020c9c6f880d1035a0c8463383370d7a1afc2208cb50a52114417b836b085e01c65d58c9c801f0024000800f14a2071c0b7400f801200040e3802d001e01c45298b67032a2b42038c327001e0024000802b9fee3d6a007c02d001200040078f6f14a5003e01680090002071c193800f00ca3b7c5698729149a0cdc05282730e92147452a400f805a002400081c700ca015c5f08edf05ee2b4c1f686a480130024302800e801300ac141802d0012025c4f0800f121600ac62289c1013218f40388a0a8133025c016800913c23c5c5014097812e0ec401540978012026404b89fd001e276415b80a7066902fe12f8334812f00ac0078009066e1af461d86b7012e0a0c6dc4099801e00ac00487b9013227644dc83371bfe1ada04cc00f00120cdc35e8c3b0d6e00ac3dc8db9012f0c9c168895c805700b4004802b135a003c0ca802d001200ac66989ac805700240158ea3133e3684007402b801e071c0a5400980560ec40044071838a056a004c02b013200240e38c45005a01c482a8065021101c600483310d7a30ec00d8ecd06920264038802d148a00ac0c9831d038e2fac511809714fe0ae41ce81d6812f01c40158099005a1ff47778a7080e30024015809700e102a68018112812f1d0c0544071817e064400483271676107c0e3802d00ca025a015c071001200b401580dd03262cba06ec02b00e2037400d813f1be1037604c8009005a064c522402b81ba00241938b3b00e22ae475186bd0882006c76685570d6e064425982d705a23bc40c98963152a06dc25085290d5211441ca8f5b08da00aa06ecab9001201c404c81931479025e3c680591dbe32fc7b54071805a02fc0388b2f013229a400482d1014a025c181830502d603743dc8abc81bb035421582530e76192a04bc0a5056e071c016832f0d7e32d42158119157a03c43dc809681830adc4804071817e006c61b832500e205140134071805a006c004809900e21ee42f280e301ae2a72038c1c700ca291402b80e301e232bc64082230d7601c205fc0090153006c25982d1064e3a8c59d8ecd0d6e1af461d8441015102ce2e48a3c8153155c25080a9067a1aa2054c65d036e080429481d508e200aa04ccf6f001100ae015849d0d5213cc278859d081a36a2015c56f0ae213d2012c51903f1003e007802b0152009418f80eb1d3d00ae04c802d004a003c0548009000200ac01681bf1f7a02cc4d589a70936066c05f89a9084e3d1205fc1bf1f7a0632059c02d01be07c204cc0a9001202644f080bf001e2c74012409980020024054800f004a026458e817b016605c450840b381be3b2c69586b700223afa04cc0251f2a003a012c0a9001e41c4054800900020094059802d005600b4168809913361ebc4d389ab0726190424d8325061902660df805b01e200b404c40b3837e00b402d80dd01e200ac04c899b135226ac129849b084e066c4af86eb097502660878ecb02e218dc317826d137d00ae23b899e804b00240008025005626cc4cf8b13004d00ae01589ad1382)))) (q (q (q (ReplayFast.packedGroup 6 0x1b40158075001e056c478800301fe27547ad83010b7613dc4f784011169023e4d0806501a634cc4da400f80560024036800f13d901d603680090056279c004806d005600040018075032e02dc4ea407580da00240158001000622744ea400f864e003a036c009000201b401e81c700061dfc0d883370d6e34ac32e81c880e7317476e400f86661adc35e8c190cba30ec2208003001200040cb81b71e8e14a40ea8471001d01b60158003001200040e384b300e611b403a806d11ce269c192808f0122269418b81970efe0cc40d881c301ba1adc35e8f470052306461d841f0bf6259c0eb82ed12da3e5c2da88e0812301cc236807500da023c274802b134e239447480030012000419a86b70cba30641c38325032e126c2ca89671952362421284210b6e004c1698e6b0dee06c40da872700b6083c049408f8056269c0048001038e000c259852701b626b2036c0910012000401583370d6e18fc60c8c7b00da000c2ca841f17b60d24622831b18ce04b41ac8547031e32cc1c283b713fa26e466f89d880db0c6c2368003001200040e384b30a4e00a42fd82d90356000c25980090002071c01485fb00d901d6039802b001200040e3807511ce023c063807300ea00ac00184b3134a0cdc35b8c1906c6267a047c073005601d404789ac80eb01d4622831b18ce04e203ac00300ea056c6c6833680eb00ac03a8a03011f0024000800300f33a8c35e84410d6e306419381970b2a06dc294847118a901d619b86b7183231ec00180090002165420f8bdb06923fb40018c19001200040158c7b0366382a039cc67005601cc17c89a900ea025c50383350d6e306403c808f13fd01e6001802b066a1adc1928903120e01e41da85b70b7e0e1c32e8c19064a000c0048001032e16546e7841f00260b5416984db1cd63b4434b80d7036a096204bc02b120a000c0048001066e1adc63d8c19012e27fc48c882b17b5025e0158003001200042f589dc80eb00ac0048001038e000c2598a0f0a4e3a8c35b8c7b183201d406d8a0680eb000c03a8c2102b501d601580030012000441589ff17b60d244de40738056000c004800105e201cc61f8f57120a26a418d8b9f1e4e107c10d859503f61bcc83e8a0680e700ac0048001038e01cc16389a880e700ac004800100062e7c20f8e93141e0c9c7a3404784ce00a2015c047001200040e3806500b206c400480010006065c24d83370d6e00ac35c404780ea01cc0238009162a0004075800280e701cc048c3370d6e3064047c003001219ec00040738006002400081971e6e01cc02380090002000c19b80a50d6e1af435f8c190cba30ec65a8155188a0c6c6338595083e2f6c2a38359196603f419c8dcd002e1a1408e80a9039a39aa039c073011e000c2598047001200040e385270602127c179815b082e029c3f38c40811f01cc18f80470012000400181c7096609ea039cf37008e01cc00480010006057404c8b8e80e701cc79b40758012093c000407380120004001815d066e1adc35e8c190cba110404780030012000402383370d6e306463d85eb1679011e023809100ea002400081c705f20bc4523833f06e6019404e80568097012c4254047801200040e380030966024404b80c10996058c03980090002000c0cb80090002071c1658409063e000c25980a517561e543ec885d02fa011c2e98cf680e7024404b81630f8a0d940048001038e000c25980c109960cdc35b86b50d7e306432e86af196a005c08e810f0012000400180a502262d6c039902882270024000800300e6139a087cb53096a2d8a060cc3f012f0024048810f1eba030423680090002025c00140c1801200040018b611632030419a410f8e0e00240488e931eba11b4000800306661adc35e8c190cba110400780091eba0ccc35c8c1b0d6a2d640048b61070e3d74001849b0e1212347f84091812201d417c80090002071c0328cec81233a4c048846d188a029c07fcc6707320c7c18a84611fca10cc0b481fb02c63cd4118836b1962110c0bb839709f6016402d80470a8a25d2053c3370d6e1af435f8c190cba30ec2208cb5001200040018673011e2c62048c0090002000c6338c451d2602442308fe51e6a05a46a28231014e2c44075c33701831af435f8c3b196a19ca05bc0e318ed029e00480010006065c23083370d6e306424d83c10b2a362420f83db0a2e262a048ce9308da00240008003012202661938097866e1adc35e8c190cba110400740918012000c5ac83370d6e31ec3dc8448811f0c9c007c59512ce154c6ee8529023e003a03cc0030012000419986b718f630640d940758012000400184b3038e0c240328059066e06c435b86b9093600ae32e8c1b0312001438d400f8dae1162001c003188a0024633800f005627ac09b8009000200ac0018a01066e1af435f8c3b196a0dd4038c193018100ae0078c450056319c103802d0642002400081c71be2029c2fc8c6710e201c2015c0030012000401689ed064e381a007c003188a0024000800f13d626ac0ca802b14120c9403a8a01062e188c5f58ef680eb28241928970805700240008c450006003c4f589ab1b0a28440ca81c70056031c500402b866e1adc69580431aea034463089be801f025c007802d063231a42fc844b001200040e3877f10e200aa025ce2310b9003e01680090002) (ReplayFast.packedGroup 6 0x32dc51a402f802a009e007802d000601dc52940158116005400e83cf00e500560458073038e005475186b70d6a31ec6d380010496003c0168a3d01660d3c7f680271c2e285200ac073038e022c000824b1d461adc0258c670d7a110461d86b5001e0c741688327188a2fac250890f0a521aa450a8451070a396c05882f305ee0c540138031005e0dac25580151bc63d8410b813c8117022c6c28072811701dc03983370d7a30ec0018e1a80e70c9c03a800905920024000824b00ea01cc00482d1001e00b45168ea3069e1adc35a8c7b1fda39645098e17145d01ce0048075064e01cc164800f063a00241688075064e3a8c35b84a10d520e1418a800f188a24544eb831d001a2fac5098d491dde094c51787fd09aa380c16588948013000c03a8327001e00b40048adb1d461adc35a807714523a740038e59030a2b7470b8a8280ef003c02080008013000c03a8327001e0c7403b8a290012003203bc00f159a000200ac00f063a31140168015024a053c438831505ee275c1b5808b042e152a025c00f188a00b408480a2806f0524025400f80021b8c007800300ee294401b8375032a037c15b867480ef003c01b800100ba015c19b80f10d7e32d403b8f6906e901de0078003000232dc5ab40378006003c6238000801f003c3718000801f3174007803718ce01dc0e381a3007a188476e8111008603440008c4500062c645488b11035e31844f18ca1018a34f203bc00f1b0a00de007800100c201da007c001001e1bfc01b408f836235fa01bc0010dc6003c01b800300022934192807514520cd435e84411d6a0bf45298047a02a0bca007c0010dc600dc000808f038e3114007809700ba319c023852718de32e46a084d302ea073a007c0370006293419b86b718f6024c04780370002000c0e383370d7e32d4526891d188a28e400782b71ff2149c50b80c5073e03a47198bec811f00dc001808f012e01d456e816508d22b6a04bc3c70001024e0018a4b1e9628e2047c003000201845144079899201e201bc075006601d401b800318ce000462283370d7e32d40478e6f1b06017463787d301e2136405088d70229023e0478093066e1adc63d8c190bd6000c51c40938002023c0018a291b062a0c026800c811f00040018a4b15b60cdc35f8cb51b0631bc55180f11ffa2c4203cc34f06fd00de01b8079063e3aa424b8399188a319c18f8a31066d01e603a80330002000c03a8a29066e1adc60c8595083e1af461d891d188a28e40d7833b1a2224bc0aa81b11f86392a01bc03700e732dc000403780ea000c000803708da0e844a18a53013228a201bc075000600dc0198a52806f00cc0018a2900f2293a001c037000615240474003800600b4053808f000200dc0398c45012e2e2419a86b71a56065481e8042811f000403a8037014e01cc6228003005a2bf404b832501262bda01bc0a700e6000403a8003005a023c1d6809d05f60bc4625803706ca29bc05f833501e203dc35e805b1ff6288461d81b109fe13342fd82bd080e0764771815502a5027601b8a32811f01cc0008c45000600b401b809714cd01ce04e808f0346029c0008003188a025c17d82f1080a3b143e28863024e04bc0398a9a811f027410280a7000201d40018c45012e02745798325011d02760008003188a025c05384050152312c23382fb05e23ad419b88b50d6e3b0c60c805b013a0dcc24780b6814f00040018c45014d02de41582ea8153000401b80750006311404b8a2d1d6a312c23382fb066e1ad435780a7145e101419288b51d860fd2053c2fb05e202f456a8fe506e23f5204bc2fb017a2f1a03bc077066d024607082b719863de2047c075033a236c006406d823a30aa007c2ad0051000e0008d050005002606f8e648007024403a800300da09c4014400380ea00240008003011e003c5c88a671b0a2bda007c00900ea023c00780970a922c2204bc075011e003c193809391ee25c2007c00f011f000417d82f106d6311405e808e801f00040018c4b08a201d40048a7b14660c9c00740919b6e0002047c31910e22c7a03ac061000101ce17d87ba80130024259800100c200dc039813100da0ccc01481bb00ea2bfc2088af880eb000403083330d6e12cc0148c19212a0032039c00100c200dc0048073064e28d457c819d0002018401b8cd7146901ce0008061006e00240398075145a3a8c03bc6b71a56188400640758932000417d82f308a2018401b8ea30d6e1af4695844109e206c402d8fbd01e201d460b8d5680eb194450940738002018401b8009146a2be40ce800100c200dc4b88a3480db000417d82f31a06149c244847d07fe00ea004c00900020bec3eb83de801f3c3c7514009832e002419381c7001e335c0398e17157900ae0d8805b020e326a007c19700120c9c000800314d202dc52240098936065c00080031896114419986b70d7a34ac60c865d088212f4294800917961ce402181c9000e06c43548fbd07662af2004ca69113a2912001c2fb18962e7c7938a9f0076020403b812f185d0006004800100da00ac00789a10006071c0328059036201d44f48325066a0a545e5407580da0024015800f0002071c4d080030346023c62f400f801201b4015809113d2003c03a800113aa18f425289b481230cdc0018009000201d40cb815b092e1adc60c84bd0012)) (q (ReplayFast.packedGroup 6 0x3c402d81b10319075601e8023003201941df803e800b05740ea80050d4d07560db815d03aa1a9c338800b1839081e21e851d1f120afc33e4085985a021469f420585fe291a0edc1a103b5080601680b083f301d405a85c102b633d41ea41e59c0607920bfc1a902fd07c615b85c10515079605a85d70596077c62c41c1893607020efc5bb0b82031a0eecbc90d9a036a0ecc5391e9d06962e081a502e6310c31a830b1786351a0ebc2df0d9d073e1cf831513ae343a0e6ce210da107260d18eda838b03840d541c398f61704146853683672b240d941c1833616ec22d41bb814a00c20dac04d00e906ce02680308357300c021419189362e9c05a410381ce35c419080b501c61fe40818404831f0b4473e418d81c20adc26840d781ae038409641858636039c03588210b4a0db20c1c0df034a16ec621418181be300c0b9417f874e0ea47b08e98829b01ac839406380c605320bec0d9055105de29d817682cf087c0b3417b86b62d020bcc845016905de29985390a6a1a620bac44706c23e220b9c1a50089000600084e082df0004764416b80023e9a0b4c00119f905960008cfe82b70004513415580021f0a0a9c0012075054600086da829700044c9414980022e0a0a2c001170104fe00088fa827b00044c240b5800202d209dc001124104e60008a5e826f000452e413580022642098c001134504b60008a1882570004530412780022652091c0011311046e0008b7e823300044fb411380022de2088c0011709043e0008aec8213000456c40ff80022b9a07ec001129903e60008a5681d700045b840dd8002260a06dc00116dd031e0008b74818b00045b640c18002296205fc00116f902f600089f2816f00044f240b3800225da058c001169902a60008b46814f00045a440a380022d4204ec001169502660008978812f00045a7409380022dea048c00113f1022e0008b7280f300045c3407780022ba203ac001154101ce0008ab080e30004559404b80022aaa023c001156900c600089b6805f0004542402b800227c2013c00113f5005600089c6801f0004524400d800228aa004c00114b5000e4928001804e000c00e82b50056000c013800d0012003c25980011cf60542000c003001e00b40068009002a000417e818105e61194178802b004e00746338c4506e2392464d805b032a374415281b10c5e41b455e80d31cfe2cba015c027000600740008061001a0024007802d056a2be2001c027001a00240008061002a003c016800315c62d6438080a101222c62013c00d00120054007802d0002009c17e86ff05e229a4015840511662fcc380402b8002003c0168009002a1bfc0158027001a29a41a780610a2a30e465a87011c2e0284511842b148900ae00080610012003c016807300550036018800d1e4600ba018c001002a000c007802d001200bc17e82f106ca0bcc2328c67188a00c47ae8b610302115455480d307c500c600a8003001e00b4004800d00020bf4179846508be0bc4633831d188a21c41b5854b0b9e06040ee8e491552016c2988b18805f0024007802d18ce000400a8c4505fa1bfc17982f108ca0d940c08455144600bc82a8bff14e100be004800f005a000400a86ff188a003417e82f118ce0bcc232818108aa288c18e839906e2392418a8c9b00b6275c152829f0ffa2eac0178a44804f0024013400d8056003c18e8009002a311401680010062007403a895100ee0e6417e82f305e20c54232836b1bce173c0ee8181151a392402d8d81001900c6004800f005a0004030803080570024007802d000600040308ae28013011c00483271cea003c00a800100c2012c15380f90a3a00ac1ee8405071d012e015800100c2011c004801d002a0bf41798465017a0c9c0078c45005a012c0c08e4900b62d0c8368c171a9d012e0238009003a00ac0008061064e372a004c0471b0a0022015c0471b0a00ac0008061008e0c9c164402b801e011c0158d850002018415380f90b9a005428e82fd05e20d9417984650006319c1938c4502f21a2c30a800d0b12064406f8455008637d4541402b8942000c023800100c236140158adc808f01c4023824b0001011e0258001064e01c403c83330d7a1104023801480f300040308015145a0cbc35c90090d8a0d9403c40718002005437f801500020184193800300e228a2025c001196e00041938015009601c619986bd0882011e17e804680970004030804b064e00546228915145e0bf480482f306ca11940c08455065e40b4509404b801e0c741cc8315092e00ae000801505fa0bcc228900906e2319c1938c451d461af4220802b09e100be1298890802b0054017804b00e2003c016800100c200747af868915f101c6017800100c2012c0388f2300ef003c0168131059101c60008061002a003c016802f00960e641eb84d5066e1adc695869f1d963bcc78a834701a206547d88a8c80970004030802f002a003c016800315c60cdc35b8d2b032a0a24021402f802a003c0168001005e012c03b824b14d20cdc35e86bf187632d40388a4480ef0004030800f005a01ce1258a3480970054007802d00960c74000802f04960cdc35b86bd0d7e18fc61d8cb500e629c45228beb1c9d01ce007802d18ce0c7462283991f2a0c5451189d7148a1ff40c980d5194a29fa025c00100c20054007802d0063) (ReplayFast.packedGroup 6 0xdc4098fd4806f119c56a8ec300b61b7c6338fd501e2018408382a10f8a3b145d0812f0076028401b810f001a067403f40c9818a000203fc06101fe0714006406f9f060c3c06780fb205e01bc0648f65025201fc54d40cf9f060c6c06280ef202d031618b8f82813b074c70c40938022024a002c09b0232001405b8033013a02be0b88130813b026c00280b7006600ae02f8f770001001605a80af026200ac04e80bd000200b408c832b018a101418d80e30b820012062c015016a039c7e580f7006102be000802d02320674015809d000200b408c80bd070e02bc078840501c203140d580431dce0ddc31786350d5e32045e183e5022e0ee40fb85dd056216d4013851b0c2d031601e802d00ca1de2057c03d00ae016c0df8064813b027400040ab83ae0ef204ec02b013a04c401681910231027601587b9006200b408c804d0169026e01680008117037c066404b8cb6062a020c5270051001e05780b5000e3b2c0288096800f18dc31a866319023fe44e18092800300040038041210a0104025805f00b206c40b3805701161284030802b027a311405a8d7904a603ac0cd818b0cbe19845ef86410d2205947d29041018a031c08282c1092202a46be81dc80c7094c13087c8808303e4045801101d6010405a80610056311406f819900c63a0407881d28083022c05480b500c200ac06f8ecb0c6e18cc31a86631836320411b800b094206640c481b10a01001e0008007016a421402f805701e241bc030849101c601040d981b4808302c47308072800f00040038041011f04dc00881388083000400380e1010a386405286370c6a198c640811501e2016c0d88041011e05240ce90311855023e61584a1023a054c0c44041816a021400c80e1011e00440208070811f2114039408580c204640088090808305cc5e28352800f010403080070262029404280610262319c62283a503d2003c70a834f0036128a042c0b501c6018409880a502723114060838706523a1c0078db51856053c17b836500c603c434d40638632319c7cc87db050d001e020806300c201ac6338c45016a001c8368101074a3ef47ce81e9054a1f6c05b8f0d083e2b2a003c06101c2024420280bd070e0ca42508199031e02dc6da8c2b029e047417b8365010a03c464a8b39000e1b62042cf9900b61cd40474063808201ac6338c45003203840528e190c6e18d46678663190204540788f990fb6016c0d881bd010a033c05a8acb04a2018c04b84a10332062a042c38512d63ee2031c06b063205d421a80871b590106622806100c601040018131025a035c1c68e87001e07a404d8319010a04b204dcc4520ea0fac055404180c2026c048806101c202d407781690082066405b8319035209843f8409b98ce03840318c45016a03bc04e840b0a42026c0528199199e06ac03a80f103d202ae7cc86ac813b02d407080a5033206ac3fa80f11f31026e00c80e1016a211412981990362016c0d48b2c80c70184202816b00c604c409680d71d0e003c18c8085816a03bc1308f2480c701840318091006202f4194809b0169018e05a815501de00646f78635190206648478f990fe901060988147006100060008063010a00cc054831b01d603fc09e808b01ba02d415b80410f72039c54b80c506b20d846f581b712120c4c1d48dcd024a19b422686b3083a11444b2408581fe022c14180b51276012a041c3af0169018e02080f901fe02d40458c2b023a067c5dc8c7d121d014e0cf8e80809f037c05a4041809603fc0458035927602d2000c0f500020034020803302120c6c05a810f0b82038c026802f0f72039c202800586f6206a000c04101ea02d415b8001000a0174027831b02ee130c3958527006a2294261831b00ba31142058405015639b43e9805706f613641f782cf0c25013e01980b102de025c24c804d189201d46c180a6800b02d407a8041000202d4019804f06360adc0718e9306f6149c0028091029205140ae81a10386345a002c0b5056e038c00285c1034231dc3a088af030a0fec2c388dd071a06ec3f540058232046c0c98004809f02c41cd80968003038c09b8139000223bc24c86f118921a445e180c103e20d4c128906d0259010607a804f001a010402780f5001a005405a80e3064203f4622805302ea36d46f881ad089617e41438359010a020c2e384d480a70294084834f00363a1c3418e63071a0d9403b8e15005d01460538cef00e9013e05a82b701ea014402780531b6e003a027c32100ba013c0318405006a1e52029c0b501ea04e4168890f127619b40968e591c2e0302028c0b5056e038c07a8051024e31140488139130202940c6864d012e306c0ba8d2d028a10f47c4834906b23fbc6f38e0480a302d407a805100a6027449d82830061027605a8981014a192c326865d183634b405a8193013a112c6f881ad1ca63a2a04ec09d177204746f881ad087e3a2a029c0b5056e038c09d81310006003c0328981014a05d442c864b0c9a31ec60d8d2d001210f41038e971f11014605a818d0262064c190818d094206dc0ea897f0206014c02841d581c600c40b4838d05263a0a0c6c981197a1b3207ac0b501be03d405a818d0682043a0c6c18d016903d605a80df03aa082400a80fd188a1a2408483191b6a1f1c43880f4841302d406f818d833e010c31a8c81131e))) (q (q (ReplayFast.packedGroup 6 0x1418b80271c8a37040424027800e00146e08007002a0adc0028d67062e04fc6228119034200d46aa82ed083e10e469d80370cde306426085b50b760f440138401008100de00a8909012100d6003835d0009001e0038037006a1b8c0254035809a32dc003834906ba004c01a800301be09d201ac00706ba004c18e802d009a32dc622834900c2275c7548049011604e40608cef025a00d4615806b13c61f2c7f3404d996e001c1a48061001a037c1ae801300920332025c35d002500de003803700960174567872b00f60204674404b8136001c1a480170096013407c81370b8202aa026c0610136012c15b8049002e19d2025c017000e0d2403080ff021e17041c483bc809306640c9800c806f004c04d86e2802f037c07180f88027005c0008013001e005c04b831f1c8a042405a831f1276013a009c0b5006e02dc00b809700260d2406f84a103323a0431b862f0c6a198c5d48c81009206c402d80f102fa01d40258fbd015209dc05340499cfe06240368074806f005c05a80df00c204240cf8097000200dc5d78724802f012400b80c5001d005e0248061021208040168013069200f40d1801701520c8c13b80a71fca01341c68075010e41b2026c061021207241004017809201840848201009a005c31b404d834601ba00bc2010936004c02480610212068c331804d002e047401b8ed0809b1bcc622809900c2042410081a300ce01f403d806900d601d476e862f175231e40538fe5201a33c440c404ba11e278a024c201093602d40cd804d0656042415b80490152038c02587b900fd012e05a82010b82066c24d815b03f2329c0254049809a080405a819b0656042415b831f00aa018c03a80ed00a20122031c44f0099015605a80d5009f2fac03a404d8026003c02680b50402066c05b8e810c5e2ea406f83490112029c13b8cdf015201d449f8201033602dc7f48e80809b02dc10080b5033600b40848065035e0adc3bb8055048900de1288df702b5004e01b804d016a042405380130c7a01d2009c013001e039c0278013001e395405082b301520424053842d01690136009800f0132311402680571af22f7405a80b1015206d4073806b01f6043437e40378026003c03187b9006e04240268057016a35e40ad825d0162066c3ba40638026003c01b81a7021100de009800f0f7200da026c05f0026003a01bc0370026003c05a8075014602d403a820101da0134054403780ea00dc0e38013001e02d415b80b3005a08040d0815b0172018c24d83c1071a19fa024c8fd0fe61d4c0248260817302d40f282cb063e098447e40b3816a028e49d809680c702a418f8a0480a302d403a80b7199a0294031404f9be202c201bc0d50169004e0098109009e00da009c013014602c40278050814700f40084013800e02dc00c8097037e08040648c570c6a2f0c24d8013016a037c05980a71e9602a405c851b0306028a009c075012e080424d8007016e032462b862f175218dc33180b502b60364768903700263eb405980a68193067410040b9929237dc18888c28167001c05b8037021201440588089803200f401f862f175218dc3318011012e06fc7de80750107033c05a4051806e042400380b7005a02d402880a30106029c3fe8000810714840cc88030c5e2ea431b8663005a025c2508099188a337c03a817f010603c402d81b1029a062a041c19903a6200a028c007016e00dc05a8199100618d4640810900a200e484d8fc680a300dc084802d013231144ef8001008b06a418e8ea910e2379c7b0821703c6042a01bc195008a001c05b8201012e200c3198c1b0c6e198c00c80371771011601e8007038e019402c8007016e200c3198c1b0c6e198c00c81b11cd200de0058d1b016d001e03080370192001c01686e3188a02c404c80b30212003c0d18045008618dc31786351876198c640805100ea3294051808301520e3479583510696022407880f300b606c40c38e69023a047c0908e2f03fe08cc7284089800e00b437180370162018408480c9001e068c02280430c6e30ec31a8c81194a028c04180a900a201d41c6862f175206ac05c80a100ce0222041c007005a1b8c01b805100ea03240078061021202c40d18045008618d4640862f175218dc33180b51ff2029c6a6817c80a300dc003802d0dc603240078061021202c4022806d0346010c31a8c810c6e198c73481b100b603c44c780b4808b032401b8007005a1b8c027800e806b03a40964007800200dc030800702121b8c064800d003a02d40cc80df008a18dc31786631752033c687802e800f02d40008037000e025c37180dd032a3bcc3178ba90c6e198c00e80cf1a1e01c2003c0dd032a001c01a803701463bcc31b86630e4a000437180b51a1e054201ac26301b9001e06e8037000e1b8c0418096800f00046878001006e00d43fe803701ba0144077807101a6001a077c1951de618dc61d890f0169014604b8051016900d63718097006a01d206ec0c9027200dc00786e30002343c06480350259033e11d817c819300dc062c24b018a32dc05440c580c2092c08480b5056e01745f280b1032e126c63780f101c607e46c1807f9892029a01bc03700ba2b3c5ed872b025e04cc746406f809e010a01dc00d032e04da01bc0c9040a17e403780c5188a340c7c18c4b05f6319c56a831105d6) (ReplayFast.packedGroup 6 0xc087401d8006042200dc00301fd005e00180768023000c017400f800606ba006c0030019002e1c680308007002c016800318ce005a001c01b0022002c0d48003005a0004007851f087e307c01c80b50056011a00dc011001600b427740038006004600f800a80070184005802d093e002c01680010006001428f8011014e00e405f80b5014a018a008c00b0a3e00b409182c30001002e0228003003600f401a801d012605c4009800107323acc24b8001062e006c001803d0022052c09a80050032034c01f8633183618dc33181c718d2002c0264045809200d600d8003007a003c0088071003b06fc02d80f1000a000c052801b0032060405a401b8036000402581130732011405883171d52018400280a5188a319c288870d06ba1c1c1ba8415023600d41e8801d080204445f1857f05761fa483488ac8097003c03980498006034c00280190726338c07b825480370114058800f00e6000c0308005037e016c07880d3013a03ac0248113162e0e4c671864b06ba18fc714801a809301140588003001e01cc0698005037e016c078809d01d60c5c04a4045800a000c00780731e2a18bc5d486370cc60064041402b8006001460882aa800700ac00140318b82126c12986450dea1b4425f8935077500ae195805f17ba0002001c005014a000c04781bf00b603c409b800f025a05540f780b4804b0884713401b82c21c32001c0150006311400d812b004a026c18e8daf1d51009600a801b025600b403080010b9a007c1e1849e803f00b46e08000803700b400a800f025a04e400d80c10652177c1f386d50c7e337c05a401b805a00540018017988a000418e8ea913ae277c022400f80aa421400b802b0256003c00f802b210a003c0168139016a015409582bb002e040406080391dfa012c2ef84091155003e0029085002e00ac007801b004a002402a812b016a04dc21381c08057005c05a8055000a0064015802d0026037c01f8635190200c407881711f8e0442018c4230055007e3ed801f007100ae8428c4518ce00040158067009d00ae01580f1000a006405a80df1fbe3f1a015c9e30001005e03090870136421405a8055000a005c01580c7009204aa015c055016a014400b81df0bae0aec20588a903e6233200bc0b5210a005c02a8005026e04440758019005600fc1c3863702261a4c018405180aa175c05a8051022203ac2de8e1280a301542058055016a077c3db404f80aa017403c404b83ce07cc02c402580d20094025848705e20bdc17c84810026408c028404b803e01542048025009e06f4036806b00960dcc03789730ba501be074802480970e7c6e1804a80db1f141cf8da501f6012c2ed83cb010d013e00f804f1b4a31140e5802480d7015400f84091c8d01a602a81bf0a32118402d816317a6143a012c01f004900c60188101016a137415d81990b7a2022012c025000100ae00c80e5151e055c08840258056009402a8407005a06fc28c8d6d009e08bc034850f0a1a118c188806d043a08f403585d7016a021c78486d280db01546228d3d04620a747e080ca80d7015410e823d0bae02d4043814302a6066c09b4069988a06fc28c8d6d009e00b402a8955054601a40b6896d047a0c8c7bb81ed088a0502034c5a9188a357c2318cac80bb0044088402580aa101c0308001037e1464027802500ba3ae43f2405d814a0012012c0010a3206fc027802d00aa101c030800500ba031c05f8387014a01540168111188a14640df8d6d009e11b403088cb0fca3c44056823f004a222402f820d040604aa02ecbe7101a076475685a106e63c442e885630fc1015605a801f00aa421462280010a3606fc6b6804f005a1014002805b1ac6027c0788d3d058240fc69081f500ba00ec03482410b0a15042ec8607095e1432034c51b037e07d411984e9000a071c30d86190bce20ec64585d908e620e42a6821305de1f8c0ac888903fa19e4333887703720a5c148889280bb160423085890926322c30d403b81b600ec004405580ba01540098b1d00a302d44f180f100a241c40474051800a029406f805080cf0c740e7406381be37a4028841f01e23e6474d405d80c2421c62281bf009e007c03082691a250156030908680a313e408a404d809a046a027c0fb00b501360088144809703ec37c404981c600640d240218f720124016801f0202016c0068021026e06c40cb8009000a05743158ce68093007c01e804300ca34ca021c0230009008600f802d006630fc009401f9f2a3ef40df80008017067400c8d1b19ca002c010801f02be3b440c482970cd100ee070809c806f0574696862703b500d675d8bc08063034463080d6804f23dc01d401d8002165c2924015805a37c40768000800f3fb43648b28800b02d40038005188a04fc0138013006a0054838813101be007476586370c5e198c5d4803702320c7406781cf006100de0138013000e001401a801520e202ba01ac007004e004c0e38033005a02440db82b7000a00d40d680bb1a8600c201ac1c7006600b4048822b0261009e003800508f2001c0028c45027e009c18b8d67006a0bb421c8d3b062a00dc00a8043017a18f40184043895e023201bc007004e00b408c8005062e3914098819d01be06fc02d80f1008618dc3178663175205f423c8030806b2f1c6b3835502f60b941f04027800e)) (q (ReplayFast.packedGroup 4 0x16401e85fb007e00a426984ff004e088401282f71e7a21041b980c30a72150c05a800f0bb208441374009800e00240068011000a008c0ae802b00b206c401b40118136002e0058011003a005c01840119a0a001c015800b000e003402c81b1000a006423c81790021002e0038005004600ac005801f000e0014011802b00b206c40198037816a0adc0208037026d010615b819503a2014a019c0050012046c2cd845c803f001c00280230056015c078815d0012005c018811b0026117423c86350e5a02d464080a51245005e0038005004600ac005c02d1b820c040194007802a001c018801306ba0784386831f01da32dc6338d6708720f4c60588411931001e04d8031002602d4622800518ce0c6c000800b17b6151c1a4835919660e140038047056e01142e080e3039a0eea003cc6706b200046598385069202d400d801f0b82038c1dd80a50d961b141bf8365181e39e46e681fb0022001c00b400b816a010400d801f01c6066c00582e91c9a0042020c41f016a0014020804781d6193c08d4041856e0014020804581b600de05280368083068407185c1130214dc325400380060aba013c003004d00fe0018040807b000c0f54029800600a201cc003182d00d6001877e8067000c5fc4031800600ca017c0031dbd00ae0018064803f) (q (ReplayFast.packedGroup 2 0xc46228015008600ac02b8001002600c4002831d005a319c033802f000608b45868ea907da0dac4eb82191bcd00160008013013600c2000c005187e1c1c0004005801a00440058009000e00040108005004600ac01a8057036203c4013800f17a200ea007c01b00720272006c0430022002c003802b00ae) (ReplayFast.packedGroup 0 0x10026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31166 : (runProg 6 (evenMask 217) (s31166,get4 s31166 0) p31166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h94 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u101 (R u99 (R u71 Z1997 71) 99) 101)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s31166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5123 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6871,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2464,Z3271⟩,⟨⟨(R u74 Z498 74),Z5596,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1516,(R Z7332 u94 94),Z1516,Z1516⟩,Z2676,Z3574⟩,⟨⟨(R u71 Z765 71),Z6007,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7681,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2841,Z3830⟩,⟨⟨Z1035,Z6560,Z1035,Z1035⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R Z7813 u104 104),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,Z3074,(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5188 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1381 91),Z6929,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2542,Z3339⟩,⟨⟨Z565,(R (R Z5710 u36 36) u48 48),Z565,Z565⟩,⟨(R u91 Z1585 91),(R Z7354 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3635⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z6070 u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1941 101),(R (R Z7708 u94 94) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2900,Z3879⟩,⟨⟨Z1110,Z6721,Z1110,Z1110⟩,(R u101 Z2313 101),(R u121 Z3132 121),(R (R (R Z4861 u8 8) u36 36) u48 48)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5400 u48 48),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1424 91),(R Z6988 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2581,Z3446⟩,⟨⟨Z645,(R Z5797 u48 48),Z645,Z645⟩,⟨Z1641,Z7389,Z1641,Z1641⟩,(R (R Z2779 u38 38) u56 56),Z3716⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z6450 u94 94),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u121 Z2096 121),(R Z7730 u94 94),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2939 121),(R Z4715 u56 56)⟩,⟨⟨(R u71 Z1193 71),Z6777,(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2362,Z3178,(R Z4901 u8 8)⟩⟩,⟨⟨⟨(R u71 Z385 71),Z5462,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z7015 u104 104),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,(R u99 Z2626 99),Z3522⟩,⟨⟨(R u16 Z686 16),(R Z5870 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1749,Z7649,Z1749,Z1749⟩,Z2802,Z3780⟩,⟨⟨(R Z1011 u18 18),(R (R Z6504 u94 94) u104 104),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u74 Z2163 74),Z7761,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2977 121),(R Z4765 u8 8)⟩,⟨⟨Z1233,(R Z6837 u94 94),Z1233,Z1233⟩,(R Z2403 u48 48),Z3233,(R Z5022 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5134 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6875,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3293⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z5634 u48 48) u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1520,Z7338,Z1520,Z1520⟩,Z2680,Z3579⟩,⟨⟨(R Z773 u80 80),Z6018,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1883 37),Z7685,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2853 u103 103),Z3839⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6612 u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z2281 37),Z7834,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3096,(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5320 u48 48),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1388 91),Z6972,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2558,Z3355⟩,⟨⟨(R u74 Z593 74),(R Z5736 u48 48),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1592 91),Z7360,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2732 101),Z3661⟩,⟨⟨(R u82 Z911 82),Z6078,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u37 Z1972 37),(R Z7718 u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2909 u104 104),Z3883⟩,⟨⟨(R u82 Z1134 82),Z6727,(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R u101 Z2322 101),(R u121 Z3142 121),(R (R Z4865 u8 8) u36 36)⟩⟩,⟨⟨⟨Z289,(R Z5413 u56 56),Z289,Z289⟩,⟨(R u91 Z1428 91),(R Z6993 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u82 Z2585 82),Z3469⟩,⟨⟨(R Z666 u69 69),(R (R Z5843 u48 48) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7633 u94 94),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2790,Z3743⟩,⟨⟨(R u91 Z967 91),(R Z6462 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2117,(R Z7743 u104 104),Z2117,Z2117⟩,(R u121 Z2944 121),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨Z1202,Z6823,Z1202,Z1202⟩,Z2371,Z3195,Z4909⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5492 u48 48),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1504,Z7025,Z1504,Z1504⟩,(R u99 Z2639 99),Z3539⟩,⟨⟨(R u74 Z704 74),Z5955,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7662 u104 104),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2806,Z3799⟩,⟨⟨(R u82 Z1019 82),(R Z6522 u94 94),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z2196 u35 35),Z7766,(R Z2196 u35 35),(R Z2196 u35 35)⟩,(R u121 Z2982 121),(R (R Z4792 u8 8) u48 48)⟩,⟨⟨Z1237,Z6843,Z1237,Z1237⟩,(R Z2407 u48 48),Z3245,(R Z5051 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5150 u36 36) u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z6881,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R u57 Z2497 57),Z3311⟩,⟨⟨(R u27 Z531 27),(R Z5653 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1558 27),(R Z7343 u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2693,Z3602⟩,⟨⟨(R u16 Z789 16),Z6054,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1892 101),(R Z7691 u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2886,Z3859⟩,⟨⟨Z1095,(R Z6621 u104 104),Z1095,Z1095⟩,⟨(R u37 Z2290 37),Z7840,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3102 u108 108),(R Z4847 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z5356 u48 48),Z186,Z186⟩,⟨(R u91 Z1393 91),Z6978,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2570,Z3373⟩,⟨⟨Z621,(R Z5749 u56 56),Z621,Z621⟩,⟨Z1606,(R Z7374 u104 104),Z1606,Z1606⟩,(R Z2748 u85 85),Z3670⟩,⟨⟨(R u82 Z918 82),Z6086,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z7722 u94 94),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2929 57),(R Z4107 u56 56)⟩,⟨⟨Z1148,Z6767,Z1148,Z1148⟩,Z2336,(R u121 Z3150 121),(R (R Z4884 u8 8) u48 48)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5436 u48 48),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1447,Z6998,Z1447,Z1447⟩,Z2594,Z3473⟩,⟨⟨Z671,(R Z5850 u48 48),Z671,Z671⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7639 u94 94),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2794,Z3749⟩,⟨⟨(R u91 Z980 91),Z6488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2129 44),(R Z7747 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2950 57),(R Z4756 u8 8)⟩,⟨⟨(R Z1222 u8 8),Z6827,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2376,Z3205,Z4954⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z5535 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1508,Z7029,Z1508,Z1508⟩,Z2651,Z3547⟩,⟨⟨Z724,Z5990,Z724,Z724⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R Z7666 u104 104),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103)⟩,(R Z2829 u56 56),Z3814⟩,⟨⟨(R u82 Z1027 82),(R Z6530 u94 94),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u99 Z2214 99),(R Z7805 u104 104),(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4796 u8 8)⟩,⟨⟨Z1246,(R Z6857 u104 104),Z1246,Z1246⟩,Z2420,Z3258,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5175 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1377 27),(R Z6924 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2529 121),Z3315⟩,⟨⟨(R u91 Z550 91),(R (R Z5689 u48 48) u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1566 27),(R Z7349 u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2703 37),Z3614⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z6061,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u101 Z1937 101),(R Z7695 u94 94),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2892,Z3868⟩,⟨⟨(R u21 Z1103 21),Z6703,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2304 101),Z7849,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3112 57),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z5378 u36 36) u56 56),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u27 Z1399 27),(R Z6982 u94 94),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u82 Z2577 82),Z3380⟩,⟨⟨(R Z640 u5 5),(R (R Z5773 u36 36) u48 48),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1621,Z7384,Z1621,Z1621⟩,(R (R Z2774 u38 38) u56 56),Z3691⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z6093,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z2064,(R Z7726 u94 94),Z2064,Z2064⟩,(R u121 Z2933 121),(R Z4539 u56 56)⟩,⟨⟨(R Z1173 u7 7),Z6773,(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R (R Z2353 u38 38) u48 48),Z3172,(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),(R Z5450 u56 56),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103)⟩,⟨Z1470,(R Z7011 u104 104),Z1470,Z1470⟩,(R Z2618 u35 35),Z3515⟩,⟨⟨Z679,(R Z5857 u56 56),Z679,Z679⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7644 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2798,Z3757⟩,⟨⟨Z999,Z6492,Z999,Z999⟩,⟨(R u74 Z2152 74),Z7757,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2973 121),(R (R Z4761 u8 8) u48 48)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z6833 u94 94),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2380,(R Z3209 u94 94),(R Z5005 u48 48)⟩⟩,⟨⟨⟨(R u74 Z491 74),(R Z5569 u48 48),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1512,Z7033,Z1512,Z1512⟩,(R (R Z2670 u36 36) u56 56),Z3563⟩,⟨⟨(R Z750 u7 7),(R Z5999 u104 104),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u99 Z1847 99),Z7676,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2834,Z3820⟩,⟨⟨(R u82 Z1031 82),(R Z6540 u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u44 Z2233 44),(R Z7809 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4806 u8 8) u48 48)⟩,⟨⟨Z1252,(R Z6861 u104 104),Z1252,Z1252⟩,(R Z2429 u103 103),Z3263,(R Z5108 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5127,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6872,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2482 u104 104) u108 108),Z3277⟩,⟨⟨(R u74 Z501 74),(R Z5601 u48 48),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1517,Z7333,Z1517,Z1517⟩,Z2677,Z3575⟩,⟨⟨Z766,Z6013,Z766,Z766⟩,⟨(R u37 Z1879 37),Z7682,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2843,Z3833⟩,⟨⟨Z1040,(R Z6606 u104 104),Z1040,Z1040⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R Z7815 u104 104),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,Z3089,(R Z4827 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z5264 u56 56),Z141,Z141⟩,⟨(R u91 Z1382 91),Z6930,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2547,Z3341⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z5718 u48 48),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u91 Z1586 91),Z7356,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3637⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z6071 u104 104),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1957 u104 104),(R (R Z7709 u94 94) u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2903,Z3880⟩,⟨⟨Z1111,(R Z6723 u104 104),Z1111,Z1111⟩,(R u101 Z2316 101),(R u121 Z3136 121),(R (R Z4862 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5404 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1425 91),(R Z6989 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u82 Z2582 82),Z3447⟩,⟨⟨Z647,(R Z5799 u48 48),Z647,Z647⟩,⟨Z1650,Z7390,Z1650,Z1650⟩,Z2781,Z3726⟩,⟨⟨Z936,(R Z6452 u94 94),Z936,Z936⟩,⟨(R u121 Z2102 121),(R Z7731 u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2940 121),(R Z4736 u8 8)⟩,⟨⟨(R u71 Z1194 71),(R Z6818 u94 94),(R u71 Z1194 71),(R u71 Z1194 71)⟩,Z2366,Z3180,(R Z4902 u8 8)⟩⟩,⟨⟨⟨Z391,(R (R Z5466 u36 36) u48 48),Z391,Z391⟩,⟨Z1501,Z7022,Z1501,Z1501⟩,Z2627,Z3524⟩,⟨⟨(R u16 Z687 16),(R Z5871 u56 56),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1750,Z7650,Z1750,Z1750⟩,Z2803,Z3784⟩,⟨⟨(R Z1013 u18 18),(R Z6509 u94 94),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z2164 u108 108),Z7762,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2978 121),(R Z4766 u8 8)⟩,⟨⟨Z1234,(R Z6838 u94 94),Z1234,Z1234⟩,(R Z2404 u48 48),Z3234,(R Z5029 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5136,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1307,Z6876,Z1307,Z1307⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3294⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z5636 u48 48),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1524,Z7340,Z1524,Z1524⟩,Z2681,Z3593⟩,⟨⟨(R u16 Z778 16),Z6024,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 Z1885 37),Z7686,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2855 u103 103),Z3841⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6614 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z2284 37),Z7835,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3099 u108 108),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5333 u48 48),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1389 91),(R Z6974 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2563 u18 18),Z3357⟩,⟨⟨(R u74 Z605 74),(R Z5737 u48 48),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1596 91),(R Z7371 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2734 101),Z3663⟩,⟨⟨(R u82 Z913 82),Z6079,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R Z1983 u7 7) u35 35),(R Z7719 u94 94),(R (R Z1983 u7 7) u35 35),(R (R Z1983 u7 7) u35 35)⟩,(R Z2910 u104 104),Z3884⟩,⟨⟨Z1137,Z6728,Z1137,Z1137⟩,Z2325,(R u121 Z3143 121),(R (R Z4866 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5424 u48 48),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u91 Z1429 91),Z6995,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u82 Z2586 82),Z3470⟩,⟨⟨(R Z668 u69 69),(R (R Z5847 u48 48) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z7635 u94 94) u104 104),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2791,Z3745⟩,⟨⟨(R u91 Z971 91),(R Z6463 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2118 44),(R Z7744 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2945 121),(R Z4752 u8 8)⟩,⟨⟨Z1203,Z6824,Z1203,Z1203⟩,Z2373,Z3196,(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5493 u48 48),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1505,Z7026,Z1505,Z1505⟩,Z2642,Z3540⟩,⟨⟨Z706,Z5982,Z706,Z706⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7663 u104 104),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2821,Z3810⟩,⟨⟨Z1021,(R Z6523 u94 94),Z1021,Z1021⟩,⟨(R u99 Z2207 99),Z7767,(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z2998,(R Z4793 u8 8)⟩,⟨⟨Z1238,Z6845,Z1238,Z1238⟩,Z2412,Z3246,(R Z5052 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5165 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1348 82),Z6920,(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u121 Z2516 121),Z3312⟩,⟨⟨Z534,(R Z5656 u48 48),Z534,Z534⟩,⟨(R u27 Z1559 27),(R (R Z7345 u94 94) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2695,Z3603⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6055,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1901 101),(R Z7692 u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2887,Z3861⟩,⟨⟨(R u21 Z1097 21),(R Z6623 u104 104),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z2291 37),Z7843,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3103 u108 108),(R (R Z4849 u8 8) u36 36)⟩⟩,⟨⟨⟨Z187,(R Z5359 u56 56),Z187,Z187⟩,⟨Z1394,Z6979,Z1394,Z1394⟩,(R u82 Z2571 82),Z3375⟩,⟨⟨Z628,(R (R Z5754 u36 36) u48 48),Z628,Z628⟩,⟨(R u16 Z1614 16),(R Z7375 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2753,Z3688⟩,⟨⟨(R u82 Z922 82),Z6088,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R Z7723 u94 94),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,(R u121 Z2930 121),(R Z4163 u48 48)⟩,⟨⟨(R u21 Z1149 21),(R Z6768 u94 94),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2339,Z3155,(R (R (R Z4885 u8 8) u48 48) u56 56)⟩⟩,⟨⟨⟨(R u71 Z334 71),Z5441,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u21 Z1455 21),Z6999,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2595,Z3475⟩,⟨⟨(R u16 Z673 16),(R Z5851 u48 48),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7640 u94 94),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2795,Z3750⟩,⟨⟨(R Z985 u67 67),Z6489,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u44 Z2131 44),Z7754,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 Z2951 57),(R Z4757 u8 8)⟩,⟨⟨(R Z1223 u56 56),Z6828,(R Z1223 u56 56),(R Z1223 u56 56)⟩,Z2377,(R Z3206 u94 94),(R Z4956 u36 36)⟩⟩,⟨⟨⟨(R u74 Z486 74),(R Z5538 u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1509,Z7030,Z1509,Z1509⟩,Z2656,Z3548⟩,⟨⟨(R u16 Z725 16),Z5992,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),Z7673,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103)⟩,(R Z2830 u56 56),Z3816⟩,⟨⟨(R u82 Z1028 82),(R Z6531 u94 94),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2219 u108 108),(R Z7806 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4800 u8 8)⟩,⟨⟨Z1247,(R Z6858 u104 104),Z1247,Z1247⟩,Z2421,Z3259,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5176 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1378 91),Z6926,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2532 121),Z3316⟩,⟨⟨(R u91 Z554 91),(R Z5691 u48 48),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1571 27),(R Z7350 u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3620⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z6063,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u101 Z1938 101),(R Z7696 u94 94),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2894,Z3873⟩,⟨⟨(R u21 Z1104 21),Z6715,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u101 Z2307 101),(R u57 Z3116 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z5383 u48 48),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u27 Z1403 27),(R (R Z6984 u94 94) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2578,Z3427⟩,⟨⟨(R Z642 u5 5),(R (R Z5775 u36 36) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u16 Z1622 16),Z7385,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R (R Z2776 u38 38) u56 56),Z3692⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z6095,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u57 Z2067 57),(R Z7727 u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2934 121),(R (R Z4563 u36 36) u48 48)⟩,⟨⟨(R u71 Z1180 71),Z6774,(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R Z2354 u38 38),Z3173,(R (R Z4894 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),Z5452,(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103)⟩,⟨Z1489,(R Z7012 u104 104),Z1489,Z1489⟩,(R Z2619 u35 35),Z3517⟩,⟨⟨Z680,(R Z5858 u56 56),Z680,Z680⟩,⟨(R (R Z1734 u36 36) u38 38),Z7646,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2799,Z3763⟩,⟨⟨Z1006,(R (R Z6501 u94 94) u104 104),Z1006,Z1006⟩,⟨Z2160,Z7758,Z2160,Z2160⟩,(R u121 Z2974 121),(R Z4762 u8 8)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z6834 u94 94),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2381,(R Z3210 u94 94),(R Z5008 u56 56)⟩⟩,⟨⟨⟨(R u74 Z492 74),(R Z5583 u56 56),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1513,Z7034,Z1513,Z1513⟩,(R (R Z2672 u36 36) u56 56),Z3564⟩,⟨⟨(R u71 Z761 71),(R Z6000 u104 104),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u99 Z1848 99),Z7677,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2836,Z3823⟩,⟨⟨Z1032,Z6545,Z1032,Z1032⟩,⟨(R u44 Z2239 44),(R Z7810 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨Z1253,(R Z6862 u104 104),Z1253,Z1253⟩,(R Z2430 u103 103),Z3264,Z5115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5128 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6873,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R u74 Z504 74),(R Z5604 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1518,(R Z7335 u104 104),Z1518,Z1518⟩,Z2678,Z3577⟩,⟨⟨(R u71 Z768 71),Z6014,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u37 Z1880 37),Z7683,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2845,Z3835⟩,⟨⟨(R u21 Z1051 21),(R Z6608 u104 104),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2276,(R Z7816 u104 104),Z2276,Z2276⟩,Z3091,(R (R Z4828 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z5294 u48 48) u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1384 91),Z6931,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2552,Z3352⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z5734 u48 48) u56 56),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u91 Z1590 91),Z7358,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3639⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z6072 u104 104),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 Z1960 37),(R (R Z7710 u94 94) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2906 u104 104),Z3881⟩,⟨⟨Z1115,Z6725,Z1115,Z1115⟩,(R u101 Z2317 101),(R u121 Z3137 121),(R (R Z4863 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5408 u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1426 91),(R Z6990 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u82 Z2583 82),Z3449⟩,⟨⟨Z648,(R Z5820 u48 48),Z648,Z648⟩,⟨(R (R Z1653 u80 80) u94 94),Z7392,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2784,Z3727⟩,⟨⟨(R u27 Z941 27),Z6456,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2106 121),(R Z7732 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2941 121),(R (R Z4741 u8 8) u36 36)⟩,⟨⟨(R Z1196 u85 85),Z6819,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2367,Z3181,(R Z4903 u8 8)⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z5490 u48 48) u56 56),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1502,Z7023,Z1502,Z1502⟩,(R u99 Z2630 99),Z3525⟩,⟨⟨Z691,Z5953,Z691,Z691⟩,⟨Z1752,Z7651,Z1752,Z1752⟩,Z2804,Z3786⟩,⟨⟨(R u82 Z1016 82),(R Z6514 u94 94),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2170,Z7763,Z2170,Z2170⟩,(R u121 Z2979 121),(R Z4784 u8 8)⟩,⟨⟨Z1235,(R Z6840 u104 104),Z1235,Z1235⟩,(R Z2405 u48 48),Z3236,(R (R Z5038 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5141 u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1330 u10 10),Z6878,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u57 Z2490 57),Z3307⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z5639 u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1525,Z7341,Z1525,Z1525⟩,Z2684,Z3596⟩,⟨⟨(R u16 Z780 16),Z6037,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7687,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2856 u103 103),Z3854⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z6618 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z2285 37),Z7837,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3100,(R (R Z4842 u8 8) u48 48)⟩⟩,⟨⟨⟨Z184,(R Z5345 u48 48),Z184,Z184⟩,⟨(R u91 Z1390 91),Z6976,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2565 u18 18),Z3359⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5747 u56 56),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1597 91),(R Z7372 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2738 101),Z3666⟩,⟨⟨(R u82 Z914 82),Z6080,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R Z7720 u94 94),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,(R Z2911 u104 104),Z3890⟩,⟨⟨(R u82 Z1140 82),Z6729,(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2329,(R u121 Z3144 121),(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5431,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u91 Z1430 91),Z6996,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u82 Z2587 82),Z3471⟩,⟨⟨(R Z669 u69 69),(R (R Z5848 u48 48) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1657 u80 80),(R Z7637 u94 94),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2792,Z3746⟩,⟨⟨(R u91 Z973 91),(R Z6464 u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2119 44),(R Z7745 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z2946,(R Z4753 u8 8)⟩,⟨⟨Z1206,Z6825,Z1206,Z1206⟩,Z2374,Z3198,(R Z4914 u48 48)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5499 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1506,Z7027,Z1506,Z1506⟩,Z2647,Z3545⟩,⟨⟨(R u74 Z715 74),Z5984,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7664 u104 104),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2824,Z3811⟩,⟨⟨Z1022,(R Z6524 u94 94),Z1022,Z1022⟩,⟨Z2209,(R Z7803 u104 104),Z2209,Z2209⟩,(R u57 (R u27 Z3003 27) 57),(R Z4794 u8 8)⟩,⟨⟨Z1241,Z6846,Z1241,Z1241⟩,Z2415,Z3251,(R Z5081 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5173 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u74 Z1349 74),(R Z6921 u94 94),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u121 Z2519 121),Z3313⟩,⟨⟨(R u91 Z544 91),(R Z5659 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1560 27),(R Z7347 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2699,Z3604⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z6056,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z7693 u94 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,Z2889,Z3862⟩,⟨⟨(R u21 Z1098 21),(R Z6624 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z2294 37),Z7846,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z3106 57),(R (R Z4852 u8 8) u48 48)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z5366 u48 48),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u27 Z1395 27),Z6980,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2573,Z3376⟩,⟨⟨Z634,(R (R (R Z5770 u36 36) u48 48) u56 56),Z634,Z634⟩,⟨(R u16 Z1618 16),(R Z7376 u104 104),(R u16 Z1618 16),(R u16 Z1618 16)⟩,Z2758,Z3689⟩,⟨⟨(R u82 Z924 82),Z6089,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z7724 u94 94),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,(R u121 Z2931 121),(R Z4343 u48 48)⟩,⟨⟨(R u21 Z1150 21),Z6769,(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R (R Z2350 u38 38) u48 48),Z3158,(R (R Z4886 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),Z5443,(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,⟨(R u21 Z1461 21),Z7000,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2601,Z3508⟩,⟨⟨(R u16 Z674 16),(R Z5852 u48 48),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7641 u94 94),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2796,Z3752⟩,⟨⟨Z989,Z6490,Z989,Z989⟩,⟨Z2148,Z7755,Z2148,Z2148⟩,(R u57 Z2953 57),(R (R Z4758 u8 8) u36 36)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z6829 u94 94),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2378,(R Z3207 u94 94),(R Z4972 u48 48)⟩⟩,⟨⟨⟨(R u74 Z488 74),(R (R Z5544 u36 36) u48 48),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1510,Z7031,Z1510,Z1510⟩,Z2662,Z3550⟩,⟨⟨(R u16 Z727 16),(R Z5997 u104 104),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z7674,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,(R Z2831 u56 56),Z3817⟩,⟨⟨(R u82 Z1029 82),(R Z6532 u94 94),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u44 Z2226 44),(R Z7807 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4801 u8 8)⟩,⟨⟨Z1249,(R Z6859 u104 104),Z1249,Z1249⟩,Z2424,Z3260,(R Z5095 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5177 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1379 91),Z6927,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2537 u97 97),Z3322⟩,⟨⟨(R u91 Z557 91),(R Z5694 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1580 91),(R Z7351 u94 94),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2712 37),Z3632⟩,⟨⟨Z830,Z6064,Z830,Z830⟩,⟨(R u101 Z1939 101),(R (R Z7706 u94 94) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2896,Z3874⟩,⟨⟨(R u21 Z1105 21),Z6719,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u101 Z2310 101),(R u57 Z3117 57),(R Z4858 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z5390 u48 48),Z247,Z247⟩,⟨(R u91 Z1421 91),(R Z6986 u94 94),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2579,Z3441⟩,⟨⟨(R Z643 u5 5),(R (R Z5783 u36 36) u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u16 Z1626 16),Z7386,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R (R Z2777 u38 38) u56 56),Z3694⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z6262 u104 104),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u57 Z2070 57),(R Z7728 u94 94),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2935 121),(R (R Z4659 u48 48) u56 56)⟩,⟨⟨(R u71 Z1182 71),Z6775,(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R (R Z2355 u38 38) u48 48),Z3174,(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u71 Z380 71),(R Z5457 u48 48),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z7013 u104 104),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,Z2621,Z3519⟩,⟨⟨Z681,(R Z5863 u56 56),Z681,Z681⟩,⟨(R (R Z1735 u36 36) u38 38),Z7647,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2800,Z3775⟩,⟨⟨Z1008,(R (R Z6502 u94 94) u104 104),Z1008,Z1008⟩,⟨(R u74 Z2161 74),Z7759,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2975 121),(R Z4763 u8 8)⟩,⟨⟨Z1230,(R Z6835 u94 94),Z1230,Z1230⟩,Z2382,Z3211,(R (R Z5014 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u74 Z495 74),Z5587,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1514,Z7035,Z1514,Z1514⟩,Z2674,Z3570⟩,⟨⟨Z763,Z6005,Z763,Z763⟩,⟨(R u99 Z1854 99),Z7679,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2837,Z3824⟩,⟨⟨Z1033,Z6547,Z1033,Z1033⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R Z7811 u104 104),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,Z3052,(R Z4811 u8 8)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6869,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2432 u103 103),Z3265,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5131 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6874,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2485 u80 80) u104 104),Z3291⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5606,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1519,Z7337,Z1519,Z1519⟩,Z2679,Z3578⟩,⟨⟨(R u71 Z770 71),Z6015,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u37 Z1882 37),Z7684,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2850,Z3837⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6610 u104 104),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z2278 37),(R Z7817 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3093,(R (R Z4831 u8 8) u48 48)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5297 u48 48),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),(R Z6971 u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2553,Z3353⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z5735 u48 48),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u91 Z1591 91),Z7359,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2729 101),Z3641⟩,⟨⟨(R u82 Z910 82),Z6077,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 Z1961 37),(R (R Z7711 u94 94) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2908 u104 104),Z3882⟩,⟨⟨(R u82 Z1133 82),Z6726,(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R u101 Z2320 101),(R u121 Z3138 121),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨Z287,(R Z5412 u56 56),Z287,Z287⟩,⟨(R u91 Z1427 91),(R Z6991 u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2584,Z3465⟩,⟨⟨(R Z665 u69 69),(R (R Z5839 u48 48) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1654 u94 94),Z7395,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2788,Z3742⟩,⟨⟨(R u27 Z945 27),(R Z6461 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2112 u97 97),(R Z7742 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2942 121),(R (R Z4744 u8 8) u48 48)⟩,⟨⟨Z1201,(R Z6821 u104 104),Z1201,Z1201⟩,Z2368,Z3186,Z4906⟩⟩,⟨⟨⟨Z406,(R Z5491 u48 48),Z406,Z406⟩,⟨Z1503,Z7024,Z1503,Z1503⟩,(R u99 Z2632 99),Z3536⟩,⟨⟨(R u74 Z702 74),Z5954,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7661 u104 104),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2805,Z3789⟩,⟨⟨(R u82 Z1018 82),(R Z6521 u94 94),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u44 Z2177 44),Z7764,(R u44 Z2177 44),(R u44 Z2177 44)⟩,(R u121 Z2980 121),(R (R Z4789 u8 8) u36 36)⟩,⟨⟨Z1236,Z6842,Z1236,Z1236⟩,(R Z2406 u48 48),Z3239,(R Z5039 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5146,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1331 u10 10) u18 18),Z6879,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,(R u57 Z2493 57),Z3310⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5647 u56 56),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1526,Z7342,Z1526,Z1526⟩,Z2688,Z3598⟩,⟨⟨(R u16 Z783 16),Z6053,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1891 101),(R (R Z7689 u94 94) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2857 u103 103),Z3858⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z6620 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2287 37),Z7838,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3101 u108 108),(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨Z185,(R Z5348 u56 56),Z185,Z185⟩,⟨(R u91 Z1391 91),Z6977,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2568,Z3372⟩,⟨⟨Z618,(R Z5748 u56 56),Z618,Z618⟩,⟨(R u91 Z1598 91),(R Z7373 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2740 101),Z3668⟩,⟨⟨(R u82 Z916 82),Z6085,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z7721 u94 94),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,(R u57 Z2926 57),(R Z4003 u8 8)⟩,⟨⟨(R (R Z1145 u85 85) u94 94),Z6730,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,Z2335,(R u121 Z3149 121),(R (R Z4883 u8 8) u48 48)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5432,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1446,Z6997,Z1446,Z1446⟩,Z2588,Z3472⟩,⟨⟨(R Z670 u69 69),(R (R Z5849 u48 48) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z7638 u94 94),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2793,Z3747⟩,⟨⟨(R u91 Z977 91),Z6476,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2128 44),(R Z7746 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2948 57),(R Z4755 u8 8)⟩,⟨⟨Z1212,Z6826,Z1212,Z1212⟩,Z2375,Z3201,(R Z4933 u56 56)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5504 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1507,Z7028,Z1507,Z1507⟩,Z2649,Z3546⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5986 u94 94),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u99 Z1799 99),(R Z7665 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2827 u56 56),Z3813⟩,⟨⟨(R u82 Z1026 82),(R Z6529 u94 94),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u99 Z2211 99),(R Z7804 u104 104),(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4795 u8 8) u56 56)⟩,⟨⟨Z1243,Z6847,Z1243,Z1243⟩,Z2418,Z3252,Z5089⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z5174 u48 48) u56 56),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z6922,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,(R u121 Z2525 121),Z3314⟩,⟨⟨(R u91 Z548 91),Z5661,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1564 27),(R Z7348 u94 94),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2700,Z3613⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R Z6057 u94 94),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R u101 Z1936 101),(R Z7694 u94 94),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2890,Z3866⟩,⟨⟨(R u21 Z1099 21),Z6701,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z2296 37),Z7848,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z3111 57),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z5375 u36 36) u48 48),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u27 Z1398 27),Z6981,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u82 Z2574 82),Z3378⟩,⟨⟨(R Z639 u5 5),(R (R Z5771 u36 36) u48 48),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u16 Z1620 16),Z7383,(R u16 Z1620 16),(R u16 Z1620 16)⟩,Z2771,Z3690⟩,⟨⟨(R u82 Z927 82),Z6091,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z7725 u94 94),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,(R u121 Z2932 121),(R Z4395 u48 48)⟩,⟨⟨(R u21 Z1152 21),(R Z6771 u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R (R Z2351 u38 38) u48 48),Z3166,(R (R Z4887 u8 8) u48 48)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),(R Z5447 u48 48),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103)⟩,⟨(R u21 Z1467 21),(R Z7010 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2616,Z3512⟩,⟨⟨(R u16 Z675 16),(R Z5853 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1712,(R Z7642 u94 94),Z1712,Z1712⟩,Z2797,Z3756⟩,⟨⟨Z995,Z6491,Z995,Z995⟩,⟨(R u74 Z2150 74),Z7756,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2954 57),(R Z4759 u8 8)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z6831 u94 94) u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2379,(R Z3208 u94 94),(R Z4998 u56 56)⟩⟩,⟨⟨⟨(R u74 Z489 74),(R (R Z5568 u48 48) u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1511,Z7032,Z1511,Z1511⟩,(R (R Z2668 u36 36) u56 56),Z3551⟩,⟨⟨(R u16 Z728 16),(R Z5998 u104 104),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),Z7675,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103)⟩,Z2833,Z3818⟩,⟨⟨(R u82 Z1030 82),(R Z6539 u104 104),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u44 Z2227 44),(R Z7808 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4802 u8 8)⟩,⟨⟨Z1250,(R Z6860 u104 104),Z1250,Z1250⟩,Z2427,Z3262,(R Z5098 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z5187 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1380 91),Z6928,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2541,Z3326⟩,⟨⟨(R Z560 u67 67),(R Z5702 u56 56),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u91 Z1584 91),(R Z7352 u94 94),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2714 37),Z3633⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6069 u104 104),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1940 101),(R (R Z7707 u94 94) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2898,Z3875⟩,⟨⟨Z1109,(R Z6720 u94 94),Z1109,Z1109⟩,(R u101 Z2311 101),(R u57 Z3118 57),(R (R Z4859 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z5399 u48 48) u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1423 91),(R Z6987 u94 94),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u82 Z2580 82),Z3443⟩,⟨⟨(R Z644 u5 5),(R Z5789 u48 48),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1628,Z7387,Z1628,Z1628⟩,(R Z2778 u38 38),Z3696⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z6264 u104 104),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u121 Z2093 121),(R Z7729 u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2937 121),(R Z4711 u56 56)⟩,⟨⟨(R u71 Z1184 71),Z6776,(R u71 Z1184 71),(R u71 Z1184 71)⟩,Z2356,Z3175,(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u71 Z382 71),(R Z5460 u56 56),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z7014 u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u99 Z2623 99),Z3521⟩,⟨⟨(R u16 Z685 16),(R Z5869 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1737 u38 38),Z7648,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2801,Z3776⟩,⟨⟨Z1009,(R (R Z6503 u94 94) u104 104),Z1009,Z1009⟩,⟨(R u74 Z2162 74),Z7760,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2976 121),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z1231,(R Z6836 u94 94),Z1231,Z1231⟩,Z2394,Z3219,(R (R Z5017 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z5591 u48 48),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1515,Z7036,Z1515,Z1515⟩,Z2675,Z3572⟩,⟨⟨(R u71 Z764 71),Z6006,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1860,Z7680,Z1860,Z1860⟩,Z2839,Z3825⟩,⟨⟨Z1034,Z6558,Z1034,Z1034⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R Z7812 u104 104),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R u44 Z3069 44),(R (R Z4822 u8 8) u56 56)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6870,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2434 u103 103),Z3268,(R Z5120 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31166 ok31166)
