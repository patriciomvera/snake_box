import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s15154 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14898937882) (lf 155653) (lf 155653)) (lf 2023609) (lf 16040943843) (lf 138549069316126)) (node (lf 783713206178758790) (lf 141300197695665) (lf 16443416757) (lf 9297915703657241051164)) (node (lf 121506840682645) (lf 121510330785989) (lf 70926620958785) (lf 1117024664016584800)) (node (lf 11745435815) (lf 70925010313297) (lf 3187075) (lf 1153009474933358624))) (node (node (node (lf 4630585349) (lf 122056528871456) (lf 4630585349) (lf 4630585349)) (lf 12953526441) (lf 132507192090855) (lf 13423296570)) (node (lf 117110136348821) (lf 1026937276696404100) (lf 1153058410315186360) (lf 131954818383900)) (node (lf 105014166282383) (lf 6241869851) (lf 3211529) (lf 2023450)) (node (lf 11879653513) (lf 15772475619) (lf 16912572540) (lf 17181016192))) (node (node (node (lf 1122439) (lf 999920075367235676) (lf 1122439) (lf 1122439)) (lf 3959857181) (lf 141303419314353) (lf 16644636792)) (node (lf 7895918115861830975622) (lf 1925325) (lf 141304224719085) (lf 9150620974244193681436)) (node (lf 10625756967207516209176) (lf 12839492372788973043740) (lf 3195179) (lf 1152996279988125704)) (node (lf 105015240155279) (lf 16443613413) (lf 1135009370007896122) (lf 9529671694))) (node (node (node (lf 900812293645844612) (lf 1153049056546455632) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953575599) (lf 1859795) (lf 17047617662)) (node (lf 32437673631771) (lf 7449862223) (lf 140204578824383) (lf 9298275998224501112872)) (node (lf 1859747) (lf 140202833862815) (lf 3342673) (lf 1153002877863591956)) (node (lf 131953275027624) (lf 136904835916005) (lf 102265050841116) (lf 11812372500)))) (node (node (node (node (lf 1106053) (lf 129757271015450) (lf 1106053) (lf 1106053)) (lf 1564839) (lf 132507057823949) (lf 16107503656)) (node (lf 945853788350218387) (lf 1153027620231119024) (lf 2089207) (lf 6862999529118679597084)) (node (lf 990879889489035404) (lf 121510330671253) (lf 141304358904001) (lf 1117024664419237990)) (node (lf 15503515811) (lf 12987084341976450695200) (lf 10201686040) (lf 15839133836))) (node (node (node (lf 1122437) (lf 1062970469076664352) (lf 1122437) (lf 1122437)) (lf 16711622825) (lf 131407411994799) (lf 16107651130)) (node (lf 7822230218758660702340) (lf 15503908999) (lf 16980599003) (lf 9298113862040845713436)) (node (lf 122608365592719) (lf 16846135515) (lf 3211535) (lf 16577708126)) (node (lf 15637749897) (lf 130307766132963) (lf 1008889888743620632) (lf 1153042460282191964))) (node (node (node (lf 1237127) (lf 15839297604) (lf 1237127) (lf 1237127)) (lf 8389091357) (lf 1153054011597586608) (lf 123159664394326)) (node (lf 84122774184073) (lf 1925259) (lf 1153060609606975724) (lf 9372062967922403770396)) (node (lf 106113677910169) (lf 9298167940976811344076) (lf 3178821) (lf 9445732839631948070920)) (node (lf 131404458745999) (lf 15638257891) (lf 131956428857440) (lf 11812323342))) (node (node (node (lf 1155211) (lf 130856648556636) (lf 1155211) (lf 1155211)) (lf 12819325087) (lf 8389599349) (lf 900822190256504856)) (node (lf 10404369013426366930962) (lf 184724396580942) (lf 9445881521099733975230) (lf 1035937877941076026)) (node (lf 15369412771) (lf 1144037465621479638) (lf 3342685) (lf 1146906)) (node (lf 1482931) (lf 132506789388489) (lf 123155772080156) (lf 1062970468271357972)))) (node (node (node (node (lf 1138823) (lf 11812470816) (lf 1138823) (lf 1138823)) (lf 2023591) (lf 1135039063399416036) (lf 136351119769646)) (node (lf 99516339626131) (lf 565315) (lf 13872528070710259515496) (lf 8264979100320919928860)) (node (lf 990879889489035404) (lf 990909030104334484) (lf 141303956250817) (lf 1144052859924365436)) (node (lf 8486285992611741450374) (lf 141302345474209) (lf 12080734260) (lf 122055186694224))) (node (node (node (lf 13221601413) (lf 9445732852826087604256) (lf 13221601413) (lf 13221601413)) (lf 12752216242) (lf 1144046262788374702) (lf 13423345728)) (node (lf 10268893331) (lf 15436791942) (lf 17114816699) (lf 9150593952646429409308)) (node (lf 999903581619609742) (lf 1810525) (lf 3277077) (lf 17180917811)) (node (lf 8560118009301034123400) (lf 15906676963) (lf 109961632899100) (lf 1153043559793819742))) (node (node (node (lf 1188972292462395396) (lf 9445732872617296904260) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1024065) (lf 2007251) (lf 136354475212896)) (node (lf 101715094446217) (lf 13758931085) (lf 1153060609204256988) (lf 1080990365010149406)) (node (lf 123708011454617) (lf 9298154428528259072156) (lf 3162443) (lf 9530605582)) (node (lf 1071961176731410574) (lf 16040911015) (lf 139654083993726) (lf 120955809267726))) (node (node (node (lf 112159649513604) (lf 15973843054) (lf 112159649513604) (lf 112159649513604)) (lf 17114325151) (lf 16712114405) (lf 9371657643955939688476)) (node (lf 51129505521691) (lf 14430150867) (lf 70927023841401) (lf 9371954901322555981888)) (node (lf 98967322116228) (lf 1144036915530088606) (lf 3162479) (lf 15838838810)) (node (lf 12416622741) (lf 9150666052579048063144) (lf 136349911810076) (lf 1071986463619268628)))) (node (node (node (node (lf 1335435) (lf 990879885126402080) (lf 1335435) (lf 1335435)) (lf 12953526453) (lf 1135039063399366860) (lf 123157382692916)) (node (lf 99516339658901) (lf 125907840344261) (lf 1153058410315284712) (lf 9297996768450533867548)) (node (lf 52229017165839) (lf 14430134423) (lf 9482770506747171700928) (lf 2023564)) (node (lf 15637749927) (lf 140752589668512) (lf 15033524320) (lf 14765097052))) (node (node (node (lf 1006706695) (lf 15570698344) (lf 1006706695) (lf 1006706695)) (lf 4362559541) (lf 132507192107185) (lf 139650862661696)) (node (lf 14429642899) (lf 127556839309448) (lf 2072701) (lf 1080989265364287516)) (node (lf 53328528793625) (lf 68725718556701) (lf 3326235) (lf 999873890375385096)) (node (lf 3154436111) (lf 134705812644037) (lf 1134992877333479452) (lf 81373390077966))) (node (node (node (lf 110512261111941) (lf 17180917840) (lf 110512261111941) (lf 110512261111941)) (lf 4362592303) (lf 2023603) (lf 139653278580836)) (node (lf 828750302635278484) (lf 1062970472097415308) (lf 141304358985967) (lf 9298167911833444024360)) (node (lf 1008911880453079196) (lf 69825498701855) (lf 3178833) (lf 81373256351764)) (node (lf 132504104607919) (lf 57731273498665) (lf 86871887822876) (lf 9932324884))) (node (node (node (lf 1216014783430770703) (lf 9445732885811436437596) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 106115691323553) (lf 16980549845) (lf 8412471988117571960860)) (node (lf 51129505521685) (lf 14698569875) (lf 70927023808577) (lf 131956832010342)) (node (lf 125356406489220) (lf 53332690051105) (lf 3252619) (lf 990879888347725856)) (node (lf 1515699) (lf 909419) (lf 116558836432926) (lf 1441818))))) (node (node (node (node (node (lf 155655) (lf 1933338) (lf 155655) (lf 155655)) (lf 1564851) (lf 16846282987) (lf 139648580960286)) (node (lf 1812111379) (lf 141300197695649) (lf 991351) (lf 6862972507520915324956)) (node (lf 121506840682637) (lf 121510330785941) (lf 141304359002361) (lf 1144046261780856928)) (node (lf 11342766215) (lf 53332555735073) (lf 3219847) (lf 1441932))) (node (node (node (lf 4630683653) (lf 15839002656) (lf 4630683653) (lf 4630683653)) (lf 12953526425) (lf 140203907735787) (lf 116560715481146)) (node (lf 6641530511650192507012) (lf 1026937276964839556) (lf 8523833403) (lf 1117002669220626460)) (node (lf 122606352326799) (lf 6376087579) (lf 3227913) (lf 10737836064)) (node (lf 15637815465) (lf 15504007331) (lf 17046790270) (lf 999920072951316572))) (node (node (node (lf 10134610055) (lf 1071964470836330564) (lf 10134610055) (lf 10134610055)) (lf 8389091381) (lf 1153054011731837160) (lf 16913072252)) (node (lf 1253401) (lf 1679499) (lf 141304224719069) (lf 9298194926834138529820)) (node (lf 88521357631641) (lf 139103322218709) (lf 3359031) (lf 15838806024)) (node (lf 131404458762415) (lf 15906676933) (lf 1008911878976176192) (lf 129751901749262))) (node (node (node (lf 7379454317793297612932) (lf 1153052355081388112) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12953575583) (lf 1859763) (lf 138555109113976)) (node (lf 10404224882845128286226) (lf 6375989263) (lf 140203773386943) (lf 9372080988917983051816)) (node (lf 15235080355) (lf 140202699612375) (lf 3178845) (lf 87970325725210)) (node (lf 131954281685166) (lf 128108608659657) (lf 105563585773596) (lf 122055723565076)))) (node (node (node (node (lf 1138821) (lf 1071978764487606298) (lf 1138821) (lf 1138821)) (lf 1564823) (lf 139104396091597) (lf 102266258800686)) (node (lf 83418980840616371454885892) (lf 1153027620231119008) (lf 2023655) (lf 9297969746852769595420)) (node (lf 120957017759892) (lf 134705007206549) (lf 141304224751809) (lf 1144046262183510118)) (node (lf 11745419399) (lf 141302345490653) (lf 10470121500) (lf 13154484292))) (node (node (node (lf 13221568645) (lf 8781641058972081029152) (lf 13221568645) (lf 13221568645)) (lf 16711622809) (lf 140203773452463) (lf 136351925076026)) (node (lf 7822230220957683957892) (lf 15436792008) (lf 16980598971) (lf 8265105201110486532124)) (node (lf 855771900802154638) (lf 14967070931) (lf 3244303) (lf 16577790056)) (node (lf 101716705222793) (lf 128108474425541) (lf 756690508633669660) (lf 1044957168736731230))) (node (node (node (lf 1368199) (lf 8191345268403510935620) (lf 1368199) (lf 1368199)) (lf 532533) (lf 2023669) (lf 139652339056726)) (node (lf 88520954929289) (lf 128657491853450) (lf 1153060609606975708) (lf 9372080982320913285148)) (node (lf 106113677893785) (lf 8265136760400524181660) (lf 3195205) (lf 78074721026062)) (node (lf 855780697969049742) (lf 16040927463) (lf 1117015862219309152) (lf 1071953477867782158))) (node (node (node (lf 1171595) (lf 140752253354076) (lf 1171595) (lf 1171595)) (lf 17114325179) (lf 8121131093) (lf 1080966175351324696)) (node (lf 1286173) (lf 22549241934) (lf 9445881518900173848766) (lf 131954818629690)) (node (lf 15369412777) (lf 1008928926708973726) (lf 3318163) (lf 120955675050010)) (node (lf 1532083) (lf 136904835899593) (lf 125354795368476) (lf 8781641052375011262484)))) (node (node (node (node (lf 1204359) (lf 990888685782925344) (lf 1204359) (lf 1204359)) (lf 9076653869361316282518) (lf 1080994218402152652) (lf 102266661453876)) (node (lf 117108525670547) (lf 1613893) (lf 13872528070710259515448) (lf 8412553052910864777244)) (node (lf 1302559) (lf 1098999269653364884) (lf 141303956119745) (lf 12013633562)) (node (lf 1333122668064743462) (lf 140752589668572) (lf 12483387450) (lf 127552744915024))) (node (node (node (lf 1220741) (lf 13154779204) (lf 1220741) (lf 1220741)) (lf 137451705688242) (lf 1144045712696983726) (lf 16107700288)) (node (lf 10671562903) (lf 15638012101) (lf 16846250171) (lf 9298167905236374257692)) (node (lf 999903581552427150) (lf 68725987057749) (lf 3162395) (lf 9396355080)) (node (lf 483375) (lf 134706081112293) (lf 1008892087766876188) (lf 1153049057351958632))) (node (node (node (lf 92919001325703) (lf 14764703824) (lf 92919001325703) (lf 92919001325703)) (lf 434205) (lf 2007219) (lf 138553498501216)) (node (lf 101715631349897) (lf 15906611405) (lf 70927023726687) (lf 900822191330246696)) (node (lf 864779649745649816) (lf 9298167940976408625308) (lf 3195211) (lf 1152999579328708622)) (node (lf 1071961176664227982) (lf 9076870068535266394278) (lf 1144050654123114616) (lf 122055320911886))) (node (node (node (lf 1171471) (lf 17181802624) (lf 1171471) (lf 1171471)) (lf 9371810785588751483038) (lf 16712114389) (lf 6862945485923151052828)) (node (lf 1946378261) (lf 14698586323) (lf 70927023841377) (lf 1117024661869101120)) (node (lf 125356406538402) (lf 1843297) (lf 3285391) (lf 140746884644890)) (node (lf 16443154581) (lf 9150666052579047833768) (lf 138548935098396) (lf 10737680410)))) (node (node (node (node (lf 1335443) (lf 999887084515360800) (lf 1335443) (lf 1335443)) (lf 12416622761) (lf 1957999) (lf 16107601972)) (node (lf 117108525703317) (lf 1026937276964864197) (lf 9445854497302812360888) (lf 1008916278163537948)) (node (lf 52228882915343) (lf 14967038103) (lf 9482770504547611443392) (lf 135804451127388)) (node (lf 97318121824393) (lf 140752589652128) (lf 15301959780) (lf 14899314782))) (node (node (node (lf 9597689991) (lf 1933488) (lf 9597689991) (lf 9597689991)) (lf 532539) (lf 141303419347177) (lf 15034024032)) (node (lf 10671546503) (lf 745551) (lf 8658067549) (lf 9150611967044938924060)) (node (lf 53330676293663) (lf 12839492374438441861204) (lf 3178785) (lf 11812274184)) (node (lf 7449468943) (lf 16443580645) (lf 864777999202385950) (lf 8191020979543525720078))) (node (node (node (lf 110512261243017) (lf 999920069864292432) (lf 110512261243017) (lf 110512261243017)) (lf 8523341883) (lf 2056419) (lf 16108011622)) (node (lf 828746454143238280) (lf 6376005711) (lf 141304358887647) (lf 1080989266169593896)) (node (lf 1008911880453079192) (lf 69825364418591) (lf 3211601) (lf 9933258772)) (node (lf 132504104607913) (lf 66527500754985) (lf 92369446043676) (lf 129752304402452))) (node (node (node (lf 86871016292486) (lf 1071986468451106908) (lf 86871016292486) (lf 86871016292486)) (lf 141300197744817) (lf 16980549813) (lf 8486258964412544385052)) (node (lf 6241394717) (lf 981902380739747986) (lf 70927023611969) (lf 136355549610104)) (node (lf 125356406538372) (lf 70925010329681) (lf 3375481) (lf 999887087602483232)) (node (lf 1564857) (lf 16040960235) (lf 117658348077086) (lf 999906875724562458))))) (node (node (node (node (node (lf 286739) (lf 15972810778) (lf 286739) (lf 286739)) (lf 1466535) (lf 132507057873125) (lf 102265856147496)) (node (lf 10134659219) (lf 141300197630113) (lf 1040503) (lf 8412499009715336232988)) (node (lf 121506572181645) (lf 117112149942421) (lf 141304359002337) (lf 1080990369707769956)) (node (lf 15503532199) (lf 70925010313249) (lf 3359103) (lf 120958091362396))) (node (node (node (lf 9463472261) (lf 130852622024736) (lf 9463472261) (lf 9463472261)) (lf 16711688377) (lf 140203907735783) (lf 123157785346106)) (node (lf 7822122132367603810436) (lf 15503909065) (lf 17114833147) (lf 1135017067730141212)) (node (lf 122608365609119) (lf 14967087323) (lf 3326217) (lf 135804451422300)) (node (lf 12416524425) (lf 1053968771944571042) (lf 711652313336627224) (lf 1044956069225103452))) (node (node (node (lf 11208351879) (lf 1153029265336959044) (lf 11208351879) (lf 11208351879)) (lf 483357) (lf 1085498367919587504) (lf 123159530176596)) (node (lf 18143619751945) (lf 1925339) (lf 141304224653533) (lf 1117024659453181980)) (node (lf 106113677910173) (lf 139103322218653) (lf 3350935) (lf 8191345235418162102280)) (node (lf 131403519221903) (lf 16443547845) (lf 1116998270033264704) (lf 1152999578522566670))) (node (node (node (lf 900812294652502150) (lf 122060555403356) (lf 900812294652502150) (lf 900812294652502150)) (lf 17114341567) (lf 1728691) (lf 139654620758136)) (node (lf 10404368998033204142098) (lf 7449731087) (lf 9445881521099734106334) (lf 7084387492795500675124)) (node (lf 12148088995) (lf 122610245099679) (lf 3195229) (lf 11812306970)) (node (lf 1080969475564880040) (lf 136904835915977) (lf 13423050780) (lf 15838904340)))) (node (node (node (node (lf 1204357) (lf 1153049056546455578) (lf 1204357) (lf 1204357)) (lf 2023615) (lf 139104127590605) (lf 13423198254)) (node (lf 86321931657363) (lf 1153027620231053472) (lf 2023639) (lf 900822190524940316)) (node (lf 120957017759884) (lf 134704470204565) (lf 141304224686273) (lf 1135043461646352504)) (node (lf 15503581351) (lf 123710025212065) (lf 10604339230) (lf 1146960))) (node (node (node (lf 10000375941) (lf 9445723845626832846880) (lf 10000375941) (lf 10000375941)) (lf 9150449853405299277976) (lf 1144046262788374758) (lf 138550948364346)) (node (lf 7822230220957885309060) (lf 14362935430) (lf 17114816747) (lf 9371909845535072895004)) (node (lf 999887088878010510) (lf 16846151899) (lf 3293455) (lf 1933491)) (node (lf 128105521225897) (lf 15638241507) (lf 837755301926486044) (lf 129757271392350))) (node (node (node (lf 1122313) (lf 9445723865418042146884) (lf 1122313) (lf 1122313)) (lf 8389140533) (lf 2056437) (lf 125359358771296)) (node (lf 88520954912905) (lf 14832738501) (lf 1153060609606910172) (lf 131954818400286)) (node (lf 123705863938201) (lf 9298167940976811344028) (lf 3227973) (lf 720654015100354574)) (node (lf 1071961176731410598) (lf 15638257831) (lf 1144037459983581280) (lf 9445615749340171108366))) (node (node (node (lf 85771370446980) (lf 15839510622) (lf 85771370446980) (lf 85771370446980)) (lf 12819226783) (lf 8389566549) (lf 7895918118056491204636)) (node (lf 18143888236565) (lf 184724396580942) (lf 9408965512754617893054) (lf 9298194943326812946490)) (node (lf 15369314437) (lf 1144037465621479582) (lf 3490145) (lf 122055186694170)) (node (lf 1466531) (lf 136904835899561) (lf 126454307012636) (lf 1062971567783002132)))) (node (node (node (node (lf 1335431) (lf 999895885037682720) (lf 1335431) (lf 1335431)) (lf 4362543129) (lf 1135039063399416012) (lf 105565196386356)) (node (lf 117110136283283) (lf 1459212463387459588) (lf 13872496543863466164280) (lf 8486340029205837201436)) (node (lf 18144022454287) (lf 1098999269653250196) (lf 141303419248833) (lf 16577036314)) (node (lf 11879653543) (lf 123709958095008) (lf 12886040640) (lf 130851279847504))) (node (node (node (lf 13221666949) (lf 14765391964) (lf 13221666949) (lf 13221666949)) (lf 137451705688242) (lf 132507192107241) (lf 136352327729216)) (node (lf 14429659287) (lf 13490495625) (lf 16846119099) (lf 9371954881531346681884)) (node (lf 1318945) (lf 53332555767837) (lf 3195163) (lf 1152998479548645384)) (node (lf 1342130966965370914) (lf 130307766132933) (lf 131951865454620) (lf 1153052355886841966))) (node (node (node (lf 110511187370119) (lf 14898937936) (lf 110511187370119) (lf 110511187370119)) (lf 1024053) (lf 2056439) (lf 139653010145376)) (node (lf 6789122479188201341064) (lf 14832738445) (lf 115457138711704186634747966) (lf 9297996775047603634216)) (node (lf 1008894837821505688) (lf 69825498701911) (lf 3260747) (lf 81373255909396)) (node (lf 106114751783081) (lf 1908841) (lf 85772107743256) (lf 15838855182))) (node (node (node (lf 1216014782356905990) (lf 1062971572614840412) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 8657575969) (lf 16712114357) (lf 900812294920142876)) (node (lf 51129237069845) (lf 14698602707) (lf 70927023841345) (lf 1135039060378615872)) (node (lf 125355601182852) (lf 53332690051153) (lf 3309935) (lf 87970326118432)) (node (lf 1098979476296319124) (lf 9150666052578913616040) (lf 139648446742556) (lf 999887084514967578)))) (node (node (node (node (lf 729663413244969092) (lf 1153009474127659040) (lf 729663413244969092) (lf 729663413244969092)) (lf 12416622745) (lf 13503516619794991923246) (lf 138550545711156)) (node (lf 99516071190661) (lf 954875284611965060) (lf 1153058410315284664) (lf 1026930676673052700)) (node (lf 88521357582479) (lf 1108007568553951382) (lf 9482761497348356702400) (lf 135805256433768)) (node (lf 128104984289447) (lf 15504023779) (lf 1966219) (lf 1933452))) (node (node (node (lf 10134560903) (lf 15973351534) (lf 10134560903) (lf 10134560903)) (lf 8389140539) (lf 132507057856689) (lf 15436677222)) (node (lf 14429708439) (lf 1486246157188972610) (lf 141304224768237) (lf 9298185919634883772444)) (node (lf 53330676293657) (lf 12839366271999406669852) (lf 3326241) (lf 107761266884616)) (node (lf 97318524477583) (lf 15638241477) (lf 1008893187278503966) (lf 1062930885449515022))) (node (node (node (lf 756688309476966532) (lf 1153042459476590672) (lf 756688309476966532) (lf 756688309476966532)) (lf 8523341871) (lf 2056403) (lf 16644964472)) (node (lf 828750302635278472) (lf 7449747535) (lf 141304358887615) (lf 1080990365681238056)) (node (lf 1008911880453062808) (lf 123710025195679) (lf 3244369) (lf 990873291277959188)) (node (lf 105564995961000) (lf 66527500738601) (lf 95667980976156) (lf 8191075026037589147668))) (node (node (node (lf 95667109314694) (lf 1071986468585324638) (lf 95667109314694) (lf 95667109314694)) (lf 141300197744801) (lf 16443547861) (lf 1080956280014962716)) (node (lf 6241361941) (lf 1744981) (lf 70926889590881) (lf 1080989269927690336)) (node (lf 3154452519) (lf 53332689952801) (lf 3473785) (lf 1044923083876270112)) (node (lf 1515687) (lf 15906726115) (lf 123155906297886) (lf 1153029265336860698))))) (node (node (node (node (node (lf 548883) (lf 129757136781338) (lf 548883) (lf 548883)) (lf 1466519) (lf 139104396091621) (lf 13423149096)) (node (lf 14161191059) (lf 869299194036617376) (lf 2040055) (lf 9297942725255005323292)) (node (lf 87971467526284) (lf 134705007206597) (lf 141304359002305) (lf 1117024664285020260)) (node (lf 11745419427) (lf 70925010214945) (lf 3383707) (lf 127555161129064))) (node (node (node (lf 10000343173) (lf 8191345248612301635616) (lf 10000343173) (lf 10000343173)) (lf 12416524441) (lf 140203907735727) (lf 125356808634426)) (node (lf 7822230220957885309074) (lf 15503794311) (lf 16980599019) (lf 8412670146501176623132)) (node (lf 122606218043535) (lf 14832853203) (lf 3162383) (lf 14898937907)) (node (lf 15637881001) (lf 1876069) (lf 864774700667502616) (lf 129757137174620))) (node (node (node (lf 1171591) (lf 120959433146436) (lf 1171591) (lf 1171591)) (lf 1024059) (lf 1153054011731804336) (lf 138552693194836)) (node (lf 88520954929301) (lf 1794187) (lf 139104664527069) (lf 9298275991627431346204)) (node (lf 123705863954589) (lf 139103053717661) (lf 3375425) (lf 9445723832432693313544)) (node (lf 131403384938639) (lf 9003074085041039229124) (lf 1144019867797536832) (lf 87970459942926))) (node (node (node (lf 900812294652502148) (lf 15839494236) (lf 900812294652502148) (lf 900812294652502148)) (lf 12819325103) (lf 9224480056518695862450) (lf 139654889193596)) (node (lf 10404369013426501156891) (lf 184724396580942) (lf 9445881521099734106302) (lf 9297996781644673400884)) (node (lf 15369314467) (lf 140202699579551) (lf 3277149) (lf 9395896346)) (node (lf 131954281685160) (lf 136905372803301) (lf 116558702215196) (lf 130851816718356)))) (node (node (node (node (lf 1335429) (lf 96767761317920) (lf 1335429) (lf 1335429)) (lf 1368215) (lf 9298240007368016167116) (lf 16107552814)) (node (lf 99516071190675) (lf 1153027619828400288) (lf 2039929) (lf 7822257242551085383708)) (node (lf 120956816359564) (lf 1098999269653364932) (lf 141304224555201) (lf 1144050660901109880)) (node (lf 15503515783) (lf 141302345490593) (lf 11678081070) (lf 120955675050064))) (node (node (node (lf 1155205) (lf 8781650066171335786528) (lf 1155205) (lf 1155205)) (lf 483355) (lf 1080995317913796782) (lf 139650460008506)) (node (lf 2080579607) (lf 15436677254) (lf 17114816731) (lf 8412724189696705167388)) (node (lf 999903581619609750) (lf 1126021967399051474) (lf 3326223) (lf 15972810803)) (node (lf 128104984289417) (lf 130307497681093) (lf 864776899690758172) (lf 1071978766501003358))) (node (node (node (lf 1188963496369373188) (lf 8781650085962545086532) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 532509) (lf 2007267) (lf 16107962464)) (node (lf 101715631349909) (lf 15906480325) (lf 1139548161054703836) (lf 9371954882630858309662)) (node (lf 123708011454621) (lf 9298167940976811278492) (lf 3260741) (lf 882783601685987342)) (node (lf 1071953480082833550) (lf 16040911075) (lf 136355549110392) (lf 1152999578523009038))) (node (node (node (lf 918820095354028164) (lf 140752387571806) (lf 918820095354028164) (lf 918820095354028164)) (lf 17114325167) (lf 16980582645) (lf 8264852999531353325596)) (node (lf 2214830107) (lf 22549364817) (lf 2105473) (lf 1080987068756918336)) (node (lf 15369412741) (lf 1144037465621446814) (lf 3514795) (lf 127552744914970)) (node (lf 1466515) (lf 136904835670185) (lf 16107405340) (lf 8781650059574266019860)))) (node (node (node (node (lf 1204363) (lf 10738073632) (lf 1204363) (lf 1204363)) (lf 8120639529) (lf 1135037413930598604) (lf 13423247412)) (node (lf 86321931657349) (lf 1459221259480481796) (lf 141303956185273) (lf 9150422815860589019164)) (node (lf 52229017165851) (lf 14967038163) (lf 9482770506747171700960) (lf 1466508)) (node (lf 11342766217) (lf 1153045214564941984) (lf 1638539) (lf 140746884644944))) (node (node (node (lf 1613957) (lf 14899609694) (lf 1613957) (lf 1613957)) (lf 16778748082) (lf 141303419363565) (lf 138551351017536)) (node (lf 10671546515) (lf 15638012041) (lf 9372081034554964132026) (lf 8486529180390187106332)) (node (lf 35736342749209) (lf 68725987057693) (lf 3277083) (lf 1062930885046861832)) (node (lf 1433647) (lf 15906709733) (lf 1116978478823964700) (lf 666610811921399822))) (node (node (node (lf 92919001325701) (lf 1933392) (lf 92919001325701) (lf 92919001325701)) (lf 1024029) (lf 2023635) (lf 16107995236)) (node (lf 720660063086346376) (lf 15906480269) (lf 115457138711704186634616894) (lf 131954818482216)) (node (lf 8265006124671624773784) (lf 53332690001951) (lf 3342667) (lf 720657313635237908)) (node (lf 132503030849705) (lf 66527500755045) (lf 123155503644696) (lf 130851414065166))) (node (node (node (lf 1216014783430647814) (lf 8781650099156684619868) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11806492703664705568800) (lf 16980549861) (lf 8264898035527627112476)) (node (lf 6241361947) (lf 14430134419) (lf 70927023808609) (lf 131956697792612)) (node (lf 1026919682362589316) (lf 70925010329693) (lf 3482023) (lf 10738565152)) (node (lf 93696104730989123072213014) (lf 1925227) (lf 102265185058846) (lf 129753109757978)))) (node (node (node (node (lf 1409359877) (lf 120957017227296) (lf 1409359877) (lf 1409359877)) (lf 16711622837) (lf 13503584176538449985582) (lf 105565599039546)) (node (lf 117110136316053) (lf 1026932878649892996) (lf 1121531563521933496) (lf 1035937875927810076)) (node (lf 122606352326807) (lf 6376104027) (lf 3178761) (lf 16577822860)) (node (lf 12416589993) (lf 15369789603) (lf 16644137080) (lf 15973056622))) (node (node (node (lf 11208302727) (lf 17181311104) (lf 11208302727) (lf 11208302727)) (lf 483381) (lf 141303419347121) (lf 1966280)) (node (lf 14429642887) (lf 1794253) (lf 139105067180253) (lf 1080990364875931676)) (node (lf 10625756950164884652056) (lf 12839492374438441861148) (lf 3457321) (lf 9445615746041636225032)) (node (lf 131403519221927) (lf 134706081079493) (lf 1135006071473012788) (lf 720654007852548110))) (node (node (node (lf 900803497552822404) (lf 1153043558988234832) (lf 900803497552822404) (lf 900803497552822404)) (lf 12953575611) (lf 2056371) (lf 16913399932)) (node (lf 828750302635262088) (lf 5436465167) (lf 140204578824415) (lf 1117024660258488360)) (node (lf 1368227) (lf 123710025162911) (lf 3260753) (lf 1044916486806503444)) (node (lf 1080969475564880040) (lf 132506789404901) (lf 98966515908636) (lf 8781370836397368541204))) (node (node (lf 95668115988618) (lf 106115288670369) (lf 16443547829) (lf 9150341751067296202780)) (node (lf 88521223348365) (lf 51132995510293) (lf 70926889590849) (lf 1080990369439334496)) (node (lf 11342766243) (lf 70925010329633) (lf 3506553) (lf 129753110642720)) (node (lf 1515671) (lf 16846266603) (lf 136350046027806) (lf 14764703770))))))
set_option maxRecDepth 524288 in
private def p15154 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2292003c3610642001c072490f86c20c840748007800e154229dc3210a75243601481a100b92406066890086130b3401a83090545242e0e2889892130f2c21748d1807201d2464c90900b922de06380cf0425229e01c80769127046c4608003800601d22c1c38d11c1160602388d08337066c0d582128ae3011c03d45458166229a249c03b11250a561488294852f0a4414b44838906124a24ac4830929135e24284d689ab121426a44ab87ae1bea0f5c1eb095514e62a285388a5f151429745538b06154a2a8c5810aa115562c08570857b155415e45538aa60af22a8c55105792276035812c805700ac14f489785ee2322114c229116d14062848500912b121c44e487f890e225237fc48b112d0206035808089cb1224272423783d608da276c48909d9139e24484e680db01a4036449f890e127a24dc48709351266243849889d71224275408983de02220fac1e903e9118e24586fe87a7122c1e9407b80d601ea038c06900e101be034806e88b3123443f431d891a0c721f6c45908c509de1f68276820b01a4082419187a20642452c213019e07c405143c5806e0b3418383c5054515d619488a48ad706f410943b98ad615d21d5c3ab0772119a20fc4d3083d242613f803e91db00cc0ba403f807a00fa0f2c2790386079201fc03f0425149603482d5020623b2033c5450a490196032800900cd05ee0d3821282e705ec007817280fb01ac02281c700f9229619384668eeb22943ba45358b0614d2483c01b015115ce01b829e8acf159c2b9854e920b0bfc3dc46e38f4603dc3b646e1895e13a236cc6e10db213dc371490380762406013805c91cf01a447347638ec603bc07d876a8ec71de407b876291ff12ec433413b84da04ea47ec00d003605d247dc2f108cd23e600a817491ef00540b848a581de1d9a444c0b3114914ee04180e8846707ac11945338a66160429d453d864a2222201c5450a791006201840108cd01fe035807e8aef0c9446f857706d923d6080834a91b30e3c46c48f389c60db2478c44f08b6133a477c4db086112ae255823291db009403748eb84460a1a474c0d1042522f615d88bc80bf033402f48e7805e01ba472c03b1131238e06680a48acb160c2b248e1864a0db246fc32509b60e2c1b648dd85a200c41de829e91b701ac01d807a88c7081423183d28a6f15cc29b48d989b60db246bc1cb08650a0e13e8283042523560f781ed0039234e4328383104123461e582b3055d15a62b0856905d20aec19e48cf823a048410948cd806e0a82465c2c506d5232605c831c89d31224274423183d2026410e81f483ef07ac11841b9837207da293c04f0a4e160428f4889871a0d3a2abc557057915e62a5855a846309a4118449d890e1272291c5790a4516ce2d985b68943121c25045c784ae091c2d645c38afa168412385928b7b072c0c6842c8b530b1c1b6813d06d116162e385848b4f121c444413d80d6098c09dc0bd025504e609c85c30b7a16a209cc1390276169a09cc13d0271231e1318286918b07fc0fd812a8b0f161c2c248c3890e08a424d48c18646046c07248bf829e0a3245ec08301c9169611c85948a97160c2a541378b1a04dc2c4413b827616922dec137027a16f245dc26d03951dee03580690ef61d8c08d874c917316542cf84f90b45060613081808e1b121c114870c830306040ea81ca916f121c1f6849a9137121c38645d184de10ba098c47702611406110826503b60a22211c501084517262e484f70ba1140644d8500916b03f43b545b38b6613f42dc48b38912129427245cd83d2086423d81f48b8f161c2bd45018b8e14042e645bb88ee132a09cc1390b75226e27b84f90b8515f60f5889a8aef1294264453f8a7e15dc2be48b183d208640fa4131880e1322096c12d041604c207ac0f50ec51fd611787f4915f11ec26548ad88f61294265489f873a0f1a44dc25f04611c3e2438475043e126a386c46f093516fe22f82128a8f1294233423583d608d20e8c24b04a216fa0e7c1cf04120742298c15f032113462b98530899b134422684cc8a8707ac25582368747123405a82f1063909de2438471113d09660f5823083ef096413b81f70a86151a147c4871135037e245818907460f4a06bc0df03fe035a146c28f03f60a32379c6f30e1a13d43874227844e06c2455c0ff115301a4016806e914f03740928212914b088c0a480dc85030a0413d8212914701a416b802f00e115362bc854c8ba708840d885cb84120a22082c2d5005a041403744fb890e13ea2e2c06900620b4403844fb84521282211c5d30b9613ec2e24315891a108c16582f506c612bc18e820b09d10c46188845106292286226845d061d227e114849e913b08ac250489b8456127a44cc06b00f9225e0c6839d07a522562388498912701ac03d807d00c2017c05e826d044e0612448c2190515223e2b98566911b0fec165488b898e119a2a0c5830a812226237849c8a87161c2a1488784c2074a442c1a100c1220e062813e8adf06a4030409784e2129404b456d8b02149a258c0cb04250d862c0853284d715bc2b6409789120d8428284e8811b023404b801c830b122c0c28212846b09ac25882349103059c0b6801c8e13088c0a580d88dbf1c241ec86de8dff06141e946fd8dfa0f5c37f487f816a0c720cec1ad033a084a248c4830921) (q (ReplayFast.packedGroup 6 0x96c26b43e588e60f9205ac0b5134519962468896845311c411446398cca18e427f86668adf00a42b740ad815a05ca500c579052d27fe14b8579119523e605a831911f127f645b80a28ba31744216472380521c8a015c2b50055017e013805e93f703344864885805222124fcc08f003927c616d89f093ef0c7c19f492f81da24ba4b9c33f07ee25ca2afc2bb05d10cf619e82db111e157a496c2cf125927c61be82e8932b0b7c4bd49158076242a46cc149139501be16b806e81d308bc1fc80e88b7b012c48a409f8902027c4b545a9858e16a40a4836c839f0b2403585bd039d1efe05e81328e63142c11285a68e5f0264083472780d608bc3df4723834205d22e7c26f09d5172613384308b1f006400588ed09f605da057c0690ed201ac0578750827b01ac09682c7027a143c283836889af128c26b45898232200224fc5c90b9d121621c8994837311d40dc421f84c60a2a09cc135113a04e210ac21f03e906e610f849e826f0b241618414815f27c4163822f0b2608d42be854303ee096413385a30b2a168409b858d0b1e121405784f5023606ec39787230e62236439340af8b12085411e8593046a07dc12c82670b4604dc2c6858f09ea02bc0dc49f58902028445849f193ea01a43b489f10132027c16382c3045e03dc2c987990a860d424fac9f10132162a4f9c9f30f8e045c3e949f38236045441049f1843a01a43b481f5089a08bc11b859293df0e043d045998b3200724bfc0470039234617188d0921f08bc1fc890e929307144cd451f92fe0b9a027c51f009d23e64a4830f0149002600488f893db005406f82ae93d7010415749e9832e057c0b849e7810a032405449e58342079a4f1c3c10762119a176c37505b60bb2293c1bb0a4d278616e82db109d263e15f898e93bf0b7417649dd864203c407249db817a0c724ecc3b70821275e091857093ab067c0f34573856615ca4acc04912b1263601c82df131a013a4e9c01b001e02a2483c033120e05e24e8c193092b14fc24a455f8abe0ba24e7c263025e07fc14549cd808e0ab24e5c2230515272610581fb01b9256e004895a938f0b3415149c5803605da4e1c23b0c29234608d88d08987131c261887282070b5408188e6938311ac24149bf8c3618cc11c8628937b00dc15146e5849e094c12286e493770c74158407785be01da293c2df0072149c03b489386c215b417188928a6f14dc2af49b9886e26524dbc0b9003926d62458489086526ce05b801c80f30b7c03c49b185be0baa35fc3db0d7d26be24584890859014601c80508dd700cc05143e587ca127a366c6eb0d42038436642bd8066029c05281e9057926b636b86f707ba1bea4d5c97b06a7156c2a588bc869b0d3415f8352926f09b40e6401f81da007a29dc02500e10d062588936811714ec0458243068126a614a85678ace0cf2454c2d7115110662bc829480e30b5c038441188220b0420c49a7831a0f4a0c3c01d11aa061c10949a5894e12a416549a38456037226ac40907d20a641e3425d84ba13524d0c009002a05e20e4c1c9133f048403f499d859a0b2a4cdc0471131266623d8230932f0b7c175898100ed26561fd84148aaf1294274407582360c8c2ab807493270c941654991887210ba465c2dd05d500be017807089cf232c1b4827109cd263e162841292270b141a5438b8716247a186c30d1225263603382e89237040c4a5451f9236147a4c5c48707e1251620c8413094e25124c4c5cd02e5261e0d181e6930b048c03d430787fe0ff4183830108cd260e14281e692fb0b7c4be82e8930314bc2b0497f8aa215624bec5590ada23424bdc38305d1019e033856092f30f0c0b945538642154a4bbc21d01b125d61fd84308aaf14bc2ab42bd810a084a074c2bd01d125ce25c841692bf00740488178875f0cb419583ae8927010415784930559253610781cc925f020c4af48bd804624ba1d7c3af077e119a00fc01f00722534290851f0a6a15b445e4971807615ac0cd80d1120524661b0891892df0c8c4b6c2e10aa115ae03d856b113125ae10e81f4838f071c0e4821292d30c0c4a3496780762432093c1270252084a2b5c26d0ad525960438963862e0bea4b0c1690039257e08b832301c90116021804504252556167895492bb251c16545338a6604fa01fc0d1007d256e00a817692b3012c109495785c6255a45ec115117a01d24abc11900e925561e188c892a70f0c1844951843a03724a7c039009d2536062804e92970b5c47348ed88ea23b24a4c0a30902029246dc12311b5251e1ff894587fa119a4a1c17102ea0f040fa488b85a60b2c1a783ff111525062ba846707fe0b2a49fc2cf059524f61e98461063924261fd8435121124ee0b083c9074923b610f849c815b23b40fa40a7815a00340534939898e15d416548c987f6232249bc19b00b913062608466926b0b4c499c4c5081d24c616782b5078600aa497c2ff052924b601b83c3054513b628e851b094a13b2495c39d07a5229e17281bb114d24a603d80430425232621c8412857b14dc15e41e5805210e40d081e103ca079c0df88c90963034c258492786360302492c2cf077e105c23c82a2924711e42654921805e01b248fc4db06d1247605b80bb0039246e2b680749233158c19e4917807e017248ac15f0039244e1828466922300d415148a58066) (ReplayFast.packedGroup 6 0x231a432c135140d06be1c181ae8ad7159c2b546f587621bd21f3c22507cd009e0138a2e8e230cac4b2438d824a0e3201ec03d141511ce239845e839300cc4af407d80fa07244854533925e0df407680c50a6509ce271827904e515be020856e8767228c52240038ab6000c2ac43a987520eca37ac161079e294a033c2eb00ce253a07fc0ff1241114e2e881ca80c301842298a0e8de70984136815a88cb18e437986f509f2119237ac4f10de9119627f87108443081c232831c83ab07541108a1a885310a40c683a0828309d40a040038a6a15b400143e78a220f9c24d46e587ce21fa030c44b00c1114e2328453061d08e6372823890b32194435837510b118de278863690cb0ddc1bd885290ab21bc42a838110c9294e1fe83a49133083c529407b913209b403d477d8efa1e9407c875e94bf0f0c01b817485ef0b4c26289b881730bdc05c808894bb11cc24e4a4f85820afc132825f096d28e615a8a3892ff011c15740e58a6a0392455c1a3076e05ca0f6c1ed03d200cc0bb472d85ae22aa38bc72d11461c5a0f7c06b03da07bc4bf499387f60b4c4c94a2f819a28ba522c03b107526ae31286190486194a1dac3b50e5916962c985a50b210ed601b8a44853f0b3c1da82b3053d0aee1c1802313560bfc15d89a88c2b185430f82430c6d29160f681e9078605e243cc1a110f106d616782b303692886169888c943b0b5401742398bc2177c11c85e293ef029410e80aa92cf0b4c4a284c708210ece1d98940922b0a0428d4903808e159c0ca819f024e01ea42fc10d0bd10e861d083d290bb21741bc885e91cb0874510429b887e131420841b5876a0a6a002c0050369064e10b81928e2b25b42b189f68243228c424405985c6156201dc059007604844b3403b8076248401782d5021500ee3ce8a1d007515463b485510f351c4e38a8713042521e60148a44880b0b7416d87ae838303bc3be403b91ca068402c8a4f005229144b381c1037a00ec48a806b0ace15c40598213149208740b986ff08121014158887912060bd418e487981b20874165840502e5216e1af831c8df70e0c43c4385870a216a2dfc4550b7d1be6181808701491b5e37d86f907b61b5a47ac2d311e9296e06f80ac94b30ae42f24a5794a223f252ac2ff10cd294e0fe80da94a3067c0ca82128bdb176c1ec85ec8007045400189dc830f061c0c58212949f10f40d183b71322280a526c1df0e8b07f40fd81d2835b06b43a2837b0e8d292e10881d293630b141a844578a9a15744d842ef819a009c020805c80cb0bbc14b406188ae0c3a01fc02700c200fc0324a49948a07840f382610502272a521c265086106fe0df8a42945f07bc5174a478916121c1f94a4583d207b40b84a438386084a516c1e91459287650e8121819604824e8c21713a10b9e1bd82e692d711fc4b54a4192b20c6c158404f8072013a51fc31f067528f600d800f015528ee4ac8530947301044424a37857218fa20cc41905d5236e258891687770eec23d817291ab062c0c341218076034c01488db0ace23540904401858a0bec20049f786f227da51ac25f03d528ce080834c9463058400e4a2f83d202a235cc3dd0d7128b610c821290fb0b6c43e4a2b9336063449b4a29810e0c3a1c6c38d064a23ca213c42708560fc2513c1f1014d289603e81c909622872511c48d09120dba510c09f03ea287e23d834c824301ac4cd85710242233c0c3818d0cca0ac250ec03b01a600a402e85670ae2065c46a88ce81a700a40698578943709841444a1987c60ac250bc5150519285613284ea896712cc11b4a1387a20ac2073c0ef045e039a26fc4df096d283600d817881a30344506494d84162532074c32301d121061c188409423009c06480850149283e0d28197042528360f886ea9417032404280c0941310042194a0786fa234a4d1c029034a268a0ccc01b02e105ee0cc817a940b001c2ac49a383e205c249bc571126e266a46ac06b007600a446a496182de25824c8c1730b9a079a4b8c19f03e205ca481c06b008e15c44cd82cb0dfe0d941584831857e0b1420a456b808e15c408e856a8acf122c24680470561010e21e83b70346262c0b981e90085124e17f85671179117e178830e87db07040908080835b0dd41c087488087010c0de81c11216048e13f81ad03cd010e44c807f03c2010c090819c8177071409181c907f610e421880bb03c6117c14284e8835f0dd41c0883080b301644cd81c1037a15c401d806b004e264448188d501a225c44d981ab89160ac202cc99b038215c448a803b035e06ac2498059055e0ab41f680bd0309124e0d581af133607040de8571122a00ec03588d5092626cc158848b01be268a4a0c2d31281280650089f08aa30b6c191855083af05cc4d081d7113125b618f83f912d9280e21e89d881cf0c8c08b80e693d302dc05986ea90f30df41c388788af3069402e42ef8af20bba4f3c2bf12530b1420b492785720aba091c12300fd242e4678928817707141fd8927121610c40f081e300fe02ec1388221030926ce24680bd0425262e245898a8aab15542ac441f85c2107a4d1c03b00d6066c02c89b293230324481490f89a6198247cc0b911f10b8e07b890e80eb0b8c03a458f90fe163a4c3c43d130d249e0e289908093012449348d984c6236244bc02713cd135e01489e884b7))) (q (q (ReplayFast.packedGroup 6 0x11fc0fa8169015e07841308670880308740f4898b08020fc423a80ad11da057c14041db80aa03720c9c0af007e0874241896c807f003c2be809f007e07640ed8531046217044a8828511da064a2e0c1db03b2221400483e7032516e612285f68b6709143124193892a16cc2dc85c10326091431145c1848a18aa2dcc2450c1516ce122860482fb05f44e844958bb6179c2ee85f1032705f40c9821708d61252298c03f08fe07cc0ed821d0012221406d44e98d361a8c27e86a489ab0b044d8445b8bc2091c2f943f58d1e091c35443f384ae0914316435b833a0fd201fc57d001e00fc23a81f308b60d6c26a81490e120fca26ac70912421df42f2445b801e0d6c38488e51242054422d403f807e0a14476857d04620524007835b07e724841f9446982be05d21f9c6cd0edd00fe10e803f01b90d6e0d183f285b31954324835b0bf900fe01f8231001e027c49082d908b707042f242d9843a0b640d083f387e610062f681e085b312743988513069907060e0876e807f00fc11889cb124213a42f242b5848e1a5c341867302fa11a20c7c401086100fe10e803f0342037201fc00f007e291c395403f843a07a413d81f5007e2542007c3d50372003a0c4c6a5048e1a320c2c3d107f61a2c21840d58d8a1afc33e400f87aa027c10e8611001e11fc0fa8231124203540c785310262061449684070b6e1d8c3d085b3043a11fc0fa808f057201544b04185813e1844007847f046203540c7853102620b640c4821d0afa181c0c281e9056a1a2c2dc4131869a04c422d832909aa0d2a2dcc4cd10e623fc36c83db0d86091437642b58422082451d418988fe08740fa83d509160ad413c8a2d015e06222c3c5c70b8209142dc42b5873a272c10483d308720ad2298c18f001e11fc30883d5043a0a1421f8531073a0ad615a83c68a63003c23f823101aa027c308850d069a1424142827b031e248410e8607030a037401d80550a621d8c0958a2d0af7123451184438cda1ca20c7c57d0c0e0b640c28443001e063c10e847f03ea023c251c0af12c1063e245818f145a09e402089c88887110c25144ab8cea0f6c34f44a38dd20f6c36944438366183206ac00f043a184422180d489070154255444382a2010406e425d85f612dc23340d58a2a05444e5826511b2087423f81f5011e08c41ea809f01ba22141cd8399064a25841b882c305920a941a8840701a9003e2be86070c220b640c2800f07aa027c0f4859b001223f432d809d013207cc0ba8a3102be1a2c32c825d02a214544e588d9088622144e4425d8c9a189c27b83d50946091433c86850d4e085c1ed846b09061adc2bd80df0b0e106c12e468b89120994516465b843a190606d821d03ea112c391815f145a09e406c46118c0e06140f0460785b206140ec85ed0c120f6c32d45ed84c2122c0c68a2c85b30b640ec865c85b315f416c862a89d309e43b142d98366184214cc40905320b62255c15101b906160b581db0cae003e2be809f043a07a41d3800f03b606840ca85ed02a209e40a4814b050a061434585bf144613a4255844b0c0e0f5c37e86d10e160d64394460787aa0ae4320892d099117b600781a112a10ad615a80dc81ab0764132827b0dbd003e35e85ed001e00cc06a45ed874e23f400486070d7a1ab41ea809f043a07a451885ed01b207cc34985151396099446c84428d2705d40af86ab09162922221c1d90a2a272c1cd8399041a15d4388894106e2110c1528a088bdb0e9c0ba815f0c0e1af4356869311b2272c106826504c229242f686f781321c222f6c3a7001223f45188175013e07a449087070bda287c37b470787aa037c15284390e0e03be3b880ef0efd1c1e1b7866d0f591bde1ea85ed0b1215d41a582d30dbf10cc22145ed8ec617b2349c3a70afa07a4140848b08961aac118850d0d251b06360875501ee1d72360c0f311691af613c83a7043a1b0435e46d58daa19cc12386808dab095c12286d48c83198c32082490c55190612386968c0f19041ee86068db719d41ee86a28d83002404e817502be28b40d5c48d03551af60fa844b145a057c39180da8d6b07d422880888d5b0e9c005801902e916de06682b88b5716dc1ee85aa8c7b1bdc255c4ab0c7919fe36083d90cfd1a4e349824704ae19cc1ee86968d271a4c122868107ba1b1a349c6ed07b21b5229fc6bd048e1a4a0c4c1890a7d1aae36d86df0e0d19c610e81e912b225b229fc18f12d911a60c984690a7e1242119c25f046519b633686710d560d6c35a467186b20d5c356466d8cde19b41aa86708337060c2f483330bcd060e2f98647066a194a06ac21d03ea035423f872282ff08740f48213033622640c1817f12db02744fc44e58306139248cc9a70561230619088c106ea246203ac3f900e9257624c887f08de103a272c17f00390e7e1cf801c895b12b42724913852225b23fbc06b11191626160891288c327cc3f985890f810cbe230845b065d1c1611787f68dbb1184227830e8db71c1436d83d70db91c161ee83db0e092036117880c875f0ebc4ae400385be000c4ca4981823e04945074965806a0a7a373c26305111a2e0f4821b04250f8e1f1892a8d131a2411f825504a61a62344c68b0d12095c373468b848e0914345495f8476094412586e692af07f410780dc9217255c4c089f08a67045c29948c7828a) (ReplayFast.packedGroup 6 0x1561ea81b900aa0874007805304120a1c0a5835480ab0874029847f02de07d404780af0b79014e02a83d50372015414183cf02fe01b4007805301aa0b0c02b896106a9015e036817f05060f3c02a800f00a6015c06c82a70381015e10e809f0afa01b40bf8283079e015415a800f00a603540c5847f03ea0624241834d05320612029c3d5044e015c029805b02ca16c400e40d580aa0a0c1e7806d01aa0d5206cc0d90cfe1aea06cc0d90cf20f5c33d40d987b60f7435b40d585060f3c15a809f01aa01541ea817f00da064c106868b0afa036406e83e90daa0f6c34a82470d85037623f81e9073a24ac15382a508422584163825c81b3087423f81f502de003c06a8335056a01541ea8283079e01b404f829d06ae227c49589b9051a033427480dc81ab015414183cf00da062c04f821d01aa11fc0c281f481ab01b414183cf00aa0ccc4d680d507aa064c131818b0d16027c10e89bd031e07d4298844f07a60a9421882c506e203640a8827d026203ba0c7c2b500aa0f540bf8193041a062c345800f013e087416c8483031d0cce2d5859a831f07cc0f4896d01be0a940c742d98a2e16dc14642b580da0a0c1e782b50bdd061604e83d50d1605a40b580d5073a0f4c0c2889f015e10c44b682c1054e0a7215ac00f0b9a01541ea8283079e01b4286828d056a101c22442b5813e0f5410e80cd0362070415c82b50891015610e805508f60ccc16c8283079e01b404f83798bce11ac2f843338a16127216cc00f00aa0de41998283079e01b40c982630d1615f42f4819b85b2066c2f0437982a2143c146433380da0a0c1e785f084b7178416c85f10337096c2fa40dd85060f3c04f834d00da064c10e80dd04fa066c43542b5859e244202ac283079e01b40c5800f0afa01541d382b5066a10443c442b5813e0fd4200834d06f20ad41998784856b06cc34c425b89ee096a0bec5f30bea13c42f8405585060f3c03681930d1615f404f821d0a7e0fd423f81f502fa054413e8a3306f223b41f483a500aa1e820bec57d02d601b414183cf02fa06241f581b882fb003c146809f0afa01b414183cf07ea062c1f78401056a1b1c0be8680856b13bc15a44018d06091c34343ef88d611b436343e98d2e091c36343cf82961cba141c6f705060f3c0a8810511c90f3e141810512ed085e10b89c085070a0c4cc894b099a143403689990bdd0a0e036868b001e0a0c146814b013e179c146814b02a217cc47685e9074b0ccc43584fd09e61b22141c1e903260834141834b12410de634882470d650d5e25586a286ab17ac2f883dd0bb50d2e04c810a866f0de41ba880e866b054450b42d98bd217641ac85f484b712442c2825a83831b6c34e40ef8d621abc1ee867680db027c007806d02a20a3428a850f01de03ac49040ef81d61d8c26a80ef05a61052036c0eb001e027c0e0828d00da1d8c1a684c501dd076e16182c7069501b60ed809d00d90a06432881e80db03ac03641db92ee07060e080eb11ca248436041d981ee1d920e0c57d001e1a2c0c9820d04c609f40e088ed013e076c2d482bf0502076416c80e10307269445740e181d618b40c180e10ffd0b6619b82490c5613f443542818c4a0db419688af05010afe15f836c83b703ac0ed86e31152133409882d883b7073422c845108ba132c0ed82d98c4a0a06124865283b707641ac862f0492199a0ecc5f90bfe180c19a84f710d5073616c81cd0c060d542fd41c181d6027c0f48105069a11ec47081c102c215d40ec41c181d6027c470834d08f604140e081d991ea13242dc845d0b6611643cd81cd86ae0d6432541c181d6027c1a6847b0b1207a416384a9064e15d44b684c913c60e9415383c9079e111c31f4193843a003c1438a2d0292052c0a882890d16027c2bd844b03ea1c8407b8725020a0d34262871e83171a2c007809f043a09842f68a1b050e28b40a88149029612342258a2303ea07340c5844303b622a441d418b869a1624286842c82ff087404786b48263216442a405589ee1b2a01fc04b1425003e140848f0382023c04e8193026200fc007809f043a02bc1f4816902d60074241805501ba222413c8495015e023c04e81d9031605fc345857a87d302bc140848f038202740c98921026200fc007809f043a07a41f7840107d2098424a440182ca25b21f7c0550012037413c8400850307040f9809d007e08740f485bf090e06e41f583ef093a11a414045bf832604c42f8440183461cac52843e988d21c6451641c1843a07d423f86408327052c04c810b143a041a098c0eb1242064c057800f0382054413c83e9013a023c098871d02ff0874516817f11aa0782098c00f032607040a883e9050a09e405780eb007e027c10e85bf08fe05a409884010ce117063b780f70f4916fe0078193038205441f4809d050a00fc2be809f038216dc4e38911059e13341f943e981d623943604193815e03ac04f821d032610f4220892107d214c404e808f0b82054413c834d08f613242de85be8b83064c0758921087a03ba298c21d11ca054406c43e9843a064c200803f07d2068c3b186c104f202742348a2c880303ac200419381d608742988193080324840edc211041a1c6c07b8712832708740d1840102d211fc0fa85310326115404783b7015e03ac01f809f069a132414281db12c114c610e81a30802)) (q (ReplayFast.packedGroup 6 0x162c28684e903e2079c11186ea80f300cc4a483af021a1d8c1fd8439135e1c5c4aa88c912e210444c782c3097214442de850d0426044c09689b30166052417e88a11246066c48f81b706e61e642b482490a5e01e43a742498ad209242978539052a01e4000874d13ba1d2a288c08514ad143601985bd0a17084c4ac88f9055a00f415c43a380661bac4d08173015606841d184aa8a131d8407e87a88a0b10e42f7450392be185227ec45f055913d60b5841089d3067c4ac888089cf0f040b588b103cd13961d785df04aa08fc2f981eb0bc10fd621c81c307e913564e9889711d1134615c81c48893186412a823f0ca607ac31243f592ea09940ef43af8872070c4ba826503c507161fd8439135e07140e183f4838b26cc4ac82ac8383071403f843912ea02ec01d806b12aa07040198271025e24744f4816902ca10441d781de879f1bec1e740e793e214dc07342ed88920bb2265c12509c60dba264c4f1101912ae15c82ac8503234c1ba8280892703f42494481859e120420744a98572165a17dc32508ce0c5c15682fb06020ae224ec437072507061b381c0892b0d9c158449182360dd44be448f823e0122245c1ff0639116608786c10b150e3e0e1827903c506361c783fb086e23bc26d8459031a1bcc0e544498ab61594224448381ee1d9a240c911134a0c3223fc3770f2d11b616783fb124a104c20b843708d911f609883930c7511de19782ca88eb129428284ca88e314142ab445388a610ba236c9a509950be600e82f9011111ae1ca85e886170c2c4b4446989de0e6222cc3fb086e10b2227c43907f626bc0f243db85a610dc1ed444b86060404471444986ea28fa223c3011259110e00689c488030ffc200443b93de1e621acc3590f51093612686168627120418943bf877e0bb21d9c43b076614ec3de443b91461cda210c10b1295107639c853b10110af651382bc88030cb416543f584e225d21f7c8a310cd0fae0108a0087d30e1c1be87b087cf03143dc43db87f624ca1ecc275107d0b3627a866082c30b3449683c306020c1c20b84bf02c10f5e0e9820f001e135a1e7c1af105902760d0803b087a0edc4c381e1013a221a076c1a101d90efe4498558877312d411b40f3887624d2072c0f301c90ebe283855687170c941c543ad8192003a0b0c17502e605842408466874b0ff449f86dc873b11f447d438989ea13e433143798c4a18bc27b862a8483090c12085f286db18a42f782410c350d96137818686c71b5c37f89ac86c3195c1ee865c8233208c43681190fa9019e010806686b30bb4489855886af29543f24355904603143f242f58402083414442bb858a139a103c20705750626132818885c30eb449d417f877a15ca058c0b102fd063e237818e84b70bd412d40e985c203a215dc1ff148103e607c82ba83cb21e40f242b584be0ad21a6c26114850d1e0fe85ca868312942dd408b89160834108848911ad008e079802301150cf623b83c6867706ec03c40a7814e28a40514339876e0f0c19c802905710b9e16d82e6831f142c0c74339880e18fa10fc8c5043d0cde1a38922866b07ec0fe81f9040207fc1a043339346006c068432390761f5401d874285cb02f442d42d988e20f9a164c9590561020600b800b014501160228080856b086414440c7818e003a155c42d031a10c2151c2cf0786104a14cc3fb086a10b2141c48d09160aaa135c47b03e9022e041832105fe22f42a4854f06c21344447808a84bb08240fd81b084b70d944ed42498a9e1534447855d0abe0cea112c375063e0cf2028c8a70a5a0ee41fc81bb05ca014420e419b87f6066a072c8d102360c8c04180e50a51085e18b82b0842b012c1e882ae83b708f431040ed801205cc1a5890c80ab0b3c01a80550e2203b20e0c2b91399066e21b88ee8327140c2ab418f844a126a0c5c2250a2629720c4c5070511061623a8214817f02fc4db4151895a22cc20a4149821a0292028c021114e14a4295854b0a46014414b40f5808e249a078c0390376265a028c3d900a103be2ac88ca81db0efc1d740e186c61b8206ec6510ca613c432a40db902a0cdc40940d981b21dac3ae80ed0ef10276014809c81b3036407a875681b303e4078875480cf0b7c03340d5864e022204ec19708d101b617f87d880af0b0c164841680ab0b3c1514053857e24a41b6400f843a014c0078055032e036a02ac09d011e02bc272400f843a003c029809f03d2015402b85cd013a023c10482870292052c0af82890a0e054410889590b32007403485a90b46076c2c683590dc5015e02a821d001e014c10482890afa015c288806d049218a202bc57d00ae0354316857d0c5601542be8605043a003c0298209050e05442be86250afa003c10e805304120a24143813502920ce42fb84ef042e15fc135838906b20874007805304120a242be862f0a1218a206ac055049201b610e800f00a6082414381490c0201542be800f043a014c10482870296054404f834d01c1015e04f864700aa15f404f82490c45015610e800f00a60824143814b013e179c10e800f00a60824143814b02a201b402b8055051205242be80d50a1217ba06ac5e90be212e41f7819a80db015c02a800f00a615f410e8209050e0524144814b02a2027c2f985070bd20de412d4057843a003c029820905120a1c0a585110bdd) (ReplayFast.packedGroup 6 0x2ee0098085017628da095c3610c1102161028084811f147426c84c0810b07e40d881ec80c718c40ed864280570fec4d786f5005607a40f980850102018c043808f08ce1384218826102a602ca031c02b07f606240208931010a07c40f98033002606440dc80b3019a018c05282fd061e0bcc0a481c50dc60654095808102ae0e4c26e851909720bb43c241c584921e4c3d582250f4906460b2801d0586104a0c4c08507f6020401581f103e6004c059819107f60b3c496840f013e06220c8c02b07f602140408013016609742f781f103e60fec20881890b6e0a3c4d685c0831305540a9850f08ea0642042c02b03d20fec4d781f1002602ec0c4808501662564480408583e207a44ac81f30066059450780c91422104c1618085123a144a05dc3fb135e1bd4167892d0902103c18280bb039e10c20c4c02b03e207a41fd89af0312021410982b904290626009802b03d207c405983fb135e256401981890b3a00720c4c1e903e207141fd89af027a00640af850d039610444ba8097031205720e2c3fb135e07140428213038e0f4421741c580d600cc2de88cf0a19070e00e87630b1507062ef82410bc106de12e817280f32834375402b87f6004c38b802b00f207ec04080b3146e03340a9819584fa286c13289748323286c21841498102138c111408184e209b4218407980261c5c01583fb135e00cc0bc801b02be028c45b807880570fec4d780330dea0b3c496802b0902103c1828019010202ec0bb82ab044d034623087a8817711e42a340b38ec617ba03cc0330ec602cc03c850a816727a4109807981a22962009c439017601e400983f5085a13d203cc10f00f206440a480b283231e3c07e8758802702ec059844f00f20fec21c89af0e2e004c0f889590322128c38b83fb087226bc0f8895912aa232416181c902ca0ae40dc89ad0f25064638b83fb087226bc05d81f112b22554059813d002600cc2278079014a11cc09581910e2e0fec21c89af03e22564009803311920b0c0db801c8257120c3c740bb816610e41c780b30256065408780bb087207040f581c304720604142834112e9070e0f5840d050a08e20e0c2590d11065609580b3089e02ec1fd8439135e1c5c4aa8411134205cc0f5810f14a208e4142818112ea14142ab412b8166113c03c83fb087226bc38b89550dea00cc009827302560f0409e80a9032a067c52884e912b204dc23985170a2612f42528147093e1e5a0cac03301521c5c0b881e703c2005413f81450a2904f62db81c2825702cc4aa83fb087226bc22782730e2e004c05d8079082226840b9819514a2134445b890708f211cc2898147028a1efc0f182b10856146c095844881670434059412b8f1e11fc3c840b3825602cc21c813d09ce104209ec26b0b9a2752059c3af006601e41fd8439135e1c5c4aa8013016604ac0f8877504b225644b081370b5a08ec2d788910a0e04f4155850a825701e43ba84e481671c5c1fd8439135e004c019807912aa23244b882c30eea07044ac850d0b7a0074096812b0166071415e820713d20f940dbc16504921e4a03cc3fb087226bc38b81b708fa043c03c809102d607c41fa8959094501e603c8439071e11f40878033036e01e422783fb087226bc38b89550dea004c295827f02962564291452b8e2e0fec21c89af08fa043c009803312aa06dc03c844f0dea079c0cf819512b222dc291c0a91142145e1ce84aa8a2b06fc289c45f018111ce23984aa88fb11f436080790293113c0a4447d887200cc0db807908fa05a438b83fb135e05ac1fa801303e2256400e813712aa144c14280c7115e22840524513887206dc03c847d02d6079a206c40d067216ec4d2848f803205c223ec44f07f610e44d78955071e09ce01987170026028c15c81c3842a22da0dbc07907f610e44d78717119210441618543036e11f4087803312e2070c00985bd091e084a0e1c1c3024a09ca268c19514a2123e45b848e88fb06dc21c841111920b0c03c83fb135e255423e847b085a134445889d504d5134638b803312e2004c2de850d023e229223ec439082201e4227895509a21b0423e4505863612aa268c9a1006605e451e82b908f213f223ec2b90d4106de0db86c1021e14120dbc43900f20e3c0db8971006623241618439082201e4227894907f626bc38b89550dea004c4ac85bd0392084c45b84d101820c6415c851113a607cc23384bd08f9144623c845e89a30fec21c89af116e25640a381450f7e07140f381e30562059421589d307ca146c22484d106f60e043d144d18f620dd43d443a38e061c0427c86ee836f10e42088955036e10b41d1446181ee1dca216c439038625d426e88ac874725544b88033087223241618079089e0fec4d78717002614342de84d0849319f435c86c4836f00cc50683a28293255452c4079829201e408687630872139c272414980f225241d783fb087226bc38b898f029206dc124819f14a20c6c10383710856136c14581e2849310e44c88410844710b41528370836f10e420883af0e2e2554462812b04d6083c0b981c503420ae20a4c12d021a1d8c140839508c219ba03cc949075e04343b183fb087226bc38b895500f2004c0a4871707f610e44d783af00262314095895913d206462da8960802700cc009801b010a29440b881f1042606fc0c841498e2e)))) (q (q (ReplayFast.packedGroup 6 0x2a422f82b100a710940dc404b886e014a015c02b0a860622015c3fb0056140a00ac00d00120f041e18013002a10dc20484070666126c02587630b16014e07081b8809700a406680a6802b0034014800907820f0c05380cd0165003600483c100961024203800d021e00544588459111a0ee43444015801a0024025840708120f0402b81f502d205bc4b581ff03f6005422c80bb02ba054c446835d02650056035804705f21fda006c04b086e004c02982f50026012c21b8053051a174c00482d9080e102438b83c107860fec00688bf013e052c0a2801503e20a2450d82650866170c06e8960802b00cc1e186f502e202a400a80190a2e223425a84af107e0de411f82470c3900362e9800d056a0fcc22d400d801a02e2029c01307f6018400980090096014c2038437021a015c0f8809901221c3c03185950b4203062cf84ff107d018e009804b0e2e10dc38780090812101c1fd888d12c20ee44ac81b909c60e4c03140578012012c204840707f6140c1dc82cb03a21652029c0090096101c21b801300a6121c24481b880a700240258407081210dc38b801300a6005c043888d13c612bc02b870f0371015e00682290371014e00483c10096101c21b83c3002602e4387803d00ae08d402980d081771d8c02b40b9806602ac15c86eb042a089c0b8801509f902be18c80c0813f0244006408b8b26164412185a0811318cc166865e810b021412982570c3902162ef82550be500360068198809700241e18a36807b00f412782450c3d00f62f0823b0bc5002601e80850012004c04f80af021e010404581f508a209ac0c284590052012c0b2801d011202e410582b1107e0a24212805280970104045826b0d82012c02b40af8012027c01e8085002605cc27d810f02e6116405d840b01c202bc0ea8a350d8217840d985dc817705cc1fd8417034a03f42808289149e08cc360817d017503f604b82350311025e029809681c3010421283150561022e01481a5043a017203ec10f00f900f6004810f013e004c01e825d00121164045840b111a02144d288af1342038427d85d3015f02bc36085e30be213e42fa40af8a12178c12585de813f0024087809e814318cc32e84f90cc1027e004807c811700240878013010a00f427d85d30012025c02982350d82022a04bc50900ad00f6004803d13120024087803d0026002404281730097061410c82b505120994360811e807b00240878009010a00f404b84590095025e00486c100af178c12885f28097102c0c18172807b0024087804b0012021444a812b007a17ba025c009021e012c004898900ad012e004810f00260024042804b07f605740a9809f012e0aac218839313ae22ea04fc00900ad0216004810f001210dc03ec6c10bdd015e1fd840f0d820b3c52c404b81b204442f7403d8ebe03f43d2402b846a172412c4009802600cc0158717086e021401e81f303e21c3c0048231018e027c066892d0572085414188b70362012c20588af02ea00644d2404b80960564138826900a60344045404b838a0e4a004c02b086e00f4004840b115e02bc4d240498ba622e441f4009805610dc01e870f03e207cc04287170066004c37a83fb00960244050892d027a012402b89e70b7a06c400484ab00fa0514144826511e6064441f407d80c201f40ad80790f7e09c40dc40dd855207341b7813101ba21ba031c6f302b609c421982a700c504f6020805d02ca015c00e4049809602140a78147007a02844968091005610dc38781f10e2e004c09e8049057208541418213038b138c0dcc83f00a718e41c486370c69012e01e81f103e60214015843700260554025804100a60e4a025c013005610dc042803d03e20554025813c82ab0554373815c809707c40f98053009606c40044053886e1c5c37a83fb035601e40d5871702a6014c15a819708cd04f624e802a823f176c2f585e10be217cc2fa83dd0991022e2f085f3047a178a03cc1f7024a047c0cb821308ce0c5c01f4053862e0cac158842506e100f6042802b086e022c49880cd00f200f448388a1066d00f609e802b0116021403c80cd1262241c4508237038a10dc01e8501028a014c0dc41c5829e140a0e0c25f08660a9426581b9826226aa01ec03d02b506de2ca8593047a168203cc033010a022c0668078827b0214177808b802606dc042808b07f6004c0198061005610dc38b825902e6174c09e89a102f2241c00c846d05720ab42888502827b026c496813c832f0cb426f419182620372070c42501c20ac20a4c4250929022e00981b7011502ee06881c081170fec009803300c2021438b81790066006c0af89fc810b0434015843700260a343b185e307b22042030c567011500f60fb8502805700cc1fd802b010a010405d8901007a02440c8403d810a02ec0158013007a07ec0ca83fb00c2065c0a483b9137d065e05d83fb007a020404280cd002607ec0ca815b07261374218826703110186020805f021900f6042804100560fec019803d012202640c8805c807b0214498801307f602ec0dc8027806626bc0ab80411202017c0cb8453054a00f45078061004d06e605d802b04b205140c4c189047e270a0c4c6130496187a0abc1ef144902ee086802a810b004c05d825d010a06e40958786810b004c05d83fb04ba02144d780330dea05dc00c8481146d) (q (ReplayFast.packedGroup 6 0x3e0078a3680c328dc13c81a100c2292c0f0407980160024459805f0141019615c863c80c727940ef8745015a0ae44f640518016014449682a3094e248a028c07d001601440318051031e09fc51a80090f6601940ea860f036618a2032c1730d5611ec52d406380120ce42dd845500ca018613c827f00c1014600489e500a21ed4068806306b21ec2032c051074e1ed446580d100f21564031806500420212028c86310c21f3c0288844810b1d1c39f89130e9101f6005807d0012063c040c8b3010901f600580091166015c02fc70d149a226a02bc13107260e8a029c38106f6212a005c00b140620fc004800b076e004c169840f095a0b14044805f0cbe198427884f30cba062c327400b8026246c00583c30821002e005805300260d1c00482d3082220c420a83b112560ffc02f80570562010451b405f8692053c1a8405180a21d02029c00b08220ec413c827f026e002402982b9001f09e4020890d0356003a029c28312b2017c040400b8016014c009800905a605440dc400b801201f4387800a80a7004c169841508220f0c004815113ca014c23282b9011e077c02d87b2811f05ac2598502811723dc069406183420182042c39300b9020615789a703c101f643f84fb0e1e00a4020817701be126425082b108a2122a005c2b9001501e60d68063004227fc3da40638f9a214442683bf0ff90186007891680bf059c0cf846314a205b405f82c880bb193c32e84f70cc1016e1ea836280a721fc0294057891a0e72025c32b12c5012647685a7034e05ca01fc543137d004e1c98012805700a4387889b12b608ac02e401792b6034a008c443012a0c4a005c643049a18c2004c00900161c5c1e58299094a10d41fd85d1135e0edc37a8011040e136c0bd83f111da11bc4ad821708cd004621a83fb0796174414c89af076e242437a855708e2064c2838427011e069c0bd83190591002e004843513b1002638b80090022264c005802b098a150c25f84c7002e01ac192804103561bd4233831712c60d0c181836b007e231410f8060807f0fec008800b008206ac004802b097e131c37a8467062e0c941698993002e258c1a1805700b60dac01f80290962260402e402b801200444c9806b0056012446f838b0276066a024c0090022264c169848500561684146858f01821652015c00905a61214008899300d6002c020853d01a600ac0c6814311bd00ae1c682d3090a0a2403140118e2e00440058041035600a400482d30dea0fec0158049098e131425f893908ce0a3400b801901a60a240ca840702f222c4063810100f9012600482f7001200ac00882d3009228842be804b117e161a025c57d069e0d244fa808a8093002c02081ab00120b4c1fd804a80570044004805f005613142a18079113a012203cc00b008206ac004802b098e1bd425f846700be006400b802900f2101c0bc81750436112c135407d8606029203cc59d00bd018613585a48057017c01584370b3900ae02f82c700120b4c1fd802b00c2105a015c01100560022030c05f0782126400c801100160104030816b0a0608d40dc406181a600a4480894280bf002416983fb001601040d586f512720b2c025c329064e278c20b4011801601040d5802900120b4c37a83fb087214ec01d81a110f20794464848500960ebc17b81df025a0f0425f89390aae0e644ae8467002e00642118011037e250c06480ae802300a400c8171043a04e43c0400b8012002c4c98011078a12a2008c0610012002c4c9871700be00440d58019002e1bd41fd82fb032e096412e8a5f0951018e4c9838d04b206da02fc0090016264c00881ab002e1bd4263805e80c300240058993002206ac00b82d30dea232424287170782017e25f82fa80970b4c1fd8439119226bc1a682f707820a2c0cf805e809316342ca859307b21c9c3f9811b0fe900ae510889d0b2a16341ec877a8017012c00483fb00560b4c46483db0dea105c02987171272002c00c817504ba155c024402b841a00aa02fc6f503f208642ba8a210016123a025c3c10786002437a804b041a080c2ba84a91441012e1e083c300121bd4015804b0e2e15d2025c2b90012165c510402b87f608442b389af136a10e40e540278096009c01583851035003e065800f09ae12c202dc08109c60dc202bc31706560dac165836900220522029c70f09f605ca025c3cf10ba2072015c37f06ee2062013c387035e0dec41340158e1e230c0b940138262193a006c0db06fa2102004c8a3002600241e0800d0052010400a8027005610dc203810f00ae034c0fa804b0512097c344404b8782010402b80d303ea1bd4204810f080e10dc38b81ab07f6012c02f805b00a627aa02fc15502a601e41c940578812043c2038437051a015c4b5804b00b627ac2128096809700a40b880190095015e020802900ba05ac042402b802a01f2013c28f008209dc02e4015801a01040148009002a009c1d6816b00b9009e0068015008206ac014800907820f0c00983fb004e10dc203828d019a055c48080d300be029c0c08501051222fc0e04027808200a41e083c307f60d3401580cd01a6029c4638026805700a414388eb0af100560068041005200241e0801502d605a402e8901046202c40e14015801a0104014800907820f0c0098015005610dc20484070dca0434066804b002e) (ReplayFast.packedGroup 6 0x1c5c0098051000e20ec2b38047078a00dc0358953125a111c1838941133a28c406a81ff041602dc00b40518026012400987c9002603c441e40078026001c41a401380a2004c39e402781ea0ae401389cc80a7275c01a40518b8a004c39940458012219a009c013000e171450e8846802701e4009878a804f0b4c0358325062e0b2c1fe842900fe0d7c013888b0616041a01ac2b9006900f6023806b07520c5c50c89cc806b15ac4bf89cd03fe07f449e403387220a14220804713ae15ac1f6849709d9004e008800700261e62018c2dd10f9004e38b85670f3a0f144a98013078600c40fa81d6806300dc0cf8160804f0c9418b835f1282131c1a4401d81e221a2008c75101e21e7a007c0330f350036022886c800f001c39d800d000e20ca006c007001e012400682b311ba0034008803d0f120acc4e68965036a035c02882f10ae20b942eb4011801a011c4c28026801b20ec0088059001a00741988420803b1c5c4a5806b05a210042b38055061a00c40238093003a058c49b401180b2003401e8047066215c40298085006a111432782e50021014e08480d901ae01442ea40358ae2011c2b3806b06621c5c044825b002328ac158400d90760cc402c8063001a1c5c008883d13be156c29a881100a620da008c2d1008e159c035801100be253449f8081065e2462008c04700d601fc01a812f04120044040c31d060a24b2031c05906620e5400681d910bd016638b87830062275c02c405f87fe0ff4186892c80b3011c2b3806b133615c403d811d126e28ac0fe82b10cca061a007c007001e0126004883a807b0e0c408400f800e1f24003803d107a003c175403d85be017a003c063000e1714399400780c61714031808101061c5c003401185620f4c1d0832f127d001e01e80110ae2232c089833101b20b741fc85590ac2001c20187f30eaa0e0c4414035841e02f415883d3074211da008c03d008e159c0358331006a04343b1804905660a7c4bf89cd079a016418d83170ae207dc094825b06be0d9c093819d010e007404583bd0021022e14e82a105820f841ef83ab096e2454266408786ce096c18d83c9006a0a7c159801b011605fc1de81f1061a0b0405184b7016a1334220835a80b30a041ca869a80930cc401e8763021a106c043857103ee023c024877f05ba25ec02c8770809301ac0238035003a0cc43b1810d0ace015404a8048811f07dc023856700d60cc406f82b104b60d7c04485e90bc20e0c382408b814a27dc4ab854481130b3c2008055074a0c32043c3310ec60434140846a807b011c1f682590ad609fc1988087021e00f2043c41b0ad60cc4067804707da096413f81ff1336275c0cf81f1045a25e4281846f099a23c42678497134e11744dd40838b8a020a042c3050e21020e0788750801f15642b6800e8103018c2e2807d8f3e01e6004879c80ef0024401406580121f52031c1210f15018617180ee80bf0b743e5405d883e1554173405b9076228c3c1405786a61d6a000c375063e26a400088c080a71f8449787f880a3204439d80c50fc101161be8822807f0dd4433403386fa1dda013c2b30b0227342b38221077a2334178831d03fe082c08e8017929a0112009c3b5078a0b3c1e184471289002e009800b05a600ba009c0130f35002e00584ef004e0e5c3274013802e0b4c01780330026002c00b80090f2a134c13a82d306fe13bc234800902a21bc44e786cf022e1d9a00bc8a3002e00cc0098853007e0a4407d84bb0e2900fe0048794802f00cc0098275001613bc1cb837f0012210c26980168067002c40b8013801613bc1cc801280570adc2b7401386f6193a005c00b0026246c3cd40138016004c45187908027002c00988a30f45004e004800b00660e04004801311460b743b683210055004e3d7872d002500ce4f0884f00a6212c3fd84bb064203dc19f82e30ac500ae14883f90a3d002e00584ef001200ac27585cf133d00ae487800911461e7a00bc703142a1bba005c4ef0e2e002a00ac08301d1004e43b87ef0046202a007c039037601da005c8a3001e20fc0098029001e002400588b3002a005c066802b097e040437c803313c6259a019c2f50141005e005802b0026005400488b3002e173451a80508057002c00980150012020200bc009001622cc00980a1002b005401581a90b4e23b400b402b8e1a00aa00ac029076e08a444d870f0115004e007883f0026015c019800b098e12fc007805b007e005417a894705c2119a01fc00b001222cc05088ed007d016e01984c7097e0024459805b031e005417a85d313c604ac41c405b8932028202bc00f107e002c00980091166015c2e68a350e62014202bc00b001222cc0508185007f00fc005405180ba0d141b640498bbe08fc2f0401582021be40438303018e02aa007c00b001e0edc0d188ab131600544b389870b9a040401980c70df10056005800f076e002404e8049002a1e5c3d487530f621cd424887728093068c1dd827f04f202b40af81d303c1005600783b70012002c459804900ad003e005805100fa01e402d800f05a6104c1fe84c7002a01f400489e50f66018c231806480b7002c19c805100fa0024030800b00a2150c03e80790012017c3d9805b02d6062202dc9e500fa00240ef82b900b501f61e1892d06020c244b38201035609ac4d0407980f2))) (q (q (ReplayFast.packedGroup 5 0x7409a80170526002c00783e90029003e00b801d0012101409a8021001e0ba42ad854b052e0e9c14d400b852610f400587a10012101409a80210522003c174855b0ab2152c14b83a701e60fdc2a8401d802e00741498777001200d200ec01700120a4c21e800b003a00cc3bb401d887a1e04091856a802f0024149856713ae009c21e8567007a0b4c0358325059610044818a030536259c47e831700960d0c15d40138006001c00982d5002e007400f81050062239c075802d018a1f4c1f589f106fa14cc1d385610536100c0a087c48063246c3e3401f8006004c00b801d003e041401687d30a661f0a016c7bb01ce1eda00fc1030f8d007600b80130006001c01c801d020a007c48587e3018a019a00fc10512361fcc00f87f3001200e414887dd00ea1f7a00fc0e51041007600b80130006007401c890b020a00b400f8800805b00e401b401d8026000c0818822802f000c00980070206005c00e87c7020a035c08283e7064a0b5403482930f8208bc16584b30cd20ae421e866a803b1f5400bc0030026040c00b8009020a03c400e4017800e000c00980170206000c08282df064a0b540038021003a0d544c6894f009e0dcc29081130a960a5417e83490aee208c1c384c2803b20943f3801f1009005e0818021020a0d54293401585720e6431d40138ea203c403e401190ee002443a4003800625240088003000e007400a8017006201c4016804305ba0b6c009404385ae239c0758071005a266c0de804700f615c4149812f017a0ab4158839505020c441f18645008601b2018c0171046200c073886c803b00440018007002a005c01088a301fe00c420c82eb05fe15643ed82e30fe1005600a8017052215c4089801d114621d441489f107f215644b78806803b21ec415887705ae01c41be89f111ce00b42b080eb0fd6100c4414015802e0a4449088a301fe03ac43a887b100e00543f4401787de275c2b881131242228c0758823100621c41c183f905ba28141744013905e03e43f740038026019400e80130022001c00180090042005a001c0ff001201dc0018822806f242c3f1401d808a004e0098011000e007401b87d680870a4417480430ab500de01b80490f8e03e43dc40498faa0b5c01b802105ba0a44016806f01d601241c1897b0ab6152c14b83a700861f02024c2dd00c21fca021c565064225cc2a9403781fe008416e89050831007600380110026007407888250006201200ec021114603fc00bc45706ae0a52009c01d0fa1004603c879900221e7c16e877712f6156417187688023004438b80070f3a0a4c0218052800f004c39d80131066001c0098048800f) (ReplayFast.packedGroup 4 0x2c3bb80011146000c0d08331000a007c21d805713bd002e00088a30025001e02d8003000214ec3cc8777000601044868007019606ac00640078002228c001804100161e84003879a801b000c4868001034200a438b89fb01a6250c00a801b003212c413c812503ba0d942c1400b8006243400081a100e6002421f81e103ce09ec1eb4005887e260a000c83b0006013419180030056000c0208001000a03ec4ca85610806003448680c300150036006801d0f39001600680010f4e2484075801d100e00140738010801b28743ce400b826a000c522800d023204fa000c05b0f3a208c07f8003005e0b5449080eb001e01341ab80170016008401183b30fb600043f640238046124c18f841c8043000c411879d0a4a219a007c00f1091007e1778002803b000c00789210082243401781ab002e068401280690e2e042c076834b013e023404d839f09ae13541e3833d089a08dc281827b04c609941cd82be802f000c01789210342009438b80ff008206ac4868335029a052c0a1801511b6077413782be802b057c391896b09ad004e3c5800f80b628e4001400b807e21b2002c22f022a0fe40dd833b0a5214d42a0800501c5001e1fc81bb00b9000e00380030e85001e45187330007000c41d88a30f06000e0018a1d0026000c00387170f3a)) (q (ReplayFast.packedGroup 1 0x215a001c78d0003016c001803b000a000429d8750800b0004451800100121e7c00288cb0ab215b400080030a760cec08a8768800b016c00088a3000e) (ReplayFast.packedGroup 0 0x188a30002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15154 : (runProg 6 (evenMask 217) (s15154,get4 s15154 0) p15154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h30 h36 h38 h44 h56 h72 h77 h82 h85 h94 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u30 (R u22 (R u21 Z1097 21) 22) 30)
  have u6 := (R u30 (R u22 (R u21 Z1103 21) 22) 30)
  have u54 := (R u30 (R u22 (R u21 Z1104 21) 22) 30)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s15154 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7378 u44 44) u77 77) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1382 91),(R u101 Z2738 101),(R (R Z4782 u8 8) u72 72)⟩,⟨(R Z352 u103 103),Z1650,(R u121 Z2982 121),Z5086⟩,⟨Z710,Z2148,Z3283,(R Z5847 u56 56)⟩,⟨(R u91 Z967 91),Z2449,Z3866,(R Z6945 u6 6)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7469 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1425 91),Z2833,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨Z504,(R Z1762 u97 97),(R Z3103 u108 108),(R (R Z5153 u36 36) u56 56)⟩,⟨Z758,(R u37 Z2285 37),Z3352,(R (R (R Z6268 u44 44) u77 77) u108 108)⟩,⟨(R u82 Z1027 82),(R u121 Z2525 121),(R (R Z4042 u8 8) u72 72),(R (R (R Z7021 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z7673 u24 24),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R u30 Z1506 30),Z2903,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨Z560,(R u101 Z1892 101),Z3195,Z5184⟩,⟨(R Z803 u8 8),(R Z2354 u38 38),Z3519,(R Z6862 u104 104)⟩,⟨Z1182,(R u82 Z2585 82),Z4506,(R (R (R Z7061 u44 44) u77 77) u108 108)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z7814 u104 104),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1584 91),(R u121 Z2942 121),(R (R (R Z4900 u8 8) u56 56) u72 72)⟩,⟨Z621,(R u37 Z1972 37),Z3252,Z5415⟩,⟨(R u82 (R u65 Z866 65) 82),Z2418,Z3696,(R Z6916 u6 6)⟩,⟨(R (R Z1250 u72 72) u86 86),Z2675,(R (R Z4756 u8 8) u72 72),(R (R (R Z7231 u24 24) u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7389 u54 54) u77 77),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1387 91),Z2791,(R (R (R Z4795 u8 8) u56 56) u72 72)⟩,⟨(R Z455 u77 77),(R Z1654 u94 94),(R u121 (R u91 Z3038 91) 121),Z5115⟩,⟨(R Z719 u77 77),Z2161,Z3299,(R Z5863 u56 56)⟩,⟨(R u91 Z977 91),(R Z2458 u44 44),(R (R Z3974 u8 8) u72 72),(R (R (R Z6979 u6 6) u24 24) u54 54)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z7476 u54 54),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u91 Z1429 91),Z2845,(R (R (R Z4845 u8 8) u56 56) u72 72)⟩,⟨Z509,(R u99 Z1811 99),(R u121 Z3137 121),Z5163⟩,⟨Z770,(R u101 Z2310 101),Z3384,(R (R Z6636 u44 44) u108 108)⟩,⟨(R u82 Z1031 82),Z2568,Z4094,(R Z7026 u6 6)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z7751 u44 44) u54 54) u108 108),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,(R u30 Z1510 30),(R Z2911 u104 104),(R (R Z4876 u8 8) u72 72)⟩,⟨Z593,(R u101 Z1903 101),(R Z3206 u94 94),Z5191⟩,⟨Z809,Z2376,Z3632,Z6877⟩,⟨Z1194,(R u99 Z2623 99),(R Z4658 u56 56),(R (R (R Z7111 u24 24) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z7821 u44 44) u108 108),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1591 91),(R u57 Z2947 57),(R Z4992 u36 36)⟩,⟨(R Z643 u5 5),(R (R (R Z2033 u8 8) u36 36) u38 38),Z3260,(R Z5667 u36 36)⟩,⟨(R u82 Z918 82),(R Z2429 u103 103),Z3749,(R (R (R (R Z6925 u6 6) u44 44) u77 77) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2685,(R (R Z4761 u8 8) u72 72),(R Z7280 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7427 u24 24) u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1391 91),(R Z2801 u86 86),(R (R Z4823 u8 8) u72 72)⟩,⟨Z491,(R u37 (R u1 Z1666 1) 37),(R Z3073 u44 44),Z5131⟩,⟨(R Z723 u94 94),(R Z2165 u108 108),Z3308,(R Z5871 u56 56)⟩,⟨Z985,Z2477,(R (R Z3998 u8 8) u72 72),(R (R Z7011 u6 6) u104 104)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7482,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1494 u77 77) u85 85) u94 94),(R Z2856 u103 103),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨(R u91 Z541 91),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R u121 Z3144 121),Z5175⟩,⟨(R Z774 u77 77),Z2329,Z3417,(R (R Z6649 u44 44) u108 108)⟩,⟨Z1040,(R u82 Z2574 82),(R Z4150 u36 36),(R Z7030 u6 6)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z7762,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u30 (R u22 Z1515 22) 30),(R u121 Z2933 121),(R (R Z4886 u8 8) u72 72)⟩,⟨Z605,(R u101 Z1938 101),(R Z3210 u94 94),(R Z5303 u56 56)⟩,⟨Z822,Z2380,Z3661,(R (R (R Z6894 u6 6) u44 44) u108 108)⟩,⟨(R Z1198 u85 85),(R u99 Z2639 99),(R Z4718 u56 56),(R (R Z7152 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R Z7830 u44 44) u54 54) u108 108),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,(R u91 Z1598 91),(R u121 Z2974 121),Z5072⟩,⟨Z675,(R u121 Z2093 121),Z3265,Z5737⟩,⟨(R (R u82 Z930 82) u86 86),(R Z2434 u103 103),Z3818,(R (R (R Z6929 u6 6) u54 54) u77 77)⟩,⟨(R u82 Z1347 82),Z2695,(R (R Z4765 u8 8) u72 72),(R Z7290 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7462 u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1421 91),(R Z2805 u86 86),(R (R Z4831 u8 8) u72 72)⟩,⟨Z497,Z1750,(R Z3099 u108 108),Z5136⟩,⟨Z733,(R u99 Z2211 99),Z3312,(R (R (R Z6076 u6 6) u44 44) u108 108)⟩,⟨(R u82 Z1019 82),(R (R Z2486 u104 104) u108 108),(R (R Z4022 u8 8) u72 72),(R (R (R Z7016 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u30 Z1501 30),Z2889,(R (R Z4858 u8 8) u72 72)⟩,⟨(R u91 Z554 91),(R (R Z1870 u104 104) u108 108),Z3158,(R Z5179 u56 56)⟩,⟨Z784,Z2348,Z3449,(R Z6774 u77 77)⟩,⟨(R u21 Z1160 21),Z2581,Z4182,(R (R Z7046 u44 44) u108 108)⟩⟩,⟨⟨⟨Z183,(R (R (R Z7802 u44 44) u104 104) u108 108),Z183,Z183⟩,(R u27 Z1558 27),(R u121 Z2938 121),(R (R Z4893 u8 8) u72 72)⟩,⟨(R Z614 u108 108),(R Z1957 u104 104),Z3239,Z5401⟩,⟨(R Z827 u72 72),Z2392,Z3689,(R (R Z6909 u6 6) u104 104)⟩,⟨Z1236,Z2651,(R (R Z4751 u8 8) u72 72),(R (R (R Z7181 u44 44) u77 77) u108 108)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z7836,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1640,(R u121 Z2978 121),Z5082⟩,⟨Z684,(R u121 Z2109 121),Z3271,(R (R Z5779 u36 36) u56 56)⟩,⟨(R (R u82 Z934 82) u86 86),Z2439,Z3854,(R Z6940 u6 6)⟩,⟨(R u91 Z1378 91),(R u37 (R u21 Z2716 21) 37),(R (R Z4775 u8 8) u72 72),(R (R (R (R Z7336 u24 24) u44 44) u77 77) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z7380 u44 44) u54 54) u77 77) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1383 91),(R u101 Z2740 101),(R (R Z4783 u8 8) u72 72)⟩,⟨(R u1 Z411 1),Z1651,(R u57 (R u27 Z3003 27) 57),Z5103⟩,⟨Z712,Z2150,Z3291,(R Z5849 u56 56)⟩,⟨(R u91 Z970 91),Z2450,Z3868,(R (R (R (R Z6975 u6 6) u24 24) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7471 u44 44) u54 54) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1426 91),Z2834,(R (R Z4840 u8 8) u72 72)⟩,⟨Z506,(R Z1763 u97 97),(R u57 Z3118 57),(R Z5154 u36 36)⟩,⟨Z759,(R u37 Z2291 37),Z3353,(R (R Z6321 u44 44) u108 108)⟩,⟨(R u82 Z1028 82),(R u121 Z2529 121),(R (R Z4046 u8 8) u72 72),(R Z7022 u6 6)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7746 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u30 Z1507 30),(R Z2906 u104 104),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨Z565,(R u101 Z1893 101),Z3196,Z5185⟩,⟨Z804,Z2367,Z3572,(R (R (R Z6866 u44 44) u54 54) u108 108)⟩,⟨Z1183,(R u82 Z2586 82),Z4526,(R (R Z7065 u54 54) u77 77)⟩⟩,⟨⟨⟨Z191,(R Z7817 u104 104),Z191,Z191⟩,(R u91 Z1585 91),(R u121 Z2943 121),(R (R Z4901 u8 8) u72 72)⟩,⟨(R Z639 u5 5),(R u37 Z1973 37),Z3257,Z5417⟩,⟨(R u65 Z872 65),Z2420,Z3742,(R (R Z6917 u6 6) u77 77)⟩,⟨(R (R Z1251 u72 72) u86 86),Z2676,(R (R Z4757 u8 8) u72 72),(R (R Z7273 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7390 u77 77),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u91 Z1388 91),Z2793,(R (R Z4814 u8 8) u72 72)⟩,⟨Z484,(R Z1655 u94 94),(R u121 (R u91 Z3040 91) 121),Z5125⟩,⟨(R (R Z720 u77 77) u94 94),Z2162,Z3303,(R Z5865 u56 56)⟩,⟨(R u91 Z979 91),Z2464,(R (R Z3978 u8 8) u72 72),(R (R (R Z6994 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7477,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1430 91),Z2850,(R (R Z4846 u8 8) u72 72)⟩,⟨Z510,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R u121 Z3138 121),Z5165⟩,⟨(R Z771 u77 77),(R u101 Z2313 101),Z3385,(R (R Z6640 u44 44) u108 108)⟩,⟨Z1032,Z2570,Z4126,(R Z7027 u6 6)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z7754,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R u30 (R u22 Z1511 22) 30),(R u121 Z2930 121),(R (R Z4882 u8 8) u72 72)⟩,⟨Z596,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R Z3207 u94 94),Z5192⟩,⟨Z815,Z2377,Z3633,(R (R Z6885 u6 6) u77 77)⟩,⟨(R Z1195 u85 85),(R u99 Z2626 99),Z4662,(R Z7116 u24 24)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z7822 u44 44) u108 108),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1592 91),(R u57 Z2949 57),(R Z4998 u56 56)⟩,⟨Z671,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3262,(R (R Z5668 u36 36) u56 56)⟩,⟨(R u82 Z924 82),(R Z2430 u103 103),Z3756,(R (R Z6926 u6 6) u77 77)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2687,(R (R Z4762 u8 8) u72 72),Z7281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7428 u24 24),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1393 91),(R Z2802 u86 86),(R (R Z4826 u8 8) u72 72)⟩,⟨Z492,Z1712,(R Z3075 u44 44),Z5132⟩,⟨Z724,(R Z2166 u108 108),Z3309,(R (R Z6038 u6 6) u77 77)⟩,⟨(R (R Z1011 u18 18) u24 24),(R (R Z2482 u104 104) u108 108),(R (R Z4002 u8 8) u72 72),(R (R Z7012 u6 6) u104 104)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R (R Z1495 u85 85) u94 94),(R Z2858 u103 103),(R (R (R Z4855 u8 8) u56 56) u72 72)⟩,⟨(R u91 Z544 91),(R u99 Z1847 99),(R u121 Z3149 121),Z5176⟩,⟨(R Z776 u77 77),Z2341,Z3441,(R (R (R Z6724 u6 6) u44 44) u108 108)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z2578,Z4162,(R Z7033 u6 6)⟩⟩,⟨⟨⟨Z175,(R (R (R Z7797 u44 44) u104 104) u108 108),Z175,Z175⟩,(R u30 (R u22 Z1517 22) 30),(R u121 Z2934 121),(R (R Z4887 u8 8) u72 72)⟩,⟨Z608,(R u101 Z1939 101),Z3219,(R Z5353 u36 36)⟩,⟨(R Z824 u72 72),Z2381,Z3663,(R Z6900 u6 6)⟩,⟨(R Z1200 u85 85),Z2642,Z4726,(R (R Z7153 u44 44) u108 108)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7831 u44 44) u54 54) u108 108),Z300,Z300⟩,Z1603,(R u121 Z2975 121),Z5076⟩,⟨(R u30 Z677 30),(R u121 Z2096 121),Z3267,(R Z5747 u56 56)⟩,⟨(R (R u82 Z931 82) u86 86),Z2435,Z3823,(R (R Z6931 u6 6) u77 77)⟩,⟨(R u82 Z1353 82),Z2698,(R (R Z4766 u8 8) u72 72),(R (R (R Z7300 u44 44) u77 77) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7463 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1422 91),Z2806,(R (R (R Z4834 u8 8) u56 56) u72 72)⟩,⟨Z498,(R Z1759 u97 97),Z3100,(R Z5150 u36 36)⟩,⟨Z739,(R u99 Z2214 99),Z3315,(R Z6080 u6 6)⟩,⟨Z1021,(R (R Z2487 u104 104) u108 108),(R (R Z4026 u8 8) u72 72),(R (R (R Z7017 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z7670 u24 24) u44 44) u54 54) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u30 (R u22 Z1502 22) 30),Z2896,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨(R u91 Z555 91),(R u37 Z1879 37),(R u30 Z3174 30),Z5180⟩,⟨Z787,(R Z2350 u38 38),Z3469,(R (R (R Z6822 u24 24) u44 44) u108 108)⟩,⟨(R u21 Z1164 21),(R u82 Z2582 82),Z4210,Z7048⟩⟩,⟨⟨⟨Z187,(R Z7803 u104 104),Z187,Z187⟩,(R u27 Z1566 27),(R u121 Z2939 121),(R (R (R Z4894 u8 8) u56 56) u72 72)⟩,⟨(R Z615 u108 108),(R u37 Z1960 37),Z3245,(R Z5404 u56 56)⟩,⟨(R Z828 u72 72),Z2401,Z3690,(R (R (R Z6910 u6 6) u44 44) u108 108)⟩,⟨Z1245,Z2656,(R (R Z4752 u8 8) u72 72),(R (R Z7185 u54 54) u77 77)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),(R Z7840 u54 54),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1641,(R u121 Z2979 121),Z5083⟩,⟨(R u30 Z687 30),(R Z2112 u97 97),Z3274,(R (R Z5783 u36 36) u56 56)⟩,⟨(R (R u82 Z935 82) u86 86),Z2443,Z3858,(R Z6941 u6 6)⟩,⟨(R u91 Z1379 91),(R u101 Z2729 101),(R (R Z4776 u8 8) u72 72),(R Z7357 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z7381 u44 44) u77 77) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1384 91),Z2780,(R (R Z4787 u8 8) u72 72)⟩,⟨(R u65 Z434 65),Z1652,(R u57 (R u27 Z3012 27) 57),Z5109⟩,⟨Z715,Z2152,Z3293,(R Z5853 u56 56)⟩,⟨(R u91 Z971 91),Z2451,Z3880,(R (R Z6976 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7472 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1427 91),Z2837,(R (R Z4842 u8 8) u72 72)⟩,⟨Z507,(R u99 Z1799 99),(R u121 Z3132 121),(R Z5155 u36 36)⟩,⟨Z760,(R u101 Z2304 101),Z3359,(R Z6472 u24 24)⟩,⟨(R u82 Z1029 82),(R Z2537 u97 97),Z4054,(R Z7023 u6 6)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7747 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u30 (R u22 Z1508 22) 30),(R Z2908 u104 104),(R (R Z4869 u8 8) u72 72)⟩,⟨Z576,(R u101 Z1901 101),Z3198,(R Z5187 u56 56)⟩,⟨Z806,Z2371,Z3613,Z6869⟩,⟨Z1184,(R u82 Z2587 82),Z4542,(R Z7067 u77 77)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z7818 u44 44) u108 108),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u91 Z1586 91),(R u121 Z2944 121),(R (R Z4902 u8 8) u72 72)⟩,⟨(R Z640 u5 5),(R u37 Z1974 37),Z3258,Z5587⟩,⟨(R u82 Z911 82),Z2421,Z3743,(R (R (R Z6920 u6 6) u24 24) u77 77)⟩,⟨(R Z1252 u72 72),Z2681,(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R (R Z7275 u44 44) u54 54) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7394 u77 77),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1389 91),Z2796,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨Z486,(R Z1656 u94 94),(R u121 (R u91 Z3041 91) 121),(R Z5128 u36 36)⟩,⟨(R (R Z721 u77 77) u94 94),Z2163,Z3305,(R Z5869 u56 56)⟩,⟨(R u91 Z980 91),Z2465,(R (R Z3982 u8 8) u72 72),(R (R (R (R Z7009 u6 6) u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7478,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1446,(R Z2853 u103 103),(R (R Z4847 u8 8) u72 72)⟩,⟨Z511,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R u121 Z3142 121),Z5171⟩,⟨(R Z772 u77 77),(R u101 Z2316 101),Z3388,(R (R (R Z6642 u44 44) u54 54) u108 108)⟩,⟨Z1033,(R u82 Z2571 82),Z4142,(R (R Z7028 u6 6) u54 54)⟩⟩,⟨⟨⟨Z141,Z7758,Z141,Z141⟩,(R u30 Z1513 30),(R u121 Z2931 121),(R (R Z4883 u8 8) u72 72)⟩,⟨Z602,(R u101 Z1936 101),(R Z3208 u94 94),(R (R Z5273 u36 36) u56 56)⟩,⟨Z816,Z2378,Z3635,(R Z6886 u6 6)⟩,⟨(R Z1196 u85 85),(R u99 Z2630 99),Z4670,Z7136⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z7824 u44 44) u54 54) u108 108),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,(R u91 Z1596 91),(R u57 Z2952 57),Z5065⟩,⟨Z672,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3263,Z5700⟩,⟨(R u82 Z925 82),(R Z2432 u103 103),Z3762,(R (R Z6927 u6 6) u77 77)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2688,(R (R Z4763 u8 8) u72 72),(R Z7284 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7429 u24 24),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1400 27),(R Z2803 u86 86),(R (R Z4827 u8 8) u72 72)⟩,⟨Z495,(R (R Z1734 u36 36) u38 38),(R Z3076 u44 44),Z5133⟩,⟨Z726,(R Z2169 u108 108),Z3310,(R (R Z6040 u6 6) u77 77)⟩,⟨(R u82 Z1016 82),(R (R Z2483 u104 104) u108 108),(R (R Z4006 u8 8) u72 72),(R (R Z7014 u6 6) u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1496 u77 77) u94 94),Z2886,(R (R Z4856 u8 8) u72 72)⟩,⟨(R u91 Z548 91),(R u99 Z1848 99),(R u121 Z3150 121),Z5177⟩,⟨Z777,Z2342,Z3443,(R Z6730 u6 6)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z2579,(R Z4174 u56 56),(R Z7036 u6 6)⟩⟩,⟨⟨⟨Z176,(R (R (R Z7798 u44 44) u104 104) u108 108),Z176,Z176⟩,(R u30 (R u22 Z1518 22) 30),(R u121 Z2935 121),(R (R Z4888 u8 8) u72 72)⟩,⟨Z612,(R u101 Z1940 101),Z3233,Z5361⟩,⟨(R Z825 u72 72),Z2388,Z3666,(R (R Z6901 u6 6) u77 77)⟩,⟨Z1232,Z2647,(R (R Z4733 u8 8) u72 72),(R (R (R Z7155 u44 44) u54 54) u108 108)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z7834 u54 54),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u30 Z1622 30),(R u121 Z2976 121),(R Z5078 u36 36)⟩,⟨Z678,(R u121 Z2102 121),Z3268,(R Z5748 u56 56)⟩,⟨(R (R u82 Z932 82) u86 86),Z2437,Z3824,(R (R Z6938 u6 6) u104 104)⟩,⟨(R Z1356 u94 94),Z2699,(R (R Z4767 u8 8) u72 72),(R Z7302 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z7467 u104 104),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,(R u91 Z1423 91),(R Z2829 u56 56),(R (R Z4836 u8 8) u72 72)⟩,⟨Z499,(R Z1760 u97 97),(R Z3101 u108 108),(R Z5151 u36 36)⟩,⟨Z755,(R Z2219 u108 108),Z3316,(R Z6088 u6 6)⟩,⟨Z1022,(R u121 Z2516 121),(R (R (R Z4034 u8 8) u56 56) u72 72),(R (R (R (R Z7019 u6 6) u44 44) u54 54) u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u30 Z1504 30),Z2898,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨(R u91 Z557 91),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3186,Z5181⟩,⟨Z796,(R Z2351 u38 38),Z3475,(R (R Z6841 u44 44) u108 108)⟩,⟨Z1180,(R u82 Z2583 82),Z4226,(R Z7050 u54 54)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z7807 u104 104),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u27 Z1571 27),(R u121 Z2940 121),(R (R (R Z4898 u8 8) u56 56) u72 72)⟩,⟨(R Z616 u108 108),(R u37 Z1961 37),Z3246,(R Z5408 u56 56)⟩,⟨(R Z829 u72 72),Z2412,Z3691,(R Z6911 u6 6)⟩,⟨(R (R Z1248 u72 72) u86 86),Z2662,(R (R Z4754 u8 8) u72 72),Z7197⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),(R Z7846 u54 54),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1642,(R u121 Z2980 121),(R Z5084 u56 56)⟩,⟨(R u30 Z690 30),Z2117,Z3276,(R Z5839 u56 56)⟩,⟨(R u27 Z941 27),Z2444,Z3862,(R Z6942 u6 6)⟩,⟨(R u91 Z1380 91),(R u101 Z2732 101),(R (R Z4777 u8 8) u72 72),(R Z7361 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7385 u54 54) u77 77),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1385 91),Z2790,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨(R u65 Z441 65),(R Z1653 u94 94),(R u121 (R u91 Z3029 91) 121),Z5113⟩,⟨(R (R Z718 u77 77) u94 94),Z2160,Z3294,(R Z5857 u56 56)⟩,⟨(R u91 Z973 91),Z2455,Z3881,(R (R Z6978 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7474,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1428 91),Z2841,(R (R Z4843 u8 8) u72 72)⟩,⟨Z508,(R u99 Z1801 99),(R u121 Z3136 121),Z5159⟩,⟨Z768,(R u101 Z2307 101),Z3382,(R (R Z6633 u44 44) u108 108)⟩,⟨(R u82 Z1030 82),Z2541,Z4078,(R (R Z7024 u6 6) u54 54)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z7748 u44 44) u108 108),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,(R u30 (R u22 Z1509 22) 30),(R Z2910 u104 104),(R (R Z4874 u8 8) u72 72)⟩,⟨Z592,(R u101 Z1902 101),Z3201,Z5190⟩,⟨Z807,Z2374,Z3614,Z6873⟩,⟨Z1193,Z2588,Z4550,(R (R Z7075 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z7820 u44 44) u54 54) u108 108),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 Z1590 91),(R u121 Z2945 121),(R (R Z4903 u8 8) u72 72)⟩,⟨(R Z642 u5 5),(R (R (R Z2032 u36 36) u38 38) u56 56),Z3259,Z5596⟩,⟨(R u82 Z913 82),Z2427,Z3746,(R (R (R Z6924 u6 6) u77 77) u104 104)⟩,⟨(R (R Z1253 u72 72) u86 86),Z2684,(R (R Z4759 u8 8) u72 72),(R (R Z7276 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7426 u24 24) u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1390 91),Z2800,(R (R (R Z4822 u8 8) u56 56) u72 72)⟩,⟨Z488,(R Z1658 u94 94),Z3052,Z5129⟩,⟨(R (R Z722 u77 77) u94 94),(R Z2164 u108 108),Z3306,(R Z5870 u56 56)⟩,⟨(R u91 Z982 91),Z2471,(R (R Z3994 u8 8) u72 72),(R (R Z7010 u6 6) u104 104)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z7481,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u30 (R u21 Z1455 21) 30),(R Z2855 u103 103),(R (R Z4848 u8 8) u72 72)⟩,⟨(R u27 Z518 27),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R u121 Z3143 121),Z5172⟩,⟨(R Z773 u77 77),(R Z2325 u77 77),Z3390,(R (R Z6645 u44 44) u108 108)⟩,⟨Z1034,Z2573,Z4146,(R Z7029 u6 6)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z7761,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u30 (R u22 Z1514 22) 30),(R u121 Z2932 121),(R (R (R Z4885 u8 8) u56 56) u72 72)⟩,⟨Z603,(R u101 Z1937 101),(R Z3209 u94 94),Z5297⟩,⟨Z819,Z2379,Z3637,(R Z6891 u6 6)⟩,⟨(R Z1197 u85 85),(R u99 Z2632 99),(R Z4710 u56 56),(R Z7151 u104 104)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z7826 u44 44) u108 108),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u91 Z1597 91),(R u121 Z2973 121),Z5066⟩,⟨(R u30 Z674 30),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3264,(R Z5734 u56 56)⟩,⟨(R u82 Z929 82),(R Z2433 u103 103),Z3763,(R (R Z6928 u6 6) u77 77)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2693,(R (R (R Z4764 u8 8) u56 56) u72 72),Z7285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u27 Z1403 27),(R Z2804 u86 86),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨Z496,(R (R Z1735 u36 36) u38 38),Z3096,Z5135⟩,⟨Z728,(R u99 Z2207 99),Z3311,(R (R (R Z6074 u6 6) u44 44) u108 108)⟩,⟨(R u82 Z1018 82),(R Z2485 u104 104),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z7015 u6 6) u104 104)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R (R (R Z1498 u77 77) u85 85) u94 94),Z2887,(R (R Z4857 u8 8) u72 72)⟩,⟨(R u91 Z550 91),(R u99 Z1854 99),Z3155,Z5178⟩,⟨Z783,Z2345,Z3446,(R Z6761 u54 54)⟩,⟨Z1148,(R u82 Z2580 82),Z4178,(R Z7037 u77 77)⟩⟩,⟨⟨⟨Z181,(R (R (R (R Z7800 u44 44) u54 54) u104 104) u108 108),Z181,Z181⟩,(R u30 (R u22 Z1520 22) 30),(R u121 Z2937 121),(R (R (R Z4890 u8 8) u56 56) u72 72)⟩,⟨(R Z613 u108 108),(R u101 Z1941 101),Z3234,(R (R Z5378 u36 36) u56 56)⟩,⟨Z826,Z2389,Z3670,(R Z6902 u6 6)⟩,⟨Z1234,Z2649,(R (R Z4744 u8 8) u72 72),(R (R Z7156 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z7835,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R Z1631 u24 24),(R u121 Z2977 121),Z5081⟩,⟨(R u30 Z681 30),(R u121 Z2106 121),Z3270,(R (R Z5775 u36 36) u56 56)⟩,⟨(R u82 Z933 82),Z2438,Z3830,(R (R (R Z6939 u6 6) u44 44) u108 108)⟩,⟨(R u27 Z1377 27),Z2700,(R (R Z4772 u8 8) u72 72),(R (R Z7304 u54 54) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7468 u44 44) u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1424 91),(R Z2830 u56 56),(R (R Z4838 u8 8) u72 72)⟩,⟨Z501,(R Z1761 u97 97),(R Z3102 u108 108),(R Z5152 u36 36)⟩,⟨Z757,(R u37 Z2278 37),Z3351,(R (R Z6092 u6 6) u54 54)⟩,⟨(R u82 Z1026 82),(R u121 Z2523 121),(R (R Z4038 u8 8) u72 72),(R (R (R Z7020 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7672 u24 24) u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u30 (R u22 Z1505 22) 30),Z2900,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72)⟩,⟨(R u91 Z558 91),(R u101 Z1891 101),Z3192,(R Z5183 u56 56)⟩,⟨(R Z799 u8 8),(R Z2353 u38 38),Z3512,Z6847⟩,⟨Z1181,Z2584,Z4462,(R Z7053 u77 77)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z7811 u104 104),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1580 91),(R u121 Z2941 121),(R (R (R Z4899 u8 8) u56 56) u72 72)⟩,⟨(R Z617 u108 108),(R u37 Z1962 37),Z3251,(R Z5412 u56 56)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2415,Z3692,(R Z6913 u6 6)⟩,⟨(R Z1249 u86 86),Z2674,(R (R Z4755 u8 8) u72 72),Z7200⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z1649,(R u121 Z2981 121),Z5085⟩,⟨Z708,Z2135,Z3277,(R Z5843 u56 56)⟩,⟨(R u91 Z964 91),Z2445,Z3863,(R (R Z6943 u6 6) u54 54)⟩,⟨(R u91 Z1381 91),(R u101 Z2734 101),(R (R Z4781 u8 8) u72 72),(R (R (R Z7377 u44 44) u77 77) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15154 ok15154)
