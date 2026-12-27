import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s23546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955757768790) (lf 57349) (lf 57349)) (node (lf 130853629116558) (lf 8264979113515059462196) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725718556701) (lf 127554355527716) (lf 68725718556701) (lf 68725718556701)) (lf 1139544861982818492)) (node (node (lf 1171595) (lf 8486340027006813945880) (lf 1171595) (lf 1171595)) (node (lf 68723570860061) (lf 122054918258696) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 8117450188125295378468) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 51129237069837) (lf 954873082634993692) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111478853765) (lf 129751768203276) (lf 117111478853765) (lf 117111478853765)) (node (lf 9150666052579048063144) (lf 130855843250256) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3449251)) (node (node (lf 125906229502117) (lf 8486340035802906968104) (lf 125906229502117) (lf 125906229502117)) (node (lf 131956429430984) (lf 7231817309306648477710) (lf 131956429430984) (lf 131956429430984)) (lf 2056437) (lf 1134993976845107230))) (node (node (node (lf 1204359) (lf 1135033559263707238) (lf 1204359) (lf 1204359)) (node (lf 134153036538020) (lf 9150620990736868098106) (lf 134153036538020) (lf 134153036538020)) (node (lf 1135030266232471708) (lf 129755526299716) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3227913)) (node (node (lf 783713206178758790) (lf 9298194924635115274264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 139101174472877) (lf 8117306057544056471560) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705812644005) (lf 120957285662756) (lf 134705812644005) (lf 134705812644005)) (lf 3342661)) (node (node (lf 10551960982613777399830) (lf 9298185919634883772444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035945575462789314) (lf 90169349013516) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1941613) (lf 878288798956634136)) (node (node (lf 15503515811) (lf 1080987067146305576) (lf 15503515811) (lf 15503515811)) (node (lf 120960574963908) (lf 7305757407988951777294) (lf 120960574963908) (lf 120960574963908)) (lf 16712114405) (lf 123156846174304))) (node (node (node (lf 4630814725) (lf 9150287705672744402968) (lf 4630814725) (lf 4630814725)) (node (lf 8120705081) (lf 1080990369707769956) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 122060555403356) (lf 140202699612319) (lf 140202699612319)) (lf 3162395)) (node (node (lf 14429659287) (lf 9297915703657241051164) (lf 14429659287) (lf 14429659287)) (node (lf 8523341883) (lf 8117504215927661133832) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 108864805060676) (lf 128108608643271) (lf 128108608643271)) (lf 3195229)) (node (node (lf 1843359) (lf 8264952079822667284510) (lf 1843359) (lf 1843359)) (node (lf 1044949476249747592) (lf 8781541968785162420236) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1135039063399416036) (lf 756690508633669660)) (node (node (lf 828755251310133384) (lf 864793394579767354) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510272597) (lf 8781541969884674048014) (lf 6510272597) (lf 6510272597)) (lf 136905574121656) (lf 131953476067380))) (node (node (node (lf 13355786375) (lf 954857689203769368) (lf 13355786375) (lf 13355786375)) (node (lf 4228341787) (lf 6051171642093026263048) (lf 4228341787) (lf 4228341787)) (node (lf 123709958095056) (lf 8707601877799440515098) (lf 123709958095056) (lf 123709958095056)) (lf 3326251)) (node (node (lf 10404368998033204142098) (lf 900818891990007836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953575613) (lf 7231763265011608305676) (lf 12953575613) (lf 12953575613)) (node (lf 1621361843598311464) (lf 8191291226307494019142) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3195245)) (node (node (lf 1351717) (lf 9298194927933650157598) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 8781713105571002810380) (lf 6375989319) (lf 6375989319)) (lf 1144046262788374758) (lf 1026927927893983260)) (node (node (lf 129753983254668) (lf 1117015864433901664) (lf 129753983254668) (lf 129753983254668)) (node (lf 14967087323) (lf 90170288537626) (lf 14967087323) (lf 14967087323)) (lf 9372081034554964132026) (lf 123158725681248)))) (node (node (node (node (lf 155655) (lf 131956428857440) (lf 155655) (lf 155655)) (node (lf 20401618990) (lf 8265006135112823734324) (lf 20401618990) (lf 20401618990)) (node (lf 12839492372788973043740) (lf 107764756545596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1720444884026638398)) (node (node (lf 17985282052) (lf 1008916277895102488) (lf 17985282052) (lf 17985282052)) (node (lf 68723570810909) (lf 1114120) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280612) (lf 7674737337554715590692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935)) (node (node (lf 1279072875734867980) (lf 9150539909450900865052) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1026930679425286276) (lf 7231817308207136849932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 8707908158857985982556) (lf 7449976939) (lf 7449976939)) (lf 3219847)) (node (node (lf 8412526040113757855906) (lf 963880282695057448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698586323) (lf 84671925010446) (lf 14698586323) (lf 14698586323)) (lf 2056403) (lf 109964250382376))) (node (node (node (lf 1335435) (lf 6198808653873847435288) (lf 1335435) (lf 1335435)) (node (lf 1515671) (lf 1008923977697722454) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 120959567364166) (lf 69825498701855) (lf 69825498701855)) (lf 3195149)) (node (node (lf 1155209) (lf 7895918118056491204636) (lf 1155209) (lf 1155209)) (node (lf 7084401006900703232156) (lf 90169080578056) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497435301) (lf 7305793462074738245692) (lf 130307497435301) (lf 130307497435301)) (lf 3260743)) (node (node (lf 12819095707) (lf 1117024659453181980) (lf 12819095707) (lf 12819095707)) (node (lf 114912455614661) (lf 7305793435686459179020) (lf 114912455614661) (lf 114912455614661)) (lf 200119438647402) (lf 878304192119652376)) (node (node (lf 1384489) (lf 1080989266169593896) (lf 1384489) (lf 1384489)) (node (lf 134155184283844) (lf 7305793436785970806798) (lf 134155184283844) (lf 134155184283844)) (lf 16980549845) (lf 864786795295408174))) (node (node (node (lf 13221601413) (lf 6641539518842936737816) (lf 13221601413) (lf 13221601413)) (node (lf 12953526453) (lf 1117024664419237990) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 1802332) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3490077)) (node (node (lf 14429708439) (lf 109962706780188) (lf 14429708439) (lf 14429708439)) (node (lf 12953575599) (lf 114358336749576) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 8191345268403510935620) (lf 131407143526599) (lf 131407143526599)) (lf 3277151)) (node (node (lf 1843357) (lf 7822257243650597011486) (lf 1843357) (lf 1843357)) (node (lf 876635) (lf 114358605185036) (lf 876635) (lf 876635)) (lf 1135039063399366828) (lf 810733704162213916)) (node (node (lf 1044936279962452104) (lf 109964049088576) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510272537) (lf 8560226076996030562318) (lf 6510272537) (lf 6510272537)) (lf 8389615707) (lf 1008913531397734458))) (node (node (node (lf 13355901063) (lf 6862972505321892069400) (lf 13355901063) (lf 13355901063)) (node (lf 138001528610971) (lf 8117206978352254140424) (lf 138001528610971) (lf 138001528610971)) (node (lf 15772475619) (lf 8117450182627737239578) (lf 15772475619) (lf 15772475619)) (lf 3326257)) (node (node (lf 102814874558611) (lf 1080962877084827676) (lf 102814874558611) (lf 102814874558611)) (node (lf 565315) (lf 8190993956846249820172) (lf 565315) (lf 565315)) (node (lf 128108608659625) (lf 8781641079862801956934) (lf 128108608659625) (lf 128108608659625)) (lf 3342701)) (node (node (lf 95119098552483) (lf 1008900885806055464) (lf 95119098552483) (lf 95119098552483)) (node (lf 6375989263) (lf 90169483231246) (lf 6375989263) (lf 6375989263)) (lf 1144045712696983726) (lf 1116978478823964700)) (node (node (lf 516143) (lf 8486313017503677579310) (lf 516143) (lf 516143)) (node (lf 14967070931) (lf 114359544709146) (lf 14967070931) (lf 14967070931)) (lf 68726792364093) (lf 16107765955)))) (node (node (node (node (lf 548883) (lf 1135030264486920288) (lf 548883) (lf 548883)) (node (lf 1387172460931514421) (lf 8265006138411358617658) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 139103053766813) (lf 122058407919676) (lf 139103053766813) (lf 139103053766813)) (lf 140204511576254)) (node (node (lf 11611119757) (lf 9150539907251877609496) (lf 11611119757) (lf 11611119757)) (node (lf 103916399665325) (lf 7674539163777948139528) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108474425509) (lf 8781541981979301953572) (lf 128108474425509) (lf 128108474425509)) (lf 3506497)) (node (node (lf 121506572230797) (lf 8412724189696705167388) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 84671790792716) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255299691) (lf 127558247841886) (lf 8255299691) (lf 8255299691)) (lf 3539325)) (node (node (lf 8412526040113757855876) (lf 7896161319033439420456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8043744303020015894674) (lf 7674584203072756809742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389599349) (lf 1026913083346157608))) (node (node (node (lf 1597603) (lf 6862891440528599253016) (lf 1597603) (lf 1597603)) (node (lf 104465954029718) (lf 131956832010342) (lf 104465954029718) (lf 104465954029718)) (node (lf 105784551419033653416149022) (lf 130855172161606) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326221)) (node (node (lf 10403111059) (lf 9297870667660967264284) (lf 10403111059) (lf 10403111059)) (node (lf 9298010295745849426076) (lf 8191237149027105013768) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003056068993060733092) (lf 8560181066288524214332) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244363)) (node (node (lf 14966579343) (lf 8264898036627138740254) (lf 14966579343) (lf 14966579343)) (node (lf 114912455614601) (lf 8560172032700990390284) (lf 114912455614601) (lf 114912455614601)) (lf 132507057873069) (lf 954870333587488792)) (node (node (lf 57727112224777) (lf 1135039058768003112) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609976631495) (lf 8560172033800502018062) (lf 122609976631495) (lf 122609976631495)) (lf 16443416757) (lf 1026916381881040942))) (node (node (node (lf 1543577607) (lf 9150296712871999160344) (lf 1543577607) (lf 1543577607)) (node (lf 12953526441) (lf 6051162634893771505672) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 129757942218856) (lf 6510338141) (lf 6510338141)) (lf 3195173)) (node (node (lf 1677910025) (lf 1135001674567352348) (lf 1677910025) (lf 1677910025)) (node (lf 17114325179) (lf 8560289124092278980616) (lf 17114325179) (lf 17114325179)) (node (lf 1044962122311188646) (lf 8560289157077627813956) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457381)) (node (node (lf 1008911880251736216) (lf 9150422816960100646942) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1925339) (lf 8781641047976964751372) (lf 1925339) (lf 1925339)) (lf 140203907735787) (lf 109961632899100)) (node (node (lf 163834346553390) (lf 117661167353942) (lf 163834346553390) (lf 163834346553390)) (node (lf 8120868889) (lf 120955809267726) (lf 8120868889) (lf 8120868889)) (lf 17114833147) (lf 1135009370007896122))) (node (node (node (lf 1188972292462395396) (lf 7896017195049270280216) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 137451571470490) (lf 78074452492296) (lf 137451571470490) (lf 137451571470490)) (node (lf 1876069) (lf 107762474844186) (lf 1876069) (lf 1876069)) (lf 3506485)) (node (node (lf 120409073868947) (lf 900822190524940316) (lf 120409073868947) (lf 120409073868947)) (node (lf 1728707) (lf 90169349013516) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 122059079008326) (lf 132506789388489) (lf 132506789388489)) (lf 3342703)) (node (node (lf 125905692565667) (lf 1080959579355201576) (lf 125905692565667) (lf 125905692565667)) (node (lf 184724396580942) (lf 114358739402766) (lf 184724396580942) (lf 184724396580942)) (lf 132507057856721) (lf 878297595452440606)) (node (node (lf 4228243471) (lf 8486340039101441851438) (lf 4228243471) (lf 4228243471)) (node (lf 16846119067) (lf 129752707727386) (lf 16846119067) (lf 16846119067)) (lf 139105067180253) (lf 1008922877850550356)))) (node (node (node (node (lf 1204357) (lf 1117018061242564708) (lf 1204357) (lf 1204357)) (node (lf 134702859460773) (lf 8412724206189379584058) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232520916) (lf 114362363281476) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3547567)) (node (node (lf 1216014782356905990) (lf 9150593950447406153752) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 139100906021021) (lf 6936714436824497684488) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081112293) (lf 114360215797796) (lf 134706081112293) (lf 134706081112293)) (lf 3195205)) (node (node (lf 121508719730829) (lf 9298167905236374257692) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023060679) (lf 8117306059743079727116) (lf 127008023060679) (lf 127008023060679)) (lf 16846266603) (lf 3441023)) (node (node (lf 6912598055) (lf 8265105207707556298792) (lf 6912598055) (lf 6912598055)) (node (lf 7852433477) (lf 8707601871202370748430) (lf 7852433477) (lf 7852433477)) (lf 7852564565) (lf 98967590363188))) (node (node (node (lf 2483101701) (lf 8264843990133075312664) (lf 2483101701) (lf 2483101701)) (node (lf 3825639449) (lf 9150548947436481200212) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 127557308317776) (lf 140202833862871) (lf 140202833862871)) (lf 3293455)) (node (node (lf 2080579607) (lf 8412471988117571960860) (lf 2080579607) (lf 2080579607)) (node (lf 4362592287) (lf 7674737322161552801800) (lf 4362592287) (lf 4362592287)) (node (lf 13208364209916567371814) (lf 8191246189211708604484) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3211601)) (node (node (lf 1302685) (lf 7895990176750040891422) (lf 1302685) (lf 1302685)) (node (lf 1044949476249747652) (lf 8117459182130410602508) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104396091621) (lf 131951597019160)) (node (node (lf 128104447402149) (lf 864790096044884020) (lf 128104447402149) (lf 128104447402149)) (node (lf 122060220809366) (lf 8117459183229922230286) (lf 122060220809366) (lf 122060220809366)) (lf 136905641238713) (lf 837768496066019380))) (node (node (node (lf 2617368583) (lf 900812294651707416) (lf 2617368583) (lf 2617368583)) (node (lf 16711622809) (lf 8559919828922833928200) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 1949806) (lf 123710025212113) (lf 123710025212113)) (lf 3522857)) (node (node (lf 12416393353) (lf 1080959578549895196) (lf 12416393353) (lf 12416393353)) (node (lf 9371810785588751483038) (lf 129751499767816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273498665) (lf 8707908145663846449220) (lf 57731273498665) (lf 57731273498665)) (lf 3457383)) (node (node (lf 811043) (lf 9298122870339612098590) (lf 811043) (lf 811043)) (node (lf 5436465223) (lf 122055186694156) (lf 5436465223) (lf 5436465223)) (lf 140203907735727) (lf 963856091493089308)) (node (node (lf 130303739076749) (lf 1008922876307046484) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241869907) (lf 8707908115977032499214) (lf 6241869907) (lf 6241869907)) (lf 17114816747) (lf 116561655914580))) (node (node (node (lf 13490135177) (lf 900822190256504856) (lf 13490135177) (lf 13490135177)) (node (lf 35738222026781) (lf 107761266884616) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930162520101) (lf 114359544709146) (lf 59930162520101) (lf 59930162520101)) (lf 3424567)) (node (node (lf 8043618171440365453450) (lf 8265006121918684200988) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459212463387459588) (lf 114358605185036) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803273) (lf 120960238452816) (lf 136905372803273) (lf 136905372803273)) (lf 3539315)) (node (node (lf 125905692598437) (lf 8486313014205142695976) (lf 125905692598437) (lf 125905692598437)) (node (lf 22549364817) (lf 129751902421006) (lf 22549364817) (lf 22549364817)) (lf 132506990739664) (lf 1008913529518686238)) (node (node (lf 131403384938639) (lf 9150620984139798331438) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 108862657576996) (lf 68725718605853) (lf 68725718605853)) (lf 139104127525053) (lf 1117009265149542484))))) (node (node (node (node (node (lf 155653) (lf 1144031962425442390) (lf 155653) (lf 155653)) (node (lf 130854635823246) (lf 8486340042399976734772) (lf 130854635823246) (lf 130854635823246)) (node (lf 12839492374438441861204) (lf 129753378816036) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2089087)) (node (node (lf 1269899) (lf 9150422813661565763608) (lf 1269899) (lf 1269899)) (node (lf 35738221977629) (lf 127552476479496) (lf 35738221977629) (lf 35738221977629)) (node (lf 64328745918533) (lf 8191237164420267802660) (lf 64328745918533) (lf 64328745918533)) (lf 3440955)) (node (node (lf 51131384569883) (lf 131954818383900) (lf 51131384569883) (lf 51131384569883)) (node (lf 125907571875973) (lf 130851279847436) (lf 125907571875973) (lf 125907571875973)) (node (lf 8855486620552901755048) (lf 8560289170271767347292) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473785)) (node (node (lf 125905692565637) (lf 9150422822457658785832) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 7305604285601620901902) (lf 5839167571) (lf 5839167571)) (lf 2007267) (lf 1144001176099864606))) (node (node (node (lf 1335431) (lf 136355549110392) (lf 1335431) (lf 1335431)) (node (lf 1396149973103722518) (lf 9298276008120105762874) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1826911) (lf 130855037943876) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 1171597) (lf 9298275989428408090648) (lf 1171597) (lf 1171597)) (node (lf 139100905971885) (lf 8191093033839028895752) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108474179749) (lf 8707863092075386617892) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 10551960982613777367054) (lf 1080990364875931676) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 963880284776317062) (lf 7231970430594467725324) (lf 963880284776317062) (lf 963880284776317062)) (lf 68726792478821) (lf 783709907374686232)) (node (node (lf 11745419399) (lf 9150593959243499175976) (lf 11745419399) (lf 11745419399)) (node (lf 134155184283858) (lf 8117414147233648443406) (lf 134155184283858) (lf 134155184283858)) (lf 16712114389) (lf 125355869429860))) (node (node (node (lf 11074084997) (lf 9297861658262689251352) (lf 11074084997) (lf 11074084997)) (node (lf 3825541145) (lf 9150621013826612281444) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 127558113624156) (lf 140202699579551) (lf 140202699579551)) (lf 3195163)) (node (node (lf 10671546515) (lf 810742501396086812) (lf 10671546515) (lf 10671546515)) (node (lf 4228243487) (lf 8191291192222633558024) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 8191291225207982391364) (lf 131407277777095) (lf 131407277777095)) (lf 3277149)) (node (node (lf 1286297) (lf 8412526032412612132894) (lf 1286297) (lf 1286297)) (node (lf 1044949476249731208) (lf 108861046964236) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1080994218402152620) (lf 94568470110236)) (node (node (lf 1044936279962468516) (lf 109963646435386) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8120885333) (lf 108861181181966) (lf 8120885333) (lf 8120885333)) (lf 16712007864) (lf 1116991672963498036))) (node (node (node (lf 10134610055) (lf 1008900884732313624) (lf 10134610055) (lf 10134610055)) (node (lf 8254873627) (lf 6936615357632695353352) (lf 8254873627) (lf 8254873627)) (node (lf 6913040483) (lf 90170288537626) (lf 6913040483) (lf 6913040483)) (lf 3178801)) (node (node (lf 10404369013426501156891) (lf 7896017197248293535772) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953559225) (lf 7305550241306580729868) (lf 12953559225) (lf 12953559225)) (node (lf 1621361843598295080) (lf 8560226107782356140102) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3244397)) (node (node (lf 55528894308389) (lf 9298275992726942973982) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 129751768203276) (lf 7449731143) (lf 7449731143)) (lf 1080995317913796782) (lf 1035913685531148316)) (node (node (lf 129754989961356) (lf 1135030262943416416) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832853203) (lf 103364428267546) (lf 14832853203) (lf 14832853203)) (lf 2072701) (lf 125357748478052)))) (node (node (node (node (lf 286727) (lf 131956428505155) (lf 286727) (lf 286727)) (node (lf 20401618984) (lf 9298167918430513791028) (lf 20401618984) (lf 20401618984)) (node (lf 123709890978005) (lf 108864268189756) (lf 123709890978005) (lf 123709890978005)) (lf 140204578824415)) (node (node (lf 17985404941) (lf 1117002668952191000) (lf 17985404941) (lf 17985404941)) (node (lf 106115557187757) (lf 6051225685288554807304) (lf 106115557187757) (lf 106115557187757)) (node (lf 107598678058756990325784612) (lf 8117459195324550135844) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375425)) (node (node (lf 10537361549) (lf 8412679153700431380508) (lf 10537361549) (lf 10537361549)) (node (lf 8412670170696942895236) (lf 7305604284502109274124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 127558113624156) (lf 7315742819) (lf 7315742819)) (lf 3375485)) (node (node (lf 8412490009117514285188) (lf 1008916278968844328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698602707) (lf 6936714440123032567822) (lf 14698602707) (lf 14698602707)) (lf 1859795) (lf 954855489308098600))) (node (node (node (lf 1597579) (lf 774704908015468568) (lf 1597579) (lf 1597579)) (node (lf 1564839) (lf 1117010368754810966) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 122059079008326) (lf 69825364451359) (lf 69825364451359)) (lf 3244301)) (node (node (lf 1712269) (lf 8264852999531353325596) (lf 1712269) (lf 1712269)) (node (lf 9298023808194401697964) (lf 8560136001704948105224) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705543946405) (lf 8117450201319434911804) (lf 134705543946405) (lf 134705543946405)) (lf 3342663)) (node (node (lf 14966579355) (lf 1135039057962696732) (lf 14966579355) (lf 14966579355)) (node (lf 128106595147973) (lf 7674728317161321299980) (lf 128106595147973) (lf 128106595147973)) (lf 1639378441399517284) (lf 864774700667502616)) (node (node (lf 2751782921) (lf 1080990365681238056) (lf 2751782921) (lf 2751782921)) (node (lf 1761367) (lf 7674728318260832927758) (lf 1761367) (lf 1761367)) (lf 16980549813) (lf 963865987097739310))) (node (node (node (lf 13221798021) (lf 6862900447727854010392) (lf 13221798021) (lf 13221798021)) (node (lf 12416622761) (lf 9298276032309361573990) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 127558247841886) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3359007)) (node (node (lf 14429642887) (lf 954857689472204828) (lf 14429642887) (lf 14429642887)) (node (lf 17114341567) (lf 8191345235418162102280) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 8560280149878373056580) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 1581209) (lf 8264979101420431556638) (lf 1581209) (lf 1581209)) (node (lf 1486246157188972610) (lf 8191345237617185357836) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1957999) (lf 878300893853155356)) (node (node (lf 7181131823) (lf 1008911881190768704) (lf 7181131823) (lf 7181131823)) (node (lf 8120885273) (lf 114358739402766) (lf 8120885273) (lf 8120885273)) (lf 8389615675) (lf 1026922978950807610))) (node (node (node (lf 13356032135) (lf 900815593186639896) (lf 13356032135) (lf 13356032135)) (node (lf 104466222637210) (lf 8190993954647226564616) (lf 104466222637210) (lf 104466222637210)) (node (lf 15504007331) (lf 8191237158922709663770) (lf 15504007331) (lf 15504007331)) (lf 3375413)) (node (node (lf 120407060603027) (lf 9150395794262824747036) (lf 120407060603027) (lf 120407060603027)) (node (lf 581699) (lf 8559928838321111941132) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 120959567364166) (lf 136904835915977) (lf 136904835915977)) (lf 3162479)) (node (node (lf 99517145063587) (lf 131952939434024) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449731087) (lf 103363622961166) (lf 7449731087) (lf 7449731087)) (lf 132507192107241) (lf 1116999920441557020)) (node (node (lf 385039) (lf 7822257252446690033710) (lf 385039) (lf 385039)) (node (lf 16846151899) (lf 120956614574106) (lf 16846151899) (lf 16846151899)) (lf 14020088513050675347516) (lf 136352864755832)))) (node (node (node (node (lf 548899) (lf 1144037459983581280) (lf 548899) (lf 548899)) (node (lf 1387172460663054372) (lf 1008916280176803898) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 139103322218709) (lf 127555966140476) (lf 139103322218709) (lf 139103322218709)) (lf 140203706269886)) (node (node (lf 774704907278172292) (lf 9298113859841822457880) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103916399665309) (lf 8559982879317617229832) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307497681093) (lf 108862657576996) (lf 130307497681093) (lf 130307497681093)) (lf 3522881)) (node (node (lf 12684861581) (lf 8486511165991677591580) (lf 12684861581) (lf 12684861581)) (node (lf 12027664488512300269574) (lf 7231862344203410636812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909419) (lf 130856782774366) (lf 909419) (lf 909419)) (lf 3359103)) (node (node (lf 1368103) (lf 8265096200508301541416) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 8117306060842591354894) (lf 1744981) (lf 1744981)) (lf 8121131061) (lf 131952670171176))) (node (node (node (lf 7158066364012550996100) (lf 7084252369413516525592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515577) (lf 136355549610104) (lf 1515577) (lf 1515577)) (node (lf 123710025195735) (lf 1622086) (lf 123710025195735) (lf 123710025195735)) (lf 3162383)) (node (node (lf 14161240211) (lf 6641584557038233780252) (lf 14161240211) (lf 14161240211)) (node (lf 9298023808193998979228) (lf 8560172030501967134728) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041038983332) (lf 8781541995173441486908) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293515)) (node (node (lf 14966841503) (lf 1080956280149180446) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147913) (lf 8781532961585907662860) (lf 128106595147913) (lf 128106595147913)) (lf 139104127639781) (lf 1008889888743620632)) (node (node (lf 7046766601) (lf 837765199745728558) (lf 7046766601) (lf 7046766601)) (node (lf 122609976631447) (lf 8707745986390446866446) (lf 122609976631447) (lf 122609976631447)) (lf 9298276040562678857908) (lf 131954482987054))) (node (node (node (lf 2617319431) (lf 9297870665461944008728) (lf 2617319431) (lf 2617319431)) (node (lf 16711688377) (lf 7674476113383164837896) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051153) (lf 130857453863016) (lf 53332690051153) (lf 53332690051153)) (lf 3227941)) (node (node (lf 3825410057) (lf 6862972507520915324956) (lf 3825410057) (lf 3825410057)) (node (lf 12819226783) (lf 8707863076682223829000) (lf 12819226783) (lf 12819226783)) (node (lf 1071983720075411622) (lf 8707863109667572662340) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359079)) (node (node (lf 1335331) (lf 131954818400286) (lf 1335331) (lf 1335331)) (node (lf 1794187) (lf 120955675049996) (lf 1794187) (lf 1794187)) (lf 132507192090799) (lf 109964250284060)) (node (node (lf 163834346553378) (lf 123158725492832) (lf 163834346553378) (lf 163834346553378)) (node (lf 8120967193) (lf 8560289127390813863950) (lf 8120967193) (lf 8120967193)) (lf 16980599019) (lf 1008911878976176192))) (node (node (node (lf 1188972293469052934) (lf 8412526029114077249560) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 137451705688218) (lf 84671522357256) (lf 137451705688218) (lf 137451705688218)) (node (lf 59930430972003) (lf 7674737332057157451802) (lf 59930430972003) (lf 59930430972003)) (lf 3522869)) (node (node (lf 6862900449933387776138) (lf 8264979100320919928860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1859779) (lf 103363488743436) (lf 1859779) (lf 1859779)) (node (lf 132506789388457) (lf 127556637229126) (lf 132506789388457) (lf 132506789388457)) (lf 3482023)) (node (node (lf 125906229436579) (lf 9150368779262130241576) (lf 125906229436579) (lf 125906229436579)) (node (lf 22549241934) (lf 120955809267726) (lf 22549241934) (lf 22549241934)) (lf 1085498367919587536) (lf 954870333990141982)) (node (node (lf 7449468943) (lf 9150422825756193669166) (lf 7449468943) (lf 7449468943)) (node (lf 9224371956933029675162) (lf 1261594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180221) (lf 1026937272601968724)))) (node (node (node (node (lf 1335429) (lf 1135032459752079460) (lf 1335429) (lf 1335429)) (node (lf 103366442524836) (lf 8486511182484352008250) (lf 103366442524836) (lf 103366442524836)) (node (lf 1008927827197329564) (lf 120959433146436) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3383707)) (node (node (lf 1216014783430647814) (lf 8486529178191163850776) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106115557138605) (lf 7231862342004387381256) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132933) (lf 8191345250811324891172) (lf 130307766132933) (lf 130307766132933)) (lf 3227973)) (node (node (lf 990895282651873420) (lf 8486529180390187106332) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 118210990497927) (lf 8191093036038052151308) (lf 118210990497927) (lf 118210990497927)) (lf 16040943843) (lf 702645114081869848)) (node (node (lf 11745435815) (lf 9150548923247225389096) (lf 11745435815) (lf 11745435815)) (node (lf 121510330785989) (lf 8781388847497343172622) (lf 121510330785989) (lf 121510330785989)) (lf 7852564533) (lf 102266125246522))) (node (node (node (lf 4630585349) (lf 8412417942723020161048) (lf 4630585349) (lf 4630585349)) (node (lf 8120639541) (lf 9150593983432754987092) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 129756331606096) (lf 140202833862815) (lf 140202833862815)) (lf 3326223)) (node (node (lf 5838675991) (lf 8486258964412544385052) (lf 5838675991) (lf 5838675991)) (node (lf 8523358271) (lf 8117459179931387346952) (lf 8523358271) (lf 8523358271)) (node (lf 13208337187768711561254) (lf 8560181070686570725444) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3244369)) (node (node (lf 15100797085) (lf 8264925058224903012382) (lf 15100797085) (lf 15100797085)) (node (lf 936859236700815496) (lf 8191246158425383026700) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507057823917) (lf 1116976279800709144)) (node (node (lf 101716168319113) (lf 109963243782196) (lf 101716168319113) (lf 101716168319113)) (node (lf 118211594469526) (lf 8191246159524894654478) (lf 118211594469526) (lf 118211594469526)) (lf 16712106216) (lf 1008905281906409524))) (node (node (node (lf 4764852231) (lf 8486258962213521129496) (lf 4764852231) (lf 4764852231)) (node (lf 9150449853405299277976) (lf 8707493781512778776584) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101321437) (lf 7231862351899992031258) (lf 15101321437) (lf 15101321437)) (lf 3162411)) (node (node (lf 101165338640520) (lf 9150368772665060474908) (lf 101165338640520) (lf 101165338640520)) (node (lf 1581121) (lf 130851011411976) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 127556503011396) (lf 66527500754985) (lf 66527500754985)) (lf 3539303)) (node (node (lf 11208532131) (lf 8486511167091189219358) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 8707908114877520871436) (lf 6376005711) (lf 6376005711)) (lf 131407411994799) (lf 1008892087766876188)) (node (node (lf 130304812884109) (lf 1117009267364134996) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241869851) (lf 8781695092272004923406) (lf 6241869851) (lf 6241869851)) (lf 17114816731) (lf 117661167083606))) (node (node (node (lf 13490266249) (lf 7896044216647034552344) (lf 13490266249) (lf 13490266249)) (node (lf 68723839311931) (lf 108860778528776) (lf 68723839311931) (lf 68723839311931)) (node (lf 64328745951333) (lf 127553684439066) (lf 64328745951333) (lf 64328745951333)) (lf 3473719)) (node (node (lf 8043618172539877081226) (lf 1080969474154692636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1459221259480481796) (lf 120955675049996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803241) (lf 122059750096976) (lf 136905372803241) (lf 136905372803241)) (lf 3252619)) (node (node (lf 125906229469349) (lf 1080962877890134056) (lf 125906229469349) (lf 125906229469349)) (node (lf 15101206729) (lf 130851414065166) (lf 15101206729) (lf 15101206729)) (lf 958563) (lf 1026907585788018718)) (node (node (lf 131404458745999) (lf 9298194936729743179822) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725987057749) (lf 114360215797796) (lf 68725987057749) (lf 68725987057749)) (lf 1139548161054703804) (lf 1117009268907638868))))) (node (node (node (node (node (lf 286725) (lf 1026943869671735392) (lf 286725) (lf 286725)) (node (lf 4362461225) (lf 9150422829054728552500) (lf 4362461225) (lf 4362461225)) (node (lf 12839366271999406669852) (lf 130852890460196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1720444884832075838)) (node (node (lf 1155085) (lf 9297996766251510611992) (lf 1155085) (lf 1155085)) (node (lf 68723839311925) (lf 129751499767816) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918501) (lf 8781532974780047196196) (lf 64328745918501) (lf 64328745918501)) (lf 3506491)) (node (node (lf 51131384569869) (lf 1135017067730141212) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276696404162) (lf 1146892) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9150666052578913616040) (lf 8781650099156684619868) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539321)) (node (node (lf 125906229436549) (lf 1080969474959999016) (lf 125906229436549) (lf 125906229436549)) (node (lf 6107603027) (lf 7674539167076483022862) (lf 6107603027) (lf 6107603027)) (lf 2007251) (lf 94569275416616))) (node (node (node (lf 1597575) (lf 1135043454868357240) (lf 1597575) (lf 1597575)) (node (lf 1564857) (lf 9298167925027583557696) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 1605700) (lf 69825498701911) (lf 69825498701911)) (lf 3326217)) (node (node (lf 1171593) (lf 6641539521041959993372) (lf 1171593) (lf 1171593)) (node (lf 139100905971869) (lf 8707601867903835865096) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079493) (lf 122056797306916) (lf 134706081079493) (lf 134706081079493)) (lf 3211591)) (node (node (lf 10671579287) (lf 9150620974244193681436) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 7305757406889440149516) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1639378441399517284) (lf 810731505138958360)) (node (node (lf 15503581351) (lf 9298167911833444024360) (lf 15503581351) (lf 15503581351)) (node (lf 134154714497220) (lf 8560136005003482988558) (lf 134154714497220) (lf 134154714497220)) (lf 16712114357) (lf 16107536523))) (node (node (node (lf 13221568645) (lf 6198817661073102192664) (lf 13221568645) (lf 13221568645)) (node (lf 8120639529) (lf 1117024664285020260) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479638) (lf 129757136912476) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3375389)) (node (node (lf 14429642899) (lf 837764099160358940) (lf 14429642899) (lf 14429642899)) (node (lf 8523341855) (lf 8560226073697495678984) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777063) (lf 8707800059272789360708) (lf 131407277777063) (lf 131407277777063)) (lf 3342685)) (node (node (lf 15100780697) (lf 9150395795362336374814) (lf 15100780697) (lf 15100780697)) (node (lf 745551) (lf 8117504218126684389388) (lf 745551) (lf 745551)) (lf 1135039063399415980) (lf 783712106397941788)) (node (node (lf 1044928033423917192) (lf 1008908582655885370) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839167513) (lf 8117504219226196017166) (lf 5839167513) (lf 5839167513)) (lf 2056315) (lf 864793392365174842))) (node (node (node (lf 11208351879) (lf 131952939302936) (lf 11208351879) (lf 11208351879)) (node (lf 11585104751533025091610) (lf 7231763262812585050120) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15504023779) (lf 7305793443383040573466) (lf 15504023779) (lf 15504023779)) (lf 3211569)) (node (node (lf 10404369013426366930962) (lf 8264952078723155656732) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115624304824) (lf 7674485122781442850828) (lf 106115624304824) (lf 106115624304824)) (node (lf 136904835916005) (lf 114362497499206) (lf 136904835916005) (lf 136904835916005)) (lf 3260781)) (node (node (lf 10773132748219717271556) (lf 837764099965665320) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302181903) (lf 130851279847436) (lf 5302181903) (lf 5302181903)) (lf 1144046262788374702) (lf 1035935127148740636)) (node (node (lf 1433647) (lf 136355549380728) (lf 1433647) (lf 1433647)) (node (lf 16846135515) (lf 107762474844186) (lf 16846135515) (lf 16846135515)) (lf 68727732019293) (lf 126457260105830)))) (node (node (node (node (lf 548871) (lf 1117015862219309152) (lf 548871) (lf 548871)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 139103053766869) (lf 114361826410556) (lf 139103053766869) (lf 139103053766869)) (lf 140203773386943)) (node (node (lf 147336437276676) (lf 7896161310237346398232) (lf 147336437276676) (lf 147336437276676)) (node (lf 106115557187741) (lf 6936669400828223897608) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307766132963) (lf 8191246171619522560036) (lf 130307766132963) (lf 130307766132963)) (lf 3408193)) (node (node (lf 12684861595) (lf 8486466129995403804700) (lf 12684861595) (lf 12684861595)) (node (lf 1026937276495052932) (lf 8191048000041778364428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893035) (lf 129757136912476) (lf 893035) (lf 893035)) (lf 3391869)) (node (node (lf 8412526037914533249156) (lf 131954818482216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134419) (lf 7231862345302922264590) (lf 14430134419) (lf 14430134419)) (lf 137455329886418) (lf 1008898684836642856))) (node (node (node (lf 1335443) (lf 6420169582758764707864) (lf 1335443) (lf 1335443)) (node (lf 1564823) (lf 1117015866312949856) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 127556637229126) (lf 69825364418591) (lf 69825364418591)) (lf 3260685)) (node (node (lf 1712265) (lf 8412426952121298173980) (lf 1712265) (lf 1712265)) (node (lf 9298023808194401697948) (lf 7674728314962298044424) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003074085041039229124) (lf 8560172059089269456956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162443)) (node (node (lf 10671546511) (lf 9298275991627431346204) (lf 10671546511) (lf 10671546511)) (node (lf 110514274869385) (lf 8117450174931155845132) (lf 110514274869385) (lf 110514274869385)) (lf 200119438647396) (lf 109964250251288)) (node (node (lf 2751766537) (lf 9150620980841263448104) (lf 2751766537) (lf 2751766537)) (node (lf 6376054867) (lf 8117450176030667472910) (lf 6376054867) (lf 6376054867)) (lf 16443547861) (lf 1008901983371526190))) (node (node (node (lf 1105927) (lf 8264852997332330070040) (lf 1105927) (lf 1105927)) (node (lf 12416622745) (lf 5239505895649074839560) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 129757271130206) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3440927)) (node (node (lf 7895918115861830975622) (lf 131952939335708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325103) (lf 8560280116893024223240) (lf 12819325103) (lf 12819325103)) (node (lf 1071984270166999238) (lf 8781641078763290329156) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3514795)) (node (node (lf 1843353) (lf 8412553054010376405022) (lf 1843353) (lf 1843353)) (node (lf 1794243) (lf 8560280119092047478796) (lf 1794243) (lf 1794243)) (lf 13503516619794991923246) (lf 837755301926486044)) (node (node (lf 163831125229602) (lf 1135012670757371968) (lf 163831125229602) (lf 163831125229602)) (node (lf 8120967253) (lf 8560280120191559106574) (lf 8120967253) (lf 8120967253)) (lf 8523833435) (lf 1116994971498381370))) (node (node (node (lf 1122313) (lf 9297942723055982067736) (lf 1122313) (lf 1122313)) (node (lf 137451705696443) (lf 8559928836122088685576) (lf 137451705696443) (lf 137451705696443)) (node (lf 15772442787) (lf 8560172040397571784730) (lf 15772442787) (lf 15772442787)) (lf 3391797)) (node (node (lf 120409073885339) (lf 9297969746852769595420) (lf 120409073885339) (lf 120409073885339)) (node (lf 1614019) (lf 78074720927756) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 8560289158177139441734) (lf 128108608430249) (lf 128108608430249)) (lf 3285391)) (node (node (lf 125905424130211) (lf 6641611585233067819048) (lf 125905424130211) (lf 125905424130211)) (node (lf 1712209) (lf 107761669537806) (lf 1712209) (lf 1712209)) (lf 132507192107217) (lf 1134992877333479452)) (node (node (lf 909359) (lf 8264979110216524578862) (lf 909359) (lf 909359)) (node (lf 14967070875) (lf 122056126218266) (lf 14967070875) (lf 14967070875)) (lf 14020088513050675216444) (lf 963886881576763476)))) (node (node (node (node (lf 1106053) (lf 131956697292900) (lf 1106053) (lf 1106053)) (node (lf 103916265447589) (lf 1117002671233892410) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890928797) (lf 1540156) (lf 123709890928797) (lf 123709890928797)) (lf 3252619)) (node (node (lf 1171471) (lf 8265105198911463276568) (lf 1171471) (lf 1171471)) (node (lf 139100906021045) (lf 8707556831907562078216) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 8191291207615796346916) (lf 130307497681061) (lf 130307497681061)) (lf 3547567)) (node (node (lf 14832345229) (lf 1080987066340999196) (lf 14832345229) (lf 14832345229)) (node (lf 12027736546106338197510) (lf 7305649320498383061004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 8781713156148537688168) (lf 16040960235) (lf 16040960235)) (lf 3383707)) (node (node (lf 3154452519) (lf 1080980470076440616) (lf 3154452519) (lf 3154452519)) (node (lf 5704933445) (lf 8191093037137563779086) (lf 5704933445) (lf 5704933445)) (lf 8389566565) (lf 1116985075893731368))) (node (node (node (lf 1089541) (lf 900805697581842456) (lf 1089541) (lf 1089541)) (node (lf 4362543157) (lf 139654084493438) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 120960238452816) (lf 140202833862875) (lf 140202833862875)) (lf 3211535)) (node (node (lf 115459056910483) (lf 6862945485923151052828) (lf 115459056910483) (lf 115459056910483)) (node (lf 4362592315) (lf 8707745983091911983112) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 7674737355146901635140) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 105014032031887) (lf 9150341752166807830558) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035269) (lf 107761535320076) (lf 128107132035269) (lf 128107132035269)) (lf 130307900350637) (lf 1008913529116033048)) (node (node (lf 89464347826474012186542088) (lf 1008901985586118702) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 122609976533143) (lf 8781532962685419290638) (lf 122609976533143) (lf 122609976533143)) (lf 2039929) (lf 1135002772938129454))) (node (node (node (lf 4764803079) (lf 6641584554839210524696) (lf 4764803079) (lf 4764803079)) (node (lf 12416524441) (lf 8117197971152999383048) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 1900648) (lf 6510338129) (lf 6510338129)) (lf 3309861)) (node (node (lf 1261038683667218440) (lf 7895990175650529263644) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17114325167) (lf 122054918258696) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8781650085962545086532) (lf 1908841) (lf 1908841)) (lf 3408231)) (node (node (lf 303139) (lf 8265096195010743402526) (lf 303139) (lf 303139)) (node (lf 1925259) (lf 8560289126291302236172) (lf 1925259) (lf 1925259)) (lf 140203907735783) (lf 954848892238331932)) (node (node (lf 103915460010125) (lf 16107765932) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 8781650056275731136526) (lf 1794139) (lf 1794139)) (lf 16980599003) (lf 1026926277485690944))) (node (node (node (lf 1188972293469052932) (lf 8486313005409049673752) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1548349) (lf 90169080578056) (lf 1548349) (lf 1548349)) (node (lf 57731139264549) (lf 8560181047596826542106) (lf 57731139264549) (lf 57731139264549)) (lf 3359031)) (node (node (lf 8043492070650799079562) (lf 9297996768450533867548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 129755660517446) (lf 136904835899593) (lf 136904835899593)) (lf 3391859)) (node (node (lf 99517413531813) (lf 6862999535715749363752) (lf 99517413531813) (lf 99517413531813)) (node (lf 184724396580942) (lf 122055320911886) (lf 184724396580942) (lf 184724396580942)) (lf 132507124990160) (lf 963857191004717086)) (node (node (lf 3154436111) (lf 8486511175887282241582) (lf 3154436111) (lf 3154436111)) (node (lf 1810525) (lf 103365099356196) (lf 1810525) (lf 1810525)) (lf 139104664527069) (lf 131955623551060)))) (node (node (node (node (lf 1597573) (lf 1144039659006836836) (lf 1597573) (lf 1597573)) (node (lf 134153036562613) (lf 9298167921729048674362) (lf 134153036562613) (lf 134153036562613)) (node (lf 1135030266232520860) (lf 122058944790596) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178761)) (node (node (lf 1216014783430770703) (lf 9298185917435860516888) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 139101174472885) (lf 7305649318299359805448) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132901) (lf 8707854084876131860516) (lf 130307766132901) (lf 130307766132901)) (lf 3260741)) (node (node (lf 1302559) (lf 1080989265364287516) (lf 1302559) (lf 1302559)) (node (lf 127007083520135) (lf 8707601870102859120652) (lf 127007083520135) (lf 127007083520135)) (lf 16846282987) (lf 878287699444989976)) (node (node (lf 15503532199) (lf 8412724196293774934056) (lf 15503532199) (lf 15503532199)) (node (lf 134705007206597) (lf 90169483231246) (lf 134705007206597) (lf 134705007206597)) (lf 7852433461) (lf 105564660129856))) (node (node (node (lf 2483134469) (lf 8486204919017992585240) (lf 2483134469) (lf 2483134469)) (node (lf 4362543145) (lf 9150593984532266614870) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612375) (lf 130855843250256) (lf 140202699612375) (lf 140202699612375)) (lf 3375385)) (node (node (lf 2080563219) (lf 1080956280014962716) (lf 2080563219) (lf 2080563219)) (node (lf 4228341807) (lf 8191246156226359771144) (lf 4228341807) (lf 4228341807)) (node (lf 13208364209366475784230) (lf 8707755023276515573828) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3293521)) (node (node (lf 1302681) (lf 6862999530218191224862) (lf 1302681) (lf 1302681)) (node (lf 8560226109437932765320) (lf 8560181039900245147660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091565) (lf 1134990678310223896)) (node (node (lf 128105521160357) (lf 1008905284121002036) (lf 128105521160357) (lf 128105521160357)) (node (lf 122060220711062) (lf 8560181040999756775438) (lf 122060220711062) (lf 122060220711062)) (lf 136905574121656) (lf 1008913530995081268))) (node (node (node (lf 10134560903) (lf 1080956279746527256) (lf 10134560903) (lf 10134560903)) (node (lf 1531963) (lf 76974940848136) (lf 1531963) (lf 1531963)) (node (lf 15101321425) (lf 7305649328194964455450) (lf 15101321425) (lf 15101321425)) (lf 3195179)) (node (node (lf 32437673631771) (lf 6862999529118679597084) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592317) (lf 78074720927756) (lf 4362592317) (lf 4362592317)) (node (lf 66527500738601) (lf 130855037943876) (lf 66527500738601) (lf 66527500738601)) (lf 3309929)) (node (node (lf 15235063971) (lf 9298167906335885885470) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 8781695091172493295628) (lf 7449747535) (lf 7449747535)) (lf 140203773485231) (lf 1008913529384468508)) (node (node (lf 103365704188044) (lf 1026943871886327904) (lf 103365704188044) (lf 103365704188044)) (node (lf 6376087635) (lf 127552879132686) (lf 6376087635) (lf 6376087635)) (lf 17114816699) (lf 117661167542358))) (node (node (node (lf 7379454317793297612932) (lf 8264979098121896673304) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33539064504349) (lf 114358336749576) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971973) (lf 7305757420083579682852) (lf 59930430971973) (lf 59930430971973)) (lf 3506487)) (node (node (lf 1286173) (lf 9150449837458353291292) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 122055186694156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789159081) (lf 127557308317776) (lf 132506789159081) (lf 132506789159081)) (lf 3408249)) (node (node (lf 125905424130181) (lf 9150395800859894513704) (lf 125905424130181) (lf 125905424130181)) (node (lf 16174948553) (lf 1163278) (lf 16174948553) (lf 16174948553)) (lf 1007715) (lf 1116979578335592478)) (node (node (lf 104465350049934) (lf 900822192135553076) (lf 104465350049934) (lf 104465350049934)) (node (lf 53332555767837) (lf 120957285662756) (lf 53332555767837) (lf 53332555767837)) (lf 1139548161054572732) (lf 1135023663659057236))))) (node (node (node (node (node (lf 548869) (lf 1035951072684589152) (lf 548869) (lf 548869)) (node (lf 20401471528) (lf 9297996781644673400884) (lf 20401471528) (lf 20401471528)) (node (lf 12839492374438441861148) (lf 1343524) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1720444884831944766)) (node (node (lf 147336437276676) (lf 963880281621315608) (lf 147336437276676) (lf 147336437276676)) (node (lf 68723839311901) (lf 130851011411976) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930162274341) (lf 107763145932836) (lf 59930162274341) (lf 59930162274341)) (lf 3522875)) (node (node (lf 1279072875734867994) (lf 1080980469271134236) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 954873085387358340) (lf 6051225687487578062860) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 122060555403356) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 954873083440300072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430150867) (lf 8707556835206096961550) (lf 14430150867) (lf 14430150867)) (lf 2056419) (lf 109962438205480))) (node (node (node (lf 1204363) (lf 5829873772398985314328) (lf 1204363) (lf 1204363)) (node (lf 1515687) (lf 131955624050772) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 114362497499206) (lf 53332690001951) (lf 53332690001951)) (lf 3178765)) (node (node (lf 1712271) (lf 6862900449926877265948) (lf 1712271) (lf 1712271)) (node (lf 139100905906333) (lf 8781388844198808289288) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079461) (lf 8781713118765142343716) (lf 134706081079461) (lf 134706081079461)) (lf 3227975)) (node (node (lf 10671579279) (lf 9298194926834138529820) (lf 10671579279) (lf 10671579279)) (node (lf 1035945575395639430) (lf 8117414146134136815628) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 200118431989860) (lf 837753102903230488)) (node (node (lf 8486285992611741450374) (lf 9371954888128416448552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269653364932) (lf 8781496933888400261134) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549861) (lf 138550008963196))) (node (node (node (lf 11074117765) (lf 6420178589958019465240) (lf 11074117765) (lf 11074117765)) (node (lf 8120639513) (lf 9298276031209849946212) (lf 8120639513) (lf 8120639513)) (node (lf 1008928926708973726) (lf 130856648556636) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391773)) (node (node (lf 10671546503) (lf 864785696924631068) (lf 10671546503) (lf 10671546503)) (node (lf 12953575611) (lf 8707800026287440527368) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 114362363281476) (lf 128108608413863) (lf 128108608413863)) (lf 3162463)) (node (node (lf 1581213) (lf 9297969747952281223198) (lf 1581213) (lf 1581213)) (node (lf 876623) (lf 8560226075896518934540) (lf 876623) (lf 876623)) (lf 1135037413930598572) (lf 878297595318222876)) (node (node (lf 1044936279962468488) (lf 1135009372222488634) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8120967255) (lf 8191291195521168441358) (lf 8120967255) (lf 8120967255)) (lf 8523849851) (lf 1008908580441292858))) (node (node (node (lf 13355835527) (lf 1116987275789402136) (lf 13355835527) (lf 13355835527)) (node (lf 138001528627387) (lf 7674485120582419595272) (lf 138001528627387) (lf 138001528627387)) (node (lf 15369789603) (lf 7674728324857902694426) (lf 15369789603) (lf 15369789603)) (lf 3309873)) (node (node (lf 10404369013426501148690) (lf 8486313007608072929308) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1597507) (lf 8117206980551277395980) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 8560280150977884684358) (lf 128108608659657) (lf 128108608659657)) (lf 3309933)) (node (node (lf 10773348921001831055364) (lf 109962706878504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449862223) (lf 84671925010446) (lf 7449862223) (lf 7449862223)) (lf 1144046262788341934) (lf 131951865454620)) (node (node (lf 385063) (lf 6862999539014284247086) (lf 385063) (lf 385063)) (node (lf 14832853147) (lf 108861986488346) (lf 14832853147) (lf 14832853147)) (lf 68727329366109) (lf 16107765899)))) (node (node (node (node (lf 286739) (lf 1135030260728823904) (lf 286739) (lf 286739)) (node (lf 11363716799950966136868) (lf 9298276004821570879540) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 121510733455517) (lf 120958896275516) (lf 121510733455517) (lf 121510733455517)) (lf 140204511707326)) (node (node (lf 11610988677) (lf 8265096191712208519192) (lf 11610988677) (lf 11610988677)) (node (lf 139101174472891) (lf 7305604282303086018568) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108474425541) (lf 8707755005684329529380) (lf 128108474425541) (lf 128108474425541)) (lf 3440961)) (node (node (lf 14832345243) (lf 1080981568782778396) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 8559982881516640485388) (lf 1630279) (lf 1630279)) (node (lf 7449960547) (lf 8707908159957497610334) (lf 7449960547) (lf 7449960547)) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 1135017068535447592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698569875) (lf 7305649321597894688782) (lf 14698569875) (lf 14698569875)) (lf 2007157) (lf 1008913530189774888))) (node (node (node (lf 1597587) (lf 6641530511643681980440) (lf 1597587) (lf 1597587)) (node (lf 1368215) (lf 131956697792612) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 129755660517446) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3293453)) (node (node (lf 114358739894408) (lf 9150296715071022415900) (lf 114358739894408) (lf 114358739894408)) (node (lf 9298023808194401632412) (lf 8117450172732132589576) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8707908163813707907236) (lf 8781532987974186729532) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195211)) (node (node (lf 14966579351) (lf 6862945487022662680606) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035271) (lf 8191237151226128269324) (lf 128107132035271) (lf 128107132035271)) (lf 139104396091627) (lf 954846693215076376)) (node (node (lf 7046766629) (lf 1117024660258488360) (lf 7046766629) (lf 7046766629)) (node (lf 6376054855) (lf 8191237152325639897102) (lf 6376054855) (lf 6376054855)) (lf 16443547829) (lf 1008913530592428078))) (node (node (node (lf 1006706695) (lf 8486213926217247342616) (lf 1006706695) (lf 1006706695)) (node (lf 16711622837) (lf 76974940848136) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1818718) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 1253401) (lf 1116987276057837596) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 120955406614536) (lf 12819325087) (lf 12819325087)) (node (lf 1071984270166999206) (lf 120959433146436) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3391845)) (node (node (lf 1843393) (lf 8486340030305348829214) (lf 1843393) (lf 1843393)) (node (lf 1925315) (lf 8707854071681992327180) (lf 1925315) (lf 1925315)) (lf 13503584176538449985582) (lf 864776899690758172)) (node (node (lf 163834346455074) (lf 116561655726164) (lf 163834346455074) (lf 163834346455074)) (node (lf 6510256153) (lf 8781641049076476379150) (lf 6510256153) (lf 6510256153)) (lf 8255135803) (lf 1116999922454822970))) (node (node (node (lf 1188963496369373188) (lf 6862999526919656341528) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1126004373065261210) (lf 8707502788712033533960) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8634112179769926238370) (lf 8781532969282489057306) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424565)) (node (node (lf 120409073901723) (lf 7084387479601361141788) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630403) (lf 84671790792716) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 8707863110767084290118) (lf 136905372803301) (lf 136905372803301)) (lf 3309935)) (node (node (lf 99517413499043) (lf 6862972514117985091624) (lf 99517413499043) (lf 99517413499043)) (node (lf 184724396580942) (lf 108861181181966) (lf 184724396580942) (lf 184724396580942)) (lf 132507192074449) (lf 783713205909569566)) (node (node (lf 3154436111) (lf 8412553062806469427246) (lf 3154436111) (lf 3154436111)) (node (lf 14698569883) (lf 127553684439066) (lf 14698569883) (lf 14698569883)) (lf 114852565098911132447113276) (lf 1008922874092453972)))) (node (node (node (node (lf 1138821) (lf 131956697751652) (lf 1138821) (lf 1138821)) (node (lf 134702591025317) (lf 8486457139288823463994) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103053717661) (lf 108864805060676) (lf 139103053717661) (lf 139103053717661)) (lf 3318163)) (node (node (lf 1215997190170861574) (lf 9150548914451132366872) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 139100906021037) (lf 84671522357256) (lf 139100906021037) (lf 139100906021037)) (node (lf 125909316706469) (lf 8707800041680603316260) (lf 125909316706469) (lf 125909316706469)) (lf 3178821)) (node (node (lf 14832607389) (lf 9150593952646429409308) (lf 14832607389) (lf 14832607389)) (node (lf 12027736550504384708614) (lf 7674584201973245181964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15906726115) (lf 3408255)) (node (node (lf 6912548903) (lf 9150539916047970631720) (lf 6912548903) (lf 6912548903)) (node (lf 6241820741) (lf 8560027918612425900046) (lf 6241820741) (lf 6241820741)) (lf 8389566517) (lf 95669055479854))) (node (node (node (lf 872488965) (lf 7895909108658213191704) (lf 872488965) (lf 872488965)) (node (lf 3825639465) (lf 8265105231896812109908) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 122059750096976) (lf 123710025195679) (lf 123710025195679)) (lf 3244303)) (node (node (lf 1237015) (lf 8264898035527627112476) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 107761266884616) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 8117459212916736180292) (lf 61029942616135) (lf 61029942616135)) (lf 3178833)) (node (node (lf 122608365592719) (lf 9297915704756752678942) (lf 122608365592719) (lf 122608365592719)) (node (lf 128106595131529) (lf 7674737324360576057356) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639725) (lf 1026904287253135384)) (node (node (lf 92919941079177) (lf 837768498280611892) (lf 92919941079177) (lf 92919941079177)) (node (lf 122060220809414) (lf 107761669537806) (lf 122060220809414) (lf 122060220809414)) (lf 1693419988130267192) (lf 1135014320159031342))) (node (node (node (lf 1543626759) (lf 6862945483724127797272) (lf 1543626759) (lf 1543626759)) (node (lf 16711622825) (lf 8190984947447971807240) (lf 16711622825) (lf 16711622825)) (node (lf 6510321745) (lf 1933420) (lf 6510321745) (lf 6510321745)) (lf 3326245)) (node (node (lf 10268893321) (lf 8264925057125391384604) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 127552476479496) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 122058944790596) (lf 66527500755045) (lf 66527500755045)) (lf 3424615)) (node (node (lf 319523) (lf 8265105202209998159902) (lf 319523) (lf 319523)) (node (lf 128657491771530) (lf 8781650055176219508748) (lf 128657491771530) (lf 128657491771530)) (lf 132507192058031) (lf 954870333855924252)) (node (node (lf 130304812884133) (lf 136352865026168) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376104027) (lf 122055320911886) (lf 6376104027) (lf 6376104027)) (lf 16980598971) (lf 131954281373760))) (node (node (node (lf 11342651529) (lf 9297969744653746339864) (lf 11342651529) (lf 11342651529)) (node (lf 35738222026805) (lf 103363220307976) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162520133) (lf 8707800036183045177370) (lf 59930162520133) (lf 59930162520133)) (lf 3408183)) (node (node (lf 8043618172539944263818) (lf 7896071240443822080028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1459221260487139394) (lf 108861046964236) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108474212521) (lf 130855172161606) (lf 128108474212521) (lf 128108474212521)) (lf 3473779)) (node (node (lf 95119098552453) (lf 8264952085320225423400) (lf 95119098552453) (lf 95119098552453)) (node (lf 184724396580942) (lf 127552879132686) (lf 184724396580942) (lf 184724396580942)) (lf 132507124957392) (lf 1008893187278503966)) (node (node (lf 7449468943) (lf 8486529190285791756334) (lf 7449468943) (lf 7449468943)) (node (lf 68725718605909) (lf 107763145932836) (lf 68725718605909) (lf 68725718605909)) (lf 139104664527037) (lf 131955624009812)))) (node (node (node (node (lf 1138823) (lf 131956831969382) (lf 1138823) (lf 1138823)) (node (lf 134152768102564) (lf 9150611983537613340730) (lf 134152768102564) (lf 134152768102564)) (node (lf 1135028616763703452) (lf 127556503011396) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3211529)) (node (node (lf 11745353871) (lf 9150620972045170425880) (lf 11745353871) (lf 11745353871)) (node (lf 106115557073053) (lf 7674584199774221926408) (lf 106115557073053) (lf 106115557073053)) (node (lf 134705812644037) (lf 8781641061171104284708) (lf 134705812644037) (lf 134705812644037)) (lf 3293509)) (node (node (lf 52228882915343) (lf 9150611967044938924060) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023044231) (lf 8781388846397831544844) (lf 127008023044231) (lf 127008023044231)) (lf 1126030764565946594) (lf 711652313336627224)) (node (node (lf 11745419427) (lf 8486511172588747358248) (lf 11745419427) (lf 11745419427)) (node (lf 1098999269653364932) (lf 7231970431693979353102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980582645) (lf 13423370412))) (node (node (node (lf 4630618117) (lf 1080949682676662296) (lf 4630618117) (lf 4630618117)) (node (lf 4362543129) (lf 9150621011627589025888) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 1704016) (lf 122610245099679) (lf 122610245099679)) (lf 3408153)) (node (node (lf 5838725143) (lf 9150341751067296202780) (lf 5838725143) (lf 5838725143)) (node (lf 4228341791) (lf 108860778528776) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 8781541999571487998020) (lf 131407277777123) (lf 131407277777123)) (lf 3342673)) (node (node (lf 1581215) (lf 7896017198347805163550) (lf 1581215) (lf 1581215)) (node (lf 1044945627757707400) (lf 8707754992490189996044) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590573) (lf 711654512359882780)) (node (node (lf 128104447385737) (lf 1135006073687605300) (lf 128104447385737) (lf 128104447385737)) (node (lf 999917328870719638) (lf 8707754993589701623822) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712106168) (lf 1026919680415924276))) (node (node (node (lf 11208302727) (lf 9150341748868272947224) (lf 11208302727) (lf 11208302727)) (node (lf 4094124059) (lf 78074452492296) (lf 4094124059) (lf 4094124059)) (node (lf 15101305041) (lf 7674584209669826576410) (lf 15101305041) (lf 15101305041)) (lf 3309867)) (node (node (lf 50031738724379) (lf 7084360458003596869660) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047702584) (lf 6051171644292049518604) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621353597059760168) (lf 8117504250012521594950) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3178861)) (node (node (lf 124255955353763) (lf 9150620975343705309214) (lf 124255955353763) (lf 124255955353763)) (node (lf 5436465167) (lf 127552744914956) (lf 5436465167) (lf 5436465167)) (lf 140203773452463) (lf 1026906486276390940)) (node (node (lf 129754989961380) (lf 131956429127776) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376087579) (lf 129751902421006) (lf 6376087579) (lf 6376087579)) (lf 16846119099) (lf 123158725222496))) (node (node (node (lf 1155211) (lf 8412553050711841521688) (lf 1155211) (lf 1155211)) (node (lf 68723570860085) (lf 120955406614536) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971941) (lf 7305793448880598712356) (lf 59930430971941) (lf 59930430971941)) (lf 3522871)) (node (node (lf 33537051025421) (lf 9298023790048298139676) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377215173) (lf 127552744914956) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835670185) (lf 129756331606096) (lf 136904835670185) (lf 136904835670185)) (lf 3424633)) (node (node (lf 99517413499013) (lf 8264979106917989695528) (lf 99517413499013) (lf 99517413499013)) (node (lf 16175079633) (lf 6051225688587089690638) (lf 16175079633) (lf 16175079633)) (lf 1666398940121808978) (lf 1116999920575774750)) (node (node (lf 130854635823270) (lf 7822257255745224917044) (lf 130854635823270) (lf 130854635823270)) (node (lf 68725987057693) (lf 122056797306916) (lf 68725987057693) (lf 68725987057693)) (lf 1139548160517701820) (lf 1008923973604081750))))))
set_option maxRecDepth 524288 in
private def p23546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123c24f858c9bcf0bb41a0830880bf0f8422d8de680bb017402f82309cab14242a74e5387c2116c22346e38dc6149a69ac3c500dd189634486248c6318c434486bf06e506f602a80e28323088c2bf8d350ced06260de82308037064400d81889ca30e241f94e4f87c6163230ac03f0c2919fe11186950cfd190e3848642860f0bb41834e4d8c3e18a6384862882f305e40e24e4b85e20d5a724c2ed00960c2271ac0371c69391e1f0841a9c8b30cc722836516f939160538e3a9c87176c3084e418bd214a26adc037036602246ad820a810f00dc0434e3f859e09ba71ec5870a3a13442b446d78e021b5a71dcc3306b230fa334c6890cd138e61c3858c9c6f11c42714e35836634ea37ac6f50afd38ce12f8c789c63008c0c5464f8d9a193a47bc3cb11ed38be01f847d0c2938b601283569c571014714c6c10d711b8637087090d71389e01f86219bfe022203ac6fb0c4201ce03a800100e5389602680709c430bb471084189c470e741cd8e169c430e741cd8e189c3f15bc1c04e1d888a03241dd4e1b833607fa6eac3e11ba938661ab8e178a3a146c2c64e15836601c2709c2290775384630684489c1f16a42c64e0d8bae09b2705c2f30b19381e1a38e069c131a24318465b8cb61c1c33146c18e121b02703c25f03a138161f084489c07116c08a83e10892106c20e860b0bf716a42fd4e0185da012425183089bff18c434486bf06f137f601b80889be70de410588978cce1af2320c3471be5137e26f82fa810f021c31386290e0e1c24320861f01c2002403845b98b721632071c03700e102f607180e5017a225c0914dfb80c20cb41924df9835e357a6fbc16103c137d638982de9be7022468f85289be3115c5a54de9806e37a26f7c4c31bdb0cac1924deb8bc614a26f4c1b31ab9199e36586669bcf04c42234cfb99f6341e22a84571a0d33ee67c845119f5347668e83249bcb065c0bb46e78d961b9a6f1c04b061537861a884469bbf15441ab4ddd818a0ee26bdc2d11af5376e14b85d70bf53766126821c9baf020c34046338c661c1c30e4dd588b610726e9c0890c521c2430f806e8d6b1ad41a54dd18d321ae26e7c03f1b9b02241b88dcb8c621a2435f4681859e09aa322c6810e2a19140834dc98df618826e3c25309f2170a6e2c7090dc11df611781fc8e3f1c7c1e9877c9b87037413247138d161c5438946998e121a626ddc2e9007e36ec0434dc189fe22426dfc387077536f617480891b770be46dcc6310d121a826dbc6a70df618da6dac6c70e0e1ada349c6930d2a1c426d9c07f01020df403d80ae8cdf1c043374db1833607f411281c29b5f0b4c0fe4dad82022f9231fc63f042136ae246858c9b3f0afc06e82470172367a12bc2570b3e13ec2de4da98b1217f26d3c2d50ac5303e2d38c0e9b4b09446d1c2cb05c9367e09088978446225c3264c13820a304a339c2d11b3d186630c8672853b0a741248da18b5608726cfc0830bba09ca6cec07f03c601fc01480170a7606340ee4d9b87fa03745f546ff8e021bfa6c9c0811b2536662d385fc9b2f13c46cac37d0af1364e2ac82009b23020c6c24d8f84920872607c5390bf52f8e5f18101181d36362d585fc9b1716ac6c4c5d10bf9361e30c86929b0b0b1c13546d98de61b626c1c5a11afe089c2de4d818b4a093c2de463f8cda18fa6bfc46509a135f6346866d8e1e19b26bdc5dd0c2119d669782128c37186c33a82228da71c543694d798b3e16f26bbc5af043d35d606682309ae717742c642a380fe00a400b818d03160a8c0f14867822e17ea101c50d0a510806100822b0405218643383cd10c135c606080da834f056c0d34d6f870e0e92300c3e701e917fe30085810bfd35b62eb82708f2b03043c6c38707711e2e3c68795079a1e2a696c2231a5a1a2a6b5c1a108d6133a259c5810b120e8a257c4af0b0612ca36ec39716e512b62d684ac84ab09540e344df8d3e137c30bc6170db91b8e371869b8df61a6a4cdc251038e265e11582e49323094c2e1489980920c2244bc7010cf10c9617783249123095c2e143a98aa20d5c1c5843d0bb60ee4116861087430e842c283a88393030c68e41c5838a089c0e4488f911e224444b83c11131096612c85c28b8309642e04895912a266c4d183c1132d225644a89990786264a44ac3c7079a2642447c88d112a0f0c447488d878e0f344464d6988ba112a6b3c1a51acb119426747e58b4216ea3c3c78709b61f926b1c0c908860b5c6b0c3b90b1218426afc03d1abb02241038d5b8c521c243324d598e0e196a6abc2e908fa00ec17d4615811218ac30a869b05f518b631686c38dda1b0a6aac2e9090e010417d4d53807206c4038465f8c2e197a6a8c0310052353e28a83569a9b1a7c32ac6cb0ca9352e1f4858c9a9315b428a85428cbb1c2432e4d4780b635160f9809a9a87026c690cd210cb935061f683568ca700f432980889a7f010469ec1ad1a7701540384d398a2607b40e74d378b3e16fa69ac70f0de91a8e38386a29a671944384861e9a6314342934d2f844619ac696c7150ce934ae02d809a9a53026c1a381ce9a4f1c1c3194d2581ae08c2691c7070c81348638486349a3f1b9c365862e8ca7059c31586fb0ca534760ce82309a3705b40be80329493292426c89ae9a3306742674d1781820ee20bbc463097105a60b481770065) (q (ReplayFast.packedGroup 6 0x3dfe2e886109efb15c41c04f7b87c20d5a6f3c04b1bcd3de601e80889eef0d741b94f759eae1bca76ec3911db93dce33e86df0a513dc66f0844505ae183a7b7c1570332073a77cc5151df20d5a77acef501e93db61a885429ed7043c1f3841a9d0b3a1430e40df8cba18a428686af0116022406f800503a51b0e36184029dbb15242a185d31db93da624d8e929ecf1ae41b84f658a32145c1ce8f63873616327b0c63b0d7d3d7e286847f0a4e3d6432bc6570dd13bce01c8ef30de63d7631286be9a7734ec18a4de78952379a7adce0d01f53d660aa81669eaf1a9c35d4f558a1a149c37086f29ea71b9c35e83729a3f00dc2938d1f01113d4601b8f4f8de63d366e580889e970f6c3574d3b89b234ea7a4c207013a3d1e69386629e8b11941924f4380163ca27a0c2ef1c3139ce01d8e729e7f0d947174f3d8a2a159232ac2fb0d3e1a8432a862502ce3cee00580709e5f00ec7974e018656380279cc3411131175e2eb826e9a6734cc0b34d4d9a9a059a768c3631da13cde31280709e5f3cbc69f4f3587d60fa478e46ad8a1a149c37386ac9e6719fc382446788ce067e0cf815e9e63016c1b2809886971a9c1a54f2f8c3e121c34c82fa9e5b14343574ee9866e3ba2795c1f301393ca628681ce859f03e416780f49a8b0dac6a24f27847616da792c22f03fd177620e841b0b52174c2c642d18bba0b443074d439a8639da791c6eb0bd53c861c383a29e3f0fc41f78f1d892612942c64f1b8bca1bd2235c3c1062506860d0846b02bd3c6606483bc9e2f14242934f1586ce19f20a9c1531a713c4e1c683ba9e23015473ec361075e39f2787c3e108313c361d883909e1705cc0194f098cd6083a343c2650d0e15fa783c0631e0b01941184e6b86c639aa781cedf06ad3c06011818c9dff348404e4efd85de353a77dc06b04613be61798eb29def14546a0c0831a813bd620f80f9059f0b3c7064ef3836234ea778cdb901193bbe0f581551a51064613082630321140e26185029ddb076402380929dd718cc038424f8b4a093a774c49b1cb53b867708d2a9dcf0da408f809c9dcb00fc2408ee3811236e66dc82fa9dc318d431480889dbf146476ec5170b193b6e2d782209db30c540f284b50ac53b5e1d783129cef144c0aa8e769dab1bbc2c6851906ad3b4e0408ec38ad6145424e8ec29da3144c3574ecf85da0d5a766c5770a8539861b48e609ccb14542b58e649d570da4755424f849e16fa765c02d03153b262548e489d5b06b40decead03793b1e127821c9d8b0c546db8d2a9d8712447594ec1835a39366fe8e4d01c53afe01b81b11d1a39640714ebd824e028275dc493094a0bfc377841f1d7314cc1ab4eb787de163275ac6d50d9e1222759c5411c9717d42f886ef1c961632758c2cd1c1938d67568e349c1f0e247074eaf9a7e3ab67268dfc9d57047c04c4ea99a4e3a6237cc62f0c4e197c69386f89d4f0cb42548e5a9d4b3a6431a86290115383e2ea8e0e9d47189c0464ea1878a0c5a74fc04b09520c3274ec139014136ae24c8daa9d37122436886b09d3307ac6954e978db219ea74ac1e5040d10262f184089cf70dac73d4e938a2a15ac2a14e91836601c472c82f89a4b036469240cd876a0332202c3d708093a3e704808c9d1b120417d4e8b894a151c2d4830c9d1316a42fe4e878d46187204bc00b012d38fe2ef8e3e818f030c06380329d0b349c04c452b8bc614aa741c155039d3a062618320880b11442024e7f83d639fc31a809a9cff197428681eb0d5e004c0e74e7d8c3a1a8c1894e2f83d6350c71746b5839e198435a4e7b809e3512248c15d092139e637a86d4861737bc1958015061539de0fb81ce9a5b08fc6964e7580ce07940504e73872e0be2738c15b006512ae24b84ab0b1934b669682de9b0f361c2bf4e6f8cf21c62736cd2307b60394008867c9cd712dc18a4e69807e0be2733c3af0e01399626185629cc7013c04c4491892212fc2374e61809e026a72fc067014139760448001013538be28681eb03a122362ee82d104d91c560f98d2a8e1f14240f9854e8e1b116c702470989860c92383c0671bdd1c0602d83128df7013c3138d2701351be604d86f78016073a26fc2e909bd1bce1ac83728d9b0ba4717469587a6223217cc2e905f10bf617482fc85ef0ba417b42fb85d20bea188c2eb06210c5e1758316862b0bac18a468989ae28ca189c2eb06251a1e34a86868cb31a5432c46798e0219e2330c6890cc1195e34486568c771a2431d46af8e121aba328c7090ca1192636686488da31bcc36846f58e1e1bd2375c70f0e191b3e38786ce8c8f1c3c323464b8e2a192a353c6fb0d4d19f6383867c8d8f1c1c37546b38e0e1b1a2bfc6f90afd1ac637b857e86971ac41a546af8d5e0d2a356c6b3069519f6356834a844719f4111467b8cf6088a33cc679044519de33b82229a570d946954e5b808a0c226eec38d1bb9378e1768de29b0713946c146018106180207bc08301ed03ce04180f281f3020c07c40fb810603ea193c2ef064d0c8617783208143020405040f5810603d21c8c2f10721024e03f809286470bbc191446f85e611ba182c2ed06090c36176830c86170bb4185430985da0c22727c2ed1c9d226617688988ddb0e4c20d46c98dda1b2272cc6990c3d393e025839d09560c32377c3e51c9d1b2e36586ee9caf) (ReplayFast.packedGroup 6 0x1dec40c82410e2e0a443e582b505461a3c16f42a381021cdc3af87d50ef62064151881b00fe1c5c0f082910f960ad43c887b1040205842c882410cde1bfc81e85b7102a1efc26a855702ea15e41be87868f23058412082050f2205d481787be8e2f1dec40c875f0faa0a8c40d85910e6e0d5429085410e2e1ec410287e28e2f02041008d930a96207415d85c71f221c5c2f542a380fe0a8c0f0853d10290a8e3af87d50ef6206415181750e6e09040b087bf207a19b434687c50f960ad416f42a380fe205429e82a303c11dee3af87d5049e01fc01480170102205481f8791031a07843bd85c3044e08940fe8d7c8ef71e44040856b040235f23afc35500fe00a400b8805208a206481d8253132216fc2d1875f03c607742a084fb03191d7e3f9881b06a6020c145829f0f961d7c20f840117d604fc06e877a900b093c82288188e6f09d481387d5028e36440a7814b0ebe1f2c402873704fa1efc1278db2a04f09d481c87bf204e412c3c8503984ee40e2825c07f04ea078c40a853d103609ec3e587fd1afb08143d842918ce620743e2881b00fe078c0f0827505160a440b087d50f7e0aec11a85971af9412616681fc8fc71f8c3c84db387a620623f1cdb30fc537de6fb820ea08f165c1085045829e052c40283d30e6d410e120859104f6172c16f90418d2617aa81fc4fb112140f62c9820ea077094c69b5039850a1f2c3e2881aa06f167c2dd50358cde08423fec0830ff940ce2e582648c0f171c3035031859a09ca817c5931afb083c6be82de9adb0b342b247d18052005c127889103191f1604182971ad91ee63e287b9050a1f42816cd591a4607440e68349001e039277fc5ed0dd71bac37e4e7786d63bfc73b502b88b605423d4c5b11add1d1612585af02f6087a384c7a9028e1d1233cc32f0e11016602b80590cf13b661b28ed8a05318442b0502780fe05d40ee44298852203c20087eea04b0d4c22f841a8ffb0b3413547758bf21512214c42907fa0ffc3fe44298eaa0fec3b64425884a10a43ba502385de0bc47e84da384a6368a735cdb71cd5408611683b89e8f02747a38208a03f1ae4379423d840e08f4104501d8232403280dc1551a71038e1af804f0366038a80cc0890c521ae47bb501787c2116422450119cf607cc8084fc39ffe349c7e14bb386d22eca80ac1eb20273ffc808cf47040d4036023900ca01f07ac103500d83aa024a7cac5131f29401602a90050de539b628981550a9a1bc40e74e2984be144c73644079c52101a718c0151c61402e0118d6b06491bc633086f0a013018419248678832106c2c2858910cd401e1af804f06e640167ae807081c70dcc7ae80e2a007097c08180e4824b02c409280f48437092c10d5001836e056c0c3462d880e18b40454fff83d6026a7fec4a7092a16327fdc14101410dde22983769ff30d741ad8cd49fef08ec1094ff5857e19fa7f9c1971fe1182616286089fe3118c25d45ff854217fa7f7c06709920c9269dc03b0d721adc35d86990d46372469d82fa9fdb0524776409986ca0262288c5090a223a6a38cc7190c0d3fae24e81d91d253b6602d8d270d463b6404d4fe98a1a0dd437085269f6b00ec17c470186520c1204cc6a31a4e016c380809907563ed27f3cf6f02ed3afe0278ebe862b015418a4fe5835a01c2376c0fd0dd93f8e06483b89fc30ca41834e8f872e28ea362c4071d1e1b127efc45d07013f762d483a29fb706b40394efb80d23bea7ecc3e108893f5e024830c93b327841e889d89fab0bbc1ab4fd380ce0c8a7e8c0c107753c0600a8f009ba7013c01b8dd29f9f0c547ab83729f9b00b40c64e8589fa0712731c3650e012f661af837080eb01d43154bb3823e398a5cbcbb3171a2e5c23e8b9897672ecc240848717b12ece5d9847f1761273608c809293730ee434a49b780960c3213cc9b704f2230c13b88c684f326dc13c827d1371271e0278e8500e1270622a8370936f23144db8283138126fe7e689cd137e09dc4e34fcd9f9a270413f89b89f9b09ec14289b69f9700ec0374fc9807e02227e3c35f01353f160d789a89f871adc1b94ef1835e06b45414a2d891a1bba515c03f1de128a602d8f8291170314019488989920c9a38bc6eb0e2d221e4438a2911120f1c4454a2987960f2451648879452221c1e98a2a9f8311541bbc35b06ed3c9e1af83729d2337441b948f391ca23cc13f89189b7b164c7934a3d8c321c42491c4db124528ee01f8dbc947300e451bc04f00e122c60348324914f00ec748488f9162229413f88a68d2b223c34a8a3707920f1451d4a3794720f3c51e469587a21a541e58a369f7f139c6bf4fbd80ba01f27ddc98d145e13745194fb98c4e02227dbc50906ba19f27dac11d088d038608083db01c13ece35c83729f630f5c1ad86ae9f5f0c642b44fad80b60c52331c45706e1025e0f582090cca198c32e8d27012e3ca2300c10f0c013eae28681d29f5301541894fa788ae0e5c1b88fa59ba20be27d1c03f01193e862ab8f9f834a133a7cec3ed01ed3e6e2e985d506ad3e6626b81769f2f0054011818e9f2b07b40e84333866601843844f93822a106a30ac2e90c2909be163826e9f23171c3024f8f85760b7a7c6c5550c250ae615c82de9f17377c3074f898b5637627c3c64b0c793e161a386bb06e53e0e1af83731ec2026a7c0c5150a89))) (q (ReplayFast.packedGroup 6 0x4c41a1860892a71a4c4a982f5146a019c0528343064a12d401f80891e9a28ec713862f06b60f3430b8d0f15a606cc2704a35807e41cc0448cef0c521ae47e049538d260bd405283430262108c2a5908300ce18267f78e5f064a07942af8fa112a628d4162803f010a02244ea862f03c6199c3048275047a37d41045083a0e633d27cac35b08aa373a7b7c10f21050a3e163828f1c1924761508150903f0bcc0ae80328b9f137448e44bb86ba207a0acc5131a7241fc7ca8f6f0cfa056425d85cf1cf141ce1ac90748a23045c210450f8a1e1442836c1b318a11a4e05186929cab116c1f08e108b73130c248845b07c20ed41d884490c1615642c684a10b711a4e3498af89bd7097c7ca4487890e2fea6c3c13101412c362ac855f0a01207e284854c8d27028c349477b9f823d5c3bd452d8bd214b2371c1ed0a26055435a44b7896e207a34fc48120e51a4e85f803b0d26419c57d46939b0e0d7458190bf1b0e0d641ad8b011686019c1fa8f85068e01b417a90b91caa1a7c34d86e70cce197c35d8379089e41b46ee9035161a37ac0f286e3040608f40e882091c0e120c15a85ed0d260b7a6f5c0a11d3a04b41dc83871bd61082836c2f500ce42e4098813707c20ec41da8e5f089207940fc85590abe2c8430583250dc60d0c23890c29cab42fc6c3835b06b22c047c28b4300ce00ec17d84712189361e6c390bf00763e9c57d4d87960242fc72a906d06e61ae434c82e900761adc6e2865d0d7a199c3658fb505f6166423b8d87160541b61b9906d21664322836c42306e61adc03682f505d2428c57b90b91bba40d4286906ca14742cc1b94e55960242fc01d83730d721a6417d84771f6a166435e86cb0cce19746e286b705d242cc86490c721464304098845b07c2397c22481e50c06395458150a396762d04098845b07c2142485180a0a193019c57b50c7a17e2c041b990b300761ae434c82fb08e23e145a190c595fa0bd403690b90262116c1f0813707620ed472f844903f2182c2ac855f064a0d0c8618b208b7308c40c485b8a18708c40c484910b7316e428050c19b0e2d5a85fc0a5149d148e1cb845705d23f0435c85231f6140d609386009e771aec7e04d5585920b92341d0350d051fce7398c34890f00ec6aa8487035a1a843f986251e753dce2f48f728c270b2c30950bd82220f9c6f5841ea1770eac7d450b986460c9c2618342a16f132c1935067872e115c83350b58de642ce35c86991f6a1aec6e486b70d460d647d483c5207142c634c8e72a15f00ec1ac8fa6a15b057423750a3a1461122855c45706f142a634f865f1d05429e2f490a58a1214a2851c60303ca153a291c3490d321b0417bc2f70a46100a850c60b0bc1427e2af8326a13b00b40c74eb588c63ad425c47038db21c0a6c3c50903da3e5433e8529041208f42a785cb04f60e146c38f8e8deb1bd436a8de4a13706a40c550998c0615a2356c3d70d593c961de86949ab308b479246e38a1a34c437186df000a35647945097816200ca84ac5070a51424e0208fa69cdf0dcc44bc897040d37466e890548c0b39bc3025091837606dc118508f83ce07a433b506d95fa41b4577508d8a1a3a0a7c2cd550082121c34d8f850dc50b3616681fea0ff144c83f508b805a061a09bc137211307ec72f50879bba00ca7b9c5091ee542167db86b6831306e40c441a7898a069a841c3e701ed42062ee8356a0ff07b42a6507d80860782785c1851e153b2e00c8ecaa0f70d442a25079824e03da682c35d06b6341283bc45315a941d601f8f4d9e9a0dca839c1550fe541c61b18fa8a0df0d6c836c3df0cf93c561eb85131e2941ae1ae8c58a0d316b41d24eb787e23ada833c2f920cb37441bc506386a2151a35fc6b906ed198633086bea0c30d0c192505f8b02161c258505d819208c282dc5f9022e375282cc2fb20af37441bb47f380821fca714c1031c5139761af8e5c9cef07dc73b4f3f80b63cfa801c3db200510a607e84288fa31f943e84e6786ca399a82ac0411d19414e01c8e8c819b01a4066500180864002303c2bb0c0d3eb61b28fac9fe713647f94ff78b263fda6f2c4d91bc91b8e37182faa0a30124183504f818236fa248c51b0921412e8258372a09b0f9c7ea504b9ba20bea822c03f20833d34793443187ae10c26d3cda70ac140f61f0845b083539a61af8fa69bc7128c6f146ed9cd21bb47d1503b8092024a72dc32d1cb540e602a8fca9cd70d6418a4d4780b60d947358d46a05f1ae47c8502783ba3a4a7c8c35f0cc53df601f8fa69ebf1adc69386b90cba07ac7a1cf431ffd3cde69a83129c170d5c6abc2f11c151ec60d987b11aad3bbe01d8fa69daf07642a34eb1800e00340384d4d80723532738c0391c7f06b48024e198b4616ea6d9ced90c39102e176839b081638626c8c3351afb128c7244d4d83623d7a694c0550ef5207619a8f7c90370cd424d8308903301141968306902b06c4402c039200d03be0778e3e8fe7353417d47e3835a013c01c87d58f8a01c23e5c1ad200d1f1630e8d270c3e197477747bf83d634a23d8cf370d411e8e1c383b68f230f5c78a4297852e3ac23c3c2ef00d639c23bdc3611dad1d7e2ae83568e6f171c8208f8e8bdb172c2f647178b36084237fc2450b6d1a3e0f58b728cdf02e431fc63f01a90a8e0a382b085231e8c39b875f0faa) (q (ReplayFast.packedGroup 6 0x1fac1e587da856b0adc15a896e884b109440987ff085a1dda212c4251006109c3c15139822a3bb289bc0671b0d34f601c8d3c808b0114196806100f9140e2819131835a2aae0d98c008a072aac0d78a98837315bc28141a78372069a826c0832099410e15a90429da30bac768470f86d61c3a880c45b2261057624a815c9e27094c8804e5582663952062c0c51e253aee1768eba9a3b3bec68e45dd86a2177289ac5d906ad44ce2d683a293831adc4e0513187c23e4a751c6a31d453b162b2856103ca12d47624db79b6e3eb27abc35f1ead44be31486b9215540be314902e8f7f000400287be9ba337441b9512d8082120479b4fe580723f92867c48d219d44ae02490e082bb057426490fe947306b451c4f8383e63e0a894c0371e9934ce01c8d33146d449e7d483c106e144966f7801521c1448e6d381fca243130c77e911f8ac2369c72150b19cf642c431a511d8b16160c1d1511b866a387a88cc32f1c3d3cae1b58f2aa22f0c843c6c8b10f19275e11281fc93a3273c4eb83c313a144566958db71cc5444e0808be6895b180c217439f895a16b42c5839ea2231564887c2d50c1d36b66d68c1aa17342e457a44698ab606942344f5788aa0dc47ab8e66a21b11c47eb510b9fae40ec29f841ea21315e42b1457f83d615fa883c3ed01063f52882c1db1399440e7b28ecea13f199c1044d65802a01ac6b283088c0304ac3004e239c4643ea338c43d213d19261ae8662820f084408386490ce1440627785bc8deb118c37a50ff8a2e11ba131c22f04c534ee02a83591a760dca87ecf1d1cb543ee1768f7aa1f33d841bc50978086062c125909100ba425a87bc38d018a02d27bacf751cd5037e3148089000e037a87ac06706491f560d687d4a1e7044c7764e2d810238b405050f19eee1ae47a6865d21df001469c47d5809e1f52876c5f90a211a7e0d7869ea1d706cc80350e99eee3d8473d50e7835a357a872c5151ef53f0e027835f1f85438e01e9040a1c3126c1958308a1bf0db405750dd868e39ba86dcd3903da196e32d82069cbb1ae435b86291a4e39727b3c3591ecd436624d8540a1af013c7ff446b88d60dc286ac35f1ebe1bca869cd21211943060d99004945307ac51448ff86564302477c8ff04fe23ba868c1db0125433e24c8ed4a017019c17780812015421e0d88072a0173f4c80590869f6f00347db452b88e214ac20c50cd865635f2865c78d083d11a623484cea1931b9c35e8662a18f00f47a750c5806e4062516c4991459430e2388f388d7f3ec435f4f3b9e7634a2860c49b06090d2e17583d7069634a285fc0051e513cee3538f3a8dc31b8478b50b9872e2bea851c21f055136a62c28da897c72f8c07f810517d5421607f8bf2a1070a144684a33946628c426d898ca0ef0fb42225071872e3112376c6f908b2189c34b86ec852b006c7658294a0cb0e5c621433180c20cc4191503586b20dc2816c0b301f13fbe1cb8c348df3116437c4fdb8b3e17f27e5d077159d3e961ae8bd49f430f444674e4788b2391a7a1c3e908993b767b68edc9e6f419417d4f0f8bf2151a1d9c3b3088d3b8e16585649d470f047314e45816616326fac32f070137661f9835699f333e481a8c78897712ec36586bd1eed35862618e81116215846d38d609a1b0da433e4cef8b5e3762651cefb076a0c9a609c45f08392fb66098c4295a742147bb4295852a03e251ac1051891254e1a484028a070cbc28147f3872e30a237cc3e101311bde2388ee28d270c6434a46098df202222dcceb701f515fe044862f0c4e197c6938f42890f3e941b944838c6e1a9c73342f584be03fc8168ea285bb18a434c86ec84c7089c06d415980aa3cda09bc4591e1d02f609b8c3b014a04dc05e848714f902f609b80a5017a1a4c01f82f502b20b7403390b91bba29f46fe8a3b0c2a18bc3158399072e0e5423b86e70cbe372461a903517d2120c0f2850d1e520744005815704c60984037857f01a6034433f448387263a747fd84210bc6080a16eca7d1bfa189c61386a31a5230da0acc131026e029405e8693007e0224366862b0d3629f43f98c391caa017c1d581591cbe07e42dc4159807e022431386a3184e39147d440bd8d26185434980a5026e11f42418c3d05d202f453e8dfd147618243178627072a0c3c365865f186e0d9c0ac40bd8a1200fc04a84230262182472f81e5011228ec317862707260e5c53e86e70cce1b2c6918c350a52081c11e820908b60f842f181ab08921084288860301fa043c606854f17d209ec16e83450179182601f80891476189c3158a7d184e1a8c6e4860880eb06b403a8f788c1341c402a8d34826f28d409b86091f0a301a304c6930c1204dc01f808914763e547a68f4f1c4e18bc3158347079e197c6e486f7194633bc1998fdb15a51bde052813115b233d472f8fcb03ca1bda09bc6930c12254c01f82f51a1a02247a68a3b0c5e18a41ad86410726197c35c85e306f2113c1fd80a5026e391403390b91bba33ec2888421206a3a745f68c1103ca381a09bc1311c8a019c09b8e5f217207e42dc8c489a1b0294686803f1e9a343e1ad8c4c9a1b00fc83382f50262420c72f8067026e07e485c85b91a1918263048a358d26254e01f906b1e991826349803f12a61b347a6835b18961a4c4a986cd007e3d347a78cf300ce0d6c2a582f5014a) (ReplayFast.packedGroup 6 0xa6c6d18da5028e053c0a582e50466444430786110846367409f888d0a9621d438b81e303be02ac0478e030af217fc24886751bbe00c46ab84a104a119d60b08197057e108c21e91650426163c2508871113602e433a489b913a20ec439c289182921c6439885f857e02e4111864f0242037442ac8e307922392109c1971bca1b6c7fa80b9017e21c46f286d50cda058c2cd82128e2f0afc42a888f113622fc4b9885f03321c5a44dc9f510520f4c45b4855916621544be889b12d9223e4478c14913706646cf488f84fa09fc4608c0f117121d643a893512620f4c422487590ea226c4fa88ad181e223c60a489b92862294607915b128d21d66f286d50cda21d4424894507a6250243ac59b02c6083c13e88ab115e0f4c413485b8c1e155430884232222348442d895f109e0f4c4ad485b90ea267c4d683d310b521d643a889f1486226c4fb91a31235227e15f89e913f2249444f81950e2f1c5c05c8d2e93d327a441e89f584fa30524f4c9e907a6244a4f4cd9f032a0f4c4fa487593d228344738875234706546cf4d21910228841e98a1a8537092414d82e48da315840d285648d6312a42a1457f8a2a15ac2b044898b3241fc23184890da21ac20e7c1eb0afe14340028001039e34847ff51a184fe230a8cfd0cf155546766ee8694a3370f947cd841ea33337fc7bc51978cbe1af41bc519584ba0834156519388aa37327a2c81907360e7472d8061065a0f947a2858ca1031f9470c830c8cfb349c284867d001a351226fc48109bd37d60f58d5e8ae30e6c3779080898315c46fa446f87c60f9472b8305073a0d4437784c108de008c1925191899242b28c7ce4f09461244186918d8dde0e6c70b8ecea3170bfc6b7514587fa041a867c3e306a6433a79acf352289094612482510319462601d904aa30f0a1c101515da30e075c8ae51878be617dc6ab50d3a1a6081a32ac03b0ca91ac628981ed0d5e153c1c285cd0d6117ee7cd85fa9fc708ac11281c68def00fc2fc86f70a811a1621f8fe284cb0afc13281210c9e1a128c2c5150ada4522201c3d50805460e3018564a30307b41035011835a40428bfc6611eed3a461af8e90a2fb0e2c21e83f2a2f7172c524517989663f5a81ac6970d36026435d844f206945de1d88326a2eb0fa41ab517387163ff27dcc03f1f711ec602787b0899701ac2658324a21b15b42b24e6d83da39b2202c3d7080a0a1c20150ef9eee3ad47354fb99db23ee2830c5a91f6f0e241d1465b8cb6406a6bec04f146e18cc6a246e58d861b9219bc3371af93d4e2868e40882b3d4c852440f882a103c20b8e208fff06c43ff440b873a102a763cfe1002a0c8a6d9c0551b6601c2702d0ef0111222e03983cb09c1090612082b88e330b2c72147058b2e0a1410746ff87d611122ebc2a51b1916962d28ec68197032c44542998532175a37dc39322191ba61bd86948dbf16f44d546c780ce4182334c45b0262381232cc6fb1bf90aee28485270dbe1ba46938e091a8a000404441b58b2206d432c87050dfd02760f9836b202501661ae86df0d8e1ba43348d2703e61c3c6a2809d041208f415d8fb7085601642e687188d9f118c245c6d50d9e122a85fd0bf01111efe3df8088a2e307ac6f450d38cca3a0e32e8e829ebf0d7c7af83729b97372c6fe43bf83d6434c74c40c988860b5c06486110b120efa8b7cdef002a0cac740851d060e0c241c38e56a2db0b0c05c861a9e071294781516b887a390a8b4c2ff07410e9e17882ed083a0e9a8b3c307096124ae1658610922b241c48a83fb125545962ed8d4a82b7010c0ad4f4783d63d1a8b1c353069a00ca8b0c3e707c602d20adc1b702b5457e624810116090d561aa8546a2bb0d3c2a34dc3a0c61122524c2bf1b851d4e14085ec89bb1d443a98032848b0914524891e848b091445c84d71175091626d84dd123506d61228195036928be48b891109ba22da344c689145d456e1408c1497c72f8c3b450b780d642da5f1c755079a1d6a36bc6d709710f0e3aa876907861d620adc15b031528c65f1915b15e5248e494892311791a263448a30a2b72f8c577810315f528d651a8b048e831da426e874093c313744f04a49924a136445f4a459182137449649ab93562924522515988020ffc3f85157858e09b28aac51d06ad454e01e8dcca2a30104734514f8aae397a370c6e11eed45360ec818a8ddb0f84376514b9b4e3dfa6dcc03b1b7237f2762c05b06ca3b128a4c5bb0fca167c2a04f2386be3d7c1ba442786be1a5c34d8d270d461aec7988e63084e0dc278ccf191bba0edc1c580fa8e2f09f438b4d4f8ada0e02555c0811a9d1bf62c98dbd1e461bf2550cacd15562a82566c1af035a2b328a3c2ef05da0cfa512ca0b04ee28926ecc58b0b0e0fca520c2530b790d2e1b0834a88db00c40af858b0b0e11b46ec49ab948226a426b89aa9483137426d8a409eb33774019831f01960ef263dcc1504be31ea0e0c22b044a07024e3c11f138d1ec601d87b08caf3d6432b8d309e070bb479a8f029ecf040c12f88b49d473cd429a8ece9c1736ec3148ea31ecd14be2f8852f0bea382a8a2c5151d9d450e2b28561034a13428a0c6370d4e34a289fc0db02a144f670b90faa27702641a88ed8a0a716a46b74ea39d46189a401c1fb01411ffe51b861f0d32414a3edc24b04611e0e22f8380885b)))) (q (q (ReplayFast.packedGroup 6 0x16762a885590aaa02b488485211bbe1db4384873f0ec6172c2da870b0bd5136e11c85590aaa152c26a84db07a6249446d88af0332134c36d83cf02ee24242d6891e89fb3c1c05044db8b4613f226bc7491bbd090e123824311d640fc459439f85960a6c047827505160a7c1508193027e084c1d385a10ab215541cf892b0b8a135c6ef813f0596052c04782a1053e09d414d82db0e361d24384873f0ec6078411c84db02c216d478444d78aaa148429d856b1bbe29043a4876d0ec61da414884d70df90e7e165829b011e09d4145829f0542064c09f8213074e16842a885590aaa053c30584470b3a0e1c2c6839f0a7643fc0148dde873f0e7c0f045a180fe377a1cfc491215a44242558c13073d167609f83a7012e0b2c14d808f04ea0a2c14f82a10326084c0a584fd89fa377a2c8c49103c113f638d83cf0ea90e9e165829b011e09d4145829f0542064c09f82130296183c2ec83a70e360d5a26dc59b0b2e164c4908f1312590e9e165860f0bb2025c14d808f04ea0a2c14f82a1032604fc109814f06ae0f3c1fe875483eb02e415e864b024607d48b6409785960a6c0478275053e0a840c9813f029e052c04b875b107222ac48c88e504a20e9c46b44a18b6a10063358df687fb107425943a784720afc05c827d0cd619b432585b512263e34211812303ea19da13ec239208d025e04b819305960a6c047827505160a7c150813f0426053c0a587330596094e89a8f8a812f064c04b80dd05960a6c047827505160a7c150813f042603dc0a780b904a6184c30784230b8a0992129c5590aa20d5c71687ad03d62d9a04bc09705960a6c047827505160a7c1508193027e084c0a78955083a1ddc2598f8a84a30b2c14d808f04ea0a2c14f82a1032604fc1098250812f0b2c14d808f04ea0a2c14f82a1032604fc10980f705c6053c0a582db072610841198777109a25044ae82390b3a172c20090470cda186438885ef012e24ec128d1352221025e0f28097211e2dcc05b8f05014108ce06e8bf2842703dc0a782cb0296107410986130c1e16042e283a704661de43ae881101ba45645f542338846107407b82510466366c1e7872084671dcc39880dd0465094638e83cf0ead084e20e802501ee152c2aa85590142084c1288253079e1c72129c3fd17d62dcc06e81eb0ee1094610982510e421dcc1d383d30b461dfa128c2510eca1c743a587470eae066411c83a709a6168c2d686db0ed63e643b04251883a03745f58b6707fe07ac3db42138e6a201c3bc87bd10221ebc05c8199057e08e40cacd2f208d064e09f808f05420a2c13a82cb0536064c0ca8213140a1f3c4a88a230f9a08e4823866b04a2176c89a4251a222183c4f985550b6a2882109c1950596023c145829b029e084c128858f0b02168c2d091110c1e152c129827d14020f3c4ff427d829e023c145827504fa128426d866b0da605dc0cc89ed079e27aa26dc2390421128626a899084fb08e44f7821103321b52129c5a312960f3c4a4425184a616fa109c253059616fc2c085a30c1e155450d83cf142d0656047828b0296064c4418dc710f1064e165814b011e0a8414f828b04ea0a6c0c991110c1e152c2aa814f032a21bc4188869110221f411d819910f209f442b821309b613f20cac275048e065413e84a0832b09444ba893d140e279c50180b90b22065416184db1e6616da128c593042219ac1288981125e25bc2dac19922d909462c982110cd609444a789f1032a45b2128c593042219ac2da8251032e45b41e989ec89fb15f46de87030971064e047828b05960a6c0c9823b048e21ba0c9c14f0325084e1e985ff1101064e047828b0426064c33a8a1304fb01ec27e8e8503ae3652109c7c707a61c9a0c9c5d90bb6161c047828b04ea0b2c14d827d0cea286c500894b10fa084c2c98193034a08444f686d5a2da19aa33ac5d90bb60f4c394835684fb171404782a1053e0a2c13a82cb053609f42ff83d3106117fe1e9885710de221426d859307fe3bfc2db427d8bb2176c047828b0f920d5a119c0b904c9023e1658da505363674172808f0bb617642c48147029604fc114814f1b4608cc13e861289a702e47fa427d888e0d5c17783ba846717442ec85db0b0216243058357074e26e2109c5551faa134a047c2cb053636940a3814b027e22341728233029e368c30891110c1e108c2aa808f1a42216c2388c0f042617fc51f8a0d124a257c52583ff04fa165c06e81068bff17fc60a828104fe239a2ffc92712c227ec8d188a084fb09f413f89268427223c4bc408f85960a6c6d281471b3a052c09f888d2222183c30882e50466053c6d1808f042614ec6078d97142a27f4250883110e62212250c3d3142509464a8894b07a6212a109c54b0426094449e8951129a37940b186d50cda3fda128c1970a96094450f888313e6379405c84a084a3065c2a5825101720f4c50c89ed1bca12861618e9684a3065c2a5887f10d21ca46f282c31bbe1b6c21e867f017e21ea109c85712fe0f4c4c1408f85960a6c6d281471b3a052c09f888d2222183c2a5861108460b941198229029e368c43a8717011e14f429d82511aae377c21e821284a31844446860f0a7a14ec2a58875084616cc2a5821322d60942109c19704260afc438889b0172088c327812101ba242c1e4891084a33bf46df408f8596) (q (ReplayFast.packedGroup 6 0xefc62c82dd06c6187c3528158862f0e9426b84d308020c5c0d481bc862f135c01d831708e236e218bc0550a0212d404486270c561a8c6e48d35062d135e1778c32880312841c083a509a600c400e824f1b8213d40c68c0700ea06b41e7878e874b0bb405682ef074a1f6419f84a1080213e43fb44d3815a2a22250c45f08ba12841d2837b077e1f62250c2f105de0edc1768cc119ae0ebc1bd87dc874b0e4c17680ab160a0e9407e8dbb184910063f887fb05e20bbc1e983c70e623f443f643ff87260d347c983bf872e31221d9c2ed18490e961a682ed05e20e841d285a9182505fe04083eb22a905be0b7817f00650e9e4778277050a23d215fc8c32106231a15ec08307ce3bf214fc12b1f390a6e28a910c84c300ec82c42438e2a3d847bb421b8772441c1dd4213893a2bfa0bec01d002e14cc130817d008600d42548471184a0bec34b8d271512313c0538b7d04230da486b417d82fa010c254849d068505f6121821302fa127429985390536086c24a849d0422133214dd1491465086e10d827d8da235fc2b042438486011c254849d04fa310a108c017002a14cc1088fd484fb2bfc7478c1e8437005c299821b1faa17547fe4265872e289a130c3571f36094e1f48ffc84230844191425187d63ff2121c4950b4e1bbc00b8533003a0d5a11dc1eb1769084e2e88185003a005c24a849d0a6614fc2d38ffd04260d5c10883891c861c643778d7b044a17f46bc82a9029208de0a18694846728c4481421b802e0054191838b1df9084e8b28356842317548b9420f9e6a0c220fac2a70329072e1b483d71cfd069e04e81f3000235720ccc32b1d01065620b8e888327075481d412190c20f3c1e989da820f16b48c540dd879e28ea06ac50d21a502fe6e28202813f027c0fe40bb82ea086a05cc3e1083902de318808a811f1914819405d8596023c171805d0e3210f42ed860f0aaa04fc88881a708460a7c1508dd507da053c0c9814b04ea0a6c083806d015202dc05c8233109a214c1ff915f17d502e605d80b917e603741e4893e8173250450580dd0172099205dc239017e035415e812112ae25744ad80bb04fa0664697412187920e9c4ac40d592760f2449c40bf84720afc06e80b902423e1c06a40b780ba176c8888719087a053c0a5808f053e0ecc165805d0bb6183c2aa8719087a053c0a5808f053e02dc489883d0792243205bc193057a023c14f805d0e3210f4165814f027e052c15082750536066405b81cb108620bc41b80bf032a0b2c0a5808f053e0a6c417823b046e084a0e5c855017208e42da863d01a9041e08382cb011e0b8c02e8719087a176c307855504a6152c09f9111034e108c14f82a107da0f541a8814f0326052c13a829b05b602bc0ed81d5221209440e580b704c20ecc10888e7124e244c41e82390b2e07d41e9866b124a083c27784fb1236058c45d421189aa0664108882f106e02fc11b867f0db605dc41d8d97106908de11d8237108213ec414421183321354108824310bd08460cc82390b6a134c33586db097215ec10843b391ae20b41e488d48397072c5fd8c3b16e20efc61341cb81ba0ecc1ac82eb0de61ae435e86af0cce072c10443b396de0d7c7a342539df60c9a128c25104a62a3c62e8b83073f06b41bec04f06be4052129c25318c243545bf425386b2094c54a8b8700aa0a2e0d6901484a70d641758f2d203d094662f8c7718e60efc5c24107859601742ed860f0e3210f40a7814b06fa15bc083421393222102083c991110d02de45588a90792209a04bcc4315f629fc71a8c2880bb01746c9825080bb023c165829b04ea0a2c14f82a1032604fc1098107073e025c171805d034e02bc1298c13016e1e043b783a787fe1a3a0d3c2cb09f9041e0ed80ab0b4215d205bc39f027e023c14f828b01ee08cc0c9405d873e025c165829b011e09d4145829f0542064c09f821301ee053c0a580ad00ba15dc2aa841d1bbe264438f80dd17d60ffc08388210f6a066405b410788a631e205bc0dd17d60ffc4128d9f0e79017605482cb011e0b8c056839f012e0a6c13a828b053e0a840c9813f0426053c0a580b7034e0ecc2df8275074e01b402e80dd020e0ffc322917a820f228c52382390b36041a1d9c53b09e6365c83e8fbc820f041c33788a2820f03741ff810680bb09d41d3896310a2172c1ff85970472084430c87110bde148402e43a789aa08ec2c983d3074e214c1ff87530dd616da1d3c23b07a6164c06e9145074e45ec52488930b8a1844307856b0b2238e422343a78b2608ec34141a785960a6c13a82a105c602dc14f82e305420b2c14d85bf00ba14c41ab87c307a61c9202ec05d0aea16441d38231034e07821d3c3a70c1633ec1fe8510874f18441d9858c816f135403685850b1e1604308860f0846152c2aa856b0666111c83e83bb016e0e9c20084d707a62124250887689af283c2508944880340fc27c8fbc874f0e9c11c863e874f135c26d82bd074e066411d82370aa2037420081210afa1b5c326455190a240fc42244db908e128443642658b96099226bc8a1109e12862e5840181ba09921d3c2bd0332186c200439f812e0b2c14d808f04ea0a2c14f82a1032604fc10982e302960b6c1d3839f09ae128438d8dde8943156427e858f0b4215442aa823909b61674057856d06ae1c2439f84a10ec5) (ReplayFast.packedGroup 6 0x14d47b28fd6890b406c5ed447983d63a0c31a43d98d7219746e281550a1a34c4101908d1e5a3eac7a58479090a17940f483d90d0d0f761ac82eb1e5a0f7432e8dc506b20bac7f482030a1a3cb47f38479090a172473c467583da3ca2337d09314e919b65cf8e29170112fe25f90fe8cd7352c1ab46619bfe022a32dc5f90a8105be22b9152803b00740b7417f803a05fa326c01d1d71192e00e919a8bf700742fd40c7803a031a065c01d0195191600e8aaa8c7f00747ac463d803a3bda30cc01d212d184e00e90e48c1f007478545ff803a3b522f7c01d0ebd17ae00e8f9a8b9700747bd45b7803a35021d4c01d075116d600e8d1a86af00741ab4169803a05a2019c01d006516b66e280811e5a34c410183d508e2178c186840b1c4116ae22083fe8b4319746e2820301be3cb47948fab07f2023e0f4808e89f300742b58aab219e13e22cec1eb001d02ce08880b31de9166e1ce849f1fad165e2418e98801f097c1ef811f1dce18d4321865d001e039a2c9c4571e45164674c8d270d6e3e420e6c4571c563e42007c00f0399163e8648f528afb3cb47d9457b8bbe09c22b8d01b0cc20dca2acd17f203515461c78ffc8a670074727808106120c1c24b840f081615c226bc01d0a2a2aac2b5807f21ca135c86784bf0a8214468a5857e89ff0b2c7bf44fb84f63eaa245c46309163f9a27cc1dd1ed913ce0d590ee89df0d6c4e344db9eba0dda26bc01d0a2a02048cf8eb2899b16141f944b783da06b432d44a181060fc47a044898b5a38e2168c01d05a243946bd44278736106a1ffc01d1c8644d430843c186b23f3a1dfcfbb1afe28ca190c3290646359419041bf850a06fa1d9cc0d1b9e2bca0dfc597037e28f42f543a58b5616321c1c5d11fb5071e114822f038d0d8e1a88f7085e30bc48ba434f807e0bea1a6c38b0d090cf61148ca2867708a4172431798122f9407f8af485e7308460c8f2316d90bbe27f818c85db053c20e42e785923b8a11dcdad15e908d60f6823a842707ac5d641d5844e265a0dfc2350e0900c601f81eb1dc100be1b281ce8057182c7fe4025835e2aa200ec01d004a0bbc18b80a905da0cec3f4401d804a028c1778317076600745e18bcb015229c469d8bdd00760d64173900506e63dd4243904b035206b435c86b70b322e746e286a3077e3ea45ef857507063cb4101854b0b921bd2012c2ef062e0ecc012801d05ce2d245a18aed06b2029405e8a5d0a4200ec69d8b5f00560584017856b06e6121c8258b650d7200c435e402f804a0c5c1d982ef003a2bb405e802b16862d240528a5d1a762d7c24e802f0356058401d852106b20b9c40b83731eea121c2cc86b90d7a3ad4018c6cb091100be012831707660bbc00e8aed16862d240528a5d00aa00ec1ac80710c3e18746e486990d461aec8938fb480570ecc01282ef062e007457680a514ba00ec5a48b431c7e2c8200ec3b3062e0bb4177801d09aa00ac054833d037e00bc0e28031035e1e220dfc4d5062e15e43f440319932324c69d8aa8805f07643cf402b804a0c5c1778b4914522d0a00ec02507660d3401582f3005e07545af8b65074a007459080411f0a0bec5b184710ad63be47348b52803b0bbc01281d516860bcc5b28b5f012a0c5c057802f037e00747af8b62803b0d3c018801d0056084c2b5915d1d8606347628d8b0a8107561d9802f05e602a40ea8363078200ec74882fb08e2301c01d8031003a076484d900687832b6c5548feb15ad0d8e054802f06c63d7c56c436386c60ecc85a802e86c7075401782f305de33cc6498cf71fd63d7c67a41d589ae00bc1d98f85008202a40ea87cb15b107560548161078207541b143c1862e0bb41778ad7067a44c40e2878886c70ecc02080a905e61f5456d41d5876602a41a7856b1db2187469f8a88805f0bcc01283b3062e0d3c1778ce5169233f468080a9159200ec0178c991e5e06b467f856b1b6500be1d98317004a2d240548ac900760bbc6728feb19fe3a6431a86370d32372417d8a3708e206a418b802516920bbc672834d00620074017818b0122075479f8c1504ba03e471942f3812a0ecc18b854b03e60d8c036803b202239ec0578d7d1a4e06a435b8f7705e632641df857504021eca1dfc031003a12748a6436386d6009418b84d70e2a349c35b8373159201be0548b48804b135c01283b306c601bc1b2803f090d01be1d9802509ae0d8c03780fd069a0e4c1df8f570836116c627406f9c163e8a012c2ef186600941d9831700de029405e852107fe32641e08aa8880311c482543ff862e0ecc03780a51d5e41cc564406f876600fc18b8f4f179500961d9803f05de01bc0128f4f178500961d9803f062e009417780a5017a0ffc55f8089147618a435c84011bd20dcc0f2835b1b0e33c2200c2ef07663ddc67b8cf31da61fca1ffd07307650f0669d8fc90c2a28ec0de86270c5216640d586a30d7243ba037c161076600fc18b802f05de33945e580a5017a02245648521147636e40de862f0c4e18ac02a84710b3206cc0d5865f0d46372434d915d00de30541e08eb51d410f066f58e7319f10e961778b43069a109c81a8b5886c70c5c61f42f38aee0bbc17984cd19ca33f425b8d00862f0bb461284a1015a0e9418b91470fc20f041e787dd20461cb218bc4a1074a0ffc58284d709a600ec1a683170ade))) (q (ReplayFast.packedGroup 6 0x3d7c37544b98dd6025c062859114aa3ba45a7448b810214542b5848b1d3d025e062830f0dea01b404b830f00c60db403683411d9212e4121854b02c20fdc1ac830f00c60db403683410de61adc3518fa90d76372435e8617009606cc03983cb09c611c418446f594521bae062870314b90dc606290b315c10c4e1cd8e9e84870dc418982430dd51a166a38adc87b303141ac86b721661a8c1ec8b2e8cdf03141ac86b70d463ea41d5805f15f913ce00c8fcc86270314581831309e60d6437986b90d7a1adc36586a31f520eac37a81310cdd146628c86848cdf144c0f68ed10a9e0f54301844c89e73cec189c0a509e5018e03183130cdd13e61c583b680c7018c7798a2909f20c4c0628703814a2b7227cc31309e50f0612f879a8627018c189803721810c4e51483130de61ae4314865d0782431c1ac80891c0a02dc00081010ef61c0c382863d09f11c165ca80a515451c0e55380a51735172608080b689f32dfc0528a8a878328a418990c706b20bac37986b90c52022405b8005020a168455280a517310c4e5148313218e0d643798f4d0d720014000865d1a721dec5fe8521180a2da404085c88627431c1ac86f31e9a02dc35c80051b8a19741898c9d04063eac06f8f29011f0a04047431386b20f04863907516d20c4c27c8aa486270d6403180c51e9a1bcc35b86a300020c4c01a81e109aa0db4187857913aa0ce403c908110ca0f2c4f243c1818a078403184d506da15cc863806309aa0d641b6830f0de63d344ea86b9000a00041a0807b0cba34e41e0896b194e13647aa44f989f22a6a1a7c471069d1bd60628afc8c4734946ba4559974a416c5e9450b9f4e2d2a25cc0c5160105de25c81770a16149a031c559218e15640318c050b5b3ddc35c858f8c52197470245598cde018c2ac8371818a2c0a188c5b10745018e0318311218e0dc227cc35905d63d3437980350b5a1ae21b8c0a51ea229d2188c06314520c4218ac03d1e990c468638b6880c728a4062806315d6300418a8b4d06222d5402f80a507561bd452c4311818a0ebc37a8310862b03141ac845706e21aec6e48d3d0623029452c4063861e03143758081014a0c542c784f90622188c02f866907c2116c2f78d8700c636fc43383ba8c4703147388a568623152c06283590e06296c1d7845506ea1ae435b86a30621163e1ac8a510de63cec35b8b1b0d460f6685d805e862b1bac05280c50cde0f6428a856b149e0d640d68d3d0c46187433386a3062a12d474a856287b303141ac82eb07b2163a381c3af0de90f6673883d914a91bd61ac8d3d1d0e3ea2375c0c515d912b61d584ac8daf00dc6e6458f818a39c452d43d986e6163c1ec466f818a2bc232dcea90c4d18068178f788a67025405744f3818a293a17bc2f70a65031605480c485ef463c1a040c594520bdc279807f061e028c0628b7501463cec52f44bf805a12fa2b8c63903d6427a235ce7d1a79031630085cb08b604ac0628de085ef11ac38182f70ae2042c382446b814611ac17bc0a90ae20bdc0858eed0cb619bc61090af1509196e33780a31ebe196a203c3d708a6101c1bb466f8ae213cc0858eed0146064c2c88b7906b2163c5b5457194521bd229ace23220113ce05184f30a6a2d9a279c70301460d6427983730d72371435b811505d614d4286820320de178c6ea8b748a6b3d7c279c4f317e21c0c05180a9022a3bb42798a9716ce1f8c5f044f38e06045427980a30a6a3bb45148b788a6b028c05485350e122de229ac115207602a429a80a30ae219bc36b8b69096e2dea36bc7e304863012337c049220a01fc87d866f0dd63c445ba466f8fc607ac2e4800f17e915c65148a5e89e71c0c08a80a909e6058477680a3150a1b5c61044f381462df405487090cde15c45fb84f314e915c63f18571150d1c2654287e3180519be38180a900fe184c74c86371b921a9c733866e8e0b3bb4622470385ee28a40518b728dfb430c69841938226064a204c11321a10f762d78fd685ef28a43818a290dfa0bdc38286f30d721b041ed82eb06b23d2c283840907b60d641758f2d07b910267768e9f095203f41c984091dad1c160518b6c8e07028c5b346fd8b221bd605486f30d76372405186eb96d234f452f466f950234f45ff43dd81462de217bc2f707ba14841b680bd08d73d7c5b942f787ba0bdc290836d017a3d7c5b342f787ba0bac1ed83590de61ae4360869905ee3d2a1eec46b0cde1bac6228d3b0146310c1ee8feb188d1bae33780a914fd19be857866e8daf13cc5bc466f81522a22235c6d70cde01541ac846b17f91b5e857866f815219ba36acdd1188519be3378a7e89e734ec01d8e911d323ed417d86371a4e16646e486a70d6e13cc51b446b9a7e187c30e8dc90d321a8c35d846b1f6919be1ac866e8da70d044c646a587aa0d5a0e6c7c51a7d040e08181cc8d1f115c34342f788ae0e5c17b46878bd2254c720468587d60d5a341cf5f179d0fde1fb86f28807020428a856b1d3e436476783930bc6100a245cecf1c1e43621fbc2eb06b21ae4796850d1b8a34c410185e707ee1adc35186b90d3219747358fb5091519de01d90068a3b0fac28e83568cb72db48578a5e87bb090c5b9431187ba0c4227cc5150ad613e432245e58102184a27cc4f9145a196a23cc4791d311726601861317fd15c61ac85708a6b) (q (ReplayFast.packedGroup 6 0xc54640416f808a00f41998af515ba2bc4020816f1cd22d3201ec719065a180402a8045080200f42b585150dee3f24315869b03ba0d3c749403d88022ea463f803d1ef218a435c82f51f8232e217ac5150b6e31940f582f520b632a2200cae316522c54020835f0ad614542e485f9080215022e4c515164a172459d86131caa16dc58583c183ba09ac1e045c9962a010422a8bd90d721a6417d8471204d0cb602a80450bc20154022832d0b9200fc02a874720822e3a3a3cf79007e18ac34d8e8d21c62ef22e4cba91976172463f460180aa01143008747196915260ee85488e8f015459b8e8f19bd180602a80450e8e180401f80551d1e41045dc4601975231fc3008cb68e8f2b8c5948b3922a22c522f0cc89166e338c7728cb4865b2b8c5948b3d162a05be1af8dd0808b3ba40b7873f065a018440c8dfb1e8a0c8c26582bd07363bf4022905b21fa17c428a81dd1f0215542f08dd704d61c34810473f80aa30ca39acfc119e105be0b7832d00c2206472d8323094a3c82022c795008a070c11483b882df05bc38cc055184d05be02a8ee902de322c5dc8b3919ce17260d78df482df01540b787190c7a1cd45c78c5d06be172239ac7190e6344bc7bc47199dd22b8c59e8b15035e0d7c38b866282df1c6402a816f171e32347e086b90c521adc693865d0f7d05be02a852502dd1c6602a8ee915c62cf459d8b15035e0ddc38bc6bd0cce403a129c5151d9e3cd4129452586b60d7c5dd44bf84be25921acd05f0b42184413e425387d21c5c186410f8bd6363204cc56b0a2a043c1f38099097e0b3a080c5491eda3d6a04cc10f07ce0d642a0405580aa02647768feb022a040204cc09904a5015602a8524839b14746d58e9280ab018c5fd871901320734129851500fe172c051806314ce2f1c02a846a839b026403181cd0c7a1cc42cb873e839b145404c87190e6a01fc2e58063039a1cfe56187e31929073604c87190e6a018c39f8c0d0812012419b81cc8e7f018c248859d00c61cfa0e6c063039a319a39ac063162e1f8c529471981321cc2248c59d18bd120e0ed8774839b016c0318a91039a317a04cc0630e6a02645e580630b2e30da1acc5f50be23914167433780b6120a187c7190ac9026639a84910a4a0214031830f0a2a172c72a905b0b6e116c00b8029181a1d1c0ee833701321d2c74f84a91d92393c5e5807b031a087411482271b7e07f47298359023a031479884b51b6d1d2e5d58c6701fe3a9204cc3e100c63f24313809917950cde28a83370ad6331c7dc8bca8e8f395428a85b720b609ac60685cb1c661e6a39ac0a509211bce3e887ea8923018c53e8ead00c6124453e465b9a6e08947bf449180c6124432d8e351871196e02a85210a96135432d44918a4a018c18786f30922379c5fd4491810a14542b58f6921b217e40ee85150ad643642f885f5062612442c646f58266384232dcfc9037a36e451d86270c5606ac2cc86a31b923ad475090388a4b018c61a852502021bd439a806318323ba453e865b1bf91cd629280310deb1494080856b0a2a018c5b88081014a29f402a80371d1e306486c8ecf011218ac6e486f51fca2fea335c51d0cd5149629281010e621cd4129473f8fc62a4239acfeb00c61cd45fd47318152094a292c0630a4a2dc237ad0611d3d120e2418eaa8b23223479e44058a2a3a2c37a8546820304040318c34852b11442024101852a04042c8806301521cc439ac7e314f91cc60318bfa8673012420442958b220404129805b06ca018c7ff86350c523de45fd41018672040428a84a91dae3bb403f8e9f032617ac0ca41018b22018c1298101181a0414752410186721644129804b1d3e12a428a81d71d16151c1d1838900b60d940318ea503d603f4080901317d206a414a433980c630e42c8833904a600c4379c06318310ce6379830f0672018c60c81d900c60e847f789ce8de7018c60c869f17f51646379806316e2164405280631c6a29f2394d05f0e51067e0cf916288db0fcc236838f006512e625c8e891d3d1cb6153891c8e5337641f9858509611c960d78a508e4301e434a471f8d5618ec74c45718ae23ffa38ed1230ac51c261f787091fae1c5e7ee8540899b17ac26685fc8e1712040d886548e13020c78f83568e0744c43818ac48e0b1a7c5a345e78bce3f5a381d131035e2a7a37ac5eb0bf91bce0318c388dd700cc337c38f016904d631e8611026a200c01080f28bcf41842a0425380c62be20bfc64502fe094a2c8c0630b222dc40558adc8b23029c2c845a1845635fc6d3459180c614960518af8897314540eb86b087b311840a8406380c63d441ec448b94ee041453f440383ae3a4a1fbc10114e50f661ec8a88850318a404480050cba37141018fab050216821ecca29014a2df21b8c1d71e1d0d663058e3c8487179c23d8524812f2bbc08f8afc80c728a43758063012e1bcc35b86a306e234a41ec40c59c9e012c18690ad1ec5018e51480c515ba018c02a877b012e19bc3794063818a018c3818a4c80c7090c04b830f00c60db405282f78102012c17b409786b2031404b86eb16a603148578af4812f025c1acc0c50b222bea04bc4b9012e03141ac8afb09aa090c2a5806302c20fda1acc24300c61244062835915ce122c5a7435980c6090c062835908ae198c35c86c11602100c56e44b98972) (ReplayFast.packedGroup 6 0x1fc77e815f007a094c56680a300721a62129c07500fe3bf40af80a30c4244c41be8b6c808b01141298055007a29ea129c0390c02011402a87cb178508e65dd90eb19d9088e0279014841f1f8c5dd41fb95ae068e34f8ab6823f298c6088a8d0a06047a0cfc07f1dfa1454732856b03450116022803d151105be03f8efd02bf14542b584c3223d04d65368ad10b3a2a4a063c88d1ada09b2035c07f1dfa0fbc1f88e650ad6130c6d581fb1eda15fc13680910269011603a807f1dfa194c300804507d200f428a806b009244ac79a820f038a3f5c2028253074644742d1819f216e057c89890b70a7a01fc77e857b07d200e428a816f048e07f4111844b0ad2031c18e80b522c5088e2aa8327009a01c46e486bb06f2115c624419f86360c6421e90f7033e15a20b7c423007201fc77e8521089e10dc21983790d721aec3288dc900e201cc51b800b009a01440298165064e08e42ab8df3056a088c3278123125e24dc821893480d701d43008045007a01ac2b581c522620e841a1898702de263c29e896682df01fc77e82c113160fec0b786da858310cc0a68989078a2162123c1330c1a112a035c6530c0201d403f8efd007a145438481c506861cc2022c03d00ea178489591310ca601fc77e81c5008a01a4230912b048e0fcc1dc8581096601aa123c58507160e24035c5bb1129011601e80750ca61784024806b2256071403f8efd008a16048bc853b2076052467d85bb0a9601142e285db0bbe0de435d8dc90bce06c46a9908712fe269c4d1805100a6091c16086048bcf44c463d897e80d700f403a86530c021784024851500fe3bf42f384a52256071431f806b0e3a0c747db90508c7f01142ed85610da215940d081fd0c7e089419185bd05fe11840d688948bc3180438c856b0bc21b6a38cc6010ca601d403f8efd0a2a1c2428a86010ca601d403f8efd007a071439485410bd60fcc1c590b70e3a1c64022831d0e6344c44c64719802a1c5e1a183228e1339940d1c4c30daa068c38e47058aae1b1a36ac4c30afe0c9c2ed917c8ca700f4329856b038a01d403f8efd07de0fb401c86d50c021bdc29e853b02c63f5c8988cfb08c20e8c1bc89a50b621aec4bb8dc9051228dc5b546f7821640ea0b1c53b1fae33ec23083a30b62024445b891102c6239236ac6530ad601d403f8efd007a180436a45e18bc2120401c81ad200e2f7236ac6d50db7336c40a8bb68dab0fb401c8621159a1a668038bd08c4300e434c84810c411a6679b904b08a60d7c5eb46638fc62eb232ac22f077242da329c0750bca145403f8efd07da18048908c250072178424081ad0c42401c5e6462196ee136c6254601814601d22f2c51500fe1c2477e45e1a2621952285c2d71efd13867398e591fc912f675b8efc80eb01d461f431580ce3af203ac31515e20c5401e807514e912461ad835f154617945304075862a01d401e80af0102184c01b8f4d06b63292196c3191b4e40a218ac32d0bc200f40578075007a0cb40408613062a2a0223ac9c716210cb6582803d015e0cb41ad80391e990cb603a80810c26313a03ac03d00ea29d403a8bfd00ea2bc406ec03708ae188203ac03d0a162b3c03a8315065901d61968075009e3b0203ac32d00aa152c06e81b11ef237e48cc80751d8218bc6ad800b00a2014c30b823f056e194c33f84750db60f4c25e84e081bb00f4248832d0a1603743318699226e07943008707199d1a6668187071991198e5e691251759037619680dd233118065668d5e81bb037403a444388860c9a285c45723320cb2256cd27138110061a4842e865b2bec20083d708a60d6c19684910cc6019c1bb86b70d662bfc26184ad0afd1006248832d0c021244331832d0bc200e403384011cca130c0f2857f064e142c21e86448a1700e4597850b1ce60d1c8544401a0ce2cc2196c5e10cc60204248803d0a2a13540d881c50802114c1bb86bd0d76199c30b8dc9065a1b5476744ad895a0c9a196c5e1080200e41968b348803115c33180810a2a124401e85e1036213540e284010d323b3c0d883790d7a1aec33386171b921b5674a80671cbe3fec1a68327133212d44454699965e44dc0f290dd21a5198e01e80ae8c03449457f45e1807a293a248c49100aa30a2248c731092117261af86631eba28e226dc4db1471137e02084de8923015457b403d814a00f2236cb91092232521a7c603069d1006020906687830104196434f83ca3cf2196d0571d1900f6054803c82df05bc34f8bcc82df0d7c36a404588da0fcc1c590b6807b05bc01e804506660cb45fd83331dca30e2196c705162d0116022816f18310c561ad831482df05bc01e8333008a0cb45ee8401176d0cb6576816f807a05bc15e8333008a0cb41e0904520b60d7c1a790e30b92316a1e0d05b057a0f042f08b0f16aa17267e086b71a4e17222f0d05b06be0dcc35c86b70d32349c82a8b07163617260f58ee687832cbc5898b3108aa06bc38b8378865b00f40b782bd06660114196904516be0d7c1b986b90d324154578432d865a438c643434f862a320a196cb1316622c8c58481af023e2cbc3098e550781047e1af811f03d63d2217ac12f019905be01e804502de0bd4199834f065a3a3c1a744019dca2da21a7cbad0e622e3217ac16f208a05bc022835f05ea3e440f58e5c865b2e4c7728bcc85eb))))) (q (q (q (ReplayFast.packedGroup 6 0xf041e5802300ce14840a88127025a28c4340840f0102007421bc66f0c89103e46888c5119e410c463440b815e0f0403382d7015e0f041e583fb027e1c1472f43fb82a2049c518868107d70e9c60a43cb80ce020428a8ffb0aae43d4193834308c210cc76743c18a2a15021d4c11918a909fe48288f104fe23821d3c3a711ba23b413d88de867302bc09e9088863f0c7c443431b92d227844ee42fb8fde20341e8873285af1c1474e41b5916e246448b8a2f036a235a169c82b1f42232a163c3b107d20c9c2aa844c858333ec0fd41bf8f7606fc40742b5816e36ec1af8bb6841f083c60a428987d64282130c5550885015602a8c1484a71f5c13b87c08447115c685420f99f606540fdc1fb144a28720fdc1fb050a09fc50841fb940209ec50441cd84d2031a0d8c6d103fa15920d1cd5505963cf20cfc2d705a615920b7cc15074e23ac46f88ed208623720b1ceb701e9057e0be8d990bd600a40c3413591a24684462411f8686240a08cc8bd0b9e24a2088c7690eb20f2c38d4075946a2322035c06b14563092035cb59166a2d4c1308a5c80ab26f44f18285139501166678a2b16a500f682e8efb0645008e0118055184e01d4022807f1dfa0f9428a904d007a076c08c85f91e1e01ac139806b044a0b1c6bb82b280d70ac415782491aed00f6011803d14fa008c6068075008a1454826807f0c2618042368601004601aa04cc1eb013101ae3f18b70808b01d4022807f1dfa01ac36a8067033d01ae03f8efd07da05ba022c03d004629f40118bfb00ea01ac011860108120124022406b80462fec03a806b0c020444011803d0e06071403f8efd0af604d428e83e900ea008c60682b50fc6047a09ac07500fe3bf4088857b007a01ac30080230e06071409a8471181a058c0af8c0d097e2e120b1c11f02bf05546994135a2f239447eb411f81222f147b38b8480d7008c0354111804600f438181c5022201d437b807f1dfa0fbc1f883ed0046303478e85e51fae14f40b18cfb08c20e8c4d285b1051225da088c0230c02011204cc04f06d228dc319809a808b01143f18baa808b011434f8bc880d7306434f8c38808b00e43ff8c38804701d403f80550a2a0114309802300d615ac26b8483022232345c78c7d0132167462e4099822201540118075008a01ac01e8a9d09ae2e3c28a856b0906047c63f803b1d220bec23880990a81044601e802300aa29ec02a8023008a01d4088806a823f1454022807500d615ac241849b01324362088c4d7035a00e48038bc280d701540118bf9004601d4022805500d614540ed8f0f08e22734024803500fe184c051852520963302035c023007a015453d803d00aa01d40228023038a01fc30986010a4a044408f81b11ba201ac79c8115207614ec369411f996233b463a859d1779044602a802300ea01fc02286130c02149401e81c507ce044461681b11ba201ac79c86f7221614ec17f898c80d70154660402380ea01fc02286131dfa057c03a80450a2a413403f8613007a01ac01181db139a3c3c01a804908e204d40519131023e0d6c8258c5b138e2e3209ac49120962a6a011c515007a01d4022807f209a1804035861300462a8c5458a990b3a2982011c07500fe0114300806b0c26008c898811f06b6094c1b9411f990619dc5ca406b807a01d4022806b023e076c4e6804903f5047e03a807f0a2a0114826803d00d6028c309811f026a008c0d1406b80ea011428a806b04ea076c4e68f0f002a012423880a3041e06c40e6912d09be113c25a90ed064a041c193420f80721454826807f0c2606b41078bb119a213bc636420fa00e412c1ad855880d7180403580230e1607363f18bb6804701d403f8efd0a2a01141f183e50c26012478e830d073a103c205840d0dde150426490ff0046222468b834d07720ea40a882291aaa15a2035c6010fc62f72022c055008a2fe403a806b03b601fc77e820f039a057a107c045007a29d43008045180201d40358409006a083a081c5f70a8d01ae022805517f201d4111863d020601ac0cf4103808a00f4554804517fa011430080750446300403f8efd07d2147431e83d522620b0478e8fd707260c6c5ce810318c50c6e1be8b8a85832e74643803b21d50ad603f80491e3a1012111c223007a011453a422380ea05bc111406b80fe3bf4033806b0da9088e03a8045007a0ad45508c9b06b6028c1118b92856b180402290ab04a744c435e8667040e07ac5ce423983d62e52107d0eb16d1011601e8055047229ec11c8075008a076c10781cd007a01540518253102a2dba11cc03d00ea01140ed820f039a0ad411c8601081200d45418a790902412c1af8a708473011410782b500ea076c11c81cd8a2a01fc1ab83e903990ad619c8074847308e462186010cc600e43ff8bd0847300e401e823904a606c48038b6d0072419a129c03916ee3bc48034239807a01d4022820f0a2a01fc1ab83e90a3a076c03386c7099216342fb85450aae397c21f8716841f00f402a820f14f600f41078a7f007a01d4022820f067201fc77e815f1f9608e41bb86bd0cce028c54181af0782403c532423995a244b4558420f80aa094c614825300ea01140ed805504723da47498471014614940d6820f04c2088c5d4423980ea011419c8253007201d402a80a30472188426d8ba884a701d4022833900ea) (q (ReplayFast.packedGroup 6 0x4f426580cb0182057c692816320f6384416b80ba8197129c0ae85150a4214fc0588a3105ae05ba01ec055014a008c00e84a702ba03a401184a90742018428a80f901e203d40dd807b0b6a402419180cb071a00f46ee90f71ffa0fb413480f681eb008c80080610086145403e80c102be1c7483d831901ea28c409240f98046129c0ae85150a7e02c451882d707d503c604180ed94621d9a065c061008601f4191816d0196424205dc2c118290156011801d094e057405d80b1023628c402a8d8f0046057425380b10a7214ec057813f00ce200c13580eb826a305202ac01d0046129c02a821d02e6061411480af0102019c375864480ab007405d8539015e01541e583fa80d701ac61f40bb803a008c0ae84a7017603a6058811a8183006484540bb817601d446640bb8046057400e84a7095202c40c18171015e0204033803321ee1c5a058c0830979027e27980f280eb28d460a405d8a7a043c00d403d833e0722016c4cb00790076011801d005a015403b805d0a7a3e2400d405d803a00b402a806100f20c8c12c814d201215542ab84cb004601dc753806d028605840a5813d01b234941d082d900ba28c42bd81b51c2233ea02ec0c10a2a01d410e8585043501560a180230a2a02bc19c814b027a019c72f855721ea0c9c1a18d711d3e09343ca84b30b6e3a241368a3107d500b600e802d00ee008c1e081430086027c5188079120500b61e0801d0286008c0ae80af067204f40408e0d1cbe07e412a80551462240c1a185eb097100760118515003a178c02e80fd0236051c0a48083005a14f431e8fd50bd603b42eb81951d3e02ec05280f919f602c205dc0af062a079460a80b1017633f45a48de914f902ee7e58c551bd22c12058c9c5137a09dc4e5402d80ba046c04181490272007401185150162010c03080a501d202ec0dd8f6d1b42063c01681cc81d3018401180431d4e046c041807d021e0e84011811b01061454279878722921a4c38e40b18a2a017409c811b01fa007401180af062a019c20781f91c1a02c40e387db0176040400c909c8177020c28a80bb02d102c6041810f00461454041815d09e616e407d863d0bd6167c88f84b90e2e0c647dd8cfb01d1017600e802300ba02c429e825701d6010c0dd8da1031e00b401485eb1d1203c4147813f01e628c416940f18a2a0074058853d004601740758043037636840c780291faa018403d832301e2133421f843302a103c6058801d0046017407581bb00f606dc31e80f107b103e66068c11080e2e8c6559045164d03ae057899b01020f2c32281510262049c26640b180ba007401180b1037601ec05280eb03460b92075c06106460eac01181bb1b4206dc0d489031462020c07c80f107aa0fb40a8844f146a03aa077cbed15fd03ae6068c1106b60dd435e86b70cce1acc103834f085d02c600e805d0046145405781c700ce02c47f18e0d133641e409383ed07b103a667e866115fd02c651880b10d62047a058c081086e05a202ec01d0046017429e801b1b1a17ac00b80290315017600e903700460174021801d013e28c41d4409f8106043c041851509e60b3c3c385eb018e03cc0cf85ab013e159202ec0af003a02042f58515004605742078e0d00aa08cc25c834280ab049c83c80f307de17541d284f2803b008c10780610782017408d81470272052400e807b2012155c2aa80b11b860154041804302d6186401980e905b1015667d8054803b046c03080231d4e00742d285c30b7608942c0826d182a18f4160401d8742046c0118075003a418c76580fb111a370c67d831b18a900760418515003a02ee0758fd480eb020c0ae85150b663adc7ea405d8782083c0308023008601b40b0851500ba169403a8a31017601f4077814f027e09241728d55059615a422181b48177018402180bb02d601ec1aa832321ee00ca077c0610046010c03e8515182a28c462a82450aae0c64094827f022203bc2bd8fd484ff20cc47b88fc81df09ec0774129948a2482077c8b5040a234a03ac05d041e03bc05d807b00ea3052077c05d0b4a0f0410780610046010c03e8c1518aa28d41228555063203bc517907719f503be230814107da113202ec20f01de09fc02e807b1b0a04a202ec27f027e053c0778a310046083c02183c100c2145400d807d1b3a01747ea89910af6305462a88f3048a110e67d8319089509fe0778a31041e008c030827f076701ec19190f7057f30541d98169057d0ece3b68749050a1d3a13fca310046010c0c680291dfa15ec1f540ef841e02940774129982a28d413f40f1825200f2058c08300c205a477e80f101620b6484840ef8106008c753815d1dfa18f41d08cfb1d6e11842d9899102a203bc0fd8c0d18220de41ad86b90d6e0ecc314865d1a4e2e7c3df8b22839b1e1c07d888d018e159413481fc824b20fc48383c5121d03e60218515024a03d42799091033e073407b40f581ea03e43c38daf0b21103e0cf9088881723ec45e820511b10b5e4468d6d04d5083e011815d0a2a02bc04083c107960b5c74f8ecf09660e242c685b10816046c0a3863d01da083a205c02305ae3a7c1e080af0a2a0204767838902ba12cc2c685b11c320f2c1fd813f1336455c72f84f30aae03cc518824518a90b5e05783c100ce102c22182d7081d110e124813f1aaa397a207c5a5015e) (ReplayFast.packedGroup 6 0x22e00182bd0a2a003c01480230036010c0c687d106a60184753808b0292053420f807d0726023408880ff147631c2007c07f01022bb45888b5900f2003a046c35301020c648658569045a1df2045c35300fe020420e841901fa04e41c985b11ade109461f82b516b101e603f808103d62bb2016c02300ee015400182bd0a2a00b40c0853b05ae305412987b8805b008c016817b182a1e9c3ce82850f3100b60168c150f4e1e7413d879a805b1ff401640778046006c05280030a2a05747258fd500aa0af41f283e31ffa3b5c7538c15187e01741bc86b90c522c147e4808b01fe31c2035cbf301fe2c1202ec45516b2335c8228bd680ab006c0118ea70006057428a81d706e217e43ba84a70dde3bf403081170566107c0bd8d6f064e155c016c79d0f0a08143cb401b8006006c02e8612803b0b9c0d8401b803a000c00d8023045a01ac0ec80550b0a01da00ec023003601ac0ec800302ba00b40e3801d07c61bbc03bc3b91c9e0d0c7e980ae803b008c0ec801c805b008c00d806b000614540ec80550bea393c2a0834300ee3bec01680af229e0c9203bc5850452085c1dc8f010645015601181d90006057402a406b8046000c28a815d0a8e392c02ec08101190156377801d8c8a02ba00dc023094e000c0ae86ef01d1000e0118055003a075c0018ea702ba006c1d0807901b20174035860d026601dc2c683b11e8501de28a85f304ce0a22035c1d702b601846928231025e0ed4066832300f63b2a00dc4610035017610c85f70b65006e67d8055004600740eb801b00f6274a015c9d910c5006e01180551d4e000c00e8043074211840eb818b0052006c6c0821900c2057428a85471dfa17cc2c6838b0e420c8a001c02300aa129c00e81030b7a000c02e8ea70a2a03ac7ea83a1029e04fc0138f0d0056112202ec02301520574253804301623a9c02e806b036e0184052851501d63f5401380770be614e47fe83b10202188c21d81b080ef145403080eb1faa009c0bd81d71f020acc15581450276033416380f880d7075c28a80eb1faa009c014818707423c347fe85f305120a4c01e874280bb008c0eb80a902ba129c02180b11d4e145402e817b036e01ac29c80fb01d60aac7fe86f51ae61bfc1da823080d7008c753804302ba129c05881d7015201740b6817b0a2a15142f980f1004e0d4c37a8273055201dc03d8139019a347202ec1d70a2a03ac7ea8029030e0e8402e853901f63ff401e828905262f8a02ec545054a00f45f14003804600742538055020616f400184610176008c0eb8cfb02da05ec17080a500d614e405482a302ba129c058828d00ba00f43ad40bb85c2008c0218061014a075c7538515029633ec1d08147027e01ac29c80bb05f605cc8ce80328177010c0878061014a400406082b10c4607f46bd8fae80d7075c28a806b0a89000e23080f5004600740eb805519f605842908539000605ec0b682ab1af601743e9880f1026171c0df405d9dfa177c07840038a72008c00e81d700aa33ec25381030b7a02a40ae80b100c21e8477e83d501ae08b405d8cfb05560acc12e80fd187e0de435c864300ba000c0728bf281af010c030815d094e02c4753811f0742183c05d8ddd01ae1a5208fc1d7030e0aac01482730bbe3bf2087c0610996349403e40f5803a03d401141038fca03660dd821505c6036412d40f99ffa099c84840f599f6075c4ef4055803a015407a85150046075c2a385f30bee05742c683e901d103d602a8023003a03d407c4101833e183422640fb87620fa42238fd5088a007c13040f982fe02ba07ad0f3004503ae1f4825080f33604448801a80d300ec01f8a4e80ab01e4011801d03ae145402a85470be601a4074c5151faa1914046c07f015d015600e802321e6008c03c84a908e2015203cc023003a075c0ae851501063bf41f783f11d6e3ff4081406987e60e2c1c48e9f06860c8c7cb80691c6208547f18d1c80d73dfc0d8405d8c520234582405580d600f68af8bf2803b0074054801d00fe3bf4011803d00aa0fa403c4055807a008c2548343007a015429c8023003a076403f8efd1dda042c2bd814701d2169402e40e9899600f402a85390046145400e81d900fe3bf4776810b0af6050c0518fed028e129c02e821d0452089405d81fd1c860c7c2b4405d937e305202ac0230a2a00740ec807f1dfa3bb40518047007a129c2a285eb1ffa0e3c3c383890716050c7f68695070615940fe82250b7900f600e807f0046011c0ec8eed0a2a3b5c2a184050bd601740a38d8d1fc638341a18c15139226ec13b89c2803b008c02a8043003a129c0ae803d1b1e03a429d8539028e02c40a58a3101ea01ec0c380291dfa15ec07540f580460574253804301620184191807d21ee05b426e40e9807a008c00e84a71482008c00e8055007a02940748a31029e051c25481d501ea145417384a702ba07f4335830f1df903d61d08be281e3018402180330aa23bf2074c4a702ba02c201ec05500c2008c021801d094e057401e85a5043a05ec677822900fa45a4058811b146202ec065c7690eaa0f4438d40bb8c1e19bc77e403d80aa008c021801d094e057401e853b0162046c51880bb030e00a477e8c150af609e205dc15d094e02c429c8061076501e628e8ffc807b0154011801d094e057428a803d0286170403b8079029a))) (q (ReplayFast.packedGroup 6 0x5ae054812f987e313c7ca8b04817f435c71785710c6a09ec05f40d9821203640978c2082d343e473d412f81b204bc622414580023512097cc4f025e0d6c05e80d9028a05a41ad83770d6e349c73480011ffd05a67778a6e828b02a4627812f01b20d6c7be8b00825f30ec06cc109028a306c627812f028a042406c80a308a60bca0b1c25d041a044c1564145828a02f40978c4f06b603640548f5f14d200ec36e848682bf3d7c5dc414582be04be0848c19186a02f40978c4f028a05a45334145989e0ba41b483d70a1a07ac35a800b039504d602784e0825f02a406cc0d9026a0424097813b80c6305a097c0d9189e04d405e8f9505d2018c59c845302dd036609a8c4f01b202f40b180d9017a04d46278fc90c4e1a8c0978e8f01b3036409a8109189e2cac65a8361014a073c5d54135828a04ec05e8135189e05ac57384551e4505ae09d813502bf148c6274145827604d47ca8c4e8277051409a8c4f021204ec59683770d6e02940b58ae0827704d462781090276306a0a2c135189e051405e8f950a463d7c5734145826a313c0848145165a0ddc35c83d708a60d6c796816d10150516627813502120d6c09d8aaf006e464a09dc35b08a60f5c1bb8dcd0d72001c796413581b204246278135066604ec05e8af91f9218bc31386cb1a4e30f45b88367031219f209ac109189e306405e82e9026a2d1c5728b4508fa0da4356413b965602940ca40d98212313c0c280d902be294a06cc19701b20224315869b027639cc0a24197965606560998baa830b042405e8c188167413428d83e700fe40747278f41231a02ca0bdcfd7132a11c41e884e28213042462b416f80c6143479186bf1771042608480a902dd04260b78c3f189e042422a80a300c605d67918bc2821305bc61f8c4f02120cac44c847106b60612084c16f02f605d461f8109189d0626387842b1e5504260e281152076028c1fa808506b6077c13a845506ea1af433381091e4606247f44109a262268445e820b029a050442e8933047e0ae434686470211063e5c9847f179905ee0b78c3f189e0d6c0bd832b113211c40c2c4551fd105ee0ba817b187e313c0e284551e4614341ad8fe9030a0626536847f14c1061689887930d7e2dca0bac17b02de433461f8c4f06b6064c0c28115207611541ba86b91b8a3c8c1018a711e462dac0ba81b316ed06160b7817b219a30fc627845506b60dd435d8dc90d72371436081930a1a3c8c0c2817f16e506165d28ba314c606cc7588fb082ff14b437d868682eb37cc1438285117a05d4474417b814605ba0b9c06315ed059e0d7847f02cd05be5828c4f187e0d6c22a8fc11b9a1ae405b8007050105b632e8f2d00263ca405781411ce905ae1eb850d039600346864169986a051c5b8415f95ca013c0af413b978a0da409d416395ca2cdc02d815f968a072c572413b82762d120adc47f1f89051e02781ca828b04cc533413b839e2f1209acb7102670da40e7412f99be399c5e24129840e01cc0f481e701a234b2093c39b024b463470b9190824300047c1411f8656130c3c68198821f12cc244410d870e040e1dc8229045a04b4080cd5909f9015e28481f306d60aec0d38d450e1e1c54795823d0a9a065c7f98057058a3a5a07dc061220623fa07cc4a50a8103c628980f1203503d6027828a81e31bc42a7402b824200aa075c83f12520f4448340e984c60952072c10d2059036601b803f1559035e1a883e507c63ff42a040cd99f6277a02ac0551851030626a83be81670f8c05940bb893a100a046d185000501f61f48f0c80f719cc168407780063b32030c32b08dd0176495801c80ab444c57b40438b06161c2fe402d9b960de2014c31109e5008e08d83a680370e3c2c6400380061cfa007c5a107fe09f2001c0230006003c261857f0ba215ac28a8da7093a057400d833d03121404127859f1e0245dc2c6401b8ad614542618510801f000c2b58515004612742a040038a2a003c00d8003005217c42fa802302ba16341d883e10c26009c786841301f6040420b8393216e1f442fc807f1d4e0af46928111062e28ec58240298006008c00786130052009c00d8ea7057a057428a905b1caa09ac14483e108b610646ea8e550086050c09c82f51ca6424404684890319003e00d80230006057428a800f005a17d42f88e4b0dde163401480610086051c0a7841b070e0a74191807b031a14fc0c3402d8006003c016814705d900b628a800300460f9400d83e31ffa003c15e837104de057437780a501523a9c0a3814f084216c460a8c3f00ba23cc18b8e271609003e00d802d004601dc01480550086003c29c853d031e062c1258da0801f006c001802d0bea008c0ae85f10b1a015403b82bd06a600a401380811d4e14543e88c150116003c209814d072201f403d87e680fb0184021818d00fa368418c80b1844e1c72007c00f01621f9c03d89ab0632202441183c7100102c66888cdb1f2a33f2045c53f0f4900b603b8055004614540168547011605d460a8027003601840118ea700060af403d800f064602c40a49085057d02c660a835300fe020420c8d6f0b0209c43dc81fb00ba38ca045c05500ee00b460a80290046006c021818d0fa2000c28a82910a820d4c0308ea7057a003c0458555064e02340a4841f072628ec66d8c7101fe1d02046c7a90831) (q (ReplayFast.packedGroup 6 0x1c1b68003010201c4081906b00ed040e682912916a101c61b6800301020d74038807780ee3d941ce8ecf0dde103424985770a8103ee1a6815080ef07148988067010201dc87a832701f6397c74e8ffb069a106a07dcddd06da000c6ac83b90b0a0f8c76780fb0606040c22786d70aee16ec4d58b5e82071064297853712d503ee1868467006501de040836d0006019c0d080fb003201dc72f8e9d1ff602d4325842121da0f8c1a685770bea077478e8edc80ef000c2348f9f1ace06942c1807703fe0b340ee8225059217e408b810881f7019c040900b061a3aec6b38e9c80e30d7489480fb02aa2c62003c00706da000c032845706f21ae431481cc800f00d4014835d06da000c7bb80710d72144c87880070cba1afc0db407186ba44c47bb86b90d6e1aec32e8dc900e200348788f15036d00d6014801111fe0cac7e9838706da000c0814029814600441b68003226e079401a80c309523a7c86681df005103ee1ae9129169a06cc86d402980522c0c6f48c528053012c033808106ba3ddc35c86bd0cba1b2c83f84b5064e0ec40148153006500d61b6913703ca000c00880fb036200d45a890e7193d00d600881b1226e079485586b90d7a18a433380352262081a01ac36d0006438401a81cd81122c0a0d8c0fb06ba06c425b90f1163103ee1b68003010203ec0fd41b18c921ae425b858f15e1004610b80bd039a06c4610804700fe02f41b680031dda07642048115021608647fc821b1846004435b8d271cf619b210dcbad199232ac2ce8c6880230ddc5d78c11002231aa10cc0bd06da000c11a82010a3209c410d8249195e08646374249817a1924118c6b71a4e39ec5b6421b995631a410cc25f1365085e05181b186da02bc05e8c2106da000c05e8217166600dc04486290d7208647fc81b106e908661b68003017a42ac10d8ccc842f0d7405e90f115e9073605e8c21017a2fdc05e836d000612dc61141bf971a43a4642412189863a0445883b8817b04847af80bc824306fc7e180bd82420db405e8b7c837f2a14090c1bf00c629ec1b68003037e2a1c0e68121022a3bb40df821704322aa41ae82e914e203c60f686e301e210ac73b4219839a04841b68003041a06fc56a41c983920dda10bc0a3039904860e680a3037e29fc1ae812114bd073610b81bf0399085e2d68a4f037f092410b821904a60db400181151dda018c1188c91035a148433b80a3037d094e1b6800300c608c45a04251a1d22dba125c06306da000c618424986da000c1258251028a09241188219022a3bb41b986b70d76349c6e4825314722df212bd0d716f5094e86b8b9a84a3092410c836d0006083603f83e106ae145c28c811508b608341b1424da0d60dca125c0a304930db40018231042e2c0a122c4b71725086610c823180761484174835d1eee462424386b90d7a199c365865d203616642898231070a1aba118c1ed20fe081c26c8230842f018c1b680030076406467b821700764104122836d00062dea10bc24906da000c10d821720e9092610c82458076406210cc21906da000c623421980760db400182188463143c357854f0a9a17342318e9a84430d7c1ad8a6a843719a404085190006443c89b4219a0d63e9a10bc35d06b6344a10ac1151baa440403f85fa841f0d7c1ae8bce841b0ec42ee410180ce02042e59137227a156c8bb40c380ce393c02580811d3e0c4c7b285ff1d9e207c8b08229045a030c08041fb80ce44dc04083e11d9e11a419383b11e063b7c2fa905b0aee152205ac3151cbe04b40a08139016a106a0fcc04921c201fc1f08ecf06562264828848f0a3e045422d85d307f907de6f7832b002a007c1838e23023d05be08b903c814308841ce83dc80cb00e4602402187c2020428e836d0142008400a80651c460c1c1868dfd06823efc2788e570c5e159c1c886e7087205ba05ac06701020e6c05a83b900660c047e941e988aa2d52095c12b1edd079e22a8df083bf3f8c70d409b9a4e1acc04d842f03ca42620eac0df14e507361b68003150d07266da835b08a610c20dfcbc100062efa0ddc32b1132123c828807f0332047c28e848880230f6c1ae8513037618d432186af0022400a0ddc04f03ee3f1a0dbcb5720362c6a0a2c35b028906d60f68bda8363115466a41a78bd21b9472041a380ae02220cfd0b71bba1e1a0cac579000615da02bc62f00ae189a0c4c35f06b62ba2054cf5f15c502960548c3f014a2c1400185ad18b1029662b8c3f031202940ca4189987e02940c48b7c832f3d7c57041959ebe2bb20c4c35f039d05be295830c82db07ac703416b80c630c2090c1211f4d05161af8fa4825f07cc1b585130b1e182431a814482130ab415781d7043d03660f68d42817f042409780bf1841004e286835b1f821ae42be865d0026074a05fc16f014605ac06c816f02da04bc08480bf203a321c55b8185873e2eda05fc16b021205b40978c4f06b62adc5db8c15009e02fa0b7c16b189e0d6c0b6812f02122adc8948b3480af199c3658d2700ad05b6052816b189e04bc084845505e505ae0848c19025f02f40978b79187e04bc0b58c4f06b62b6425690d682d7313c61f812f06b602a422a836f0d7218a47e48b00825f30fc06c8c4f025e05ac0b6835b017a0ba4538803b0a1a15f41b9848707be1ae41c98b891b8a42f20b6cf5f187d) (ReplayFast.packedGroup 6 0x1c3c9845721562b4c4d086b90292371445e83f92149017e008800721561ae432e80d5012211fc2e484848043071439840118042054c050805f002207dc0b940118042054c0318af7000e0044010815300c2062402f8d0706ea1aec6e486b91b8a1adc050832b098637bc0cc811f1bc601341d5830b22de11c405a80cd01360d2429340cd9fca2b7a05acae9163617245a5406180c600840a9805f01421c1c57b405f82a6437c010815300c62bdc0a980a1219a054c05080cd065643d40d084c7096a0044010805f00c202d2066c007004200440a9836d01420cac29081e121ea131c25a806700be3fec2ba80cc824742942ca812282af080c7d581650bc646520a9c1530146001c7af815681531ae435e8dc50cba1b2c0544157817a2eda0a9c0a302a6018c0038f5f1785054e00880070a420db41959051023e01262ba80be802301241b680af00220124050832b21ea12d489b81e50e0e008400384bb160504ee44b90aa80bf0794003852103c207fc0e0800712ce12ec0d68b1e8093017c024901d000e148410a40498146012405e81850275012602f807f0022012419583070b360c24247918d002207e402fc0071ebe028c02f80111c0202f40038bad21561ae46e28f53173e044c806405f8146004402f81bb027606b401c9007017a06b401c8007175a14340aa8457215637cc35c82db1b8a194432e8e41040605947d58b9f0bc6058a09dc0bd000e3d7c5c6405f8146017c09d84b7017a06fa09dc0bd176a33342e48c848207327c1cf8bce81ab001c0488039035a195a048c0070b262e6a02fc011000e1484024832b0612127c247830700fe12cc1d1851f07120d5a008c02100c6004402f809115c643a45a040918122017c008800701aa04ec1ae81151baa178c20a40d580220352048c05f002202f40318091175243a465f409180be0044081815300c602445dc901119150246031809108ae05a20a9c1030277018c5e0839f1921040e031800706da128c4db8393032638ec1b986b90d6e1b046e28d27020639ec5dc90a71741040e0038ce90d1e32ca06ac4d5017a018c003836d02c238ec1b986b90d7a371432e86cb02d602a669882030b2a19d483f8157024500460108063000e035405480d5020602f403180070022054a06ac1030042018c003836d0102028c0508e2305ee2c5401c81ad01aa195c0f284711b0e0054186410380be040c09d41539ebe2ea209dc06302be001a086c00706ea1ae43608dc502fd040e22b805f00c605d4003405f814605cc010c021010a043401b80890c521ae40318f27178500860108037011218a435c8085021a018c39a40218206021405080210946012c040813b1c9e017c87d830d070e385a09dc085006e022431486b9021a018c1bc845719d5040e042810d006e022431486b91eee05aa010d0c5021a02840408007026205ac08183e10cd2172c2f785070041040e6fe86290d72040c03190ab191504361b680af01421c1c8359128814302f409d80bd000e02840cb80bd014237f431486b91e4e2eda050c0bd166a02f4050810d017a44dc6fe81310c521ae4033808106f23374014870d08ae333a091c6cf1fe1043605e90c515e9040e6fe862b1b92439c0f281ad006e38946c340a19bfa18a435c837306b6335a02bc0571bf9001e03180a1000e2afa061c36d1c7644a2050c063000e30bc003824b0142018c00380a304a10286003824b000e018c2d68af6812312dc5c74007800e2a22008c07f0a69001e00880071f862de2008c0110206030c895913922620df4003836d00060044061912b0206012489c8409038a44c4100810d041a04540508091089e053c6f98577182a102c141897a81230db400181ed17aa2e9c22a8090821b44e489581c506da000c0864103800e004406180490812040c77681d90292042c7e1836d0006048c0a981ed179d054e85586b716f641ac5b58e2916cd048e5b9836d0006080422b89b48207001c1b680030022030c8959131009210240a980dd03d6040c22b90ab0d721af435d86c10c2e372403981231be605ec1c983d11c6e3f5a0bdc1ed17aa0a545d34091934225a46f980910a7a22dc14389a4824707ac00880c32256001c03f851906da000c06e81c52262012420482010206115c85586bd0d76185c6e4807301a2034c091818b1315048e21181490282053c2bb840b1266261416181230c9e1a440bd8e191d1226bc4d882870481062e067818b08e20bfc27183d11325062e4d0807f133a25a46f980910a6214f416d88b71d9e26940a88595050e110439b89a682a70db40018011018644ac1b68007038a0804898810d8aee25c2081c245179d03760f581b481870db405780078146001a014c6710bdd001e00380291602343c89440718096393c03380810aae154c1938ecf1bba207c377403583c244c40e2896a805300a489b8081002200d4334855d21f500d6003801100ce00a46f7913703ca00d45ad80dd1a1100d66f48b008053001c89b81e5002200a4866807106ba00d403bc1b31cdd01c65b08de91a2900d68628b5a80530db489b800703c200a40ef8573226225aa014c00703c20db4008832b0aea2752003c0a300520044003836d0006012c8668e9f0952030c033911d006a043419340359ad63464267818d0316089c2d881d70439001e0148011006a)))) (q (q (ReplayFast.packedGroup 6 0x1a1457f40b786d6036205ac051025e2c8480880ad14b902ce0d180a080a302bc028800a815f02b405240a980960c841948fe1076244cc7244093864a445c00a8fe0808f0ca4724804b06423f8424b8387077208bc26788b0800f1eac3d683c90e4500060d7800700020272003c1af03e6001a010c45901710046010804701560042023c02115f500b659690b905f900860108b05015600b408a800b008e01267768050808f002c2a58049022a44046ea85a900a2011c80e8093000a02a46ed812a815339ec31a865d1bd6019a028d01100a100160028c0c8147001452940a1800a2b1a048c005192d023e0028c3a810f00145614081800a2ab203fc005198901de0028cc280e7001460c4071800a30da037c005187d019e0028be880cb00145624063800a3382030c0051571017e0028ac080b3001464a4053800a2a7a028c00517f500d60028b2a805b00145b84021815a0014037400b800a29f2003c09d040e002c0038664802744740874011800a30d2004c00515f1001e3288166800b0db4052800900c629ec002835b00122a04003800506be004c004805314bd001e0048acf08ae00141ad80110012001c01a822115960de435c80210c52197401683f6806b00141af80110012001c01a8a69226e07941bc86b90c52197485f4035800a0d7c0048a5f226e079400283470022002401080fd07ee0a7c12e919703a100863308010800b001400380090022073c52f400580c6002453d8035004218c41fa8011000e022400283730d7219746e2850d01be0142029c08102620f8438685ef226d00d60048acf08ae00d2028d0bf03a6023c1014035800e00441ba86b90c52197400481d5005b0c540f290be804302dc0084013802616b4008401380122b6a008c0110012001c7af8a5e8023028c52e8009817a018c0088013004200245948cbb036644a40718de91c9a0d6c5d481e5009a361c65c4009800e00b401b8dfd0c5e18ac32f8dc9001206cc6ad91291bd23854039823f0c820adc005805100a6186c34584fb05bd002605e802d001200840088bb1006e4102004c007017a00b46fe862b1b92189c691862f0dce00dc01080350366356c8948de91c2a01cc11f8345068e0d6c32081e5056e002402880530a4e397c89b831508f60474635808701ce19fc07082870e2217b201ac0bd0042004466d402d8042004c05e8b34804300840618021002605ca010c36d002602bc01680070a420db40108059006a393c02f8071017d017e03380811cbe0504096813900be2224377918d083501660108011000e14841b680298ae602fa010c02d00ce020401080130022001c1b6913700b200a4334405980ce44dc04083e11d9e11a419383b10a4215cc02c8e4f03be19a416a85d903fe12ac11386de80b31484032402d80420db402c8de9005a079489b8cfa80b3004c02c81e706f21ae435e86bb1b8a199c6e48afb004206cc0398207041608fc0f28e5f023a00840d980730026001c0688afd039214346988203211e0eb412184731e3501660098afb226e079401081b302750086008806100b20084030c0070102018403b80371bfa3d3431783470dce149c238807f1c9e26dc1cd812520d501fe01b8f4d06b600448988c011abe079489b8c4a80ef004c00880610102001c01a8e4f00ee04045aa81e906b63fa42388127136d01de01a81610026004405e8063000e2d741ae80a91eed00d60098011000e14841b68195006901962b9803480c301846fe86290d720de4008822280c300440098b5e80bf0ee41a6842680b300dc8208b768043004c00880071ebe2baa009c0bd00c6004c60b800706da004c71d83730d72371400886fc8027004c7af8006802702f40518b6d000e3d7c00380210146016402f901d16d6148410a8b7501662d9c12f801280bf028c008913106fa017c0038d4d16d1017e0088b7680b3001c7af80a316e6016400390ab08ae1ae43608dc502fe06cc22b90ab1be61af435d86671b9204a202cc0110146019402f80071ebe018402c8bcc80cb028c0088007032644c46008039200e2f34089815508ae42ac6f986b905b63714328865d02ad01860038f5f1ea62f3202fc0071ebe2e9202cc6e70d7a42aa009c3df002500861b680070a42004405e857300be028c010806106ba019480e8115040208d446c8077017a001c1ae8011176232b40278059230e15c2032c011000e14840e29131095e26a48748b9680c300840518060804301941ae8021036607b4737402180ca0d7405180bd00420584003801100c603747bb86e11cde12ec35c81ab1b8a048a032c05f0146001c03f811500ca02440a283730d6e349c12b409187c2375476785e32129019637386bd0499008602f836d000e14840088573022a00847bb86b91b8a42942f18dd5017d0086008836d000e14842b980bf0146017c0088091000e0db429085730042071488082ff00ca056c8758b9a812300448988c01100a2f6a02fc0a300be018405e82311eed018605e80071ebe2ed202fc0a30022017c10783730d7a1adc3338d2700c239ec5e681b323010186341800680bf028c02f806103260d7422b8169021a2daa030c0a300be064c003845721561ae43608dc502fe3d7c5d3405f8022001c02f81031eee1ae435b8dc51a4e39ec0c78f1680bf0db400880070a4215cc89881c500be) (q (ReplayFast.packedGroup 6 0x3142017c009015e2a12014c08f0013004c04a8009007600c426a8029005e013c0248d911bfa189c3158d271b92012c6958fe50471012e7f28c8c8093000403183651bfa374c32c862f0c4e034c06881f103de1b9c351867b1f5a1b640bb402f809202b40178abc80930294043403b8012004c018801100e2047c185847103320cac8b78de31bde01341d584c303ee00440578369007637f432c862703ca1acc2b486031a3e33ec200403b80be014c1eb84511ef2026c3134031801200a40189171189500c60578a8080530da40e780088023130c049400996b2004400480ad028e293a008c013001200442b783351b221e0c58c80ad169629541b480f480232bf4009800906d202b452e801100522ce469486ab0c76435a014c0130012117c0148b43066e2c42008c0ad14ba2d4c22f83290f0600a4018801122620da423a40318652012c72484971fc20e6c05e801f0fbe1bcc192832307a6155c68b807910d500a60418f6b016a146c05e401380263084009802900da00c401d8049005e305a024c45d223100ee0098029015200ea018c029002600c4028804919a5015e283918280a304cc2cb8cbc807700ec60f4049805e32e2018c029002601b401880490cf20134610833314f201440e58c1c80a30254664836904261962024c0ad00922acc66c8cd1028e332a024c0ad007745c453c40318052004c036845f015a44640188ab519a6336401cc1b3006e0262018c06d08be44640568029002600c48b8813319a100c60998ab080532bd4009c06d006200a402480510026025c3768c2e802701b401880290092014401d80891476374c317862707260f1432f86a31cc600e422e8f6b02de2f9c009816d18150146028809708ba00ec1f0911905ba187c8368a3680a300ec3d88089147636e46e9862b07260e541cc847108ee034c06883cf1b9228dc0d481ab0372419422e8e55207a04dc7b5816f05322fbc0f1819113890126018802900da012402b8c2f189a450402840578076022451d8dd3078a189c3518e631a4e0e4c01c845f1ed630ac5d98be6809300c4014806d0092015c04bd0711475015e024803b009e117c88c8c5100a206cc775405184223132024c03b0f62022451d8db90c4e18ac1c984711a4e372451b81a90372419422f8f6b18962ecc5f74029806201b4024802908ba013c0288057167e2d3c1cb8e73114e1a5c5ad856f2275015e028845d0f622bdc57f856f22761a5c7398afa80a300ec57b83650df2187434b82f90e3e0562014c0490062014457d80291ce50146036845f0062012401d8af706ca00a417c83931ed63aa430e81590d5618ec04b8f3080531a5c0148d2704210126580806d009215bc1978fdf065e3a042b7878302420e1c1328afa809300c43d88afe806302a454280a9019e01b4018804900a23a3c02b40518dda29ea024c6cd08ba4464541403180a200c402440518d9a03842b7832f0cf21e0c026805081c304cc56840cf949e02a6056806d815201b429940058106001432640b7819e0e4c1e782fa816b020c1f383568167158418c8fd8814702fc28a80cd054e1502050c0bf0a2a019c1ac81d71f0102761c4806081231ba428240858b4e11942584081886a10f434a407f8932360c05885be80ef127429f8edb04f101ce0ee8f8080cf09f42d08f7e80cb0cbc6b040619fba03e41d1405988160dfc47c88d7040a22da02bca55005e2aea028ca7f03962a02024cc2b06d2004a010ce4720a60082023c45907c2387480b40399d1e00bc61440359cce3102014c6970d42349c7048fc91d322cea009cc2f039e2bda008c03915e100361948fe100260c22005c7f3196d00161f783f11ffa3db2000c12f000202ac5824001800a01440048fed03b2002c00080950a9608040f6807108a226d2005c095025e0042002c0b50156025401a808500220014052800b21620282005c095010a0044000800d05d214243c886971ce6002a006d0b1010d001604a8035010a004400080a5000a01dc03f8147010100160528095006a02140088001001a064c00280e10a96021c05083d708a2011c014400d8002025401a808500220034027809d035a01640e58090801b025401a8085002200041b580870142014c0e5800d01e1011e284836b034e3dcc1c982eb20a20cac0304035812a011c05280350166028c008403580fe00d402b8080800302d40558065000202d4024811303b640ec03940498152000405a80b700ce042c02440b79cf618d432e8deb0009000605a80ab0002019604a80b5010a004485880a8800302d40558095016a021400880af08460004040807f1cf618d431c8dc50cce1b2c8538064800302d4057842301c60014089900d000239ec31a86391b8a197433386cb00ca406c048406583e614243878529047a08247c787130c0d00061b580a100a614240008e6d08f202dc03284b500c201346f640e3816a025404280110152038673d86351b8a429c04740b5812a04bc05a40b3807e07cc1b586590165026e1b4809a81bf162425040938652024a06ec351223d03661f780e481ab0a6c00140cd9a92000a061cd4f000502fe2b68002817b0e748c640b5808e00440578af52162293a051c0352162028a023c12f008d02a6052800a808f02d40048d9100220fd42a580bd0152011c57b40a98a962bdc6c880a8817b) (ReplayFast.packedGroup 6 0x3746d383571efe1db43a6876920861d3a00ec0090006001405f851500ca002400dc0bf0a2a3b14619400580160fd40048003017e14540468005003603342a0801d1efe08ac1128da709a2010c0eb81c3015a0cfc0608c010fc62a0a00ec009017e000c28a800b07ea0234002801b0a82033404a80d50da2450c02181d71b6202b419f80c11d8a30b200dc0bf0a2a028413e85a100620ffa002c009011a002c1fa83a1000602fc28a80ad003a00142a08f7f045a089406d801b014636a4011401b8012145405f8003003a00142a08f7f1b4e132411680ad044a036c7f184ff0a1617442f180cd1af6023400583f502a2113c1bd8fbb005a2a0c077804f03ae17dc600858d01b2138411d4005803a002400180bf015a023400583f50742145400d8f810bc617447bf850b09fe169c11682251b4e3f8c06d84c9010a16340be8005006a175c014403588e20fd40a8844f06f6240c11d87a500d20e5c17e83570d3a0f54361401b803a002400180ad011a002c1fa83a10a2a02540bc8037003600e408d808306ae0ffc1f7803480730254004800b07ea007400180bf015a05e4046803700360e8428a81d720be184411682251b4e036c26484b10b0a008a01bc0bf0a2a24ac173905f07fe075c018401b806e077429f80bf0a2a000c0ae84a7030205c40c1803106ae0ffc00d82d501863adc2278a3100b100de29f8d7b03ae0ab482f85af043e08943084035845a089406d8023829226e200ec02300160fd401a8da90012007406680bf0a2a000c36880d5015a02341d0809503ba07f411682251fc60ee406d8da11e021a541bd8322806b008c00480d5003a033414b85e3017e1454001856109921b44056808d00160fd404a81d7014617dc2f981c51b5e07f411682250b1a036c06c872d089e0dec7dd8c01005a08ec09a8a82805b0fd41d080cb0d4a00d200ec023001202fc28a80030ac21b4406a80ad00160fd404a853f010a001401b811b003a00b201bc0230012002c05f8515012a17cc01c805d006d00e600480bf0a2a000c0118561010a14fc056817d0be63ff436880d5011a002c1fa83a1012a0a940fe822d044a3f8c06d8029830e35441c58028806f02fc28a80030ac2021429f80ad000a1b4401680d4806b0fd401986c5006e00fc53c4033874242e4480402d87ea36bc0fe822d044a036c0a8837b007a240a011c009017e14542b084c900160fd404a8f81004600b40ee402f80ea0faa016c009017e000c28a85410ac2132404a800b07ea023401184b10b5e161436880d50742412400e81fd055a08b411283b90662036c014c1490d29008e05f85150a823e0436880d5094e06040eb8031209200741ab8eb700ea008c60a4011845e098c792400b8012000c05f851500220e840148065005a002c0668c291d8a3dfc11682251b4e0ef42738d3713a1002e01680110012000c28a80bf00520194056802f074214fc0058ec51efe08b411281c1077a34dc06d8090805b004400480030a2a02fc0148065015a00bc2a084710016016c76c86270c3a1a5c0168bfd1f923f9453c4029805e00440148c4316a6333c6508ebf159d00b658c8b2d008200b2017c0110012000c05f8515005e01940058e990c6e1a9c01a400b996e002c51d8b38805f02540048011005200cc05f808d188600ec01780c3029201247dd86891fc606747bf8038809314fc6cc85eb000a28c43a8402f80220254004802900660234621803b1b520e8400180bf0a2a0cfc32a802f0e3a0c640248da9009628c408c81c704aa0dec4dc404b810617ac6c680c706f61a5412a813d013d00be05f8d99094e17ac06f802e8077002400883a1012a00a404680330be602fc28a81d7019a019c2fb84950b1a0014025803b018605340a4803d01d500ee01d8319004e0d4c1c8404b817e14548a58560807700240eb80cd000602fc28a809506ae03741c5838f063a183c02e803b055201261bd8236807735ec81880d4806702fc28a8f810a82075c24e84a7092a060c0c0817100620d5c01980c302923adc119403380360cfa018c083005f046c076401b86ae006c1f885df0bb6046c518801d07d500a600480ad0005006e1ab819f0e3a0c7400d80328023002400180bf0a2a02543c18013002200a401785f103ba033427380310afd00be05f80728053145400180bf002602b43c1833f005217d405f851503ba033404284b10e3a162c32a4029800602fc28a801300e500460048515000602fc3c1845f012a00440a1802f065e12742a085f1082e10447618d51002e00a434a83bd045a08bc308803983fa0352017c009017e000c0088143015a1e0c22f8515067e023401785f1082e0cb434a40319b4e1842017c0090006117c017835300621062017c0bf0a2a035c1ab40118012000c00880391d85004600480030a2a02fc00880ad0f060cfc0ae802f00734094018c393160a28ec612402f8a2a392a008c45f1826150400884208053093c177401388be43b42fc811718261504008c3e320d1002600480ab00dd0026009800900da117488d806d160a134c8b88c54801300246268013005200bc0278009006200442b783351b22387c3c1844f00720da4027803b075e34a435486ab0d92189431d8e6103ca01241eb842f00ae0d2a024cfe5193900ee7608c8e80732cfc2358b1c806300bc0048b630072))) (q (ReplayFast.packedGroup 6 0x30c40e83290036004400980170116033418681f5002e02fc00180c3103a022c186863d0a2a0ca400d800700c200f41c38014800f0d4c37a863d0006030c194851520b640f41cd82ff008e03340ee80c50abe001c82780c907760cec815400786a6111c00a813d000e30545f980ff00f1004e31e851521f63cd4018851521f63b3c05f809d0186000c0568f35019a145487d82f11d9e18f4194881d017e3a7c0e28013008628c48a18119087a22548988ad68027000c05681c50c7a02fc150801304c63f44123889503fa2a84898840b15060fdc39240118012145405f800300160014007881d01860ca400d806700220064066814303ea008a00dc5870ba2450a00cc009001e00440a18003000a030c19480bf0a2a3b3c00f801c8023002400180bf000a003c06183290016207428a80670022005c041830d0f46005401e80830bf201ac60a40118012002c00180bf000a003c0618329103a145403380cd003602b476780dd09f2007c04e830d0d2a004400c813d09a203cc6ec401f8012000c002800f103a030c19480bf0a2a3b3c0058067019a17e42068e9f03b9007627c809d0d290056010875a801f002c0028009017e003400b802701160c22006c00308ba117c05f85151d9e17ac012800d001e0274182400f817e145424d800e801b02fc06e851500061324006809d0e0100362528eb71e3a39441c58ec68017001400480bf0a2a000c7c0854121b212a400680c3015a0ca417f817904fa168400a835300461e2c20c814300162a8200acecf0bb63a8c308400d800a002405f80030a2a150424984a509524364290845f08ba005400b802722ce053c0a6800d003a09f2006c017003e00341914027801200961bd8002802b002428a8003017e001422f845d1d9e150486c800f029e05241948541095202747f0801506460e2c1dc8f1d0452177c6bb82ad005d0016004800301560012011c2fb00461fe41e9872e804702dc1e6873a80431da41e38758803b35ec3d1842d0e761cac39390430e79006e14b8d7b01a9004e07d8694801710a448a40058012000c05f8515012a001422e83810016023427584f50a8202c469b400b8012000c002845d017e0e04056863d0a2a002c00d80fd0286004c1d0811b0176028c23884e709ee15fc04083570f1600745158ab7035a321a00ecb210fc62972009c003017e04e40a1845d070214542e580131ca600742a0841705f61ce41e787f4803b127408381dd0055006e00480050016000c22e84c1017e0e0428a801b05ce04fc0a5801d07421a5401084c51f7e03342a082a105ca36a470940218012000c22e86950756130405f863d0a2a15fc2b1808103ca0d5c065911500a900760108e5280370024002863d004600f40048005012a002c01183a1003a000c05f80ad08ba0e0428a801b004a098c01384ed0e39009e586840a80370024002800b00061174260801a8047000c05f863d0a2a172c00980211ca6305409e806b0221007600180bf015a11741c0851509ce15fc2b18da7003a0e84012826303f90076001845d017e0e04273857f0a2a004c03d80b900ee3052005c009000a18f400e80230062002405f80030a2a008c2a080cd003a0e84002845d070202b419f800b0c7a009c0a582a1010228c40658efc804f0024011801d0742001428a8003017e11741c080ad067e002c31e802501d200f41d4402582a2358c34a4023803a0e8400280090a2a000c05f845d070202b419f800b0c160254011814301021a5477e83b10632158c38e8c5503363ff43c591310049008e00e83a1000a002428a8003017e11741c080ad067e002c31e80230296020477e803d0195008e00e80050012145400180bf08ba0e04056833f0016182c31e80230a7e169c6cc8029007a009c62a40298a2a07143a2815d055219cc33540278816157c491402388e200741d08009000a000c05f845d0c7a008c01e89148047007400480050c7a00f4022401d800a002428a8003017e11741c080ad067e002c30585cb0026009c00e80cd0a8207742fa815d0046105c03e858c8047002428a8003017e172c22e83810016183404a80211ca642dc09e81fd03d6001a00ec009000602fc002845d070200740a181391ca6041c09b853f0055007623880090006145400285cb017e004c22e8381015a0cfc005860d012a18f40108e53216e04f40fe8111000e0c5c30a8078801711742b080b306320e8434a813d1ad1001600480bf0a2a0254002800b003a008c32d85408047000c28a80bf00ca01fa00ec0bf0a2a03542bf86d109ca15044eb8d36801700240018005015a145405f806500160fd400e80290186053c22781490282008c06685410a0a178c7bf81a90382075c0168033020a122c0de8c0a80670e8485c8a26805b0fd43a8835707aa18b401940239af6145405f8521093a12642468023005a14fc7bf8d89044a428a016cd7b005a390c1128eb7021228c2016c0f70079008e011855f09d2102a014c01d1af600240018005015a145405f806500160fd41d08095005200b405f85150022050c38e86951f7e3c64018c0a3023500b604a80090016001400e81490053000c28a80bf00ca0fd41d0802912560b9c2c483ff076e020c1e1823b072e1fd2014c003015a145405f806507420dec008871d1f7e15047bf850b045a089489f40239af6) (q (ReplayFast.packedGroup 1 0xc0008c588007002400180ab0012001c001800500162074046400b800602fc28a91491036436400b800c800f00140048003017e145404a800b001e) (ReplayFast.packedGroup 0 0x2029c037400196fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23546 : (runProg 6 (evenMask 217) (s23546,get4 s23546 0) p23546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h24 h36 h38 h44 h56 h64 h72 h74 h80 h85 h102 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R (R (R (R Z6229 u10 10) u64 64) u74 74) u128 128)
  have u89 := (R (R (R (R Z6230 u10 10) u64 64) u74 74) u128 128)
  have u59 := (R (R (R (R Z6231 u10 10) u64 64) u74 74) u128 128)
  have u123 := (R (R (R (R Z6232 u10 10) u64 64) u74 74) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4634 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5591,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2348,(R (R Z7211 u10 10) u74 74),Z2348,Z2348⟩,(R Z3210 u128 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4997,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1510,(R (R Z6759 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2557,Z7525,Z2557,Z2557⟩,Z3589⟩,⟨⟨Z680,(R Z5148 u36 36),Z680,Z680⟩,⟨Z1753,(R (R Z6914 u10 10) u74 74),Z1753,Z1753⟩,⟨Z2695,(R (R Z7817 u64 64) u128 128),Z2695,Z2695⟩,Z3861⟩,⟨⟨Z927,Z5358,Z927,Z927⟩,⟨(R (R Z2058 u102 102) u103 103),Z7058,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2931 121),Z4246⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4702,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5699,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2381 u102 102),(R (R Z7254 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3353⟩,⟨⟨(R Z352 u103 103),Z5049,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1541,Z6800,Z1541,Z1541⟩,⟨Z2582,(R (R Z7556 u64 64) u128 128),Z2582,Z2582⟩,Z3641⟩,⟨⟨(R Z747 u16 16),Z5181,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1812 u103 103),(R (R Z6958 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2753,Z4056⟩,⟨⟨(R u91 Z977 91),(R Z5399 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2165 u74 74) u108 108),Z7119,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2974 121),(R Z4342 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4918,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1401 27),(R Z5853 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,(R (R Z7278 u10 10) u74 74),Z2424,Z2424⟩,Z3441⟩,⟨⟨(R u91 Z548 91),Z5086,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1566 27),Z6857,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,(R (R Z7740 u64 64) u128 128),Z2623,Z2623⟩,Z3743⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5240,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1869 u108 108),Z7007,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2800 u102 102),Z4126⟩,⟨⟨(R Z1036 u88 88),(R Z5443 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2224 44),Z7143,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R Z3102 u108 108) u123 123),(R Z4454 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4957 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1461 21),Z6734,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7317,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3525⟩,⟨⟨(R Z640 u5 5),(R Z5117 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u80 Z1635 80),Z6891,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7771,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3811⟩,⟨⟨Z883,Z5305,Z883,Z883⟩,⟨(R u37 Z1969 37),Z7034,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2853 u103 103),Z4168⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z5491 u22 22),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),(R (R Z7174 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3155,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4658 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5601,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2354 u38 38),(R (R Z7238 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z5014 u36 36),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1519,(R (R (R (R Z6763 u10 10) u64 64) u74 74) u128 128),Z1519,Z1519⟩,⟨Z2563,Z7531,Z2563,Z2563⟩,Z3613⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5162,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R Z1761 u102 102),Z6922,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 Z2703 37),Z7837,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3868⟩,⟨⟨Z931,(R Z5374 u36 36),Z931,Z931⟩,⟨(R u121 Z2096 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2940 121),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4905,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1381 91),(R Z5761 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R (R Z7259 u10 10) u74 74),Z2392,Z2392⟩,Z3373⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5065,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1547,(R (R Z6805 u64 64) u128 128),Z1547,Z1547⟩,⟨Z2586,Z7688,Z2586,Z2586⟩,Z3647⟩,⟨⟨(R u80 Z753 80),(R Z5187 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1845,Z6992,Z1845,Z1845⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z4076⟩,⟨⟨Z989,(R Z5404 u56 56),Z989,Z989⟩,⟨(R (R Z2169 u74 74) u108 108),Z7128,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2978 121),Z4378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4924,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1421 91),(R Z5863 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u103 103),(R (R (R (R Z7282 u10 10) u64 64) u74 74) u128 128),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3456⟩,⟨⟨(R u91 Z557 91),(R (R Z5092 u22 22) u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1584 91),(R (R Z6862 u64 64) u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,Z7754,Z2632,Z2632⟩,Z3754⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5249,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 Z1885 37),(R (R Z7015 u64 64) u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2805 u102 102),Z4138⟩,⟨⟨(R Z1041 u88 88),(R (R Z5454 u22 22) u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z2230 44),Z7148,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3111 57),Z4488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4967,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1489,Z6742,Z1489,Z1489⟩,⟨(R u121 Z2525 121),Z7356,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3551⟩,⟨⟨Z650,(R Z5123 u56 56),Z650,Z650⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6896,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2677,Z7785,Z2677,Z2677⟩,Z3817⟩,⟨⟨Z910,(R Z5320 u22 22),Z910,Z910⟩,⟨(R u37 Z1973 37),(R (R Z7039 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2858 u103 103),Z4178⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),Z5516,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z2313 101),(R (R Z7180 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3178,(R (R Z4576 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4668,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5656,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2365,(R (R Z7243 u10 10) u74 74),Z2365,Z2365⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u72 Z287 72),Z5026,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1531,Z6771,Z1531,Z1531⟩,⟨Z2571,Z7537,Z2571,Z2571⟩,Z3618⟩,⟨⟨Z706,Z5172,Z706,Z706⟩,⟨(R Z1786 u36 36),(R (R Z6931 u64 64) u128 128),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2714 37),(R (R Z7845 u64 64) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3879⟩,⟨⟨Z935,Z5382,Z935,Z935⟩,⟨Z2112,Z7087,Z2112,Z2112⟩,(R u57 Z2947 57),Z4290⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5779 u36 36) u56 56),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2404,(R (R Z7263 u10 10) u74 74),Z2404,Z2404⟩,Z3380⟩,⟨⟨(R u65 Z443 65),Z5071,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1551,Z6843,Z1551,Z1551⟩,⟨Z2591,Z7701,Z2591,Z2591⟩,Z3665⟩,⟨⟨(R u80 Z759 80),Z5201,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1851,Z6997,Z1851,Z1851⟩,Z2783,Z4088⟩,⟨⟨Z1005,(R Z5413 u56 56),Z1005,Z1005⟩,⟨Z2207,Z7133,Z2207,Z2207⟩,(R u121 Z2982 121),Z4398⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4934,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1425 91),Z6717,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2436 44),(R (R Z7287 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3489⟩,⟨⟨(R u44 Z574 44),(R Z5100 u22 22),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1592 91),Z6874,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2644 u123 123),Z7759,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3780⟩,⟨⟨(R u80 Z826 80),Z5255,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z1901 101),Z7025,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2834,(R Z4150 u36 36)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5465 u22 22) u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u44 Z2239 44),(R (R Z7162 u64 64) u128 128),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3132 121),Z4506⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4983,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6747 u64 64) u128 128),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2541,(R (R Z7361 u64 64) u128 128),Z2541,Z2541⟩,Z3569⟩,⟨⟨Z663,(R Z5128 u36 36),Z663,Z663⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6903 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2685,(R (R Z7790 u64 64) u128 128),Z2685,Z2685⟩,Z3825⟩,⟨⟨Z916,(R Z5336 u56 56),Z916,Z916⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7045 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2897,Z4200⟩,⟨⟨(R u24 Z1156 24),Z5527,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u101 Z2322 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3192,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1351,Z5687,Z1351,Z1351⟩,⟨(R Z2376 u102 102),(R (R Z7249 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3339⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5039,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1536,Z6795,Z1536,Z1536⟩,⟨Z2578,(R (R Z7545 u64 64) u128 128),Z2578,Z2578⟩,Z3633⟩,⟨⟨Z717,Z5176,Z717,Z717⟩,⟨Z1799,Z6953,Z1799,Z1799⟩,(R u101 Z2734 101),Z3883⟩,⟨⟨(R u27 Z954 27),Z5390,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z2131 44),Z7092,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 Z2954 57),(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4914,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z1397 27),Z5793,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,(R (R Z7268 u10 10) u74 74),Z2414,Z2414⟩,Z3388⟩,⟨⟨(R u27 Z518 27),Z5082,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1559 27),Z6848,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2616 u59 59),Z7736,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3690⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5227,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1865 u108 108),Z7003,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2790,(R Z4106 u56 56)⟩,⟨⟨Z1019,(R Z5432 u22 22),Z1019,Z1019⟩,⟨(R (R Z2219 u108 108) u123 123),Z7139,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3093,Z4422⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4942 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1430 91),Z6727,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2463,(R (R (R (R Z7292 u10 10) u64 64) u74 74) u128 128),Z2463,Z2463⟩,Z3515⟩,⟨⟨(R u80 Z608 80),(R Z5111 u56 56),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1603,(R (R Z6882 u64 64) u128 128),Z1603,Z1603⟩,⟨Z2651,Z7763,Z2651,Z2651⟩,Z3789⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5290,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1959 37),(R (R Z7030 u64 64) u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2841,Z4158⟩,⟨⟨Z1140,(R Z5474 u22 22),Z1140,Z1140⟩,⟨(R u37 Z2281 37),Z7167,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3142 121),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4992 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1503,(R (R Z6754 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2548,(R (R Z7376 u64 64) u128 128),Z2548,Z2548⟩,Z3575⟩,⟨⟨Z669,Z5141,Z669,Z669⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6909 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2690,(R (R Z7807 u64 64) u128 128),Z2690,Z2690⟩,Z3841⟩,⟨⟨Z922,Z5347,Z922,Z922⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7050 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R (R Z2911 u88 88) u128 128),Z4228⟩,⟨⟨Z1193,Z5578,Z1193,Z1193⟩,⟨Z2339,(R (R Z7206 u10 10) u74 74),Z2339,Z2339⟩,Z3204,Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4646,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5593,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2350 u38 38),(R (R Z7212 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3211⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4999,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1512,(R (R Z6760 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2558,Z7526,Z2558,Z2558⟩,Z3593⟩,⟨⟨Z681,(R (R Z5153 u36 36) u56 56),Z681,Z681⟩,⟨Z1754,(R (R Z6915 u10 10) u74 74),Z1754,Z1754⟩,⟨Z2696,Z7833,Z2696,Z2696⟩,Z3862⟩,⟨⟨Z928,Z5360,Z928,Z928⟩,⟨(R u57 Z2067 57),Z7059,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2932 121),Z4250⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4710 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5705,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2382,(R (R Z7255 u10 10) u74 74),Z2382,Z2382⟩,Z3357⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5054,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1544,Z6801,Z1544,Z1544⟩,⟨Z2583,Z7558,Z2583,Z2583⟩,Z3642⟩,⟨⟨(R Z749 u16 16),(R Z5183 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1813 u103 103),Z6982,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2758,Z4066⟩,⟨⟨(R u91 Z979 91),Z5400,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7122,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2975 121),(R Z4346 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4919,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1402 27),Z5854,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,(R (R Z7279 u10 10) u74 74),Z2427,Z2427⟩,Z3443⟩,⟨⟨(R u91 Z550 91),(R Z5089 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1570 27),Z6858,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2626,Z7743,Z2626,Z2626⟩,Z3746⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5241,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1870 u108 108),(R (R Z7008 u64 64) u128 128),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2802 u102 102),(R Z4130 u22 22)⟩,⟨⟨(R Z1037 u88 88),(R (R Z5444 u22 22) u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z7144 u64 64) u128 128),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128),Z4458⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4959 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1467 21),Z6737,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u57 Z2490 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3545⟩,⟨⟨(R Z642 u5 5),Z5119,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u80 Z1644 80),Z6892,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7772,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3813⟩,⟨⟨Z898,Z5310,Z898,Z898⟩,⟨(R u37 Z1970 37),(R (R Z7035 u64 64) u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2855 u103 103),Z4170⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R Z5492 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158,(R Z4566 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4659 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5636,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2356,(R (R Z7239 u10 10) u74 74),Z2356,Z2356⟩,Z3251⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z5018 u36 36),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1528,Z6765,Z1528,Z1528⟩,⟨Z2565,Z7533,Z2565,Z2565⟩,Z3614⟩,⟨⟨(R u80 Z699 80),Z5166,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1762,Z6923,Z1762,Z1762⟩,⟨(R u37 Z2706 37),(R (R Z7839 u64 64) u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3873⟩,⟨⟨Z932,(R Z5375 u36 36),Z932,Z932⟩,⟨(R u121 Z2102 121),Z7084,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2942 121),Z4278⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4906 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1387 91),(R Z5765 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R (R Z7260 u10 10) u74 74),Z2398,Z2398⟩,Z3375⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5066,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1548,Z6835,Z1548,Z1548⟩,⟨Z2587,Z7691,Z2587,Z2587⟩,Z3651⟩,⟨⟨(R u80 Z754 80),(R Z5188 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1847,Z6993,Z1847,Z1847⟩,(R (R Z2778 u22 22) u38 38),Z4078⟩,⟨⟨(R u24 Z995 24),(R Z5408 u56 56),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2170,Z7129,Z2170,Z2170⟩,(R u121 Z2979 121),Z4390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4925,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1422 91),Z5866,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u103 103),(R (R Z7283 u10 10) u74 74),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3460⟩,⟨⟨(R u91 Z558 91),(R Z5093 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1586 91),Z6869,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2639,Z7755,Z2639,Z2639⟩,Z3756⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5251,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7022,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2806,Z4140⟩,⟨⟨(R u21 Z1057 21),(R Z5457 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u44 Z2233 44),(R (R Z7151 u64 64) u128 128),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3112 57),Z4490⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4969 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1494 u85 85) u89 89),Z6743,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u121 Z2529 121),Z7357,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3563⟩,⟨⟨Z651,Z5124,Z651,Z651⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6897,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2681,(R (R Z7786 u64 64) u128 128),Z2681,Z2681⟩,Z3818⟩,⟨⟨Z911,(R (R Z5323 u22 22) u56 56),Z911,Z911⟩,⟨(R u37 Z1974 37),(R (R Z7042 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2886,Z4180⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z5523,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z2316 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3180 u64 64),(R Z4578 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4670,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1331 u10 10) u25 25),(R Z5665 u36 36),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2367,(R (R Z7244 u10 10) u74 74),Z2367,Z2367⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z298 u102 102),Z5027,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1532,Z6775,Z1532,Z1532⟩,⟨Z2573,(R (R Z7538 u64 64) u128 128),Z2573,Z2573⟩,Z3619⟩,⟨⟨(R u80 Z711 80),Z5173,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1787 u36 36),Z6949,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7848 u64 64) u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3880⟩,⟨⟨Z936,Z5383,Z936,Z936⟩,⟨Z2117,Z7089,Z2117,Z2117⟩,(R u57 Z2950 57),(R Z4299 u56 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4910,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1394,(R (R Z5783 u36 36) u56 56),Z1394,Z1394⟩,⟨Z2409,(R (R (R (R Z7264 u10 10) u64 64) u74 74) u128 128),Z2409,Z2409⟩,Z3382⟩,⟨⟨(R u65 Z450 65),Z5075,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1552,Z6844,Z1552,Z1552⟩,⟨Z2593,Z7703,Z2593,Z2593⟩,Z3668⟩,⟨⟨(R u80 Z760 80),(R Z5204 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1854,Z6999,Z1854,Z1854⟩,Z2784,Z4094⟩,⟨⟨(R u24 Z1008 24),(R Z5419 u22 22),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2209,Z7134,Z2209,Z2209⟩,Z2998,(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4935,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1427 91),Z6723,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2437,(R (R Z7288 u10 10) u74 74),Z2437,Z2437⟩,Z3491⟩,⟨⟨(R u44 Z585 44),Z5103,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1596 91),Z6875,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2646 u123 123),Z7760,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3784⟩,⟨⟨Z830,(R (R Z5273 u36 36) u56 56),Z830,Z830⟩,⟨(R u101 Z1902 101),(R (R Z7026 u64 64) u128 128),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2836,(R Z4152 u36 36)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z5466 u22 22) u36 36),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u44 Z2242 44),Z7163,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3136 121),Z4526⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4985,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6748 u10 10) u74 74),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2542,Z7362,Z2542,Z2542⟩,Z3570⟩,⟨⟨Z665,Z5131,Z665,Z665⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6906 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2686,(R (R Z7793 u64 64) u128 128),Z2686,Z2686⟩,Z3830⟩,⟨⟨Z918,Z5337,Z918,Z918⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7047 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R Z2908 u88 88),Z4220⟩,⟨⟨(R u24 Z1158 24),Z5529,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2325,(R (R (R (R Z7187 u10 10) u64 64) u74 74) u128 128),Z2325,Z2325⟩,Z3193,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5688,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2377 u102 102),(R (R Z7251 u10 10) u74 74),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3341⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5042,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1537,Z6796,Z1537,Z1537⟩,⟨Z2579,Z7552,Z2579,Z2579⟩,Z3635⟩,⟨⟨(R Z722 u74 74),Z5178,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1800,Z6954,Z1800,Z1800⟩,(R u101 Z2738 101),Z4050⟩,⟨⟨(R u91 Z967 91),Z5394,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2148,Z7093,Z2148,Z2148⟩,(R u57 Z2955 57),(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4915,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1398 27),Z5799,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,(R (R Z7269 u10 10) u74 74),Z2418,Z2418⟩,Z3390⟩,⟨⟨(R u27 Z522 27),Z5083,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1560 27),Z6850,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2618 u59 59),Z7737,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3691⟩,⟨⟨(R u80 Z807 80),Z5228,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1866 u108 108),Z7004,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2792,Z4110⟩,⟨⟨Z1029,(R (R Z5433 u22 22) u36 36),Z1029,Z1029⟩,⟨(R (R Z2220 u108 108) u123 123),Z7140,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128),Z4442⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4947,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1446,Z6728,Z1446,Z1446⟩,⟨(R u80 Z2465 80),Z7310,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3517⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5112,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1606,(R (R Z6883 u64 64) u128 128),Z1606,Z1606⟩,⟨Z2656,(R (R Z7765 u64 64) u128 128),Z2656,Z2656⟩,Z3792⟩,⟨⟨(R u65 Z859 65),Z5293,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1960 37),Z7031,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2845,Z4162⟩,⟨⟨Z1141,(R Z5478 u22 22),Z1141,Z1141⟩,⟨(R u37 Z2285 37),Z7168,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3143 121),(R Z4558 u36 36)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4994,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1504,(R (R Z6755 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2552,(R (R Z7394 u64 64) u128 128),Z2552,Z2552⟩,Z3577⟩,⟨⟨Z670,(R Z5144 u56 56),Z670,Z670⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6911 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2691,(R (R Z7811 u64 64) u128 128),Z2691,Z2691⟩,Z3854⟩,⟨⟨Z924,(R Z5348 u56 56),Z924,Z924⟩,⟨(R u72 Z2055 72),(R (R Z7051 u10 10) u74 74),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u57 Z2916 57),Z4230⟩,⟨⟨Z1194,Z5579,Z1194,Z1194⟩,⟨Z2341,(R (R Z7207 u10 10) u74 74),Z2341,Z2341⟩,(R Z3206 u128 128),Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4650,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1206 24),Z5595,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2351 u38 38),(R (R Z7213 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z247,Z5000,Z247,Z247⟩,⟨Z1513,(R (R Z6761 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2559,Z7529,Z2559,Z2559⟩,Z3595⟩,⟨⟨Z691,(R Z5155 u36 36),Z691,Z691⟩,⟨(R Z1759 u102 102),(R (R (R (R Z6916 u10 10) u64 64) u74 74) u128 128),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2699,Z7835,Z2699,Z2699⟩,Z3864⟩,⟨⟨Z929,(R Z5369 u56 56),Z929,Z929⟩,⟨(R u57 Z2070 57),Z7060,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2933 121),(R Z4254 u22 22)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1379 91),Z5736,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R (R (R (R Z7256 u10 10) u64 64) u74 74) u128 128),Z2388,Z2388⟩,Z3359⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5060,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1545,Z6803,Z1545,Z1545⟩,⟨Z2584,(R (R Z7560 u64 64) u128 128),Z2584,Z2584⟩,Z3644⟩,⟨⟨(R u80 Z751 80),Z5184,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1814 u103 103),Z6983,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2774 u38 38) u56 56),Z4070⟩,⟨⟨(R u91 Z980 91),Z5401,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7124,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2976 121),(R (R Z4354 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4921,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1403 27),(R Z5857 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2429 u103 103),(R (R Z7280 u10 10) u74 74),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3451⟩,⟨⟨(R u91 Z554 91),(R Z5090 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1572 27),Z6859,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2627,Z7745,Z2627,Z2627⟩,Z3749⟩,⟨⟨(R u80 Z816 80),Z5244,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 Z1879 37),Z7010,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2803 u102 102),Z4134⟩,⟨⟨(R Z1038 u88 88),(R Z5447 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z2227 44),Z7146,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3105,Z4470⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4962 u22 22) u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1470 u25 25),Z6738,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u121 Z2516 121),Z7353,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3546⟩,⟨⟨(R Z643 u5 5),Z5120,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6893,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2675,(R (R Z7775 u64 64) u128 128),Z2675,Z2675⟩,Z3814⟩,⟨⟨(R Z904 u22 22),(R Z5315 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1971 37),(R (R Z7036 u64 64) u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2856 u103 103),Z4172⟩,⟨⟨Z1148,(R (R Z5503 u22 22) u56 56),Z1148,Z1148⟩,⟨(R u101 Z2310 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3166,(R Z4570 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4662,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1307,Z5644,Z1307,Z1307⟩,⟨Z2361,(R (R Z7240 u10 10) u74 74),Z2361,Z2361⟩,Z3257⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z5021,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1529,Z6768,Z1529,Z1529⟩,⟨Z2568,Z7534,Z2568,Z2568⟩,Z3615⟩,⟨⟨(R u80 Z700 80),Z5167,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1763 u102 102),Z6927,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7841 u64 64) u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3874⟩,⟨⟨Z933,(R (R Z5378 u36 36) u56 56),Z933,Z933⟩,⟨(R u121 Z2106 121),Z7085,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4286⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1388 91),(R Z5771 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R (R Z7261 u10 10) u74 74),Z2401,Z2401⟩,Z3376⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5067,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1549,Z6840,Z1549,Z1549⟩,⟨Z2588,Z7693,Z2588,Z2588⟩,Z3661⟩,⟨⟨(R u80 Z755 80),Z5190,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1848,Z6995,Z1848,Z1848⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z4084 u36 36)⟩,⟨⟨(R u24 Z1001 24),Z5409,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z2171 44),Z7131,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2980 121),Z4394⟩⟩,⟨⟨⟨Z88,Z4930,Z88,Z88⟩,⟨(R u91 Z1423 91),Z6713,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),(R (R Z7284 u10 10) u74 74),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3463⟩,⟨⟨Z560,(R (R Z5098 u22 22) u56 56),Z560,Z560⟩,⟨(R u91 Z1590 91),Z6870,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2641 u123 123),Z7757,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3763⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5252,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1898 101),Z7023,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2829 u56 56),Z4142⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5462 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u44 Z2235 44),Z7159,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3117 57),Z4502⟩⟩,⟨⟨⟨Z141,Z4977,Z141,Z141⟩,⟨(R (R Z1495 u85 85) u89 89),Z6744,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u121 Z2532 121),Z7358,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3564⟩,⟨⟨Z654,Z5125,Z654,Z654⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6900 u64 64) u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2683,Z7787,Z2683,Z2683⟩,Z3823⟩,⟨⟨Z913,Z5327,Z913,Z913⟩,⟨Z2011,(R (R Z7043 u10 10) u74 74),Z2011,Z2011⟩,Z2888,Z4182⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z5525,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z2317 101),(R (R Z7183 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3181 u64 64),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4678 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1344,(R Z5669 u36 36),Z1344,Z1344⟩,⟨Z2368,(R (R (R (R Z7247 u10 10) u64 64) u74 74) u128 128),Z2368,Z2368⟩,Z3322⟩,⟨⟨Z300,Z5029,Z300,Z300⟩,⟨Z1533,Z6776,Z1533,Z1533⟩,⟨Z2574,Z7541,Z2574,Z2574⟩,Z3620⟩,⟨⟨(R u80 Z712 80),(R Z5174 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1788 u36 36),Z6950,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2729 101),Z7849,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3881⟩,⟨⟨(R u27 Z941 27),(R Z5386 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2119 44),Z7090,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2951 57),Z4302⟩⟩,⟨⟨⟨Z35,(R Z4911 u36 36),Z35,Z35⟩,⟨(R u27 Z1395 27),(R (R Z5785 u36 36) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,(R (R Z7266 u10 10) u74 74),Z2411,Z2411⟩,Z3384⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5076,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u27 Z1554 27),Z6845,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,Z7733,Z2594,Z2594⟩,Z3670⟩,⟨⟨Z764,Z5205,Z764,Z764⟩,⟨Z1856,(R (R Z7000 u64 64) u128 128),Z1856,Z1856⟩,Z2786,Z4096⟩,⟨⟨Z1013,(R Z5424 u22 22),Z1013,Z1013⟩,⟨Z2214,Z7135,Z2214,Z2214⟩,Z3052,Z4414⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4939,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1428 91),Z6725,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2440 44),(R (R (R (R Z7289 u10 10) u64 64) u74 74) u128 128),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3495⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5107,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1597 91),(R (R Z6877 u64 64) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7761,Z2647,Z2647⟩,Z3786⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5278,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1903 101),Z7027,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2837,Z4154⟩,⟨⟨Z1138,(R (R (R Z5469 u22 22) u36 36) u56 56),Z1138,Z1138⟩,⟨Z2276,Z7165,Z2276,Z2276⟩,(R u121 Z3137 121),Z4530⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4986,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1500,(R (R Z6750 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2545,Z7366,Z2545,Z2545⟩,Z3572⟩,⟨⟨Z666,Z5136,Z666,Z666⟩,⟨Z1712,(R (R Z6907 u10 10) u74 74),Z1712,Z1712⟩,⟨Z2687,(R (R Z7795 u64 64) u128 128),Z2687,Z2687⟩,Z3835⟩,⟨⟨Z920,Z5340,Z920,Z920⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7048 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R (R Z2909 u88 88) u128 128),Z4222⟩,⟨⟨(R u21 Z1160 21),Z5567,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2329,(R (R Z7204 u10 10) u74 74),Z2329,Z2329⟩,Z3201,(R Z4606 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5691,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2379 u102 102),(R (R Z7252 u10 10) u74 74),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3351⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5045,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1539,Z6797,Z1539,Z1539⟩,⟨Z2580,Z7554,Z2580,Z2580⟩,Z3637⟩,⟨⟨Z724,(R Z5179 u56 56),Z724,Z724⟩,⟨Z1801,Z6956,Z1801,Z1801⟩,(R u101 Z2740 101),Z4052⟩,⟨⟨(R u91 Z971 91),Z5397,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2160,(R (R Z7094 u64 64) u128 128),Z2160,Z2160⟩,(R u57 Z2956 57),(R Z4326 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4916,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1399 27),Z5820,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2420,(R (R Z7270 u10 10) u74 74),Z2420,Z2420⟩,Z3432⟩,⟨⟨(R u27 Z524 27),(R Z5084 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1564 27),Z6851,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2620 u59 59),Z7738,(R Z2620 u59 59),(R Z2620 u59 59)⟩,Z3694⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5235,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1867,Z7005,Z1867,Z1867⟩,Z2794,Z4114⟩,⟨⟨Z1030,(R Z5436 u22 22),Z1030,Z1030⟩,⟨(R (R Z2221 u108 108) u123 123),Z7141,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3100 u123 123) u128 128),Z4444⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4948 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1447,(R (R Z6730 u64 64) u128 128),Z1447,Z1447⟩,⟨(R u80 Z2470 80),Z7311,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3519⟩,⟨⟨Z621,Z5115,Z621,Z621⟩,⟨(R u24 Z1608 24),(R (R Z6884 u10 10) u74 74),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2662,(R (R Z7768 u64 64) u128 128),Z2662,Z2662⟩,Z3799⟩,⟨⟨(R u65 Z866 65),Z5296,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1961 37),Z7032,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2847,Z4164⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R Z5488 u22 22),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z2287 37),(R (R Z7169 u64 64) u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3144 121),(R Z4560 u36 36)⟩⟩,⟨⟨⟨Z191,Z4995,Z191,Z191⟩,⟨Z1506,(R (R Z6756 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2553,Z7513,Z2553,Z2553⟩,Z3578⟩,⟨⟨Z671,Z5145,Z671,Z671⟩,⟨(R Z1737 u38 38),(R (R Z6912 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2692,(R (R Z7814 u64 64) u128 128),Z2692,Z2692⟩,Z3859⟩,⟨⟨Z925,Z5349,Z925,Z925⟩,⟨(R u72 Z2056 72),(R (R (R (R Z7052 u10 10) u64 64) u74 74) u128 128),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u57 Z2923 57),Z4242⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z5588 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2342,(R (R Z7209 u10 10) u74 74),Z2342,Z2342⟩,(R Z3207 u128 128),Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5596,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2353 u38 38),(R (R (R (R Z7214 u10 10) u64 64) u74 74) u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5013 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1516,(R (R Z6762 u10 10) u74 74),Z1516,Z1516⟩,⟨Z2560,(R (R Z7530 u64 64) u128 128),Z2560,Z2560⟩,Z3596⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z5161 u56 56),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R Z1760 u102 102),Z6918,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2700,(R (R Z7836 u64 64) u128 128),Z2700,Z2700⟩,Z3866⟩,⟨⟨Z930,(R Z5373 u36 36),Z930,Z930⟩,⟨(R u121 Z2093 121),Z7065,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2939 121),(R Z4274 u36 36)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4904,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1380 91),(R (R Z5757 u36 36) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,(R (R Z7257 u10 10) u74 74),Z2389,Z2389⟩,Z3372⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5061,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1546,Z6804,Z1546,Z1546⟩,⟨Z2585,Z7564,Z2585,Z2585⟩,Z3645⟩,⟨⟨(R u80 Z752 80),Z5185,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1817 u103 103),Z6986,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z4074⟩,⟨⟨Z985,Z5402,Z985,Z985⟩,⟨(R Z2168 u74 74),Z7126,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2977 121),(R Z4362 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4923,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1404 27),Z5860,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2430 u103 103),(R (R Z7281 u10 10) u74 74),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3452⟩,⟨⟨(R u91 Z555 91),(R Z5091 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1580 91),Z6860,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,(R (R Z7747 u64 64) u128 128),Z2630,Z2630⟩,Z3750⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5245,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1880 37),Z7012,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2804 u102 102),Z4136⟩,⟨⟨(R Z1040 u88 88),(R Z5452 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z2229 44),Z7147,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3106 57),Z4486⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4963 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1477,Z6740,Z1477,Z1477⟩,⟨(R u121 Z2523 121),Z7354,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3550⟩,⟨⟨(R Z644 u5 5),Z5122,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1659,Z6895,Z1659,Z1659⟩,⟨Z2676,Z7783,Z2676,Z2676⟩,Z3816⟩,⟨⟨(R Z906 u22 22),(R (R Z5317 u22 22) u36 36),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1972 37),(R (R Z7037 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2857 u103 103),(R Z4174 u56 56)⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),Z5509,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z2311 101),(R (R Z7179 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3175,(R (R Z4574 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1329 u25 25),Z5650,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2362,(R (R Z7242 u10 10) u74 74),Z2362,Z2362⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u72 Z285 72),Z5022,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1530,Z6770,Z1530,Z1530⟩,⟨Z2570,Z7536,Z2570,Z2570⟩,Z3616⟩,⟨⟨(R u80 Z701 80),(R Z5168 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1765,Z6928,Z1765,Z1765⟩,⟨(R u37 Z2712 37),Z7843,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3875⟩,⟨⟨Z934,(R Z5380 u36 36),Z934,Z934⟩,⟨(R u121 Z2109 121),Z7086,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2946,Z4288⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1390 91),(R (R Z5775 u36 36) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,(R (R Z7262 u10 10) u74 74),Z2403,Z2403⟩,Z3378⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5070,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1550,Z6842,Z1550,Z1550⟩,⟨Z2590,Z7695,Z2590,Z2590⟩,Z3663⟩,⟨⟨(R u80 Z757 80),Z5196,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1850,Z6996,Z1850,Z1850⟩,Z2781,Z4086⟩,⟨⟨(R u24 Z1002 24),(R Z5412 u56 56),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z2175 44),Z7132,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2981 121),Z4396⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4932,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1424 91),(R (R Z6714 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R (R (R (R Z7286 u10 10) u64 64) u74 74) u128 128),Z2435,Z2435⟩,Z3465⟩,⟨⟨Z565,(R Z5099 u22 22),Z565,Z565⟩,⟨(R u91 Z1591 91),(R (R Z6873 u64 64) u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2642 u123 123),(R (R Z7758 u64 64) u128 128),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3776⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5253,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1899 101),Z7024,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2830 u56 56),Z4146⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z5464 u22 22) u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u44 Z2236 44),Z7161,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3124 57),Z4504⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4979,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1496 u89 89),Z6745,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2537,Z7360,Z2537,Z2537⟩,Z3566⟩,⟨⟨Z660,Z5127,Z660,Z660⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6901 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2684,Z7788,Z2684,Z2684⟩,Z3824⟩,⟨⟨Z914,Z5328,Z914,Z914⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7044 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2891,Z4198⟩,⟨⟨(R u24 Z1154 24),Z5526,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z2320 101),(R (R Z7184 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3183,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4680 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1348,Z5675,Z1348,Z1348⟩,⟨Z2374,(R (R Z7248 u10 10) u74 74),Z2374,Z2374⟩,Z3326⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5033,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1535,(R (R Z6778 u64 64) u128 128),Z1535,Z1535⟩,⟨Z2577,Z7543,Z2577,Z2577⟩,Z3632⟩,⟨⟨(R u80 Z713 80),Z5175,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1789 u36 36),Z6951,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u101 Z2732 101),Z3882⟩,⟨⟨(R u27 Z945 27),Z5387,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2128 44),Z7091,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2953 57),(R Z4314 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4913,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1396 27),Z5789,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,(R (R Z7267 u10 10) u74 74),Z2412,Z2412⟩,Z3385⟩,⟨⟨Z512,Z5081,Z512,Z512⟩,⟨(R u27 Z1558 27),(R (R Z6847 u64 64) u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2600,Z7735,Z2600,Z2600⟩,Z3689⟩,⟨⟨Z770,Z5206,Z770,Z770⟩,⟨Z1860,Z7001,Z1860,Z1860⟩,Z2788,Z4098⟩,⟨⟨Z1018,(R Z5431 u22 22),Z1018,Z1018⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7136 u64 64) u128 128),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R Z3074 u59 59) u64 64),Z4416⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4940,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1429 91),Z6726,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2446 44),(R (R (R (R Z7291 u10 10) u64 64) u74 74) u128 128),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3496⟩,⟨⟨(R u80 Z596 80),Z5108,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1598 91),(R (R Z6880 u64 64) u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,(R (R Z7762 u64 64) u128 128),Z2649,Z2649⟩,Z3787⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5285,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z7029,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,Z2839,Z4156⟩,⟨⟨Z1139,(R (R Z5470 u22 22) u36 36),Z1139,Z1139⟩,⟨(R u37 Z2278 37),(R (R Z7166 u64 64) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3138 121),(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4989,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1501,(R (R Z6753 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2547,Z7374,Z2547,Z2547⟩,Z3574⟩,⟨⟨Z668,Z5140,Z668,Z668⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6908 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2689,(R (R Z7796 u64 64) u128 128),Z2689,Z2689⟩,Z3839⟩,⟨⟨Z921,Z5345,Z921,Z921⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7049 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R (R Z2910 u88 88) u128 128),Z4226⟩,⟨⟨(R u21 Z1164 21),Z5572,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2335,(R (R Z7205 u10 10) u74 74),Z2335,Z2335⟩,Z3202,(R Z4608 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4696 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5695,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2380 u102 102),(R (R Z7253 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3352⟩,⟨⟨(R u72 Z334 72),Z5048,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1540,Z6798,Z1540,Z1540⟩,⟨Z2581,Z7555,Z2581,Z2581⟩,Z3639⟩,⟨⟨Z739,Z5180,Z739,Z739⟩,⟨Z1811,Z6957,Z1811,Z1811⟩,(R Z2748 u85 85),Z4054⟩,⟨⟨(R u91 Z973 91),Z5398,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2164 u108 108),Z7118,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2973 121),(R (R Z4332 u22 22) u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4917 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1400 27),Z5844,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,(R (R (R (R Z7271 u10 10) u64 64) u74 74) u128 128),Z2421,Z2421⟩,Z3433⟩,⟨⟨(R u27 Z531 27),Z5085,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1565 27),(R (R Z6855 u64 64) u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,Z7739,Z2621,Z2621⟩,Z3696⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5239,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1868 u108 108),Z7006,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2797,Z4122⟩,⟨⟨Z1031,(R Z5441 u22 22),Z1031,Z1031⟩,⟨(R Z2222 u123 123),Z7142,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128),Z4446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4949,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1455 21),(R (R Z6731 u10 10) u74 74),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u80 Z2476 80),Z7312,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3524⟩,⟨⟨Z628,Z5116,Z628,Z628⟩,⟨(R (R Z1629 u16 16) u64 64),Z6887,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7770,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3810⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5304,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 Z1962 37),(R (R Z7033 u64 64) u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2850,Z4166⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R (R Z5490 u22 22) u56 56),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R (R Z7171 u64 64) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3150 121),(R Z4562 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4996,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1507,(R (R Z6758 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2554,Z7522,Z2554,Z2554⟩,Z3579⟩,⟨⟨Z679,Z5146,Z679,Z679⟩,⟨Z1752,(R (R Z6913 u10 10) u74 74),Z1752,Z1752⟩,⟨Z2693,(R (R Z7816 u64 64) u128 128),Z2693,Z2693⟩,Z3860⟩,⟨⟨Z926,Z5356,Z926,Z926⟩,⟨(R u72 Z2057 72),Z7054,(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4244⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z5589,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2345,(R (R Z7210 u10 10) u74 74),Z2345,Z2345⟩,(R Z3208 u128 128),Z4622⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23546 ok23546)
