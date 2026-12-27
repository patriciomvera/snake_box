import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552508028) (lf 57349) (lf 57349)) (node (lf 16040583343) (lf 98415418146824) (lf 16040583343) (lf 16040583343)) (node (lf 6376054855) (lf 8781496940485470027802) (lf 6376054855) (lf 6376054855)) (lf 8121032761)) (node (node (lf 1155211) (lf 109964250579008) (lf 1155211) (lf 1155211)) (node (lf 12416622745) (lf 15838576691) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 108864805060676) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106302)) (node (node (lf 12416393353) (lf 131952939237420) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 8117261021547782684680) (lf 1581121) (lf 1581121)) (node (lf 128108608659625) (lf 990900775847329862) (lf 128108608659625) (lf 128108608659625)) (lf 3277089)) (node (node (lf 123708011454623) (lf 131956696973340) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695949) (lf 8781370831999322030092) (lf 1695949) (lf 1695949)) (lf 9372026984762366017742) (lf 3162463))) (node (node (node (lf 1138823) (lf 13423370268) (lf 1138823) (lf 1138823)) (node (lf 16174620817) (lf 135799081926668) (lf 16174620817) (lf 16174620817)) (node (lf 1794139) (lf 8707854079378573721626) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 148439304618014) (lf 16107765955) (lf 148439304618014) (lf 148439304618014)) (node (lf 1126004372998078618) (lf 107764152664132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106993846205060452603936802) (lf 14898937936) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304358969537)) (node (node (lf 981886983952621706) (lf 1117010364996714582) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 565315) (lf 9127460872) (lf 565315) (lf 565315)) (node (lf 9150666052578913616040) (lf 1071984262045827152) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359031)) (node (node (lf 6912598055) (lf 1117024660526923820) (lf 6912598055) (lf 6912598055)) (node (lf 15906480325) (lf 8781496932788888633356) (lf 15906480325) (lf 15906480325)) (lf 1153054011731837160) (lf 3244397))) (node (node (node (lf 1122437) (lf 1116999920575774750) (lf 1122437) (lf 1122437)) (node (lf 1482805) (lf 10737836064) (lf 1482805) (lf 1482805)) (node (lf 51133398294557) (lf 882793493264105504) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672658419772)) (node (node (lf 12147957893) (lf 136354475827320) (lf 12147957893) (lf 12147957893)) (node (lf 68723570745373) (lf 122052099571763) (lf 68723570745373) (lf 68723570745373)) (node (lf 134706081112293) (lf 140753058660456) (lf 134706081112293) (lf 134706081112293)) (lf 3318163)) (node (node (lf 1302559) (lf 7822131139562495524888) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 8781541966586139164680) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792478821) (lf 3195205)) (node (node (lf 15637881001) (lf 1117024661869101120) (lf 15637881001) (lf 15637881001)) (node (lf 909391) (lf 999876089399083020) (lf 909391) (lf 909391)) (lf 1728691) (lf 3219847))) (node (node (node (lf 891803995751907463) (lf 1116999921649516590) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1564823) (lf 13288128563) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703500) (lf 8707854082677108604960) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9445872513900345131228)) (node (node (lf 14429659287) (lf 1135043458626453624) (lf 14429659287) (lf 14429659287)) (node (lf 4362592287) (lf 6936606350433440595976) (lf 4362592287) (lf 4362592287)) (node (lf 128108608413863) (lf 8560181070686570725444) (lf 128108608413863) (lf 128108608413863)) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 1144001175226662940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 84671790792716) (lf 128106595147973) (lf 128106595147973)) (lf 8855504637150434525356) (lf 3342667)) (node (node (lf 4094009357) (lf 1117015867252473942) (lf 4094009357) (lf 4094009357)) (node (lf 14698602707) (lf 8117288053041151606810) (lf 14698602707) (lf 14698602707)) (lf 16980549845) (lf 107214464483380)))) (node (node (node (node (lf 155655) (lf 109964250251288) (lf 155655) (lf 155655)) (node (lf 11745468561) (lf 1071931485487259656) (lf 11745468561) (lf 11745468561)) (node (lf 122609976533143) (lf 8191237158922709663770) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284712)) (node (node (lf 147337511018500) (lf 1026927930309902400) (lf 147337511018500) (lf 147337511018500)) (node (lf 12416524441) (lf 15972810803) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 127556503011396) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2105473)) (node (node (lf 17044376608787) (lf 109963646206010) (lf 17044376608787) (lf 17044376608787)) (node (lf 11806492703664705601592) (lf 8781343808202534502408) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835915945) (lf 8781641079862801956934) (lf 136904835915945) (lf 136904835915945)) (lf 3424553)) (node (node (lf 864779649745617040) (lf 900814494077648926) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1679499) (lf 9395896332) (lf 1679499) (lf 1679499)) (lf 9372026984762097385646) (lf 3342687))) (node (node (node (lf 1204363) (lf 15033983004) (lf 1204363) (lf 1204363)) (node (lf 1080959579624636560) (lf 999897532962947084) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 6376087579) (lf 108862389141536) (lf 6376087579) (lf 6376087579)) (lf 16846250171)) (node (node (lf 10805715085) (lf 123159530987604) (lf 10805715085) (lf 10805715085)) (node (lf 35738222026781) (lf 1112516664463523908) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 17180917840) (lf 15504007331) (lf 15504007331)) (lf 141304224751809)) (node (node (lf 33537319477275) (lf 136354475409528) (lf 33537319477275) (lf 33537319477275)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 8707863122861712195676) (lf 8255283307) (lf 8255283307)) (lf 3506487)) (node (node (lf 15503515811) (lf 1080966177230372916) (lf 15503515811) (lf 15503515811)) (node (lf 15906480269) (lf 8191237151226128269324) (lf 15906480269) (lf 15906480269)) (lf 2007267) (lf 3309935))) (node (node (node (lf 1613957) (lf 123158389915688) (lf 1613957) (lf 1613957)) (node (lf 16443220149) (lf 846764694902824992) (lf 16443220149) (lf 16443220149)) (node (lf 1567303803656110108) (lf 8707745996286051516448) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 139105067180253)) (node (node (lf 116558434287748) (lf 131956697751652) (lf 116558434287748) (lf 116558434287748)) (node (lf 103916399665325) (lf 129754385449040) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229124) (lf 7305793462074738245692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178761)) (node (node (lf 6375612447) (lf 123158725328920) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504854511682) (lf 1062924286098538504) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1639378441399517284) (lf 3342661)) (node (node (lf 3154485283) (lf 16107962568) (lf 3154485283) (lf 3154485283)) (node (lf 130856783569094) (lf 8191345237617185357836) (lf 130856783569094) (lf 130856783569094)) (lf 8121131109) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 123158390014004) (lf 110510650499207) (lf 110510650499207)) (node (lf 9076653869361316282518) (lf 1466448) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451359) (lf 8707908125872637149216) (lf 69825364451359) (lf 69825364451359)) (lf 9335178535360133824700)) (node (node (lf 14429708439) (lf 1143997877900525592) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 8117197971152999383048) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 999906875724660804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326223)) (node (node (lf 1318945) (lf 864785690750451740) (lf 1318945) (lf 1318945)) (node (lf 127556839325892) (lf 693631313797922828) (lf 127556839325892) (lf 127556839325892)) (lf 1957999) (lf 3260753)) (node (node (lf 12684992653) (lf 1135043460572610680) (lf 12684992653) (lf 12684992653)) (node (lf 51132995625029) (lf 108861986488346) (lf 51132995625029) (lf 51132995625029)) (lf 16443416757) (lf 13422952587)))) (node (node (node (node (lf 548883) (lf 1135014318682636312) (lf 548883) (lf 548883)) (node (lf 12953428137) (lf 9395658764) (lf 12953428137) (lf 12953428137)) (node (lf 1108007568553853078) (lf 8781541976481743814682) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153058410315186360)) (node (node (lf 918813498284261508) (lf 1135014321366990912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094124059) (lf 17181335680) (lf 4094124059) (lf 4094124059)) (node (lf 141302345490593) (lf 13288210502) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590849)) (node (node (lf 50031738740763) (lf 109964048859200) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559295) (lf 720650712538939400) (lf 17248559295) (lf 17248559295)) (node (lf 136904835899561) (lf 999920069864292432) (lf 136904835899561) (lf 136904835899561)) (lf 3195179)) (node (node (lf 8265006124671624741008) (lf 131954818482216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1695883) (lf 129751768203276) (lf 1695883) (lf 1695883)) (lf 16175194349) (lf 3391845))) (node (node (node (lf 1597587) (lf 139651063988252) (lf 1597587) (lf 1597587)) (node (lf 434227) (lf 12013748250) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 127554087092256) (lf 16846135515) (lf 16846135515)) (lf 70926889607277)) (node (node (lf 1237139) (lf 123159665205334) (lf 1237139) (lf 1237139)) (node (lf 33539064438813) (lf 1153057307447263300) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930162520133) (lf 130856648556636) (lf 59930162520133) (lf 59930162520133)) (lf 141303419248833)) (node (node (lf 51131384569883) (lf 1117018061578109028) (lf 51131384569883) (lf 51131384569883)) (node (lf 1613893) (lf 8117414143935113560072) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 8781713149551467921500) (lf 909419) (lf 909419)) (lf 3309885)) (node (node (lf 57727112241161) (lf 1080969476167958586) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 891789697402585100) (lf 6376005711) (lf 6376005711)) (lf 2023651) (lf 3473779))) (node (node (node (lf 188423) (lf 878307491996762156) (lf 188423) (lf 188423)) (node (lf 1564857) (lf 1112510064977739808) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 8191246169420499304480) (lf 123709890978005) (lf 123709890978005)) (lf 141304224719037)) (node (node (lf 116560313385092) (lf 131956831969382) (lf 116560313385092) (lf 116560313385092)) (node (lf 139100905971885) (lf 140749501890640) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099008066820260036) (lf 8781541995173441486908) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326217)) (node (node (lf 105014166282395) (lf 1117015863091724312) (lf 105014166282395) (lf 105014166282395)) (node (lf 127007486189767) (lf 8781641045777941495816) (lf 127007486189767) (lf 127007486189767)) (lf 1639378441399468076) (lf 3260743)) (node (node (lf 7181131821) (lf 1135032463845720164) (lf 7181131821) (lf 7181131821)) (node (lf 22549241934) (lf 8707863078881247084556) (lf 22549241934) (lf 22549241934)) (lf 7852564565) (lf 9664815132))) (node (node (node (lf 110512261177481) (lf 878307492936286266) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543145) (lf 14765416540) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357382577569822) (lf 108864268189756) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 115457138711704186634747966)) (node (node (lf 1677910025) (lf 16107307036) (lf 1677910025) (lf 1677910025)) (node (lf 17114341567) (lf 8781280757807751200776) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 1153029265336959044) (lf 66527500755045) (lf 66527500755045)) (lf 3293467)) (node (node (lf 1297054836638056472) (lf 864793387331960860) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 127556839325832) (lf 8781343810401557757964) (lf 127556839325832) (lf 127556839325832)) (lf 13503584176538450182222) (lf 3227993)) (node (node (lf 129754989961356) (lf 630578718045208584) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916741) (lf 127553684439066) (lf 14295916741) (lf 14295916741)) (lf 974935) (lf 15033565323)))) (node (node (node (node (lf 1138821) (lf 107214463729692) (lf 1138821) (lf 1138821)) (node (lf 16174817453) (lf 882803942651101196) (lf 16174817453) (lf 16174817453)) (node (lf 8120885273) (lf 1062934181703188506) (lf 8120885273) (lf 8120885273)) (lf 8389615675)) (node (node (lf 3154370567) (lf 15034024075) (lf 3154370567) (lf 3154370567)) (node (lf 855787295844221082) (lf 999902477677985843) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564941984) (lf 129755660517446) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1729453183732744256)) (node (node (lf 10404369013426366930962) (lf 125357748519012) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526433) (lf 8781370829800298774536) (lf 12953526433) (lf 12953526433)) (node (lf 136904835670185) (lf 1153042459476590672) (lf 136904835670185) (lf 136904835670185)) (lf 3375413)) (node (node (lf 124256760676515) (lf 7084387488397454164012) (lf 124256760676515) (lf 124256760676515)) (node (lf 1794187) (lf 7305757406889440149516) (lf 1794187) (lf 1794187)) (lf 141303419347177) (lf 3539303))) (node (node (node (lf 872488965) (lf 837756401438113822) (lf 872488965) (lf 872488965)) (node (lf 1482931) (lf 84667764465690) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 7231970441589584003104) (lf 14967070875) (lf 14967070875)) (lf 70926889492541)) (node (node (lf 14161207443) (lf 125359359549540) (lf 14161207443) (lf 14161207443)) (node (lf 35738221912093) (lf 1112511167039520838) (lf 35738221912093) (lf 35738221912093)) (node (lf 13134604257418583777378) (lf 130856782774366) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9482761497348356702400)) (node (node (lf 51131384569869) (lf 139654084034686) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 9445615746041636225032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846266603) (lf 3440961)) (node (node (lf 11342766217) (lf 1026930679088971840) (lf 11342766217) (lf 11342766217)) (node (lf 7449731143) (lf 8707754992490189996044) (lf 7449731143) (lf 7449731143)) (lf 2056403) (lf 3424633))) (node (node (node (lf 11208302727) (lf 1144021519279570988) (lf 11208302727) (lf 11208302727)) (node (lf 1564851) (lf 13153894451) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 1062937480238071840) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664527069)) (node (node (lf 5838725143) (lf 136355549110392) (lf 5838725143) (lf 5838725143)) (node (lf 1135011022429913260) (lf 1112519964743286878) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 8707908141265799938108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260685)) (node (node (lf 122606218076311) (lf 864777994168942620) (lf 122606218076311) (lf 122606218076311)) (node (lf 7896134315035445444742) (lf 8781713103371979554824) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 139104396091621) (lf 3195211)) (node (node (lf 1342130966965370924) (lf 1144050658216755320) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6107619411) (lf 8781713105571002810380) (lf 6107619411) (lf 6107619411)) (lf 16712114405) (lf 107213659177000))) (node (node (node (lf 7379454313395251101828) (lf 131954483085370) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8120639529) (lf 15570108467) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862863) (lf 127555966140476) (lf 140202833862863) (lf 140202833862863)) (lf 140204578824415)) (node (node (lf 10268893321) (lf 123155906691102) (lf 10268893321) (lf 10268893321)) (node (lf 12819226783) (lf 6936669400828223897608) (lf 12819226783) (lf 12819226783)) (node (lf 1621353597059760168) (lf 9445723865418042146884) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3440927)) (node (node (lf 88521357598865) (lf 1135012667535654940) (lf 88521357598865) (lf 88521357598865)) (node (lf 745539) (lf 720652911562194956) (lf 745539) (lf 745539)) (lf 132507192058031) (lf 3244381)) (node (node (lf 909359) (lf 806229004821676040) (lf 909359) (lf 909359)) (node (lf 16443416773) (lf 7305757414586021543962) (lf 16443416773) (lf 16443416773)) (lf 2023639) (lf 16107307147))))) (node (node (node (node (node (lf 155653) (lf 139651064135806) (lf 155653) (lf 155653)) (node (lf 130854635823270) (lf 74774777298952) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376054807) (lf 7305793443383040573466) (lf 6376054807) (lf 6376054807)) (lf 113643749955258445950943288)) (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 16711622837) (lf 15839158380) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 13153992772) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230)) (node (node (lf 101715631349897) (lf 109963243552820) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222010401) (lf 8191047997842755108872) (lf 35738222010401) (lf 35738222010401)) (node (lf 136905372803303) (lf 999907975236288582) (lf 136905372803303) (lf 136905372803303)) (lf 3326241)) (node (node (lf 123705863905425) (lf 136355548954652) (lf 123705863905425) (lf 123705863905425)) (node (lf 1679555) (lf 103363488743436) (lf 1679555) (lf 1679555)) (lf 9372026984762366017710) (lf 3211615))) (node (node (node (lf 1204359) (lf 116561319460892) (lf 1204359) (lf 1204359)) (node (lf 16174817425) (lf 990868890009886732) (lf 16174817425) (lf 16174817425)) (node (lf 6376104027) (lf 8707908122574102265882) (lf 6376104027) (lf 6376104027)) (lf 17114816747)) (node (node (lf 1216014783430770694) (lf 136352865214584) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1548349) (lf 135802840023108) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 15570108496) (lf 15504023779) (lf 15504023779)) (lf 141304358904033)) (node (node (lf 981886983751221386) (lf 1144031962760986710) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 581699) (lf 120955406614536) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1071986461069115472) (lf 1925227) (lf 1925227)) (lf 3408183)) (node (node (lf 11342766243) (lf 1135039059036438572) (lf 11342766243) (lf 11342766243)) (node (lf 13758931085) (lf 7305793435686459179020) (lf 13758931085) (lf 13758931085)) (lf 111830139851395718072385586) (lf 3260781))) (node (node (node (lf 13221568645) (lf 1135014319085289502) (lf 13221568645) (lf 13221568645)) (node (lf 11363716799950966136882) (lf 12013797408) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718605853) (lf 8117450185926272122912) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658288700)) (node (node (lf 14295441541) (lf 138553498501187) (lf 14295441541) (lf 14295441541)) (node (lf 95509714830349899919622172) (lf 122053777408080) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307766132933) (lf 130857722298476) (lf 130307766132933) (lf 130307766132933)) (lf 3326211)) (node (node (lf 2214846491) (lf 7895918115857467949080) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 990866690986868744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 59930565189677) (lf 3227973)) (node (node (lf 15637749897) (lf 1135039060378615872) (lf 15637749897) (lf 15637749897)) (node (lf 14966972615) (lf 1062926485121794060) (lf 14966972615) (lf 14966972615)) (lf 9224480056518695862450) (lf 3391869))) (node (node (node (lf 1122313) (lf 1135014320159031342) (lf 1122313) (lf 1122313)) (node (lf 2023615) (lf 13289021510) (lf 2023615) (lf 2023615)) (node (lf 1135030266232471756) (lf 8781641058972081029152) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9445872513900345131196)) (node (node (lf 10671546515) (lf 1144050657881211000) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 7231754255613330292744) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526599) (lf 8707755023276515573828) (lf 131407143526599) (lf 131407143526599)) (lf 3244303)) (node (node (lf 999903581619609754) (lf 109962437394460) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 110514274869385) (lf 6936669403027247153164) (lf 110514274869385) (lf 110514274869385)) (lf 9298240007368015970476) (lf 3178833)) (node (node (lf 7315365933) (lf 136355549806712) (lf 7315365933) (lf 7315365933)) (node (lf 14430134419) (lf 8707583863400931000346) (lf 14430134419) (lf 14430134419)) (lf 16980549813) (lf 102264246198330)))) (node (node (node (node (lf 286727) (lf 123158389784600) (lf 286727) (lf 286727)) (node (lf 16174669993) (lf 1071931486091722760) (lf 16174669993) (lf 16174669993)) (node (lf 1108007568553951430) (lf 8560172040397571784730) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445854497302812360888)) (node (node (lf 147337511141389) (lf 1035935129564659776) (lf 147337511141389) (lf 147337511141389)) (node (lf 16711622825) (lf 15973376110) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 129755526299716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841401)) (node (node (lf 32437673631771) (lf 1026922979286351930) (lf 32437673631771) (lf 32437673631771)) (node (lf 11806492703664705568800) (lf 9445426594857286320136) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 8781650087062056714310) (lf 136905372803301) (lf 136905372803301)) (lf 3457321)) (node (node (lf 1008894837821472912) (lf 900822190659158046) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1695939) (lf 120955675049996) (lf 1695939) (lf 1695939)) (lf 9372022478413690945710) (lf 3514795))) (node (node (node (lf 1335435) (lf 16107724828) (lf 1335435) (lf 1335435)) (node (lf 1080969475363537040) (lf 1062947927746248716) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 104576584825608357357961242) (lf 10738073632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846119099)) (node (node (lf 10805715081) (lf 131955624009812) (lf 10805715081) (lf 10805715081)) (node (lf 33539064504365) (lf 1062957276212330564) (lf 33539064504365) (lf 33539064504365)) (node (lf 8634112179769926238370) (lf 122060555403356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141303956250849)) (node (node (lf 51129505521691) (lf 138553498665084) (lf 51129505521691) (lf 51129505521691)) (node (lf 1630403) (lf 130851011411976) (lf 1630403) (lf 1630403)) (node (lf 893035) (lf 8781650099156684619868) (lf 893035) (lf 893035)) (lf 3359035)) (node (node (lf 15503581351) (lf 1080969475765305396) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472097415308) (lf 8560172032700990390284) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007251) (lf 3482023))) (node (node (node (lf 1105927) (lf 131954482937896) (lf 1105927) (lf 1105927)) (node (lf 1098981675520925874) (lf 882803943993278496) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1567320846287716380) (lf 8781532972581023940640) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 139105067180221)) (node (node (lf 116560313385106) (lf 1117018065000661092) (lf 116560313385106) (lf 116560313385106)) (node (lf 139100906021045) (lf 135805524607056) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008067021611234) (lf 8560172059089269456956) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3211529)) (node (node (lf 6375596059) (lf 1008922874964770840) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 1071931485487497224) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1639370194860933164) (lf 3162439)) (node (node (lf 3959808045) (lf 136354475868280) (lf 3959808045) (lf 3959808045)) (node (lf 22549241934) (lf 8707854071681992327180) (lf 22549241934) (lf 22549241934)) (lf 8121131061) (lf 3277185))) (node (node (node (lf 110512261111943) (lf 131954483036212) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362543157) (lf 974928) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 8781695102167609573408) (lf 69825364418591) (lf 69825364418591)) (lf 9445872510601273245884)) (node (node (lf 14429642887) (lf 86871082516508) (lf 14429642887) (lf 14429642887)) (node (lf 8523341871) (lf 8190984947447971807240) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 1044942872669454404) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162395)) (node (node (lf 18144022470681) (lf 131952938418204) (lf 18144022470681) (lf 18144022470681)) (node (lf 110514207752328) (lf 8117261023746805940236) (lf 110514207752328) (lf 110514207752328)) (lf 61030076833839) (lf 3293521)) (node (node (lf 15906349229) (lf 1135043461646352504) (lf 15906349229) (lf 15906349229)) (node (lf 6241820741) (lf 10335420442) (lf 6241820741) (lf 6241820741)) (lf 991351) (lf 13423370384)))) (node (node (node (node (lf 548899) (lf 86870746972188) (lf 548899) (lf 548899)) (node (lf 11611218065) (lf 12013633548) (lf 11611218065) (lf 11611218065)) (node (lf 9076798001593970114710) (lf 990876586591518746) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056315)) (node (node (lf 7527046280383705464964) (lf 1144021520621748288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94905178124558541550665754) (lf 990895278289027123) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474209) (lf 120959567364166) (lf 141302345474209) (lf 141302345474209)) (lf 1729453183866994808)) (node (node (lf 10404224882845128286226) (lf 123158188392512) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953559225) (lf 8117288043145546956808) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803273) (lf 1044956066809086032) (lf 136905372803273) (lf 136905372803273)) (lf 3244331)) (node (node (lf 1008911880453030032) (lf 6862999537914772619308) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1794243) (lf 130851279847436) (lf 1794243) (lf 1794243)) (lf 141303419363561) (lf 3457381))) (node (node (node (lf 1597603) (lf 774706006654812190) (lf 1597603) (lf 1597603)) (node (lf 483379) (lf 846775146571595802) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 129753110380576) (lf 14832853147) (lf 14832853147)) (lf 68727732019293)) (node (node (lf 1269907) (lf 131955758227542) (lf 1269907) (lf 1269907)) (node (lf 68723570860061) (lf 135802974240838) (lf 68723570860061) (lf 68723570860061)) (node (lf 64328745951333) (lf 140752253354076) (lf 64328745951333) (lf 64328745951333)) (lf 9482770506747171700928)) (node (node (lf 33537319477261) (lf 1135032460087623780) (lf 33537319477261) (lf 33537319477261)) (node (lf 1459221260487139394) (lf 8560136001704948105224) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1007723) (lf 8781713150650979549278) (lf 1007723) (lf 1007723)) (lf 3350935)) (node (node (lf 57728185999369) (lf 1026930678686318650) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449747535) (lf 8117459182130410602508) (lf 7449747535) (lf 7449747535)) (lf 2023635) (lf 3506547))) (node (node (node (lf 319495) (lf 109964250415148) (lf 319495) (lf 319495)) (node (lf 1515687) (lf 12616958003) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 990879885126402080) (lf 139103322218715) (lf 139103322218715)) (lf 141304224653533)) (node (node (lf 1237015) (lf 1117019164512288870) (lf 1237015) (lf 1237015)) (node (lf 864795044787683500) (lf 140754065293392) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1099008067021611204) (lf 8560280145480326545468) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3178765)) (node (node (lf 122606352326811) (lf 1144046256949018648) (lf 122606352326811) (lf 122606352326811)) (node (lf 127008023060679) (lf 8707863076682223829000) (lf 127008023060679) (lf 127008023060679)) (lf 139104396091627) (lf 3293511)) (node (node (lf 7181131823) (lf 136355549610104) (lf 7181131823) (lf 7181131823)) (node (lf 22549241934) (lf 8781650055176219508748) (lf 22549241934) (lf 22549241934)) (lf 7852564533) (lf 13087408156))) (node (node (node (lf 110512261243017) (lf 109964250529850) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543129) (lf 14764925020) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862875) (lf 12617121852) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887647)) (node (node (lf 2214797321) (lf 138548129792028) (lf 2214797321) (lf 2214797321)) (node (lf 12819325103) (lf 9445363544462503018504) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 8191345268403510935620) (lf 57731273498665) (lf 57731273498665)) (lf 3326235)) (node (node (lf 1297071879269629980) (lf 131953878056988) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 127556839309448) (lf 87970325725196) (lf 127556839309448) (lf 127556839309448)) (lf 13503516619794991923246) (lf 3490139)) (node (node (lf 1433647) (lf 806221308240166920) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 129752707727386) (lf 134705007206597) (lf 134705007206597)) (lf 2040055) (lf 15033565251)))) (node (node (node (node (lf 1204357) (lf 107214866432028) (lf 1204357) (lf 1204357)) (node (lf 16174653585) (lf 1112496869495832588) (lf 16174653585) (lf 16174653585)) (node (lf 8120868889) (lf 1071941381092147226) (lf 8120868889) (lf 8120868889)) (lf 17114833147)) (node (node (lf 148437157003270) (lf 15034024131) (lf 148437157003270) (lf 148437157003270)) (node (lf 1126004373065261234) (lf 1062952873400696883) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589668512) (lf 130855172161606) (lf 140752589668512) (lf 140752589668512)) (lf 141304359002361)) (node (node (lf 10404369013426501148690) (lf 16107765904) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 17248559289) (lf 103363220307976) (lf 17248559289) (lf 17248559289)) (node (lf 9150666052579048063144) (lf 1044957166320730192) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391797)) (node (node (lf 1368103) (lf 1080966176693501996) (lf 1368103) (lf 1368103)) (node (lf 1925259) (lf 8117414146134136815628) (lf 1925259) (lf 1925259)) (lf 16175177961) (lf 3309929))) (node (node (node (lf 4630585349) (lf 878304192522305566) (lf 4630585349) (lf 4630585349)) (node (lf 1532083) (lf 135800021450778) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 8117414157129253093408) (lf 14698569883) (lf 14698569883)) (lf 70926889361469)) (node (node (lf 14161240211) (lf 126458871177318) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 1112516664597741638) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307766132963) (lf 140752387571806) (lf 130307766132963) (lf 130307766132963)) (lf 3162371)) (node (node (lf 10478020867438799962124) (lf 1135043455203901560) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125908377215173) (lf 891787498379329544) (lf 125908377215173) (lf 125908377215173)) (lf 16040943843) (lf 3522881)) (node (node (lf 15637749927) (lf 1117002671636545600) (lf 15637749927) (lf 15637749927)) (node (lf 647239) (lf 8781541968785162420236) (lf 647239) (lf 647239)) (lf 2056371) (lf 3449251))) (node (node (node (lf 13355786375) (lf 878307492130979886) (lf 13355786375) (lf 13355786375)) (node (lf 1466535) (lf 13154803780) (lf 1466535) (lf 1466535)) (node (lf 1008927827197329612) (lf 1071944679627030560) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 139104664527037)) (node (node (lf 10268893331) (lf 136355549569144) (lf 10268893331) (lf 10268893331)) (node (lf 1135012671898681516) (lf 5682227753418909384712) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 131407277777123) (lf 8781695117560772362300) (lf 131407277777123) (lf 131407277777123)) (lf 3293453)) (node (node (lf 122608365592731) (lf 109961766223900) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486430125394151096454) (lf 9445795890026731372552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127590573) (lf 3244363)) (node (node (lf 1342130966965354530) (lf 1008923978502946900) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 102157552558725185994768402) (lf 87971265249306) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712114389) (lf 107213927612460))) (node (node (node (lf 7379454317793297612932) (lf 1116999922454822970) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639513) (lf 15570722920) (lf 8120639513) (lf 8120639513)) (node (lf 123710025097375) (lf 129754989428796) (lf 123710025097375) (lf 123710025097375)) (lf 140204578693311)) (node (node (lf 88520954929289) (lf 1116979578671136798) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325167) (lf 7231817306008113594376) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598295080) (lf 8560289157077627813956) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3490079)) (node (node (lf 106113677910169) (lf 125357748158492) (lf 106113677910169) (lf 106113677910169)) (node (lf 876611) (lf 8117288045344570212364) (lf 876611) (lf 876611)) (lf 140203907735727) (lf 3277149)) (node (node (lf 7449468967) (lf 12013600776) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 8117414153830718210074) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2039929) (lf 16107307075))))) (node (node (node (node (node (lf 286725) (lf 107212584484888) (lf 286725) (lf 286725)) (node (lf 11745468585) (lf 135798813491208) (lf 11745468585) (lf 11745468585)) (node (lf 52232641470535) (lf 882790194729222170) (lf 52232641470535) (lf 52232641470535)) (lf 141303956283625)) (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 12953526425) (lf 15838666860) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 120959433146436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766)) (node (node (lf 828750302635278472) (lf 1026919680751468596) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 70922862567457) (lf 8559982879317617229832) (lf 70922862567457) (lf 70922862567457)) (node (lf 132506789404873) (lf 1071965570347958342) (lf 132506789404873) (lf 132506789404873)) (lf 3375401)) (node (node (lf 123708011454617) (lf 139654083887132) (lf 123708011454617) (lf 123708011454617)) (node (lf 1794253) (lf 107761535320076) (lf 1794253) (lf 1794253)) (lf 8855513644349823500462) (lf 3277151))) (node (node (node (lf 1335431) (lf 117660831105052) (lf 1335431) (lf 1335431)) (node (lf 864786797510852752) (lf 990890333708189708) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 8255152219) (lf 103364830920736) (lf 8255152219) (lf 8255152219)) (lf 17114816731)) (node (node (lf 88520417976457) (lf 138551888470140) (lf 88520417976457) (lf 88520417976457)) (node (lf 35738222026805) (lf 1112511166905303108) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772459235) (lf 15838576720) (lf 15772459235) (lf 15772459235)) (lf 141304358772929)) (node (node (lf 8043618172539877081226) (lf 125359359131748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 680003) (lf 122054918258696) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 1153051255569743952) (lf 7449976939) (lf 7449976939)) (lf 3424567)) (node (node (lf 15503532199) (lf 1144046258291195948) (lf 15503532199) (lf 15503532199)) (node (lf 15906611405) (lf 882782498147827724) (lf 15906611405) (lf 15906611405)) (lf 2023669) (lf 3309933))) (node (node (node (lf 1155205) (lf 878307491728326696) (lf 1155205) (lf 1155205)) (node (lf 1387172460663054386) (lf 10738393120) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725718556701) (lf 8191237162221244547104) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768237)) (node (node (lf 14295670937) (lf 138553499082876) (lf 14295670937) (lf 14295670937)) (node (lf 106115557187765) (lf 135804584968272) (lf 106115557187765) (lf 106115557187765)) (node (lf 134705812644037) (lf 140753327095916) (lf 134705812644037) (lf 134705812644037)) (lf 3547567)) (node (node (lf 52229017165851) (lf 9150296712871999160344) (lf 52229017165851) (lf 52229017165851)) (node (lf 8412670172895966150788) (lf 999873890375827464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68726792478765) (lf 3260741)) (node (node (lf 128105521160329) (lf 1144046259633373248) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 1071933684510752780) (lf 16040714439) (lf 16040714439)) (lf 2007157) (lf 3416479))) (node (node (node (lf 1188963496369373188) (lf 878307492533633076) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1368215) (lf 16577511494) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 9445723845626832846880) (lf 1826911) (lf 1826911)) (lf 9445872513900345000124)) (node (node (lf 14429642899) (lf 1144052856904466556) (lf 14429642899) (lf 14429642899)) (node (lf 4228341807) (lf 7305541231908302716936) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 9445624786226239815748) (lf 131407143297191) (lf 131407143297191)) (lf 3260687)) (node (node (lf 999903581619609750) (lf 810742494416699420) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128106595147913) (lf 7231817308207136849932) (lf 128106595147913) (lf 128106595147913)) (lf 9298226494919463764140) (lf 3211601)) (node (node (lf 7315234829) (lf 138554573062268) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 103364428267546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547861) (lf 107214867136570)))) (node (node (node (node (lf 548871) (lf 131954482806808) (lf 548871) (lf 548871)) (node (lf 12953444497) (lf 806229005090111500) (lf 12953444497) (lf 12953444497)) (node (lf 1108007568553951382) (lf 9445615755937240875034) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315284664)) (node (node (lf 1206988891270258692) (lf 131954483134528) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16711622809) (lf 15972884590) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 130855037943876) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841345)) (node (node (lf 50029859676187) (lf 131953878761530) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575613) (lf 87970057289736) (lf 12953575613) (lf 12953575613)) (node (lf 132506789388489) (lf 8781695123058330501190) (lf 132506789388489) (lf 132506789388489)) (lf 3522857)) (node (node (lf 1008911880453079192) (lf 131956429013022) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1794255) (lf 122055186694156) (lf 1794255) (lf 1794255)) (lf 132507192107241) (lf 3195235))) (node (node (node (lf 1597579) (lf 136352529055772) (lf 1597579) (lf 1597579)) (node (lf 1080969475363504272) (lf 1112519959240359948) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 14967087323) (lf 120957017227296) (lf 14967087323) (lf 14967087323)) (lf 9372081034554964132026)) (node (node (lf 87970662154376) (lf 1117009268907638868) (lf 87970662154376) (lf 87970662154376)) (node (lf 33539064504349) (lf 1112519962998456388) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 127558113624156) (lf 1876069) (lf 1876069)) (lf 141303956250817)) (node (node (lf 33537051025421) (lf 139653010292862) (lf 33537051025421) (lf 33537051025421)) (node (lf 1728707) (lf 140746616209416) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 9445732885811436437596) (lf 7449960547) (lf 7449960547)) (lf 3440955)) (node (node (lf 8486285992611741450374) (lf 1026930678283665460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 8781532961585907662860) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 3359091))) (node (node (node (lf 73735) (lf 1116999921246863400) (lf 73735) (lf 73735)) (node (lf 93696104730989123072213014) (lf 990879885126164512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492372788973043740) (lf 9445615759235775758368) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149)) (node (node (lf 954862087250788484) (lf 1135032463510175844) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 139100906021037) (lf 130853897093200) (lf 139100906021037) (lf 139100906021037)) (node (lf 1062977070778040516) (lf 8781532987974186729532) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3227913)) (node (node (lf 86441664369572614550798358) (lf 1008923974476415000) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12027736546106338197510) (lf 1152996279988125704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1639378441399517228) (lf 3211591)) (node (node (lf 7181033517) (lf 138553499123836) (lf 7181033517) (lf 7181033517)) (node (lf 22549241934) (lf 8781641047976964751372) (lf 22549241934) (lf 22549241934)) (lf 8389566549) (lf 3309953))) (node (node (node (lf 110510650499205) (lf 1116999922052169780) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825639465) (lf 2023504) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357382577635406) (lf 8781713116566119088160) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 13422952476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575611) (lf 8559919828922833928200) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 1062957271447371844) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195163)) (node (node (lf 35736342749213) (lf 131953475354652) (lf 35736342749213) (lf 35736342749213)) (node (lf 1044945627757707400) (lf 8191048000041778364428) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826438324271) (lf 3342673)) (node (node (lf 15906218125) (lf 1144050660901109880) (lf 15906218125) (lf 15906218125)) (node (lf 121510330785989) (lf 120956614574106) (lf 121510330785989) (lf 121510330785989)) (lf 1040503) (lf 116561319952468)))) (node (node (node (node (lf 9518817198302440767492) (lf 107212987154460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16174653609) (lf 9396215820) (lf 16174653609) (lf 16174653609)) (node (lf 8120885333) (lf 999883785980477466) (lf 8120885333) (lf 8120885333)) (lf 8523849851)) (node (node (lf 918828891648401546) (lf 116561655914580) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105016045559963) (lf 990895284127760444) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668572) (lf 122059079008326) (lf 140752589668572) (lf 140752589668572)) (lf 1729453183866994752)) (node (node (lf 10404368998033204142098) (lf 1026926277821235264) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953559201) (lf 8191075019440519381000) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803241) (lf 1062970465587003472) (lf 136905372803241) (lf 136905372803241)) (lf 3309867)) (node (node (lf 319523) (lf 7084360466799689891884) (lf 319523) (lf 319523)) (node (lf 1925315) (lf 140746884644876) (lf 1925315) (lf 1925315)) (lf 16175194345) (lf 3408231))) (node (node (node (lf 7158066364012550996100) (lf 878296495940796446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 882803943590625306) (lf 417827) (lf 417827)) (node (lf 14967070931) (lf 130852622024736) (lf 14967070931) (lf 14967070931)) (lf 68727732019261)) (node (node (lf 1728659) (lf 1117010368419266646) (lf 1728659) (lf 1728659)) (node (lf 35738221977629) (lf 990900781685899334) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930430971973) (lf 127558247841886) (lf 59930430971973) (lf 59930430971973)) (lf 9482770506746634698944)) (node (node (lf 51129505521677) (lf 136355549151352) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459212463387459588) (lf 8781496930589865377800) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16040960235) (lf 3375425)) (node (node (lf 1333122668064743462) (lf 131956429242426) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 663631) (lf 8191246158425383026700) (lf 663631) (lf 663631)) (lf 2023603) (lf 3252619))) (node (node (node (lf 581639) (lf 131954482970668) (lf 581639) (lf 581639)) (node (lf 1515671) (lf 12617932860) (lf 1515671) (lf 1515671)) (node (lf 123709890928845) (lf 999887084515360800) (lf 123709890928845) (lf 123709890928845)) (lf 141304224653501)) (node (node (lf 2080579607) (lf 1135033563021803622) (lf 2080579607) (lf 2080579607)) (node (lf 1135012671898730676) (lf 999920075568562268) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892455) (lf 8707854098070271393852) (lf 1892455) (lf 1892455)) (lf 3195149)) (node (node (lf 122606352326807) (lf 810734797835190300) (lf 122606352326807) (lf 122606352326807)) (node (lf 127008023044231) (lf 8781650052977196253192) (lf 127008023044231) (lf 127008023044231)) (lf 139104127639781) (lf 3342663)) (node (node (lf 1342104577880981538) (lf 138554572865660) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 2752593) (lf 8781695091172493295628) (lf 2752593) (lf 2752593)) (lf 7852433461) (lf 86871082819614))) (node (node (node (lf 6198790635083801870468) (lf 123157785698362) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8120705081) (lf 16577691740) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 120958896275516) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887615)) (node (node (lf 3825410057) (lf 774706006990356510) (lf 3825410057) (lf 3825410057)) (node (lf 12819325087) (lf 5903651732698609958920) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 8560280149878373056580) (lf 66527500738601) (lf 66527500738601)) (lf 3375389)) (node (node (lf 1297071879269629976) (lf 1135009369000722460) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 745551) (lf 6936696424625011425292) (lf 745551) (lf 745551)) (lf 13503584176538449985582) (lf 3178845)) (node (node (lf 385063) (lf 630578722608611336) (lf 385063) (lf 385063)) (node (lf 14832804037) (lf 130852219371546) (lf 14832804037) (lf 14832804037)) (lf 2089207) (lf 15033983120)))) (node (node (node (node (lf 1335429) (lf 107215269134364) (lf 1335429) (lf 1335429)) (node (lf 12953395345) (lf 891811141905858572) (lf 12953395345) (lf 12953395345)) (node (lf 189124053745688) (lf 1153006175592775706) (lf 189124053745688) (lf 189124053745688)) (lf 16980599019)) (node (node (lf 148439304486918) (lf 125357748936804) (lf 148439304486918) (lf 148439304486918)) (node (lf 9224227824150620029082) (lf 1062952878165819452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589652128) (lf 140750776959046) (lf 140752589652128) (lf 140752589652128)) (lf 141304359002337)) (node (node (lf 837756402512576650) (lf 136352864796792) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17248559265) (lf 107761266884616) (lf 17248559265) (lf 17248559265)) (node (lf 8855486620552901755048) (lf 1062971565098647632) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424565)) (node (node (lf 3154452519) (lf 1080969475228434476) (lf 3154452519) (lf 3154452519)) (node (lf 8634058124478226382986) (lf 8191201122429109239820) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 17248952557) (lf 3178861))) (node (node (node (lf 4630618117) (lf 878307491057238046) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 990890334647713818) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 8707709967489032486944) (lf 16846119067) (lf 16846119067)) (lf 68727329366109)) (node (node (lf 12147957907) (lf 16107962435) (lf 12147957907) (lf 12147957907)) (node (lf 33538661785629) (lf 1153057307581481030) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474425541) (lf 129757942218856) (lf 128108474425541) (lf 128108474425541)) (lf 3227907)) (node (node (lf 10478164998020239958042) (lf 1144050654458658936) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8412670172896167502018) (lf 8191246156226359771144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846282987) (lf 3547567)) (node (node (lf 128104447402121) (lf 131956429291584) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 9445624755439914237964) (lf 7449862223) (lf 7449862223)) (lf 1859795) (lf 3539321))) (node (node (node (lf 13355901063) (lf 109964250431534) (lf 13355901063) (lf 13355901063)) (node (lf 1466519) (lf 13154312260) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520916) (lf 1153009474127659040) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139104664395965)) (node (node (lf 10671562903) (lf 138554572824700) (lf 10671562903) (lf 10671562903)) (node (lf 4362592315) (lf 5903588682303826657288) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 891820483728162884) (lf 128108608643271) (lf 128108608643271)) (lf 3326221)) (node (node (lf 855771900802187414) (lf 954849988058529820) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8486466154191170060422) (lf 9445804897225986129928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298240007368016167116) (lf 3260747)) (node (node (lf 1342130966965370914) (lf 1117015867118256212) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430150867) (lf 6936696432321592819738) (lf 14430150867) (lf 14430150867)) (lf 16712114357) (lf 95667176431662))) (node (node (node (lf 7379454317793767399558) (lf 1135014320964337722) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953526453) (lf 15570231400) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 130854501072956) (lf 140202833862815) (lf 140202833862815)) (lf 140203773386943)) (node (node (lf 10805780617) (lf 1134999474738790440) (lf 10805780617) (lf 10805780617)) (node (lf 17114325151) (lf 7305604282303086018568) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 8781650085962545086532) (lf 136904835916005) (lf 136904835916005)) (lf 3178785)) (node (node (lf 123705863954585) (lf 16107765788) (lf 123705863954585) (lf 123705863954585)) (node (lf 876635) (lf 8191075021639542636556) (lf 876635) (lf 876635)) (lf 131407411994799) (lf 3293533)) (node (node (lf 7449600047) (lf 16577003528) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 8560136011600552755226) (lf 1761367) (lf 1761367)) (lf 8121131113) (lf 16107724944))))) (node (node (node (node (node (lf 548869) (lf 878307490654584856) (lf 548869) (lf 548869)) (node (lf 12953444525) (lf 990890333439754248) (lf 12953444525) (lf 12953444525)) (node (lf 122609976631495) (lf 8117450182627737239578) (lf 122609976631495) (lf 122609976631495)) (lf 141303956185273)) (node (node (lf 147336437276676) (lf 123158390112320) (lf 147336437276676) (lf 147336437276676)) (node (lf 16711688377) (lf 16577822828) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 122058944790596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 1116991673299042356) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 8707556831907562078216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915977) (lf 1153030364848586822) (lf 136904835915977) (lf 136904835915977)) (lf 3408169)) (node (node (lf 123708011454609) (lf 1135043453861691420) (lf 123708011454609) (lf 123708011454609)) (node (lf 1925325) (lf 108861046964236) (lf 1925325) (lf 1925325)) (lf 9372026984762365821102) (lf 3318163))) (node (node (node (lf 1597575) (lf 15033524252) (lf 1597575) (lf 1597575)) (node (lf 1080969475363537064) (lf 990868891822161932) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 6241869851) (lf 107762877497376) (lf 6241869851) (lf 6241869851)) (lf 17114816699)) (node (node (lf 9731940489) (lf 139651400097918) (lf 9731940489) (lf 9731940489)) (node (lf 35738222026797) (lf 1044942877702815812) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789603) (lf 15972810832) (lf 15369789603) (lf 15369789603)) (lf 141304224751841)) (node (node (lf 18143888236557) (lf 16107962512) (lf 18143888236557) (lf 18143888236557)) (node (lf 811075) (lf 127552476479496) (lf 811075) (lf 811075)) (node (lf 7315742819) (lf 1153052355081388112) (lf 7315742819) (lf 7315742819)) (lf 3473719)) (node (node (lf 11745419427) (lf 131956429144110) (lf 11745419427) (lf 11745419427)) (node (lf 14832738445) (lf 8117450174931155845132) (lf 14832738445) (lf 14832738445)) (lf 2056437) (lf 3285391))) (node (node (node (lf 13221601413) (lf 109964250382376) (lf 13221601413) (lf 13221601413)) (node (lf 12685090997) (lf 16577200160) (lf 12685090997) (lf 12685090997)) (node (lf 1567320846287716436) (lf 8560172043696106668064) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 141304224768221)) (node (node (lf 98966248243332) (lf 139653010710654) (lf 98966248243332) (lf 98966248243332)) (node (lf 139101174472891) (lf 135805256138832) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081079493) (lf 140753461313646) (lf 134706081079493) (lf 134706081079493)) (lf 3383707)) (node (node (lf 2214846487) (lf 1008911879848329240) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1044909887320621064) (lf 1630279) (lf 1630279)) (lf 68726792429613) (lf 3293509)) (node (node (lf 1044936279962468488) (lf 123159665246294) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040845519) (lf 1152998479011381260) (lf 16040845519) (lf 16040845519)) (lf 8389599349) (lf 3383707))) (node (node (node (lf 1188972292462395396) (lf 109964250480692) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2023575) (lf 655411) (lf 2023575) (lf 2023575)) (node (lf 52232909938719) (lf 8781650066171335786528) (lf 52232909938719) (lf 52232909938719)) (lf 9445872513899808129212)) (node (node (lf 10671546503) (lf 1116976280136253464) (lf 10671546503) (lf 10671546503)) (node (lf 4228341791) (lf 630578719991365640) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394310) (lf 990899676335702084) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293455)) (node (node (lf 999903581552459926) (lf 837764092583575580) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128106595131529) (lf 7305604284502109274124) (lf 128106595131529) (lf 128106595131529)) (lf 9298240007367613317292) (lf 3244369)) (node (node (lf 59927477723149) (lf 139654084690046) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 107762474844186) (lf 1744981) (lf 1744981)) (lf 16443547829) (lf 107215269789760)))) (node (node (node (node (lf 286739) (lf 1116999920173121560) (lf 286739) (lf 286739)) (node (lf 16174817455) (lf 1112477078286237708) (lf 16174817455) (lf 16174817455)) (node (lf 1108003719927611542) (lf 891797393983979546) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1121531563521933496)) (node (node (lf 774698310208405636) (lf 1116999922857476160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1531963) (lf 16577839214) (lf 1531963) (lf 1531963)) (node (lf 123710025212065) (lf 140750642741316) (lf 123710025212065) (lf 123710025212065)) (lf 70927023808577)) (node (node (lf 50031738724379) (lf 1116994971833925690) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575585) (lf 6936696422425988169736) (lf 12953575585) (lf 12953575585)) (node (lf 136904835899593) (lf 8781713137456840015942) (lf 136904835899593) (lf 136904835899593)) (lf 3162411)) (node (node (lf 1008911880453079184) (lf 1144046257351671838) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1925327) (lf 127552744914956) (lf 1925327) (lf 1925327)) (lf 141303419363565) (lf 3375461))) (node (node (node (lf 1335443) (lf 138551552344092) (lf 1335443) (lf 1335443)) (node (lf 1080969475229286544) (lf 10335182874) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 14832853203) (lf 122056528871456) (lf 14832853203) (lf 14832853203)) (lf 2072701)) (node (node (lf 1204243) (lf 1135023667417153620) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 1153029268759904324) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430972003) (lf 129757136912476) (lf 59930430972003) (lf 59930430972003)) (lf 141303956119745)) (node (node (lf 51129237069837) (lf 131956697333860) (lf 51129237069837) (lf 51129237069837)) (node (lf 1859779) (lf 7305757404690416893960) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 8781695135152958406748) (lf 8255299691) (lf 8255299691)) (lf 3506491)) (node (node (lf 1384489) (lf 131956429193268) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 9445615748240659480588) (lf 5436465223) (lf 5436465223)) (lf 2056439) (lf 3391859))) (node (node (node (lf 4764803079) (lf 1135014319756378152) (lf 4764803079) (lf 4764803079)) (node (lf 1515699) (lf 990879886938439712) (lf 1515699) (lf 1515699)) (node (lf 1567320846287667228) (lf 891800692518862880) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 141304224719069)) (node (node (lf 116560313335940) (lf 1144039662764933220) (lf 116560313335940) (lf 116560313335940)) (node (lf 139101174472885) (lf 135805658841168) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099005867797004484) (lf 8707755018878469062716) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3260681)) (node (node (lf 88521357615255) (lf 131956428963864) (lf 88521357615255) (lf 88521357615255)) (node (lf 98531217821735768159698950) (lf 8707854069482969071624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13429788191944845590572) (lf 3227975)) (node (node (lf 7181017123) (lf 131956697792612) (lf 7181017123) (lf 7181017123)) (node (lf 22549241934) (lf 8560289126291302236172) (lf 22549241934) (lf 22549241934)) (lf 8389566517) (lf 107212585435160))) (node (node (node (lf 110511187435657) (lf 1135014320561684532) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639541) (lf 14764703795) (lf 8120639541) (lf 8120639541)) (node (lf 12913148743045081579550) (lf 107764756545596) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 70927023726687)) (node (node (lf 1253401) (lf 117657408552988) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 8707493781512778776584) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 1071964470836330564) (lf 1908841) (lf 1908841)) (lf 3277083)) (node (node (lf 35736342732825) (lf 1135006070465789980) (lf 35736342732825) (lf 35736342732825)) (node (lf 1044945627757707400) (lf 8707556834106585333772) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826438291503) (lf 3195219)) (node (node (lf 130304812884109) (lf 1144052859924365436) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804051) (lf 122056126218266) (lf 14832804051) (lf 14832804051)) (lf 974951) (lf 117660831580246)))) (node (node (node (node (lf 1106053) (lf 95662008287260) (lf 1106053) (lf 1106053)) (node (lf 12953428113) (lf 16577036300) (lf 12953428113) (lf 12953428113)) (node (lf 5839167513) (lf 1044919782925271066) (lf 5839167513) (lf 5839167513)) (lf 8389615707)) (node (node (lf 918828891447050372) (lf 117661167542358) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 138001394393243) (lf 1112510066856788028) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709958095008) (lf 127556637229126) (lf 123709958095008) (lf 123709958095008)) (lf 1729453183866961984)) (node (node (lf 10404369013426501156891) (lf 131954281414720) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17248559293) (lf 8707583853505326350344) (lf 17248559293) (lf 17248559293)) (node (lf 132506789159081) (lf 1071977664975962192) (lf 132506789159081) (lf 132506789159081)) (lf 3326251)) (node (node (lf 811043) (lf 1080962878158569516) (lf 811043) (lf 811043)) (node (lf 1925339) (lf 7231970430594467725324) (lf 1925339) (lf 1925339)) (lf 17248952559) (lf 3457383))) (node (node (node (lf 1089541) (lf 783713205909569566) (lf 1089541) (lf 1089541)) (node (lf 417811) (lf 891811142845382682) (lf 417811) (lf 417811)) (node (lf 16846151899) (lf 140748226822176) (lf 16846151899) (lf 16846151899)) (lf 70926889492573)) (node (node (lf 10403111059) (lf 1135024766928781398) (lf 10403111059) (lf 10403111059)) (node (lf 68723839311925) (lf 999907980940656710) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918533) (lf 129757271130206) (lf 64328745918533) (lf 64328745918533)) (lf 9482770504547611443392)) (node (node (lf 51131384602653) (lf 138554572406908) (lf 51131384602653) (lf 51131384602653)) (node (lf 1459221259480481796) (lf 882780299124572168) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 15906726115) (lf 3408193)) (node (node (lf 10920940896786378440712) (lf 1080989267377553466) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6375989319) (lf 8560181039900245147660) (lf 6375989319) (lf 6375989319)) (lf 2056419) (lf 3408249))) (node (node (node (lf 10134560903) (lf 1116999921515298860) (lf 10134560903) (lf 10134560903)) (node (lf 2023609) (lf 12617441340) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 1044923081460154400) (lf 139103322218709) (lf 139103322218709)) (lf 141304224522429)) (node (node (lf 5838675991) (lf 1144040762276560998) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898730668) (lf 1062971569863491678) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 61029942616135) (lf 8781641074365243818044) (lf 61029942616135) (lf 61029942616135)) (lf 3244301)) (node (node (lf 122608365609119) (lf 837756396002066460) (lf 122608365609119) (lf 122608365609119)) (node (lf 8486466157489772093634) (lf 8781695088973470040072) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 139104127639725) (lf 3162443)) (node (node (lf 1342130966160048162) (lf 139654084493438) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839167571) (lf 9445777877827245113356) (lf 5839167571) (lf 5839167571)) (lf 16980582645) (lf 107212988088350))) (node (node (node (lf 7379382255801213173892) (lf 131953878720570) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541145) (lf 14899634270) (lf 3825541145) (lf 3825541145)) (node (lf 123710025162911) (lf 122058407919676) (lf 123710025162911) (lf 123710025162911)) (lf 141304358756543)) (node (node (lf 10805780631) (lf 837756401773658142) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 84671522357256) (lf 17114325179) (lf 17114325179)) (node (lf 1621361843598311524) (lf 8781641078763290329156) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490077)) (node (node (lf 1297071879269613592) (lf 131954280759324) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 876623) (lf 7231844329804901122060) (lf 876623) (lf 876623)) (lf 140203907735783) (lf 3195229)) (node (node (lf 516143) (lf 1112466082901360648) (lf 516143) (lf 516143)) (node (lf 16443482325) (lf 7231970438291049119770) (lf 16443482325) (lf 16443482325)) (lf 2023655) (lf 126456924602470)))) (node (node (node (node (lf 1597573) (lf 13422911516) (lf 1597573) (lf 1597573)) (node (lf 16174817449) (lf 1112497969007476748) (lf 16174817449) (lf 16174817449)) (node (lf 189124053729304) (lf 8191345245313766752282) (lf 189124053729304) (lf 189124053729304)) (lf 16980599003)) (node (node (lf 148439304617990) (lf 126457260564582) (lf 148439304617990) (lf 148439304617990)) (node (lf 1126003273486450842) (lf 1112518862949941308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 14764703824) (lf 6913040483) (lf 6913040483)) (lf 141304359002305)) (node (node (lf 981871590588432522) (lf 1144030863249358932) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933595545760) (lf 108860778528776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9150666052579047833768) (lf 1071978764487606352) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473717)) (node (node (lf 6912548903) (lf 131956429127724) (lf 6912548903) (lf 6912548903)) (node (lf 14832738501) (lf 8707709956493916209164) (lf 14832738501) (lf 14832738501)) (lf 17248952553) (lf 3195245))) (node (node (node (lf 9463472261) (lf 131954482855966) (lf 9463472261) (lf 9463472261)) (node (lf 1466515) (lf 1062947928685772826) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 8781496943784004911136) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 14295441555) (lf 16107962563) (lf 14295441555) (lf 14295441555)) (node (lf 68723570810909) (lf 135804450734160) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307497681093) (lf 130857453863016) (lf 130307497681093) (lf 130307497681093)) (lf 3252619)) (node (node (lf 10478164998020239958028) (lf 711652306021744664) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 7822338331541218279556) (lf 8707754990291166740488) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941613) (lf 3178821)) (node (node (lf 12416524425) (lf 1080989267780206656) (lf 12416524425) (lf 12416524425)) (node (lf 778319) (lf 990868890010124300) (lf 778319) (lf 778319)) (lf 1859763) (lf 3187075))) (node (node (node (lf 13356032135) (lf 131954482987054) (lf 13356032135) (lf 13356032135)) (node (lf 1564839) (lf 16577495108) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520908) (lf 8191345248612301635616) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 139104127525053)) (node (node (lf 10268893319) (lf 139654084452478) (lf 10268893319) (lf 10268893319)) (node (lf 4362592303) (lf 76974940848136) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 8117459212916736180292) (lf 131407277777095) (lf 131407277777095)) (lf 3162383)) (node (node (lf 999887088878043286) (lf 1116979577059786780) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8486466157489704943750) (lf 5903651734897633214476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298240007368016167084) (lf 3293515)) (node (node (lf 1417261) (lf 1144046260975550548) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 720660608143589402) (lf 14698586323) (lf 14698586323)) (lf 16980549861) (lf 107214061830190))) (node (node (node (lf 7379454317793767399556) (lf 1144021520219095098) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416622761) (lf 16577790056) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 140750105870396) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099734106334)) (node (node (lf 12416458905) (lf 1026915282704957484) (lf 12416458905) (lf 12416458905)) (node (lf 9371810785588751483038) (lf 693629114774667272) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608659657) (lf 9445777908613570691140) (lf 128108608659657) (lf 128108608659657)) (lf 3211553)) (node (node (lf 123705863954577) (lf 16107962396) (lf 123705863954577) (lf 123705863954577)) (node (lf 1486246157188972610) (lf 8707583855704349605900) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 140203773452463) (lf 3342685)) (node (node (lf 16040452263) (lf 74772159815688) (lf 16040452263) (lf 16040452263)) (node (lf 5839151175) (lf 8707709964190497603610) (lf 5839151175) (lf 5839151175)) (lf 8658034793) (lf 136352529252472))))))
set_option maxRecDepth 524288 in
private def p28934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7940454e91804601d2747c081074e00fc0484e8d807a3a1a745c0391d0d37ee1948dfa8da31ccc3684e8981023632743cddd010d01fe0e1807d80fa005c03f4e858bbe198a741c63f08953a060278e0e9ac7013c5b54723849a168c6b187229ccf09fc0634e47885e170a68fc00f02311afe01e86be96f3391c1db83b91a3d07160e282688eef1ddc0998e668eef2de40968bde8e031c5437846ed8f821bb2367c6cf0e011cee39d877697f72f745ba8b6302562e6a5eecbdd024e04d45fd4bdd987604bc5ee4e7f8d9639f63e086d49cf70cb41ce4e1f8106387a14ec23b05391dee3bd87a70e8939e631286829cef18fc2a64e75808201d25f0c6d50f821b2c5b5c0f300c92d7e5af8133025204dc5b54b5f97c204e40988b5e97c32dec0968be08f470ddc1ba863f0f4539ce2e18e49065e0e72738c00503ad39be1ee85c28f471e8c2a647af8f5e168a735ce6b023139b602280b3019d1bee3c586fa9cd7003c0ed4e69800a076a733c12916d1399619483671bf51b3e3d386ce9cc70dd4730c3eb1cbf0f542248e5d9c561d923cfc79f0f821d9272dc1351c39396601e8de89caf0fac2244e558272394e1f58dc69b1302046c44d8b9ae612d46c54e5187e60fb47244e4f865201241a24dcd8bf2373214dc23b05351bae37587bf0df9393614889569bdb10b46f64e4b8eda1c0e39987029b9717e46e54e498a7a14ec2e14e479c8a34141de8d029c8b0ecc1d88d0a9c8700c41ce4e4181de0322705c4911c1538fe33e84869c7b19cc2c34e3b891e363e1cf8d8e9c73188414d4e37865e170a71ac3f5019138ce07e80769c630f9c22646dd8e661b72717c3b1192938b63d387009c571f043bb4e298262112a207c5f9081d1e8e3d18d6f0895389e2168673091a121a712c5e10cc5388e09b844a9c43020c059866a9c3f02cc21c811e9c3b022c70dc6dd0e661db41ea4e198072022270bc76507a938562fc85f50915384e2fc85f5090138461c3838109be16542c24e0f8072019a377c7a70ddd38362cb85869c1719cc2434e09808601ea703c05b06c60d6a6a5c63f03ce04e42a68d4b0115381611f823d0069380e6a5854c9c03137c1b0835a9bff18bc2a64dfd838a040403d4dfb80920e7c1fa833e9bf3067c69a47a58f0e1e92244c3a3012d1216244838d090937de1c78397090537d631285f50d4611cc33f4df381ca10326d0c5f505ee3682341c5f50d05092e11d82c904950a6611d82989be302746f7c0650dbf1b7c3df86c89bdb123c22f4deb809a022436a87c10d9601926f4c3b51bbd1d863b0837e9bcf0c8401e83cd066a37963a087649bc70ec46f0c03d1bbf02246eec3cd0f8f1b74399876c85330bd414c460d8be61832395c72b0f8e1bd409e45198be61462366c7b50d9918462f982870a26184241bc5f30c2120ce41b8833039620e26edc6e11bb31f043cf4d658be635926ebc28d1ac9375628a8dd0852708cc08582929ba708cc1494dd18be60a2c3054dcf8852052c08a47418f821d026c5cd8b066d371e1908d7d807a371c04345198a3235f26e6c0e91b970f742074dc9864202246e3c3351b8b1b7439987489b871d3c3da86e29b831e043df87629b7f355c04e471d8f761c726dec7c70e5536ee1658d9495eb04bc57a4db9834a13aa6dbc4bb0b85367e2f9828b1b3d36d62f985110c1536ce2f98d9e9b6316e43324d8385f616126aec1b5049a357438246f9829a09346c186f8848708c41214daf8bea186c33f470b8f561c2a6d6c23b0c4e0a823dcc7bb0f7136ae041808118ea2f940978b829b53020461281e116e5058e38d87b682bf057c13081629b4f1b5439dc7c10dfd1b16362873a8f2f1eac3cb4da58be617646d182530c151eb62f985dd0506182a363c6c70f5a168a6d1c4a309d51c6e3e2871a9b43189c34147218d8e1c8412647098e721eec3844d9f8bae182a39ac735060d367630d866103d619926a1c23b1a85366e11d85f50c4e170a6ccc2390495350e3138d429b2f0794295854c8cd710cc08f46678cd6169c3334d958476188414f4d938bf203841ee840c9b2317cc2ec8950929b08ec14c44e98be62532269c5f7035212a427444cd899a16a426949eb84a2097c0e349c1938227ac34689ec9b1f0fd422d4d8d808e02426c3c5e509911e6e0408d86863704140ab826886230c6c18882688d831b043cd4d8b8f421d0e3da87429b130e9c6c3c0450121361614386109a83011c6a04d838f761c921adc32b06b536062f98d7c9aff020402383a3012535f614586109af7169c2dc83fa9af3038408249518516183a4a5c94b12a135de1468610929b0a34307494b929a10544a54d758bb21822387c7bf0e1d1afe04486d70d7e1d0c19b4d73896a152a6b8c6d91adf1e9c3bd47158d821c526b6c0fd018d35ae21a85c28e231f043884d4d9a9a1c426b4c4390739359e02780669acb175c3064d638f8a1eba3a5c7bf0e953586295854a9abf093438c8d5d8f8e1c826adc055013d352617e861b1a9135661bb81d69aaf1b4c6aac7bf0dbd354e07d82689aa31efc3754d4f8dda35363e086e09a971e943c386da9a9317d423e869d0d05351e1e385889a8b17dc0d282689a870bdc150429d85ee189c14e4d4187460d0269fc5f50afe34f60d584ec9a7706942744d3981c2103269bc1c1037609a269ac49f09b1) (ReplayFast.packedGroup 6 0x3dbe7b780869f0f11842a7c4ad0a9d1f2e1e287ca9f0b011404b4f838a6a3af27c0c3a901523dfe0f680949efb194c6b24f558bba3d527bdc3a1098637ca03fc0ab00fd3dce2008f729ef30efc0a580a09eef031c2f480c89eeb124c22f4f738772135c1a44f7181123dbe6e283369edb1b8473e80889ed714e47b4c5370b853b760638edd01913d9e1a681f309aa16127b2c74f0ef13d8e200834a9ec3391c2e1853907393d7e2618ecc9ebb1d5c3c14f5b86520e841ce4f598a621d5a7abc1af00cd38fe29a83c50b1a38fa7a6c3bf1e993d56141860c9b8702d41f240d1869a370c6ad40cb81a2006c0654555874212fc263833b1c8e11842aa839c9ea710ec2e14f518f2a1dcc25c4f4f874a157473dc6590c92391c73d85c29e1f01247874f4d829602727a5c6d31aaa382a790c0431e413d263e280749e8f194c2ae47bf8db61b4c38a8d550f7d3d160558f43808603f47904f41815207b46bf4f3f8da6023279ec4d506991a1e17b86270d0d36de2608db68eb712e43c6875a9ab335647004f3b8d361992705c3c11c153ce61c0838f0ac13cde1ee840c9e6b14d42c885609e671bbc1bf4d538a6a16342b041038206354a798c40901d93cbe21184489e5b1b740434f2b866a1d2c39f478581fa01d23a8c46f0f0a1d42794c3a1098e15942f083449e4f1d3473e80869e4b17843324f238742166c26185609e430d8c02d8076890319cc24040e784d2038e07180e700693c7e6aa809c9e3b1bbc372809c9e370f9c19a454f8c5e153a78cc02300ed3c5e26f83569e2b02943cd4d69878e35a2789c33f1e2317942654f0f87ce0d12786c05b00691ebe1cb87ae9e17364c1ac4f098dc2027a75fcebf066d3c1e06485e71e0b0a046cc4f039d4601d2780c7170ec13a261d18e889dff04bc0454efd83e208ba77dc0ab063a062277cc7870f293bde01e83eb06713bd605581c304593bce369808a9de300f4777c3eb06693bb621381169dd70fc42e14ee9863a165c1164ee78a9a0df42254ee588721eba771c5d909fa128c2654ee18ce61ad207dc0fb0f893b7e0fc87a90ae53b6e6a884271db604523e4c6c30f913b762f48d989db700443934ed989ae0d3276bc7a90ea53b5602680649da70a3c0ed4ed18166047a756c30f1d593b3e01c80869ceb03f473a4ecd873e01241fa83449d9700f419a4ec988021f0a763c52b0e4d3a761b08dfa9c8b0f1471fc4df0b0938e6026809c81ef03dc07f82689c4f0f141ac4e0b809a07e404f4e01809a027a6fec0b3019137e60448001013d34d631382f705352de60a58dcf0f9b002404e47cb89be0d6a3e2c1b9037e09a23e1c05506951f0602686d31aaa027a3dfc09f0016075a3ddc0391d390c6e06e831a8f6b0ebc74547b3875e0f3a3d8c0411bf91ebe1e38e0a8f570f1c71f47a78bde37e23c9c5ef1a6913662f784d8866b0c8419a433986420ce2199c32106650cde19083368c0717ac30146718bda19c21a7c323069d0d261918348869b0c8c1a64245846209121a5c32306951e4611d8e388f172de41d78e448e7b0f147004733878e389a386c73d0e191b0e3dd86c2802b1ccc00a47178e661c5a379c7330de51ba639986e889431f0425043db8f820f6a3abc7c10ead10ae3c5842a8def1e2c37b478d8f561e4a3c3c7c50f5d1e063e287c28ee71f143c847718f0e1f32398c7870e611dbe3d387ca8d7b1ed435e475f8f6a1dc23a7c7b50e9d1c9e3df87268d771efc35d475d8f7e1e022d1c7b30b451d6e3d885a289431e34250442b8ee610aa1edc76f07b50dfe3ae837e8eb31d6c1bf47578eb20dfa394c75f06fd1c9e3ab837e849b1ca412647258e4e0932361c7250499005636180148d7b1af400a46bb8d760052762c0911d870e1408f4d5b8776356a6f9c0430681375e2f98dd68913020424446118d5a18426dcc5f71b7136d61f18df29b4b0a2c6da4da389fa36926c8c5f71b4519ae041866a9aef17cc6bb4d758be635d26c2c5f31b0925462f989508243020c090411d81060472091c08302450496041812486bf0cac1af435786560d5a33fc5f50cfd0a8611d82a0853f08ec14f46878bea1a1a340c5f50d01047e041811e87cb0cb41f240958102025204bc081012d023e040808e8c1f17cc307460b8be6182a304c5f30c110cfe194833e8d0b17d434244eb8bee13aa69ec5f71a7913b62fb84ec89cf17dc2734d3b8bee34ea1aec32b06b90d66195835889570cbc255433d86520cf21a2c32906890d0e194834286830ca41a04199847a0662049c0810125024604080909a7317e469c440b8bf2102a209c5f9082510362fc840c882317e420845118a2236426a0c3291a813b061f3845a8f0b1e9c3c24ebf8e821b2a75ec3c50739391e2188e469d7717fc49a4eb9837e06e40a8814f04d13ade200837f06961d643e0874c9d6b0e041c6845a8f531e1c3d44eb3897a13142e14eb186520dc41a045758cde15d2757c0fd03251b563e086d49d4303f47504ead86323a8a755c05506461b2c370874d00ca019c04e809f0696035c174819d1d391b5636a8ea89d47015c7514ea983ca0222753c30f040208b2752c4d50a393a3e0528e8e9d4701641344ea19d22032274fc08101520e9c0484e9d9c1e019474dc2771ab936361cf80810152363274cc3c7085a123c2414e978eca3a563e086d51d27)) (q (ReplayFast.packedGroup 6 0x42b607e8041061e0c5418c8edd1d4602c47a450ab87521e6a854c039009a380404e8e0f214f019417480d5033a1eea852c09d1f42050470f8cb4a13b040412380c6a10b020c1c08385070e42746188135195a42141d28c892147328c65e90a1807a07946f4509f876a0f3284ec3851da202cc09182f5070e0e04020808314fe29ec07e8153018e032465a83e7077e4274751824718f204e465690851912379c651509d870a3b4402080b301fa053c09182f514fe29ec7a4c0ab1e91426e36d86e701124266000809ca12f14ac0ed5095870e0e141c48381212a32b484283a7074a123c6448ca3171e32f41e6803d0eca1d9c73e86cd0112079c63c8315031a063c07780ab1daa2c9a84ac385212a32241d083a3197a328c5c783cd0eca1d8c73e8e2b1da22fc4213812f010e022c22580070a8a1c9a84ac385212a3b445f85095a12a1d941e68ca2a12b109c1908e7d0eae42345c783a90a5632f2849c04f069542461f5908f879a379419a508d825e422e01e80869fbf39741e8470987523f7a2b3c6850cfe09442d3860c8abf157c1c385668c3f10e409041a7806a38140d3826886171c24185461d8c3a187c1ce467185d619c2844c4f10f25421e1b2805b0f954216194839f0739420e1d3845a92a31adc35a85d712a11afe19086bea103186c34e86608c8717342228642a0ff0adc121507d8b4e16ac23a840d04c21a0a83dc5770d0941e619983210a821c9a83bc3b5079e40f404f50758a6a158a839c61b0d0541c6211844aa0df02a404a506d885a0f1c1ce506b8002021a834c3b3079d13e626b84f89a8f19cc6a35067809e1d4e8328ed889f313e43608752a0cb40c43d94a95952a0cc41b55063826a3a1a0cbc5230c5e158a0cac197032a1c1a7cfc5351f3e0e72385c70b0e3d3f867f08ed08e0f06d438384b8a0c30e5c2b047738866116a383c7730e0d417e1cb845a952b2a5458d505d891a120282dd03d07993bae1fc8eeaa0b3011c0f68096952b2a546388c73009e0ebc1e687631aaa38e47d08141028631dc70f8be4a073050c81c504f9bba3c7e01c8ed3826a021a734c3af1ac7358c6fbd03307992a5654a903b18492e7e2c28b9d8ce612746fb4481878e12025cdcf1f0d912a5654a8b1a96eb1c4473e852b03ca1d5c0448421000a3b4c0914a978e2239f429581e50eae022c044810f1cd12a56638804f18e60ed41b88a95172e2dd454b83cc96c70dfc6b78446952f012419187630e960d2c2008b9d152e1c9c5cd852b07ce2e7c2618344952f108454b8b632007054c7684b9b8eca38ac3b183230e4e400c291852b17422e7c2c684c30aba3b34317844717352a5e21084271c762e6a54acc73076a0dc41b580490072013c2778ddd010e02240ef81e5152a04bc1e687630ece1d2c366834d1d02019426a81af01de2f9405980c91eee031c19d83f104722a5c2cd8f69153717cc28d4a97809e1d8c3a5834b0be22a6c8274a95809231ec2618ecd068a2a5c54a83f907e2166c7b4c5670ac218747b450578d7a1b5a82ac4c31aa5414e329849308be41461cb855ca09f013c3b187671aaa1d2c3668e01013a0d2c0fa81f701b21eea826c7650799412e29c853707e60fb42e15049863a08ba823c7a50a9541161e6814320873c7c3b15041828640fe1da9039a0720f3281ec6e90ed940ee054879aa0731d8c6aa8e38a06f050c04e50358ec60f2a819c6d10ed9359e6b3834ca0631d3c3b3502f9cba113a816c52b2057152c814c79f0f65409e2958dd90a9540962a590238f4a1dac1e750218072407e3d987c70111407621387569acf13cc6b3501b8656129c251803506ba0d6c1e18db4a0331384134501787860d6a6c5c3211b1540566aa8ffaa02710e40b24eef80763bba808c7410669403e29a85869e0f011c783500d8bce3662799cf330231402e1b88d409fdb0fac7f65009880211ba803c3eb200b395c3bd8334a0070ee47ac50018da2019a7ffc437086a3f6a7fecd7b05353fee02a83bb01393fe63a787589fef059412a80dd1db93fd63748fa09e0f02cc7838e6c9f9f03cc7e74ff38a561d5a7f8c4a3035206627bdc3671ef53fbe23783fd06b1075e29581d69f1f048c7c7811e9fdb0cd43bd8f2e9fd709bc3014fe983f2356a7f3c45f08b6178430e85c285ef189c17b86809fcb050471c4fe3860208b27f0c2f502453f7e053809383da024a7eec43d08763f6e25f84c70b853f666b7837e9faf3cbc7d08fd58dd21dfa7e9c14101413f460a18e389f9f01347d544a9835212a40cc4fcd86c637ea7e5c04107ea3b3406480cf0bce04046cc4fc988421c9a7e3c1411da13f160748410838b06f40e24fc3877a1c9a7e0c3ef1ed53efe20b81709f7b0f8c2074fbb8166048a7dcc39d024618a414d4fb78d9639f47674fb5816a101c1f24ed987723b627d9cf6b07393ec669a81248dd7109c0a181150dd605c25f0c04d17c13ebe21381431e3a045273fce7f1ac53e0e1958f829f5b050404e4fab82923e847d4c1711f4f38b43724fa58d9235547d04fa380be09a27d0c3bf029202727cfc32f1e9d3e7602a83bb0286049c6abc09d1aae021a7cdc5250a953e666aa8f9783f202827cac3a50cb20fdc2304f938a6a35a60418d689f2311840918f8f85ea1e427c6cdc30b853e2e1b1804907ea032406780dd050204127c4c0f31da9) (ReplayFast.packedGroup 6 0x37228d4c04d1f41469e09a8e529c6f0cb471b4fa5809a3e945b551a5874e3e4605984331f223b428d1c5db0c1146868ae86c8a33f0ecc1e786d50ec946761918423076e1c9a8cdc5850b060bf429e919988fa1a0a758c0491d61400e21c9002a32f0e847275195809e3d8a8c9c44907623f7a745c3b5025e3a2a8c8c04306c60cfa88fc149077e108c88f518f877e0272800d0010e913a561ee840a8b97108c7e1458982f643922c1c589071e160a0b1c5cb02c63a528c6c3a9012d3cce14885311e65462e059811c9ec70edc7b15189899e0e8426551878d0a368417882d6a30b020c0408bfb96be2fea2e4c5c909ea09e4301518385420b628bbc083010245da8c0c5cf048545fe28a8d808b97172c121517d84fa45ee2f18d98a2f31aa41438d64a2ef050c5b0517583ca30ca8b9c5d70c1145c62f18662a2df1c7412151538106454a8b6c6191ba545ae17d868485e70bcc150516982aa055c7a442cd81060b346ca4d1f8e1e35440ec81d506fa347a8b3cd55001a02728b2c46122c712b41f383389c6b00640148e349f6f00e40268fb700cd0a0e2ee8282a2c30bbc18f4d598da6355436d87151ab10c2e138830b03690a0e141860ea2bf0a0c2ee8d98a2bb0eec7b3515b85a211828acc6830b01455e2ce86550ac545563cf854ca2a70bcc4a651518cbe158a8a7c00d013d4536195832d21c51fd63fa87f10069452e34d8d64a29317fc49451478cee055c24351459aee360403e511fa23e11ba8a1c6e90f1145063b287b2a013108c804513f826a022a89ec139011544ee6aa91398ec61eca89bc0770a2e01d289ac76520d1197632e85c297370efc5cd51338b863924197906ca067013c81987b2a263016c03c512f8ec635547f44ed980aa3b62896c63b22570f2c72ece5d0895051e0288147013944a60268039079e1d8c3b38d550d9a02740329127828203bc0c6512588ae033a891c0b31da210ec3358f7707f603223aac7550dd23fa2012c02509a60d6a890c05b06b5447e3c486e9013944762ff891ca2370ed40269119879e40ce81980669d031ecc8198e808de30c540c9437b82a206221bcc37900220dec88982910de2445e38a81daa22b07a40475113852204c408c40b7816e053c08f51119ae2022a887c3b3076233f2830c38520c144360218342a21718fc2928e029acf00ec3b287630ece1d043a586cd1ace0cda721c083087a0a5c72147c387761f0a3adc0f321bd14be292852f0eb5442629a83a520da39e41ce50cfa0f2433a7b3c0551aaa1d2c7b3809ea20f14ac0f1829106fe1ca437787150232441600790969feb3b2402a8ff50ea90456213812b0229440e09b84231d0540962959024a20300ec19a50ff86ce37ca7f7c4230eba35547d0814900963fba3e1c74b1aaa01543e1809d07fa42fa2a9c3a5072e154c23050fd809e0d32796c44b1e5a1dfa87dc77921f31d0c19950f78626089a87ac6550abd43ce01c90de9f4701747d150f187460cfa877cb790da543b60968b78a1d7011c1a24ebd86563af236fc04d076a38e436f90d6a1d3127c39150e7824e422a78bc3c51e2d4396142831ea1c70384207426184c209440824e439c86048a870c4df0a35437e02683b51bef37dc03242459d2a058c12250dd869a40c41e750db87761f0a80bc3b51d192e6e0a58e389333197c32e84c8932b115c2f0866092d311f417e868492cf0e9c04b46c3881e405c20640c38bd609ec06a86c2817f030c05f803480e701cc28b837092cb259c4ca8965054a25a24cac96705520ab44ca4993809a2e6c033496792ce264c15a899881bf0a742c340db81be036c01a50d987ea012406750d78076019286ac03d0111434e1da809e9bdf01346f7809ea1a3195c22e4b799aa235541df8b78a19f12d419b50cd8b1e41d2865c4bb1c8d3dbe01e8f6ea193015483b40e581ca00d2863c4db0b09271e1cb838d0bee17d42c5409b809a026a4a4c9c7129210644e550bb876a028285bc0550776028a1e9c3b107a541e66f283ce9fd737941994e958b963faa6e4c03d1b91373e2fb85f50b01353e026806693c301741ad49dd809a41da4edc4b514b5274e6a78dce9297252c4e989e1082e27724e9c41b0832276a4c8c991139e13d44e94dbf9946385c83c8c891b7e3a52842c52507661c9a6dfd07919120e8465e83a3171e0e7c6568385217604bc6188bf1210a07947688b27028242dc01c8089009a36fa706c6731c19431674b83d519453a561d08cbd07463a545c75079a0f2328a85fc141090542de0a983bf196942563698ea8a0f30ed483c9095196941e683c90b7195941e653e8a79079a108c3b287630ece39f46aa86cd217e41e45c7908d17e24214861d0a9164d41e685f87411c560ea465e907921830fac2235079888a41e285fce2b1cad42ee09a8b8f07520e8c65e8c8919460c8429590bb196a42f61d890b9209942ee1da9094a173108c1d88756a14b3fcc65e5095a16e32b41e687651c56425461890a517e2109c0958e56a14b42dc656909518620f343b18d552172429284ac3cd0ec6355484a8141013a42e60009090a16f328c1d28cbd073e32241d390a1171d118e02a834c88bb11741c28462a13339f46aa9099010d42d601e8ed28e1300fc38450b38cde11c2144c289038d380e701808ca1630c5411550af82063d223bdc77b0899))) (q (q (ReplayFast.packedGroup 6 0x4e46e2510b8272442a93bd27703ca38646e48e7d0eca427c948c3eb193d4a3e1f58d16a4ef079493b501187ce40423e5c3c509be1f2c28f89e100be181c134928d840219d42c14191832208b4945c14103e6026a3ddc0d505d207ec3dd52779b920f9c01e80890db61e94249927708b9347e148812d1a3e3cfa944c7411d814a1e31b844aa50b17b42f78570a50700f480f52819946421c648527f824e05c293ec2911a3d0bb617682c70f2149ee35f9279896a328a93bc62f1b2d49b61d9926c8a5f0ecc6f0452d8a5a14ba93ac291025a045a939c3eb0ef63bba938c73f1ddd49be00581d68f57123c21687aaa4db14942b9510187ce4402935c3b320693d667ac8764a35f0c848d75269884e46ba0e2c103038a01d2933c1c5020601f2932d091171538a631f8e28a48f0fac19083d30eca491c85c52638ece0f4a930c3d317a1497e8bd80caa2df45bc396525d8282388292dc0ef019549661788684885710ac2d15057800a415a92bc03b219d44ce0f985828c9f191c32791328c5318a414f5255828a494e2148470a4a313941af520185224802927c7b3249b1d943a091010ece1b343b1874b075e424c20b90d69df3427c3b287411ddd35e639480cf01920a046bc4dff9b6a3d440ef8dfe92e30a44094897087b30f6477c524b89be0d7a924c2d1019d351e292854c8b27164c6a34ee7826e3b9a923c37d0e8238ac1998541088d491633c862c9ea30e9c23044d9893e3d4426c47a78f0e1e543d34e69807639a2921c0031aa20452920c419116548fe3b183d2a47b12d4618523b847e08e40665235885248d207cc04101f202c406451a58202091c06540ed81f202c40765107884e04c4883501986ca1ec480c835aa2b739b41d384331b6a456c8d25239a33a1dd48815237a10a1d8a91ac129220d48ce2198120a46304cc0b9522f88663eea5eec30502e52d7e0428b5f17b948b6099813918a535c66b8808ca457109c097844aa4530cac1b687eaa44f0c5416d5225870a0e5c2b14553874a157c2a98564a4470f741fd4dc5811a371419a522183c231f290fc42708462c0a90ec3b3075e2d0290dc319038208ba90cc3af07622cf290bc1eb242b197c2af51f3874a197c8f9920ea42717dc1af521186d201e2907c1eb14a53d861d28f60a41b04d4797520b874a15741cb845886730e0419c5209875e359e0278d66a40f07845984a2f945e0f4a902c3b108521c9a7e1c4230a623f0a901c42708463052900c429028a045a16cc23904760b628ffc23f0476048a8fecc2d23f704bc5ed51f987d637228fbc94d12e547d61f38de69ea710f47a951f3872e117a8f8c3351bcb37941ea51ef876242428f6c385072e1592731d0b5026a39f43b28e63079947ae3b283d2a3d30ec46ee51e7876646ca8f2c5ff083d478e7e08460a3c318842f18dbb1c4219928efc5a70b6e133a54dc5f71535474e0f08c7ea30f38841504e8d87663a328bec6bb0d9145461d2865f1bd915d61de8574a28f177c267511782663a32889c66f127137061bb8dc081f702ac07d510b83ce442a80dc5b120353ebe0958fae8dd704ac3754f8b9f1637ea878cdaf230d37e61da8df89feb0eec7fa5053874a414a783cf07147143ae01d8b6a82c709bc0b1509d884e444a82cc491228d0de600983789d930eec7644f3180824272250c3a920b1017602e8f30864f0c9c25043db864a0f6a2c4c2ef0b114346054911488c70eec2314f1b89264342772c1531dc91e9e27987a69b6b0e9c7c24da5859e45f2353c6a71bad2a4e02390f094730e8c87547298bf236d2389c5d91b490ce61c7856281332a4c19c853515120e5c29180990cbe0e9401e8233046a07e40ee87130e863c6c23043398132197c1d281eb007a0c8411982350aca158c256859115120f040fc853103ba1c4c38a87430db61b9c39483392116028408683e7237e28e282bc53103b53f4e3d8860c95330ed4530ca2f079d294e1d29150949302ac18a822e9473475c51c4a2f9bca0cda04cca9314920e945298099007a08cc11a8a61145e020c21981e11f06022454486db0a62445a524ca53007a0c8411b823500aa2922549d1d314dd292635d86d303c20222377c36509da3d5428d46e59fa63b4204cc03d064208dc1198099025a292454c83bf029610a408d86ef0db21b941bf8089039a3de2524d1d3013204b454983a5149210b4247845b07ce31cc1da8de69493292404cc321046e08cc11a905721161b6c36987151aa2044c08c809923bd2926093812d1491477e1be81dca3bb077c2568564a3b710cc22f51d98cbe46fa8ebc3371bca41a28eac42308dd3706211856d07a63704238437b8bce132207dc0411c6603f407d8ead06f5474e01e91c714cd474602080fd1bf9415e11b8235007a415c8454d839b0616028e7c151061e063a69dc4a30a0234ea8e6c42d091e116a8e5c3b51d0d472601e91c7876a4242760cec11d9500561da8321046e08d4026803b079e00543b64489808e12228e2c3631be5470e2188fdaa1af013c86b51c1875e43f28dfc43308c146f614a8151023903ee8de807701f601e28dec05900ae040c3e2807c9c67010471951bb88861c9a8dcc28d0c191f1e1e687c7227d46de05b8268a36b010475051b3807a42428d8c3c3073946be1e68ff30ec946b61f58f2e817b02f401a51ab87ce) (ReplayFast.packedGroup 6 0x26c25681df021a166c830921502f21b9461591fd161a0ed4768804d2233427c0a090428dcb0c5490d8455045e08ac0d781f322322c8459183b5213e04bc3b18af71aaa1b9288cc1f3007a013403386c90d9a35543b38e011ab6427c1e083bf14da32446538ca109be08047d190b695eb2bd4589410da142043461941cf950a2a041648b2882f3166c79c409b810a02b418a84ad03be428404d8179039e166c2af862f1f3300f40438e7d0eca4b0401e80871cfa1d9436c8d6f0da635547db81af044e07cc700909f06ea112c64f41cf9ca632ba0bcc085015a12b40ef90a1242a043695e81ce813702140568f9922320c8401e90a122fa12b42cd81df0abe418418a810d01663b44091814102f20b2c06583e7066a1cfc3a487431aaa1b443b3809b2583427c590409b809a026c03381f3035e089a086d2c30b3600f40868bed238e2faa086c1df007a0c840978c9f076a04340d7928b044d45f65428a811652329465783b5025e0b245f99003196e0f4c85c8763039a35547005119810a02b425681df242a073e0ef8315214200f45948ca5198601341da8595257e089c0d79118821b013403386d1132645f408681cf0ec14afe1da928b83e6416c7004f9983be021405684ad21424afc945859b0abe41841e0803d258202cc7688123028205e416580cb07ce0cd47cc873ea5830f0401e85312582382c961cb23025e2bda960c3210dc235543ab87410ec60cd48348441193d4a2e1e0803d06422a145408b29195e0b24298874125161d5a95fc4ad03be428490a92bd96523294935ce0b1aaa49aa95dcb2314e60b2280ac141202942ce1e08429029642ca8bec04d1326019c084917ca42b166c90a442b8cbe154a1ffc3ff08554ae60a48ffaa51b4a343cf9068a267135489952b587d634025efc2c317bd4a861dd83c71ecd42de0ff92b4a0330f0c80c451f8bee17cc28f50a183ca42dc95c84ef03ca4a8401e832101121b4c6aa90a10a564a7c65392811f3a0eec7fd8beb0e4e05042108ed0a53f00f494f52b983ca019401e8de918554ade18b822ea56b080413452b3876a38840a0905b1ff54ac6099813516614abe6b2860d0bb61182875c4ad066e1d2436890eaa54b4a9484f52ad8b3e4aa2955c291212e003c08952a9862e089a950d0a11642428495052a781e637aa952c3b50eca1d8c3b38e7d1aaa1b347678e3902d63b52951c31704554a8603281e5007a37ac0798c2a9227244c3478928a52f0c742cf8ef4a52704e40968c12a4e33f0c9385209a4121eca946c6391a8d4a2e2208334a4f3137c78b89e10b02360c20685b90d0548de1df8726a21718dc6a350e18282187a226c7a51a8d0dfe1bf8d6f08993f8e02d835c9f473e8c204835e9de314942a44df1809a3b5470780ef035e062494582248a8701346f8406580ca150a35fc5f50b05150e0f285430d7d3a4621184468a8749e401e8321076a433c6df8a7d14f237a484f87650ec61d9c73e87411aaa1b340438337066a42a42a183e7164e1c9c2108441195a116c2478cb5240a47445f84a6781fa01040c9831904223a4476e406583ca01923c5d23720d10076017801d019d0b2636586e12151019616480ab00c91cc61f58b428afb388460d42c983ca0b2222ac23904760b4a228c3b5213e40f405043ab8e820cd41f38ea085930b2401e8de91de20cc453381c3075631cc18a80fd008206240c980751d42008c02c805707ce3cc40638f77066a08e439f8d5508a212541fd81570b6609a2228c0fd0386010403a804b062a06240a091310326123c3c580a303f2329a1d5c03d054603f4020913100ea008c010802700ae09f41e4910b193d0b262ca8ef10a7e02141988a6705920eac2be43c9a526345a161c12d058501fe07e807e8587023436d87311a3e0a440f98fe3058509f606380c91dba094413e81930312123c228845502ce0f247dc42c9808203f40e180750046031c064805721c20c5452486f1059208b40c4848f08a2048c17c8166a1c33b740f8921a8afb01040e180fd00ea01640138021004601fc06480c71eee0fec11c8f550b6616f41ef90ad09a208b40c981890a361bbc24a847b0afa0e72533c1e500cb13bc72c90e10b2a2c8401e8e1914ce29ac0328ca6a1c33bc472c8b2109de00f40268e191bd61afc6e486d30dae03bc5338a6b095a0f9c3a586cd082e019403390db194e06bc0658c911eaa438293dc1f3044949de3b28dd91a8d3dc62568f70a4df17cc2fa86b69de33bc40f290b79cb249ea77ec05b06d11eee0f28e1880cb0f0402686d30dae3554366809d013e1eec0324191807a386402686d30dae3554366806500ce03bc0d781909de349dc9378ef09c6702ac7194ef1863a167c0e18ef509de0c74055853f1de2329c1e08efd252e327a77ec525007a0c841f583350e7e1c9c2e584271942400c5f54ef194d229b418e80ab03e6021477e8ea703fe4a040818ef1193e124c3784ef19de21cfc6aa90b71df549be18e92770156167c0e1822f03be3bd40f9803d24dd38ce1b2805b1c6549de93b90a116411f2e2cf83c509be1f2c4f0928d1a6d4a7e1e0929d83f21efe3df80888f97167c3e5529b9ea60492937c3b501121b6c36987151aaa49ba94cc3e7211d4a5e2498eaea4df49bc04f52958a3a135423150b7828242da898c36522614a4e01e83eb1b8b)) (q (ReplayFast.packedGroup 6 0x94410140ff81fe2a7404c90191b92065439841c1809a380404e819d05d21c820cac03d1bd6372470c86d30dae1b343a18337095a353c13b81af0e96166c850819506620dac94a92b4832b174470c86d31aaa166c705928f0a6a39140f981951ab106461138187045103fe54e8099007a021407f80ad1ee23e642cd80850f223964639877706a21b6c36986d70e2a35546a886cd03222bfc58881bb8522050c1bb87cd022506461d2859b007a37ac6a781910aba14d40798e0b18b506460d7803d1bd631cc2cd862f01e6063e01e8bde81ff026401e8f7101322a747cc83a50b3600f41988791203231cc1a886d30dae35543a1833507ce03fc0dd81c117fe25941028211031e118492f80ef1bd6280450282fe831f0d443698d51074a0e5c210855d08a606440c78aff028249d217fc3a5007a3e6463983510dae1d0c19a83e7239a1b4c3ae845b08c2365492f80ef01ee05f46f582ff168a2bfc33683bf0296494a4b2c59b0f220e94830855f08b6365492f917b030a25921a8c03d1c3202340968afe81ff166c54d80ff0a3614841b584dd09be0d4c1a88acd1f1a0e641cb8f4e9f1b0e947ca84610c923e32566ca011c162b3280cc0991cb13e661d2859b03d6197c91291ab08c10dde1ba83771cd53bf602080f9019e08fc1344a678386166c0f58a4882f3010407e81c300ea008c0638239153e0fbc1fb83a50b362a6c90b81791ed6299c22b855c9ae300f409c8d711d4b18ec8384791874a48bc71082f5242e0a6c3c885390ab937c61d78ddc81ff166c82983a51a8a03fc6eb9051255d35162cd80cb22be3d5466cc1eb21e9334e2ae8ccf872e11825ffd217074a084c830855f08b645ec0c180ca97fb48ec0648029016a3d3c7b083971f292dae2568ea4959714c494f4a9f808202ac7504a9d8132295a535d09f1949295e01e90a11bd2329214ac63b089d02660f0809884fb197c90b920f244a14dc7ca84ce821b02cc0634099813209f414a810d18e6428466c8e6319a60e941da803d14ae2ff40938e8694af398c66983b51c4248bc17a8de707ce1e448df410d821a428a517c3eb1a2504360868ca28977050c08a4339895a28ba086c1df021a398c656410d807a295c0864295a1420a5463983390b36077c01e84bb239605a401e8b5f1bca02cc19b84ad20c23e3c2af44bb807a12ec3688be48977166c0ef8e21245e0bd452b87910abd0ce67318cd5007a0ce43688bfe86732a7454f83b502d20104710922f02820bd46f383cd07ce1d8c07c8dfd1aaa05940808ffb1d4640646674295852a0c84535833909764a446be44bb826a327a19cc59b03be485432f83a5241e12ec26082d9244a0ce41cd839508c20fbc5368f6094d700f48e5803d03be29ac2cd8041024e04d45f68de501660cdc19a84ad07ce41842af812315330b2c0674295a142329401e82952396428409a8cae852b00f414a86d1824e472a14ac3b502d20f5402090a1007a1d943b187411aaa0cd41f380f917e602cc710922f019e050414a82cb013a3fec0b2845d08f611dc64c804b07570d941ac427d813209f41d58c7888ab02ac22843ab8756328a228c0fd008201f477e80748757428c61883b503be00f405580fd062a114422a8189032606fc0a0909f0eca1d8c3a08d55066e0cd47fd80a1013a12b41f381f30096043407c822b0b3a325c24a847b02ae11dc6a2835e84fb077c0e186d118e60ed413e859b184a010401e80ab01fa08a403a81f30096027c1d586e084fb31cc0e18041214200f454f8c3d153a02ac07e913100ea008c01080271d5a015c848822f19aa165413e46d18386077c85086d11532166c5248c2a9533010462c8ac9159602ac07e8315044a01d40c4802300b2015c17c8f3104d11b460e181df0da2166c524803d14d6471c6164a6ba42a295e2568a988e933554372c763213d1b460ef81c308a242846194451815603f418a8189044a05040f9845082f301d4756822e813305e404c8ca301362c9a0bcc09902f231cc04d8b1a82f302140b480ad214205e46528b210b36077c01e8321009a1b447b780871afa3edc25686d707ce06bc2af86cd045e3b54167925a8da304d464f81df007a43ac90a45b38e921b445b54179807a0ed40bc809b2396077c09a8b230b360b2632f83a5244a47d42304179a1422ca404dc03d2549026604d8c79013631cc0bc8b1b076a00f4530859b03be12b483080990b6601341da8a5718ea0b2473e908d17ca446476845b3895a077c04c83b5074a3cd491090690ec61d9c6aa86cd14ae42a20bcd0a118f5026e04d803d02f20cdc6f28ca282f3328c01e91cb007a077c25690a3021a2c9c1da84ad03be026401e832114fa36fc65682c91e6a1d0465f83350a6211043ab410d88560f9c8f8409b8136043401e83370e861d9c372410d821a077c18a803d066e1d24368873f1aaa37c43a187672581043601e83370e82077c04280ad1ede05e404c810d0b66327c0978b2114d62fac1649003077e32822d9c3b50e8200f48e392ba839f16cc1fd410d8b360c54907865f23e6043429c82d702fe098c8c341798e82428465283b5039d04362cd831508aa4854907865f074a13041cb91e28137077c256809b021a166c2af92150c5e00f40438e7d0eca05e4372c3d5185505e618a8f98821b428401e8ca5076a021c73e81ce8137) (ReplayFast.packedGroup 6 0x27cc506808307aa38143b18a1d1aaa0154870cfa1013a438451451019cc629c2865d0cb144a43ae01c875aa1970ed411d903f209e28340a081490c3e28a284ec1ed2139428e01d83d521be01143b280ef0e82440491d509d808a463256ac23b047e28f40368ad4a10b050c0b85071814e1e6a829c3e7247541460248034867b0e841b0833c9a430ebc69042d98cbe0b62823c3a51f0540a60f08a54a03318fc4954f9b9fe61d32786c23d047e0cac7864e058656016c7cd406d88720492034c06900da38127fcc045020a031a7cfc43323fd3e6e0208e049f33354484e4f8781920a04067474787661d1a7bec4f10a913dc600690849ecf0aec6a34bdf8db62f7c766429781660a5c0914c17826e305a33bc6b90d6a181c33b82689cff40a46a3452da12230b21f4c6d30ba20fa429687269bd739546394ddd9bba022a6f1c4c1219537160938c069b630e84194865f1bf60fd476685551ac70e34230476f87ea3b341cf8f868ed300e473f8ea88d331a643b787689a8b011488a474783c63512226c44d0e8d35660f48d7e9a8b18fc93b83ca99a716746694d218072358a68dc1af0a35344e1d286bc9a0b41a43cf910a99ab10bc8e1474f8e9e4652669c6530abd0cf6261833c81270ea40494c5ba44a118262bc323084631467fc9194989f18dc7784c3d801e077260bc63f089d1f267e1877520e10c0e18187c897ff0e0419f4bfd8652010c7024bbd977a17fc4f1474f8e9e498a5efc4ad208d2c460f28b8495eb126c4f34acd83c231ba54ec79f1f3529ae0f192aa8e031c040894a5783d208a2517c32f07060e542b191470ac128161d983b117a528062b1855f0a6e133a4b2c1e118f1239e2d58db08f9b41a47e187628f630c7424981928e6300f43a083c884fb07ac13e46ef83d61bba37ac1eb0b3a4a8a377c59d256d1af632f91da8cbb11dc206464d8c9a19722a1c1e5193107060f281c089b30fbc05a80c888a72bd409a8127160107262f283fb0b7a133a08bc113022e003c1be81da8367404c091409b8136295a0d4c3c10a8504560a187cd02290426084813302723182084cc3d026a335204dc1c9214200f40d990a1021230cc04d8135024e32bc5f98ca51506388491782f5150e02cc7988ea302820a5c0418041076a379c84f83e70ec603e40678d5502ca09a412482cb1ff638dc8df845d193200d41c0847703520d7a04dcb291866026c65241098212072685081c183c231ea084c099021200f485081c1238e32920e0c0ab01fa1bc407e804109de0cc42288caf09de123c2498d8103821d0c3b38a6a83830cd41f38cc5019217fc39488e7082e2482084d0a1007a04240d9c0871cfa1d945354109a1420424594812f21422fcc8018cb7194a0efc19083d30e921d9470081cd2171042604c90a116520a8c0b490a1007a0c840268ca5076a06cc37a813d213e1d8c3b38d551c0202740e481090d7906ce5428a81009a00f41da83cf22361d8c3b381b31aaa1b3404e81c101aa3b521e4c337066a12b41f3855286a3078458d42ff844e06561298194837707cc0d78190831f17441f4852c81ff07846394099807a026454e80ff031e3dc46e483c906a20bfc90b8791007a022436d86d30e2a35546a88e5918ae31cc60b813303750d461a88dc907933964517435185fe46ac90b83a501fa2a7c06581bf1b3245ec8288f9485ff00f42c88de9159634820c7c099007a3dc407f8099031e00f404486d70e8639645a38eef1a250b0e78280c8831f03fc04c8a9d007a063c72c8b47254e315a0c7c03d01121b4c6aa818f0b2237a46908e0b168d063e6e483e702f20e948e6803d01121b4c3c88e591a3631cc8768c1682f307ac21540ff81fe2a7404c803d02f23dc401e818f05fe0d442298e5918e648b404686d30b36070c161874b08c6135428d8d550776356c0f9822d22f23fa41e485351ece0e042ae445385fe070c2cd803d0112372436983e70e96396495a846309aa147428d806f1a890e6e8af80cc86a30bfc0e1859b03d6157c01e80891b921b4c6aa874b1cb24ad46ad846303e6135411391790a350bfe8438dc91cb22b2c947418f8386166c54d818e858700f495a8dc51a01063e05581c3008203f403a804b226200f40448dc90da60f9c6aa923b1d5a3bd40f98d5b013e0ed495a4179813200f47b88a9d01fe070c1d2809905fe0d440bc859b0f22485c01e80890da635541cd85350aba18bc22983bb00aa4a0c7b38c73078e063c1618fa11829114e01e8e5918e60b0c607439b807a02243698d5507364a0c7f48c5b1f3a306a1a8c099153a03fc17f81790b361e4490b83a503860104850803d0112372436983e70e960d441048453020201bc28e852109aa3df4231855d0a6a0e6a229cdc9007a022436b8743066e1744369874b1aaa0f9c54d84530ad21bbc3988d5b08c6068426c4731807a02243698d51010a1cc472c8c73181e340c3bb92008e63313c6f18c508ddf0e9429a923b085a0f1c2c28f9f09b600b45fe4453807a02243698d5507364a0c7f48ca687372b2c72c8d0486a3166c90b83a50386157c79c85611e6a0e6c1ca853706a214742908d3d22f2089a1a8c6530cb22a6c020806f24763d8405a80cd22f6094c37742ff874a166c0e1836500b614843d88dc907ce3df417f920a82f302ac0bc42ff8b3635143538cd2832b)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbe5388f96812b36fc04a8a9684fb054c3354095947a32b404a8a7f14f62b54618812702662fc463c80830ede32f42c88db104f91dbe04a8ad51862049c5f88a3d195a10b4768814114e242840f2852b1912426c3d2876e95ab28f4656842d012a36fc2478ded154231e432f8cbd2142363c6444aa1825a2dd251ec09501be2e3c09a890d9ada30c206fcdbf0f35025665180df171e36fc04a8f7f1979025604a8cc10b2e23c204ac0df171e243404a8cac921b037c550409594e236fc31b83d10eca38ac6ec844b06fa15340ef809492133a4c65e40df81be431465e42cd94e20f3a06fc3c71b7e14d42c882cd0aba12b406f8bf1010610e47ad8f6f1911037e29a8dbf0b220b342b181eb18f20f1c083829112121f8c8a980de921314d46df8591059a157451e83c714fe29ec4868ad5195a242423c91df1c6d2b566df808b0dae1d0c55b8ad50739243629a8dbf0b22158c0f58c790522041c2d3829f12190b3651e85911afa07ac63c82cd01161b4c6e68bf11b2a0a444864dcd8b2214d41e38dbf08723af48ae8c96859b020c16687e305222fc26beca3d0b22240251ec5910a6a36fc53f8a7b03be3cd483a862f0bbe259432f864b195a38dc6b48a3d17e135b60978b75a0062fc256bc4911dc12b5653f8a7b095a3ffc77b8c88956f0cac1948ab586d21faa550cd89171d2a5e3cd8b8e8b673bbc01d804d0b652a0e728847894e30ed46514a43a38a3c448c84a3f825e3b3a51ec12f084e48ac3ba877f1aa21b7450e808b0002000c08c8ca31aaa0ed40e5809e946f050c7fd4a3581662a649174a338082032407c8fbd1f1928c61fa8a9e87d304bc190908d1afa0fa47b74751877e10043a890da8f4f0294744470b850e1764357860c836f090c38581b68b8317bc24f87a6839f16940e745378b8216b41fd44ab8a6e12aa515cfdb238928a621684811b9a1cca23cc329073e41b2239c47908e60e72512c3a50ca6433250ec12f010d28361d7904e940f01348c749fb8bb618324fcc6f30e2e39aa4c5c0691541262683291c092eb365c70189118f3a00143879096847f0ed4034808900ca427c3b2876312221f747cf8239047e436451a49119bb239f4044823f122225d44bcce7d076a3aa40038b7492eb0ed40448a3d03ca14ac754808b0a9a001c8dd4911876a02243eece7d1d52001c54b437780821f7211ec0451b120dda044c089047a296a1bbc5ad0b8208e411f83fb019d0b4e1da8e0081132a0c48882d3011240a48fc408995060b4c52a8a83122207845388911007a02247cf86d31aa21b6c38a8a31052204b41bb8de085a701a411d8239062a07ac169496f878e38f2488c0691f02284a484c53520d9240e897906891ef14d41d2906c8fbb08e411f8d6c8deb029485544eb847608e40f488f684b30e8c81d423d950608f403482591e82284a12cc9fb00d208ec11c806d03be078447b8a54847b012403480ab1ef60ca412d8259047a07cc10185910ff225ba11ec7dd03f22a2c2c887f90b2214d403485bf0b76096c12c823d047608e411f80351e1a13ac2c28583078e1a0c18e86f51dd22954035890912060a9448847dd8fba25be78690c914c5256e1d084c306c20d0247bc31505a523d63b287631cfa35546fc48eb9c9605ca41dc3a1098615721bac37520091b46216846080d3290c368806890733cf42c14833810220ca37ec1e5021f00e46ef4069876a01a408786e58286049c1ea81258eca42643b1410f956a28c2036c0391bd101a603486fd01021b94087803f1e1a01b402a8a6280db020401f8f0d1aaa0ed411d823f013a3e840a08125146e01b455b4125876a355404e81411f420c8c518823b047e049421084390e4e14ac56b410f80d21bf40878ab513f220e48518a34907328f451f85bb0b5a08ec11c8e89091207a410b8669146618fc09b897512de0a944bc410f821e1bf6034823b141a28a49178083076a416c51283b5013a38e4025800113e62ff48e38a1880d30ed403486fd144a20d670286e48dfb096412e810702ba1bf2419c03f1e191bf60408143076a08f411f86fd014e00fc3eb80350096204e3a4809c8dfb050c1da80452082281c09584271c0a1bf43ba8171089203bc8294069821e01a23eac1e91b69043e08785b5814e3622087c24f04ba08e411f8ff880d328ac12c825d020e05740a183b5047601a42da80ad13e61f5447b8e39021e3fcc37045b582860ed412d8259049e16d411c8efd07ea2864190909f10661d940878ff280d3096412e810702ba050c40988eb102a02b4034895a8da3290c84e8a1d0da2284a419c23b107223dc4c5883b00d11b46368812704b20974083815d15aa20cc0ef8e1c9067050c1da81270476404c3698d551aa2028404e81f3001220cc08981cb106a23d40348988a027022c0f082d914a92b56093814304b20974083815d015a23aa368c3b515aa1b42702cd551aa2045256ac00100063ebc5384a1da13a28745214a29828208ec11f8a0d0292049421c8a28956b096412e823b047e047480991fe94ef07845654a1d847628749178a30943b432c50e90e114ee281c51e80831c0a2ad41ea8ff50ec6405456a4a77876a0f5409a87650ec639f46aa808700023e8404e8141047628c430f8a76a1c30ed411d89f3141a286404183d517fa1d8c0258d5521c1287611d83b52202) (ReplayFast.packedGroup 6 0x2de436990e6953b2a748344c79809e31e223cce4908f107be1d481ee93df06740da49c384fe45ea4e0c9c3138227bc4e241c183822e0a77ec25304ca041277bc05b06c6010c79080791b2634ec7f1454180861502770cfa1207a0f4a76dc04306c6016c03d49c38cda270a51ac39f146924261d28908945f0ca45174e03891e380a76bc0b31fc13aae21a8fb499b3167466c47ab82ae1eaa076c05701d92c9e0748b26959302245644e6b87763aaa72bc0831f71155619485549ca30e5c7f34e4b82860fac2138e57200a490c3ba4da79b4e422a5f0cbe11e3d38ee7f7911f0da641aa0e8c14b08521d4208cc0870116109c001875703a204626c7c43300920fd47108d8f02fa37f2706c04d1c0b07e48694e03885a420a6fcc0b31bef10e40a0811e9b9b015433983c701a3161c2c081f309aa0342660c3b5198136fe1df8d550e4e00347d04db180363b726bec12f0782050c76d86d31da600040018fae997b0f1c7064cb59fbe112247ac1f911e932b68e2910d07023c2a56ac76515aa1d8a651c3a320e112ae27184aa992f07e483b47cb86c21f2a644c73d002e256a63cc3af1bed16f62de84ca986301244ad4bf19aea468c7274b8f83ca4a723aac7551db127864f08f368df30ba437c4b2788ee3cda54bc63f18fd006e00d8f1894ff27ec0664a7d81fa062253dcf55018d0ee676c8ed709ae14941dc857294f3109c0a5875085f715ec17d868094e309b40db49c39382270c4f7c68f13dd270e34589c293df1a444f749a3933a268c34689a48dbb2e3c25a8b9088ab0fd48ad4095812a328a0e9d20d026a3f5c3bf80010dba3b4a04ac455171e02540e98c89034707a4244409594e232f404a8cb5034632b41e987651c56074c644842318f218fc2258447027204c41f38b8f1e0e2fc2538c1d3191211542508b8e88ab025465a8a7108aa068c6568a7b012a32d41e987651cfa3b4c61887670d9a1d8c6aa81d3191229c453c8a7d1e8a430a53dc095196a068c65683d30ec61d2c3b28e2b03a632246df8a7f14f600047b18c97152e35f45c78039164e47148c884c7097e0f9c1f885c31e5e04bc09c8bf118f20a5e21e82969afb074c2508c88952f001c04a8cb5034632b4211876514e242922a0d1c506c6016c80d8a4283a7068c6568095196a108c5388dbf064242441e683eb007a00ec3b28b8f164e38ac3a090b91e2a3cbc223833318622a5c2a08cbc834735f46448321012a32d40d18bf1085229c41e687650eae1d8c6aa86ed02963de404e800903a6046a6becd7d1b62015464b4db19afa3f340268b269afb025465a81a317e229c40a588129adb391c7c64cbf81663e2a0d1c095196a068c59383d50ec6355492e8a06834736fc0d18c89146b010c05983f51f961dbe51a91be8347025465a8a7107a21d8c6aa81a308ab330464b41a39c42050421980b31fc20104041832b00b600d40d1876f197d068e19880951b7e3af429d819904ca068c22a816499830f348188ec89213194c7ba44a58846464a08ac4ad1471037e51c84890ab6118204ac0df012a29c46df8cc1195a35b459380ab014e30c45c7809b191224246aa8d511afa045402a8bf1094a325a484c0df012a35b459380a7171e330465680ab186204d436989089afb02546b68b27015630c46608cad14e235546a8809d022a35f2252d1c507d212945214d6d994602545388063079a35b43b180a91aaa30c471c8fd11afb050470f8bf09adb2c9c0268cc1195a02545388a7914fa2e3c05680391ada021c7db86d30dae35543668e01214e0272660cca319822e3c04c8c89198202546df83f51bf601248e68c31015a3f340378c971bfa1d2451b8bf09983025453880a70152328c5938c310eb60f5401d8763191235541fa8fd122b62fc2519c03b0eb528ae0218df3067e179425284ca859b14e41c7805b232228ac1ee835881bf328c06f8e7d0eca0b321f4c43901060cac8d840df9b7e037c002800107d22e3c01e8c89065228cc5f884391f2632fc0598a711da2048c0a0828f03f214c404e8d4d03b928ce5198cad01be33046188003000229c47d74cc181be0fa45c78039164e02ac04a43e987d2037c01b8dbf012d0fa65198cad03be0fa46be4a3381be025453f8a7b085a33046d88c8903da2e3c01c8b2707ea37ec7668fcd00de12fc5194db1807a35f60f68b8e9983037c6608c89007a36d45c74cc181be00dc04a8a710d7a30c46da8b8f00722c9c1fa8dfb1f9a01bc64b8ca31bfa2fc45bac3cd0ec6355451b46bd885a38ea06fc0df195a1af45c78aa183da36d2486d1df0ab91af606f8cad085a36fc53f8a7b010e24346188133024e31e45f88f950cbe3b4414b80830d7a38dc8df847b07de3eca486cdbf154237b432f8c7881bf037c5c78ed3121a021a0f7c1ef1f09037e0f680de95ab1bb46aa8114952f04dc06f81ef18f1037e6df8f84812b328c06f8b27012a49ac65f40df81be322404a8cbf15aa0d8c6518a97192d2b5604a80df1912010c6df8df3147a325c6518cbf152f29c489783cc947b0f0c4b2c05b06b634ec03c43e9811644fc48640df9946037c5c7803d012a32fc5388a7914fa259465683e91479259606f8b8f007a025465f919f197a259406f8b8f007a29c46ef496594e2077c4b2865f0e62413251ecbf12006418c61843e9884e0fa23d2c9f90ec1)) (q (ReplayFast.packedGroup 6 0x357e6af8cce8c3b10c430e846094a7294c6af90aaa23f1cc48a0511993c6279434889bca22b163483a510ba3da117a1abc5f90bee0d5a66accd523d944060328c7aa1f7449c04e50e18b2241d2866c25504a205927ffc65f21551dbe024839f07ea1dba79bcfff1e6d432e0f48096a18717fc34b50c19f82158a83fc03b14c1410e2f083fa9f83192c32d8e369d870df42a44e25884618dc2234dd38c3a389237dc1a10ade1e4a0a6c2e71ba6053437d872e877b108c1de8b6290270ed440941979c561d5c0cb844a9a9b07b48c645739a9a31d46398ec3014e02a42b98b1a9d8731cc7e08c6f0642353463a8ec3184a3e048218c7b16363bbc39f852b20fe2f9421383b50e4d41fe8018c77084648da821cc73076a1c2463d8ec3184a3f0463783211a9a31d4826852b1fe642e42138c7720062f9281cc3b5238e0f34802c00120853b0e6398fc118de353463a83b507aa1d8c8e388351aaa00045f2809d0f3602cc0a08ec29f8331cc6a68c7519462c6c12c85738ae630926a6cd4d0f7e30926a6cc731a9a2f941da8d89014e40e458d4d4d9a9a11546374d4d98e636240538a3316351efe1d3903a8ae7013441a903f1dc22f946fc8c7680af16540e180ab1d4e015a0ebc525076a07940fc87bf000a00046a681d68477382c37387a90a6207e41e0823b0ae53dfe23881f30cda161a784c05b06ca01ea51ec04314793afe0a08f3c9cf31a843404e778c320a4a71ed17516e538c65bc87749abf0e5c7ca8fc095af1cc43b24ac980763afc6a74aab83c2377a548c52b03c639da545cd551c09298e2568a6094b714d42c8920e94ab013c8d080669433109c0978323079a1d9473e8e2b0eae022c2a2922a942700f40978427200924ae1d0804920d63aac49549f3858a08924edc535092e127449dc3c70b1e38f2498c23105c2357c3614915850e182a487c2870d5e27ea17cc2f11cf1039e17c80e68d87173c83f40eb8bb646e2072c0eb01c90f761ee86c289d7188c6d78562837b00fc08ac1c3226101de1f3811480b30df4860405780ee016402b926680ef01dc03c81bd020508f62d688ff21862aac11e84eb1431242e18e8ad6920f05045ee490588ae0fea47fd0bf14d201a40328a1300d208f6054823c91fb13bc04c47c186ee438211ec5ad04791b8e31f844e8b7f18bc71845ada19629a42d6806880ff0d9c03f45bb8eae3c220e3d0c3038e16fc53481df00d202a42dd823c8b7f2b240e381e5142516ee0548d7e89d7019452d423b8076382c37086e30e821b3411d833684b713cc04a423f8f8238620e3ca6900d208fc0e380a90479071e12d823f038e022403484eb00ca49ac4f9423f80d208fc2d6c2591425096e12d823f142513ae11f8a1884b701a405580690f4e08f20e3c1c7151508ee2798d4e838f430c56490e10b2a093c2d685970c16276c86685bf0b76096c05484eb0cc6071c26580950476241c5488a550c7223f211dc23b0472241448588ff126624c410c82af14c62452483c23b047213d4487890712760abc52a4a638d2231fa4edd0cd0b2a16445318a6900d22b243d380950f66276c7bf4a639066298a870c06914d143663ee904c9a9b353486950cd9426432e11f8a68a18b0ec46ef50c38a7e42fe0448a688b733554869441388fe0bf407486830b72104a7c2c73d002e0d8478b83870a7a0cfc1a083dd1d651c1683b90df20661d8c0ce82771aaa06d404e870505d20354390492b898e3e12494c92912561a2c4964a0194021332855cccf14a5429e24481ef099942960e5890ea147133c8c4833e9b8b37145d3509b85e21a0a84cc03f011d423601d90dea107050c092439987120e642304dc59b8a310a60fcc5f1792049c60f506b87420d12832c36b12350a4e1738292a0bf207c41080349ac70e046b14be3a0be31ec09b813117c5417e63d8c6102523082829cb0115d204b4598504f87020e142434d1f83c2347a02fc05f078a494267fccff01322f5a822c32906d52e3e1e08525171d333e1c38ccea07b1ddc63950319b12085c6da435b87020d6a269cfe306b20f14269502f8a6235f2814d185103d3bde230849c836706cc08e40c1882a1fba05ec0c10179399e8d68f651ec536c63d9903121b501f603e801b1cce36c251eca3d1ded2f8601c8be09bef37dc7fd502798ee406e8e380011dc140563bf870302e1404e31b922a9ff30f1c06f4fef8786037e2168329074e020476683f501be116c7a8848d0c3a3a127f6c14b207d3f9e0fc85729c770efc71d4fe19aaa1c9c04e8421217d3f7e02a87529edb00f47b68fa09faf0eec86d8dcd07fa0e5c2404fcb807a04d47f640d180aa0eec0684fc58c1235d42eb855c9f7b0ed48224fb9878e3ed68ae913892f302cc4bc46238c4619fa1bac3eb06ea42427d9c3211f853e7e81783cc96eb0ed45ba4f97870e417a1dcc1f907710dbe194836e8823104462344a7894e066223bc4771f8931a6198923d082231a2227c3eb21f6113a62bc3b718ad3e2e2d385b709a1058606e847d02c1104661984b5184d0d56394803506aa03ac2084f8586523ffc7d946eb93f21dfa367c12b0dd6050c00181710d9e3e2241ac3b510693dfe81387649eeb00f46f88a1c9e7b44ec7fd4f2780723c9c2314f378a6a0f1c7ad4f1f8742464278cc0491fb60d02785c1271e153c3600090ce9e17) (ReplayFast.packedGroup 6 0x20641528bf70836050c40287d3030630e2412c829054e207467886a7100a115c411839307060cb419592af04aa103c20b882499e308141c98383003e00c441784610d2220b4662c0eb14f5327620b88b290ab236c46f868b11b91f6e00f8031018e061445f42a78fb600b4153885507060ca400f8c5d812e311a626ce850a3526564ca80ce988f2c446454c1d81d6033a606c0310726048c416887b1082203c085816b17b51f6e01683291916088c8fe82190fb52ffe2f080ce8fb72c443ed4bd788fa3682273c32f0656139a553c329188e2a9c5548127026a302c67a8297181a0fdc71b4bc7901a106c4554579865e0cac2bc8d3c96bb31cc1488c0496b7042c5fb48c5918a1a34463486190c2231259cc01f00620332568c329065a410c557c01f0062033a482c5e11209238e471868d11c12a5610288610d221a344b488e2945f0814448888f0d16224c4b4888691a701d41b5488b882a220a430c6911181139e2bb84e690b711d4205484d89e6212a422c5f50c3638da3c2c88f09e222223b4c86110b516262c4884e89af0cbc19485d9099d00b6195802d065e1da4273809509ae0ca41958369113d135e26b8769805a1644194832b06d2228226bc32906561da426b8c808ed30ca464645638ac623522c4c8450d2221322b1c8d30d22222a260c88111461a44452402d8652166c01684c106de28ba260c32914bd00b62cd8205072a0e4c194838b005a095c13185f30bea373c55688df11b619bc3478aa5117e223470a8181063d0a9e10b87fc805b0ca401682a703da2e12153c32906de166c1ca8383065a15842b18db70c42130442a8879054e0aac4468da510d513061c1832906562e5c38484c0805b00b41948c6e89832a54450402d86520dbc2cd839507060cb4641802d0ac615742608db7065213bc52e8a59065632040ef867b163a02148d885888cf700e470c8e7d1cd500b61ca838306520cbc016838b0c5e39ec64281390cf60e54194832b1902166c1c9838b0062022c36986d91cfa35546b787651ab63fec915906903e605045f38c8d1f62161a33dc329159916261028393003e0cb4013838b06561e140e18769117e126c4c5821700ea438c87285890cf6122a4c5c8dd11b61a444464785815a1ff23b4c50f1fa50dbe11e898a8693237c34688dc840b0ca4662836f175e0d241028c4d06561e1463f81330ed11e16194836f069233141958aaf0ed32ffc678436f99f223f41a48cc506de2bcc5eb878524122f1a1b7c76906de22823b4c36f01320cac1a487690f0a0cbc568859109ce227c26b8d2724122d72568cd2524122d6a1b7c32b06920dba3b4ccf90f0a0d24102832915a231343b48b3895a3428467c4ab18292355a1a4c32b06923272535c6ed0e2229aa429c291022d0d265588cc5040a0ca41958cf923ea00f41a48c5d15a62b4404c91a109de3e741b48c1d10a61fac8e98297145e3f0471b822304920b6a1a4d1f519f20ca4195809909de0da467f88a3075e00f43d987650ec6379c3a0874b082a0cdc278834899ff007c0138d771b0201ea3fac033003e009c01887f499f333145ca4ab1998a2ac45ca4c0d87060cbc196864d237d2ac61958ab11a0e077c72c91f4956333fc0ef91f521aa1b4c6aa803d1f3a3fec0a08ab1203e3072558c39323112abe1948cc5175e2ac41028c4d155e0e0c09a81271c3a33e46068e3723760fdc8df4e1d865233145d78205189a0e541c1838b024e390c6064def807237ba6f8c1331c393316654801f1a9a0e0c00f90cb18fe37c40f18cc49be30cac8fe80a71be20ca41b588529be347f410d882b19fe47f410d8217111a0cac0b68f3d193936e620c888499ff30dc102ccff040a02a45ca4cff8656327465483290656081405591f5013213bc1b6809b00aa1d4c9048b5d0b222282663cfb71e4e13cc7b74ab59be2422a3c2c32b193908161948c8f07061e6c5ca8785156a0ca4195820519fe427c3b1874b193a3b6466342058f0a026c8f1838b072a16441978329003e009c19592111b720812517c395070607ac8604785803e009c8fc81c30f0908162c28205145d2ad61958329240213bc55a5201a3fa02645e351fd87061e6a8fcc32906560dac3f551f58652323a8f9c32b06520da28f1c3292451470e44b914d101146ee1978329065a2abc558864ca363009c00f8863006203f476e51ad903a21c41598890a3570104053808ea3432f1c04d8cf08757016c1d5519fa0d21d8c8c9cd55231f07e485d4a2b870e28aa823c0830866411a8c6c48f1d5d4626018811ea30f04dc752517d881a0fa4207516d88463cb28adc4271e59451e0d58d910b011aa6354891497ff2ebc59c87b519c90d0679b83a10681272e2ff89ca81c3016c7f19121008603841ee8bfea1f3080465e4f1786c23c5a857cadf21422ca23b0c3210ec11a6e30d85d70d36198a321c68b0c2a190a525c23d11fe16b452546698c4219a2431c25104a6093c12b8255215d2186431869110c11d6687c8758a2770f7c1fd513981aa0b84390465d81d21972361c26b0d8501f6020807c8e271c4c2af472b8e5645b24a4cd85129144c6085814c8ba700a400c80c6836f174c0db512f850e27ea286c50d06d106ae2c081ab0b0d3c661d08f18a24f0e8419f4e738a6a16342c043ef87de0fdc73950ab896a0252529c65f14a5))) (q (q (ReplayFast.packedGroup 6 0x173406b85f107ae08cc16e90e8854f09ac102832f06560d2445588c9100a34fc2e688a11166234428c85f107ae213424f8f5510d608c436187190e3e1b1c3c68631097109ae10285d9237209241a488ab101a201464e419b81d60584102819b04d6067415382d10692205445342d1872a0e2c195880517ae25a4120861305aa0b446d182490b090b561c591f3102a141c8cd42d18ad222844238895113a225c43985770b9a0f5c11985c1113d0a9e28c88a70482169c6ea88a084d709ac102419b81d60584102819b04d7231445f917f049b09ac1268249117109ae45f85131135093642484e704b622ea0cec329065a176c67883fa833703ac0cd819c8493142c26b419d82c208141a4885f107e201445985f101b20672105d1390e690676450851910963d54138819d126221aa0cdc0eb02c220544104161840a1a44416413f827e15dc2bd856303421da209fc19b040a262c197832b09da158c0d0819f0ed2082c2c440eb840a1a44180801f00620aec075898b10c221644718161018e203c7bb80c9049205bc43d82dd049a210417e847d20f604fa126c329065a042c395843f07f5058610280eb10c2216447182bb0d220584420816d049a0b84062886d04d6460438d8737060d09360b682bb003e00c406788ad0492111443d82dd02161caa075c01f0062093407582739eaa033a126c01f006229ea09fc563054e17bc102886110b2238c180898b07ce0aec348802d065e0cb421f83f71b3621ec11982dd05a20314407827302de1cac0858841152a2c9c2bd88b50ed2035c0d0824d0dee04fc0e58dc885a30aec00f803110da031c13591810e3236f473b884102c30bf40be8160854f17bc102885910c20c044c5869106520cb41fd8d7b0bd241f417d886d116a1da4118826b23020b7c0d087190e420364420824185fa4662048c417112d00b6048802d003e00c406780eb018d02467aa802d84820a9c01682050652209446382d1080a0244418898b11c2322c16a837b1196151c42b821b0ffd0b56430887b055200c41c9812306520cac16a8aaf199211dc23e88b5080231da048c851080a081434882d1104a0a9c194832b1316139c2b1809109e2233428684c08123101412088c710fa0aa44128205054e262c430809100620e4c091832918162eac665810b154e210c0bf8800880b0b4401882410726231c0918825054e00b4102832f06520cac44788710bd608cc40d898b112246b464584e70b8e18c431b8563110e20bc41e8a2f05fa104c23e85690af6221434187690b4e068426488890f0a127c3c98ce119f61e54202878690370a9c428888e85a30a9c1028823111e224c345889105a22b44153882305a2223c10288930d16224440d801f00624492168c205054e208c44788930d160b4444840918706007c0484823840a0904463882506522164411868f10fe237c15481c710b6233c2ff8cca919f0cbc194832d0c9a26642fb8aa9119e13c446b485b85a22b42411c20510b20a9c40d802d132a216c4118ad090b7007c018885a932b00b400f803110b6199a463c2a7005a081400f803117fe206c4ca88c710b1265610282a717fe206c016801f0062223c449868b1122231e31088c71329206e40d888697ff0a9c102832f065a366c6038bff10c2221a5ffc02d003e00c44638bfe980f238c6a14825854e08144188825111e22443458893110e238c6a18241054e20c44128891040a223c3458893005a0ca44c58c8b0c7218c431b888711c620bc41e8595145d20be438839307060ca4085829317ee301c39782d508c21bdc09e816b018a201a412c205054e20c44c58383003e2094048c09704360242412c2051062218442c88e31a86209441882a705aa30e2412c241040a20c4430885911c60a9c4c5824918720b5c2ca8969131621641248329003e0cac10a821b104a03146068ea1105d30361c1839308c20ca46e28801088a1fb2412c189104a303261cc241040a20c4430885911c60a9c4c58aaf0b2a25a2557c32918721a4443d8aaf108130e6194887d155e210a124c32f065a0a741248d9a91c70e4c018812317ae047a42cc8e30d221a3c47248319062214661c82d1805a0a9c10283830652007c62e866705a2216404b8c470d1e214262ec5e300620e0c194801f19ea221c22b80c91e0a0b4462e885099f3060c3f34cf58472178c4228031003e1a3c40d845701920a046cc88598472178c42283830652007c1688097188e216261cc2a7040a007c01880cf0bc22b4422b8887103622fc2fa861b038e38da5adc5e106520cb41fd4aaf85522d6a418c01f00622304418885b88ae033c4608457005a007c018885b0191231e2f186210596198a42dc2810bc63664411c3830652007c411483186520cb4821802d0cce0e0c194801f155e208e168809710450dee197832906f520be1b584c0904b1a444004823988e215a40dc8c70d1e230240cc89d102b0ca4195851306d12016196832b10b50906402882d04823d5440c42419052007c0188241018e20144168815005a081419486a7105e322c31b8c84900b2054153881d005a0814348868f105e20a441890810bc2208c20d8805093a20a40c187d2902b0a9c40e820507260cbc194832d006233c4412882d0d1e20a4418882b08ae17d46a4861b038e208c08f88150c9a38dc14e85e31036) (ReplayFast.packedGroup 6 0x1d403c80630ffa09ec06286ab0d5a09d4289828309d2171442488b910d2221c0cf84f3056e29c2062c0c50ffd09ee3fe8243003e009c8fc80790fee0ca4195850506d103163fa8243003e009c8fc8075229a01cc03c87fd06520cac358836909de09ec3f38073100209e43fe87ef0fa60aec34485c70c061edc3c086a31006190c20c87ed0f9e058c06287e0850b0ca419685e907f509ee12187d884eb176400f802700f201d428784e884e317cc2fa86b2827f04fc459424384861ff2136c8a91016106c460424991620924454426b81d20936405824d116103a61c9832d07160cac205840f01d2121a12dc5cf0b8e21b2126c4191181092620b880a84872adc28b87ea81af035c016889082c300b40b088e4848334d4359423186ee42b20b5c25d02d5087e2cb890a841f07ac8ab420780b6134a102c03d066d071e0228dfc836b0e8482a41ad91fe0dba0d0c5d70d5100b6317802c833700e47354185a4de19da0c0c3bb1b9905f61e2927882f70e1c166416b84aa3e8a07dc3871ca103b60958e4a81d7123451440d3826e2f72061c37701f501ce400802d818600b445f82230fe900b601680c301a605ac142820f01d60cac039802700660ca41b48505035a0dac037849b065a438c0e38161100617d4178847d01da09a20b5c0eb005a030c10f8329003e009c195822311a500b6075832906560dac016880d01d601bc3fe402d805a058446f8805248104fe20c880c805b00b446d40eb914204fc061402d818603ac016413f84461faa016c0c3050e034c0b0802d063e0bc446f402d805a030c1438161072a0e4c1c58031114247cc2838f550c1a169c46f82f1048239e42c28207023e460a016c13f114200b4061828702c204fc46f88ff05e217cc1ca8393065a0e2c195816b1b0a438c30685070b4e426c34084830b0a037485b416b81860a1c4fd801f0062032209fc0c301d7088c30887ea818703ac06b80d3110e030c24d413d82962f6a061c0d7111e221c061886504de08c40b0889308ea11f4442883d027e21c430c82af027904fe06c80d7111e17ac102898b02c2224c197832d0c4e366c17b82fb0ad215dc3b4856305d2068439287972112105444485e5110504f606b81611126221c23e80d7107a223c061886504de173c0da881c8187058406b8893065e0cb47aa888f110e207409e8d9b027e22140bd847d107a030c0b58807018a222a0bdc0d702c2224c069888711c605ec0af883c82f70cb4197816101ae224c09e8d9b01a63d544478887103a0e4c1c18141018605ac40380c508c2126209fc32d065e058406b8893027a366c7aa888f110e20741958475082634e441e80c302d6201a09ec0d701a6221c1c983830bd23bda069c0d7027a221c09e80d701a6066c0b08893100a221467c8883082e201a09ec0d3027a066c018801f030a032209ec315027a034c8af87da827b0c540698287003e00c48af8a7f01a60c548af822302f6034c00f8031183a062a069c0d3027a090c0b081810fe904f61118187117d034e10282430bd6058406b832f0652262c4498887027e201c13d817d10e208cc09e8a2f05fa11f412085690af615dc2ca859111c6059c2d387690ac6132406982e5034222243928797211104f606b8243110e04fc403813d02fb058406b88931b4211d46dc413f8486035c4438161112605a40be88e31a86030a09ec1690187035c41e88710c3220748d6829302161cb4397871d0dee04f422288830186201c062886504de4602061c2e70466058406b8893040a262c09f80c2830309340b48393006206040c38185023e1f5c40187cf04b609243f2425b81aa0bc43fe82330c320acc173829322621cb423280c324b241ec2bd87f703421f7a126c829030e1f4a121c0d7111e090c460424985e236b2121c1870ffd06d68b7829282c3058406b8205036a1a2c447866d10aa081434582230ffd06de20d8810836b058406b8891040a19b442a8223100105860758161117e066c4558f55036e21bc2ea8d850e1613bc0da88a4836f058445f819b115617340758d850e1613bc45081b58a32141c10288dd0bda185443588c910962344118826d093e06d48a688b307ae1b1c38c878f048618e425c41b587ce2ce20b0c249103203ac3088160833b066c44a416181d6361427785030a2a227c4238f5510ce09b40cf81610e1a06d20b0c7990df6083c42e40eb81ae223440a888081af081406b866d0d1a21641a488151149035e180820501ae23940b0898b11c2067446680eb09de13c4273856281d7035c472820502c20c044708275033a2334260898b06520cac075857b036e1da43cc870d06d2145c4f7858881d7035c472820502c2218418088e104ea067446684c1100a22dc4c5832906560bdc43e8419082a0dac1b48811115e018c2828517018a158c2c480eb10dd06de4c585690af615dc3b4856303421e4a0cec205060205842608161040a0c044c58329065614320b0c0d702c2229428791f282c3035c0b088dc8337007c0188cc482c3035c0b085131149058606b88e502c223544528519119a096c42741618a06139a075c4f3033e0a940db40d7840a03ac0b0819b01ae231445f82fb0b4e375412640d7833603ac0b0819d04d60a9c40a8579114e201417d85a70c26189c8dc8dd5108e225444e8809112e21cc44f8271033e)) (q (ReplayFast.packedGroup 6 0x9d4178865f05c90bc616f803d075e14b2173cfdf18690b9688f81df25050b8e1f5833284eb09d461342e18b2214d4950427585c20b7c00f8c33184a02641d28fdf156a30d40968bdb1f2609d2170cc2705be3094616813915690b7e0498b7285bb12a42c242d58ef60cca168c9f90ec10afe4e98f4c81270afc6c482bf1d1230a415f8d45057e096c1688093076a092c6124093807e024c61942d1807e024c5278a4d188630ec15b8c60859b0fcc2628a3884bb37ec12e8370858b0ed412542bf814e096a15bc9030a56078c02a83af06461ecc83b87650ec607d46ec8ff30e96152c2a68d7308c6436c25884b70f2618d41ec400f852210a40a58f790dc21bb4388800f0235036629583af06460f343b287630e223fcc85c8d550e96076c2128ffb21b603640a641d5a13e2de43b141818a6a163c0c0400f801e0752159cf1d1dd90abe3809096854f18ac14f429386f2441a12dc25b161909762ca8d891d9a36d46fd84ff04121afc12e42858c7245543d9427f8bee1afa13dc1e912cd09762ca81e909420e9c6c48ecd1bf60fd410484c5097a13fc2c1825d1c8e118430d869d0cc5097622d8f971d6a431c723425b84ba096c6148063012a09ec5b99021015a45d40278753186a291c034902103be0e8479a90e10b221fe47408f37035e09fa13dc25d012a096c61483af0646018c13d84a10f663cf46d88765003e30cc1d180811fe610842338c2f078e0e7429d900b1e220dc4549427f8f6643243b181f304f2089c178869f20e509ee02787531869097612e84ef04b630a45208a4516e619ec0ef827b186a06d471e427b84ba2dcc6148a4509de290401c8273809e0ebc382906884bb096c614827304b909e60278d550e96434c89991c084eb3304617425d809e0ebc3d989890ec613546aa874b21260ff44818c3504ba165483b8ffb03e605042c18cc1185e0f1c5cf42738942096e12d8c2884df00ec1d7826d83ee0f320cfc3af14c2423c3d99209131240cc24f85d10ece067c366870704ee435a135c42d20b9097600f8081073e30cc8ca8db51d9a30bc0ef84ad20da148c815425b8f664934613424f82723a0a126c63f0a9a1e8c81141f7809a0ed43b187671aaa1b3404f809d1a9e3b540fb81f501aa3a6a125c3cf0eca37645484237803e02cc8284235846a08dc35d41a5834a14046c842459e2637ca121c14b077e04bc6ab42398bca39ba0dbcdb50866047e05980451f76047c76b8165219a03747bb824b018d067602a83bb1f5e000c7ce4161803e10cc0598f8f1dae38846c483a7008a395c22f847b02fe3fda074c3a523b23e4206bc01f05ee23dc6d040cd84fe4032048c32308463ada039cff5190d01c601c8a5480670ebc018c7c32069009e01c81351561007e00f807301d201c4013401f849a08e400f8033033e00c404880cd036e234200fc0cd003e2232019c2390066007c06b809100621814066819d02c108e6066884a82c30334406809109de00cc00f80d70d120c2c0b78160836f141c013419d865e0cb417182dd11be366c43c4163875e4372018c0cd0066007c06b80310d65058641580cd86520cac01380cd06d104fe1e79005211d0336019801f0b3e035a018c033003e035c01386b911b609ec402813e805b0f4c7d98762803f00cc0168027019a007c018824307260e0c22f8284805b0334019832d0656243c013827b02c60a1401688e11022106445b8805081612340b0402d819a243c0ce88db019a009c196832b02c60a14016848d0816067413d813e82c706744358033019a243c013819d036e08e446d802d0d120ca4195836909de058a11cc033019a243c013832906560da40db802d0d12096c27782bf105a09bc12241b791ba06761118072819b08e40668033049a06740db802c849b09ec0134239819a007c01886a104e506760ce88e0836f1a9413640cd819a00cc0b086af004e09ec3588bc711b506760db88ae81d30a4c01340cd804e01cc13c826d0066007c01880cd0be60e541c982390bba38dc31682c5003e00c41cd40c5960e2d3c41a8b168067009c00f803101d209ec06285f3018e00cc3238f54818b0934013827b018a09aa074c02700e60ca4195819d049a0314074424d804e007c018827b04ea0322121c27b018d0316013832906560314121825d049e372c13d914b0a6e115c12642938656411213dc07304f30ca4195819c818b009c0398329065603140cec06f06d503162fa861b00662ce2060c7710d2902468f9802680670cbc1968292804f226c4508027108e088403940278122228c13c8033003e009c01880c1018a229401686b10d462204453905f05c6185401686890b8e0cbc19482bb06121ce439b87b90f02180c321864109de225429f8d86818b177c13d40c18122228c44e80c1018a09d445240c584f200cc00f8027006200b434486b10d46172444088a70f7a0b8c36283090576417a060c0911146225420a841b23850246196832b0d56067401688a50d4e35944048255081e0242039c7fd018a01cc06087ea80e701cc3fa40c18ffa0ca41958369003e009c1b59137229a0302149c2390bc6170a124c61b0bae3cea074c0e916b60922060c7ff01821fb213dc32f06521564268407380e609d6194832d1209090e2f08844818b20543f54079a4422e4a039c80100e6090c00f802723f2) (ReplayFast.packedGroup 6 0x204c41a876502820fdc7158dd907f60e8c75880770ae607a4853445b808a0ebc868903b0ae60e8c1258c8a870738ac6ec80768433140410c838304de029c6a2850300aa1d4c19884cd195e12d449785731962165c3338cb30c7224ca10cc3830a020ebc1a38503014e351410c8093079a1d947158dd908b615cc25a82cc8433029c02a87531e2a03f484c8381070a0e1c6a283af06463cf410c814119863b4427f450384de025210cc3af079a3cf43b1814122ba08640c445018e120e0e04283af068e0e0c13c85010a06495c59145038a0202141a3838304f242749048b4e8a0302141a3838304f242741d783cd0eca1d041718085068e09e41d783cd1ace2ca21c1d09d04de0d1c28080a9070632ba280d09d04de0cc41a3836d075e14040548d45070623b463d813117e62ca48018d6707a632da171c4b505c5140684e826f06620d1c1b68045015235141c188ed18f604c461180b31d7e3b12137c085068e13bc13c826f20760e041c385951f6913b62138e2889830f1c26044e7886e0bc2142d09d16b109be042834709de09e40548e89120609bc59580fd038646d40e782311d7e0622137c085068e13bc13c804504de139c0548d45011e077c14284ed196113fe2b9910717e913b61d783231512323401d80a91a8a15cc54681f7220e0f4c5fa900319710a16042834709de09e405480631cfe13b41428d05152d0a1629282850ae513b62cf906484df427427384ef150a2a041378c8a89cf02141a384ef04b209e226bc2fd201d134e01d911a898310dc29e82f080ef0b3403b8c16859b18fc76183d884f3024c13c82cd0981099e133826302ba3852264c66d0b0513063d987631aaa3cf451b84bd82820d5225bce2116e10d567108b60859b09e40498355059a12da23cc14107f50e4e13d80de859b0e4c16683a701020c241d7806908f20f343b28dd9093f148c6da83f51d9a333c0ef854e88f30e9c04083090a7a148c1e3842d075e297c24f83cc859b0e4c03483c701020ca404a8c8b150e0b3423c83ed008e10b46da80df016a49247a844b98dda1c4408b44b780aa3b8479e8143036e2fba1c9c0950126165419883af1b1236d405381e906d6058479e87b30726050c57b44b1878e10b470983a701020c2429e83ef1f2d127e3b28dd907de37fa23ec5351e8d0d5613c809312060d52139c525075e41a43b587a9250a00ec00a8272873701547708b53085a3cf40a081431da22c1a1aac0551dc232e42168f3d0282050c7688bf48657155c6af427981260cac13c839b06a911ee1be9286873701547de809516c23fd484f8b8d0ec60f1c21c8d550e961f0c6ad8463093a07cc26a859286ab0cac13c839a856f0d54245427984f2328c15b4473834615ca20ccec70ee90ade2398093056e106413c44778c7e0f343b28e2b1bb23b9a20cc47708ce15cc23d8419190d11ee02a8fbd17ce119c2b981370c7e029c21c847a88ef1ecc3b28e2b014e351423b857288f702cc7c788f288cf029c233447787d6305a239c09308b60ada233c1e92131116e02a8f3d1dc220d4209c14107ed0ade13c8093012a328c15b43d7823e12221cac12918ed0ade1ca8c850386029c5398a6f120632c42ca805520ee0adc0f98a570ae50e5602a8ee11a521ecc3b18d55146e0f5c7fd427984f202521c1c331215613341b6891884f3024c1c1839504f2104a20cd2b91faa440a209cb1d165201547de81a30ae614ac91c881302820e2a13cc055207e4104770814107ee240c02a87b30ec640fc0a087651dc241041d7832304f20504202ced108423fca13cc3af0e96424c1fe8bf517de16541e38279173a45721fdcbe71c3e321a1fbcbf31c3e32da1ecc63f1c450c1e0598ed7060d0e561ca809287af37e4610439580aa0ebc1918b231dc232ac4818cb10b2a0f1c1ea87630e9609e48ae90930ce6148c1fe849d1fc10a161428cb28707024c1ca8382873b14cc3ab439580aa3b8441a8813028239a41c5cb251c3e2bda1c1d24f16450cae1c180950126166c38487b30ec60e2c29a832a87171c241cd4383812642741c18aed009e1ecc3b1890317aa14d42c88ee122ba0f1c5e74383871642741d78093072a0e6c29a839d15c60e8426181b51e1e07ac1c18ae0873b14d42cd804f0f661d8c173c74b1ec60b9a1cdc7b30ec635547f48b92872b166c84e83af06621ecc1b58adf07271d9c366804f00763d5c3b287630e821d2c19b8b6b06990e2e84e8b8a87070f343b28e2b026e0a547cf8af30c5e166441d437b81f24694134417782ee05cc20d81410d2e19b48274377878e373c6b582f08657015477082e7a2ba0f1c5c642e5826e04ac57c4093812630a216fc59105cd096e2ff88d90656278a049c09316e60b9412d82df0b2214d41d78cc1185e0dbe1e3915d20690b9e0f5864b20e90b7e173809484eb02b448d425b84ea096c16f8f7b05cb30cc1d782e486ab19cc24e87c285cb0f341728764803f007c30e4349803e374a071c01f01c5039e00f80e681cb007c07240db803e036a05ec01f01790cbe00f8354865b007c7c9432b803e11ca194c01f11ed0c7e00f8f60817f007c05f430b803e4422184c01f20d9069e00f81a6860f007c72b42fb803e35a2178c01f073900d600f803484eb0ebc13a82df22820b963ee897917b509d616f82750136312213acc2705be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c40b6847b0a9108d61a3809300620864002823317221ecc3b1874b0ed61dc43b28dd912062e4c6608b8d00aa3cf483b8db108c605040f983fd09aa00cc74c866d0ce62e2c27f8b94846706c410c800519820adc5c641b1800a00c410c8fdf172503c630085fd0e450366212839c80ff16742488926809f050425b4033878e122c1cb858a800b00c400280330f6a04bc5068039009e0ebc191874f079a31e43b180f501e2355411a8e81131243247fd81b10bde1be2019c00520420ebc019874f00fe14d42c8836f0b2214d4655920f03c231da03fc347000a00c4833902100663484049874f196232e48a8922080670d1c01884ef000a018c1b8807f1a421d3c049809b01b200cc1198cae81b332ac6fd8c8680ff0d1c01884ef000a018c1b89067196237ec1394005875e0c8c03f800501b216441ff84b31eea04bc21381d5190e427c1d08765032e39f40ef808a89670ffc00280d90b2214d484f8cc10ec62fbc257cd5522ba3fec1c68fc687ff001406c82b78b2214d47dc40d980623f7c03f83af0646427c3b287631cfa35546ad82b701b22fd215bc0311fbe427c3b18d551ff605046608e1f1971001603f83af0646427c3b287631cfa35546ad800501b304bc80e81cd0115001603f909f0eca39f43b184af07fe10fc0028169227e0adc0f2843917e5001603f909f0eca39f425783af068e024c2828ea903ca092c00280d8856f1d2c86d83fd1aaa3fec0a083c7056d12be660807f075e32dc84f8a190eca25e45f743ff80623f7c03f83af1986330450c8f3d197237e45fa434d83be065a03fc3af198201fc25785910a6a0d341b78caa869b01fc25785350b223ee403f84af0b2214d49078cc1075e31dc0f0834d1bc20ffa257ccc100623f7c1a38cb119722cac54784b3095e142e055850a896700c47ef92b317e901fe6608031068e08cc6578b2900fe32dc51a8bf30d7a12be5ba809287ff2c942878c86869b04b46ee4233875e0c8c3d981e50a561d943b18ddf0eae376438887dd0e9600140008d970a96425c1a6834b0c2e12cc25782330bde0ffa28ac12d18ed143e51a8bee84e3197c1d0859d062e083c7ff82712095140e4a8904885cf2f9c13cd003190d09ce64690a11985067e26384bf1ad9058e2c790f480ff026c645407399aa1182018c09502c601cc10c83af00fe00ec9328503043201cc0cf8b93078e0ebc1a38279085a123c018419f82c601fc01d8273033d01fe2818163009e0d1c039827904320ebc191807f1716143c5c98595079a1d943b182e72006148c80e8b608a1f01cc10c807f1716140c0b1834704f20ebc19183cd0eca1d8c8018d550e962d846ad850f21f901fe10c8073170a01fc281c21900e62e343a7816380e608641d7809500aa14545c8859b02c62e4c29a850282c70254039821915be0d1c13c8515172233045c6805501560ebc191851917160f343b2876302c635548018d5b0a1e2d8228cc59b091e249a28ac21900e62b7c04a834704f233045c680ab0386285c11e83af0646400c73a8b611d5a46349348b8a8a1f15ac80e407f868e1af413c4073813201fc690809500fe01cc1d783cd0ec6355428a8cc11ff628dc28781410a322ca457b83a1065a3fa459545199ef6387c5f9451580fe0ebc1e687631aaa1d9473e807319823fec51b81410716025473284f30a2732ac70f8bec80e70ebc1e6876300e635547fd8a370a1b050470f8be683373cc4751407f875e0c8c0cd805500fe00e41e687630ece35543a582350d9a43f42f790a880ff33041a38093012a1434289851500fe2c8c59484c32006465c57b83e7025e145e2138e5e8a2b02541a3809319821434289807f075e2c8c50c900315ed144e03f8b248a1f2c947bd8cb68a1b0d1c049809519821af47328b248a0b400c5f9419b868e024c52c8a5d0a0a32146608c870a1a2c740cd8e7d147e400c5f3450d868e024c04a8505190a14340ef8a5f1496070c055909f0ec639d46aa8ead24f6356a286d09f19821d9464390031cfa3bfc5f34505868e024c286850f191633042828c868a1f143410c8b108a1b297452c8a5f0cf62c740558cc1190e142e118918c8a0f07ac85840578b2a08f40e180430a3e015a282d1511599140e17390348a03124c49344f383ca44fa019c42d078e123c01944c982723a92236c5351275116e3d7896e886b44f4637434f8e9a1e0c1a7846d09aa13221fdc385086a3acc87f439b99822e3215fc4231cba0f4a137c055057d086610c92b3043236d40ef8d89008a02141a3839b00c614041fd809308b609ec109827909de2624295902b095a13cc766826e8a030e6c84e82191b6a077c02283af068e0fec049827b18f62fcc7e886e109131bb4388811688b702141a3920904f10e6e10c8d89014e0e6c1fd845b0912086476684ad1b6a077c8164489868e024c5ba8afa88b7427410c8db51b1202141a38331043609e427784b506da13344e7439b868e0fec04982191b12029c84e839b04310fee3df8218822f050c1488129022d0fde24784b084df0db45f38c6f0252258a10cc3f7043209bc1a383fb0f661d946ec8c850746122483881df1d6212b46b043fba13a32bc1fbc3f7213a08640538e891e7a050402a834708b6024c770883507f513fe29586371efa1a4a1fbd09d00aa086413783af068e116c04983cd1dc2) (ReplayFast.packedGroup 6 0x14d4061920f0172009c5c38c8118e20ed401e8aaa81af04c413740c38172009c6488b871926472464040b99e8a02e40138c9114ca14fc04481808173009c05c8f45192102e60138f45192602ac7bd85ad0b2214d401380c31e8a0e8405c832d01fa035c0f583150de23cd48708a7d1a92451a06bcb87076a31c45f4909f03c20de408c8764817316b42c88535004e030c6e78f451c5e02e406b8274817302ac2d683a10a6a083c05c84950fe1030e1e28c93078a0f1c1c885910a6a299405c80c304eb09d41598c7717f204bc0ea42b3827232540ea8be884eb2e645da8b6702620752115c62f043d035e07e85910a6a373c05580430742020c1b683ff096647447ad855d063206fc43183e703121084317822d0096050422381f30eea355405140b9815616441d081eb05be141c5248f3503fe06fc25380b8818702cc8e880c30676035a100c201061e08aa137c42707d6401c2788448849318bc74841b5839e0322073c0fd00821644118818901ce135c7a440cd81fa3b341fa8a31019a032a05cc201008642dc7ed8ea3017200d20cfc1f30b15060635e819e81af0e041c68f8f0ab90346347898480e3270c0654027a13a0dbc01385350b22483c13a81eb036a13bc0028248804f00145c480d704ea06040028c7300e248b413783a11ef60cb407f8ef300aa0eec0028d55004e0342137c0d7000a09d427782498132320a068cc531f423442038c275000a31cc0d685910a6a09bc7bd84c3107603fc1598139157e2d0c05991971f1e0e3421e80d11dd601c412484db1a350ace04585350b221462137d003000a09d42c880ff000a13dc3698e7d1aaa356c0f98055077623f46748ce7084610041a740d786de06042c880d708661e449178ed701d20a6c1fa91de81af035c0028c7304de04cc615426f9ebe015406b8181010614d41d2843305e20eb418480051942320c615803d1561035e0c080d70da6001407f8d8f21aa11f206bc055086624240418535074a0bc41d685911aaa1d2c7fd8d5b028207cc91980d7107106060028beb068e00141378b89000a03fc1e382750b2214d41598f23098620ec024906b07f206046ce80d085670014170426f800a31cc1378bc1177e0edc0a5829102620154159426f800a31cc07f812d04dd0d1e002837109fe2e2429a83a5061210b41e385911b9e001463981ad068e04b407f836b0a5a3b341fa84bf098e451c33c85c31b860eec02a83fd06961d343768711022e30aa296c00509ee4574369436b8d7a0daa27fc371000a2e247af800501fe0b8627b82e10da513de86a8c8286d70d1c285836b103d0dc60028c7306e21ddc5c4800501fe09be002826f194106b62d681ac86e300142c884f717d6001427f800518e60d1c09688f112fa02ac1b844f7800a3d7c27b8b6911fa301227bc4ef000a31cc29681e109ed14b600284ff83a22f0227bc005025a13dc137c26f16f2000c79f44f7813233a2278c77500063e62273c13116d1065e0cb86fe827b052409e440b97d63d34650419f808603f426c83f51d9a102c0cf44b381663b72257c4230b7d0dde260837684eb12cc002834700aa09d42d684e709ee12bc2c884f116422fac6508039048512be1a383a11d6216b42c88535000a12bc36986c9016601241d08b2114da00e470c8ed51fba021c0ef80ef024604e487080c7059631ca013cb211856009c65044f7812a001413a84e709ee13fc2968beb14f23282296c0ab0b220f1c1d083bb0a6a00141918beb025e04640c0915d01a21b846548bf10da619e433e8d5b0bfe022c15090a48a1f28747698bda89ff0014615819d17d513de13a83a1065a139c2d6834709fe474474a850f09ed146625786d28a1f02ac0028a6d06da1004639813911dd13fe00284f71fea30aa27bc005194113c61d08eb1097e012429a83c71b9e451c33c8eeb06e2449a273c005213a2e22222c23103110db60558591074207ac52485071e6a06e40df82011fba46da13ac005068e13c427b836d09ce001413a8c83000a11146398139198e2c82222c591000a25f4222812f17d511162c8897d03d614d40599003237a12bc39f8ecb040a111425689c913aa3ce421280d084eb02142c8827489ef13c40d6800509ee320c2c880550a6a001401e84ff18e603fc09c808d1b921b4c1f3915d23a20f1c5f58243194113fe0558591000a07ac5248507037207cc1008d5b0dc21d047658a6d07ce0dea27bc47d0b22015429a800509ee31cc09c908b1ede1b4c256915d078e3ce40ef8c2b1eda328227bc5910a6a07ac27f8d5522ba3fec1c683c71e7205042568ed11ede13dc8fd44ff800a1b4c85a8c2a89e313c47c0836e89e30d1c278836d0b22427413a44f780aa00147d08a37182913c600287091711139e04c8cea8967001464f447d800a320a23dc083016600d2212c69d20e50ffe0418fdd05e10e76079894686df00145c443278076400419b425f84be36446c142b79dd6370a08cc6ed1cfa04bc08c427380721b5211ac1351d2d03c627b832701e108ce29a858f0b0108661d2858f08f906c61f58fea82db19e406840339a6a462a018c53909cd001611a8031043200141198b910f661d8c3a58d550ed61dc43b28dd91c5606c46608b8d00aa3cf483b8a371b62118c0a081f307fa1354019866d0ce62e540b68355171505b631b86930d2a)) (q (ReplayFast.packedGroup 6 0x2ff40a78f5a82ef02c402e8c2a82c7050c0a48bee81631c24058414fa38a0d8c1ab8fdc816302e4058904700ba058c0bb81c906520ed40a782330dca445c5f2414f874a14d40a74233807a0ed46d48dde839305dc0b180b90162411c0e483a50a6a053c1da86e5076a2f945f7813304e907260bb8163017202c4823805d17b60e9429a81c9029f197c0a741c9985e309409690ef211505de05c80b1208e01740bb832916e6296c1da8b61170645dc094829107aa1d943b186ed1aaa044c004903682ef017405c80b1208e2dcc52d8b8d16c2040c5c14163817202c4823816302ee067c1da86e517cd067e7e680b882ef02e405881770a7e022402e8b85078a411c216826706520e948c891c506c60fcc1f684bf0fd2170c32486790b224384104900e82ef02e4058816302ee14fc0448255170905de8238fcd16ca2ea40818b9682c7017405c80b11f9a309a058c0b9048e02c4119816302ee2e2c23283b50a7e02241e2805b0a6a29d41ea8de70eca1d8c1f38e7d1aaa439c5f685130302056c1bd84a9033e017a0bbce63106a07246fc8b6082c702e48438095048e02c40bb8b8b04660ed405c908700ba125c84f8de10eca077c73e874121ce081476584ad07ce2fb402080b302c63cc40648cb3106e01be4e5806f229108ce058824704be0b745c582331c2d0b7673183d50ec635543b28e2b238e0fac5c18001026e434c14a81f308da2e5212fc0b1048e05dc5c582330eca0f4c65542339cfa422c0998c7482ef02c41238e6302ed0606020847a82ef2e340a481c8816314fc04480b104aa321405c8247016214fc044825502ee060409a83b507aa20d428681248303091c05c80b10a7e022412a8177078a016c29a909f106a1d8c5b28d551c3e050485d81f3008211ec2c882dc82ef32141e28177026a0ed41704177876a016c5d4909f029220d43b18b650eba47541fe804108f612a41af40b1817201740588177190a14fc044818082ef02e405882470a7e022402e81810466097c09a909f047220d43b2876b0eda07cc5f38e2b0ee21c0c2368c6f065a323c18281770529097e02e89db03e608e61da909f20c61d8c00085b88467017405c853f0112091c0588181076a0f1402d8b97213e04dc3b1876d15aa35543818b65087208cc11c81b9065a14d412f819f828211fc0cf90ba84bf413c69a861e847312042418907175d08ce1da82470172427c56a8b65078a016c02e849d0ce608cc0dcc04104bd06061e2805b0a6a0e840219191238a0d8c1f484bf1c4e0d5c5fd823906821f44413849d13b6191410490e0816302c405c805d190a06e48c28180816302e412383b5016204d40c082e1990e09d684f8149024902c612380b900ba125c1da909f0eca1d8c3b68e2b0eba1c0c13a8b97175204dc0a480b11e5d09d61b188990371091e02e824704ea30b216fc6ef0a221aca123c53f011201741238255184d091e05c82470a7e02241e2805d0a6a0b7c1708c4314a20e848e2836302d63cdc5af881e85c3017405c82df0a7e02245238c25184e04e41d091c506c6207c79b42df8a7e02245bb8a0f074247141b190291e6d091e02e8c2d048e017413ad1c916e5097e254847a848f14fc044824704aa0174613425581720f1402d83a1232247141b184bf1c4e0d5c16f8238848f017429f808901720f1429a8a47185a2dcc6178c250272091c61391e92115091e21183a1232205ac1f38bdb1c6211220dcc3c500b614d41d0804323220d8c7ad8e2707be1ca469c840d04aa3b720c0c3c500b6010c1b18e071c4e12a41978363103d05ae1d083ff23890556866916081731c2405c8f7b09de009c5c38099190102e602e80270172055452d8c9101262fa441a8c9282ab009c64880270e1202e402e809302aa2e1c5f48c811c36439a0aac0c30b2205546388be91c3604a404541558a6a2e645b38291106a2ecc7668103176a0f1c194825f129a21da081c12903a902e6384805d004e02e402080b31e62324452d80270126040c5c38c931cc63202081c09303d6296c2c880270a6a0e8479482fb041e438430784970c5e040c6498c95026a0afa081cbbd176d02e63848027018602e464840c3970e078463840b980ba024c0138b871be231c2058cfbf23a9017637a805d14b6030c0d680b080bb05ac02e80c3017205545c48a69193e0fac509810317d505ae02e8c731712055472a8c9e82ab02e402e8c8281cf0f9c256842a80bb017452d80e6829f00f41da8e5923ba2982073c0c30a7e0224058c3c50a6a16446e780ab00b6010407e8e7510c606e476e8029005e02c40734103808203f4891810d23a202cc7bb8151029e091c0e7922300be09a202ec16b0a7e022406180b9210e0f1429a8591015607ac2838a491b9e08040ff81030f8a01740aa416b82d602e40c08275239200f463a8bed025a472a13acc85159a09d2159c1391d0d06060c080c284eb386c21a426f8262109c1f58cb4839340e45c5416b8a7e022406183c50a6a16440558dcf04de07ac2838a49040207fc3e2810300ba030c84380b902ab072413a405d878a14d46e7816b02aa1024271857f00ba122c0148385244a196c1bb427581561254378426f84de030c0c08b8304ea2e2a0c0c05b030109d606b8b6084df02e45c241c983d6058c0e480f88303010407e88630965030e0138c910b22) (ReplayFast.packedGroup 6 0x5de639929309ce2efa0a7c67309221ada07fc9e713c61a3c4de408d927e257420d895e80bb0fac16a4019a13a0062015c04d1dc100a61828970804f0994206805e803300640138c91029e411c5f58b8900ba2c8401c853f217e164452d8c73005603fc026812d011a1b4c6aa927d0052102a0a7c14f0032327c5c4805d164200e40138c91078a29b429f90bf0a6a07ac0bb8c8307423cd487083ff0c5e2fac097915a82ef006402e8b21029e07ac2c88b89193e00e4536853f217e067c09a812f18562fac18a80b3200646f465083bf02ee06bc11381f303fe38043708741066e3b2c25683e720c2157c09182cb01ee032a0bbc04d13260c9c0a08176833f00645c48e53193d053e2c88019193e2e24639813900ba2c8401c802719220f1429a8087009a1b4c36b86d91aaa1b346b7814f19063b540778be11856067c2058beb1a3e48ac0f9863b08da32a20cfc049074229b429f90bf07fe400c6fe855d095e32820a7c019193e37ac5c440338d121252015c3c509be39cc823829d0b1a14d46c18c891c7e13bc00c81ad039200ac10487e301322d7200cc02700ba006458f8033170e296c061806c8033017400c8adf04920ed482d805d00322b7c29f8089006601342c8904716c23d348698b8d005307cc0d3401980ba00642778c890052026458e40298066006401c80288057137c1e28e730b1a14d46c181c900420d7c6e783a5144a354c88a8649033e41ca014ce3f03e63224277904714b602646378d1f17cd00660198019208e017457b89fd0a7e022452d8b1b025a00a458e814f06a22c94877808a8053017429f8089208e2bdc52d8b1b025a16448458f6f0da612b45bc802b1649006601983c5074a14fc044805d0a6a164452d8dcf040a01b40ef8a2521c23cd432c8649159a053c25f8fdb041e391c1f680290032428c1f283531b064562102c591078a0e9429a833100da077c8708f350cb212b4267820509461cfc2c28d5503e60b4a114c14902662f7210cc11b0012028a107c3c5074a14d47c18f4f098e391a0a7ca5b0b2214d4194842d0056069c0148021098e12fc8a9814f0c9249120e4c5350b1a373c1d282f10616378c10c41a780560ca40108029085a0f1429a8dcf074a403c2c2867909c6053c32c84c70bca0dcc22c84751c4d00ae194802b004200a41e285351b9e0e942ae86590c9212ac0a7c42d0b86101c71383e507da0dca019c05d004e00cc58f83c516462b7c2c8810b163a069c592909f08460e844fe853f011214d43b287631c56053c0a58af707fe08cc72741a78742164429a82fb15ee0ed40978427213e1d9473e8a1d0116001c1a64177895a4184768410b95be02e601e91c7164500ce0198b8b0216009c649805d02ee32140d380271926322404a83a10b2214d405c8cb2834f14d41d083b50072083c0c8caab18e905de2c88cab009a0ed41e28535013201b477084ef20b6077c61682d3140e2e6c0f9814117da403c2c284e502ee36848c541778b2219d418e8227035e2b2425681a7084a157a085c033171605dc64280390eb630b429a83a105f62fb42c8804d076a29d429f808921e6427c6ef80ef0eca1d8c3b381df1cfa35543668f3521c23b3c169809d1a9e3cdc08581f3035e174c6dd819110e905de2c88033076a2e2c01c802719260f1404c806d20b6077c16981f308da403c659866d213e446c530876b035e13d43b8822706021a5a019c02703922e1c0bb8423009a0f1450b853f011214d42c88ef9170a0e841e987631aaa053c5cd90d302822d840f983ff201e3cd40f5803282ef009c5c38591171a01341e285351df22e141d08c8902ee427c3b18d5521a607cc236900f172a2fc412d41c9804e08a41238c81076a013401c8255192a090c5f483a11bbe427c87981df0eca03bc02490e11c5607246fe4255874214d417d8e8b17d108a612383c50072017429a859104aa11941d883d31bbe1d943b1876703be39f46aa86cd1d9e04e41698d4f03e606bc114900f044e02b418e831505f231bc6d58f5a84ab16441e2803900ba092404a825504be0ed484f8ddf0eca1dac3b1876703be39f43b88d550d9a3b3c1698d4f027207cc0d78229201e089c056866d06020c548618c7e84bf4afc2364255848e092404a85910a6a321c1d08255017232ea12ac3b5074214d401c820f155631da124d2bf1c7d091e01c91c681630a2c05842338aba07261f38248834f06341448226833f101c6db417799120f1429a8dcf0a7e02245e7804d213e1d8c6aa90d303e616142c384e30cf23bac7558fdb232d056621381312259053e1da8d550eba3dfc85d40b98bfe3f1424a89e2816307ac87b405d8e1205dc05c805d208e02c40a78beb024e2e220a7c14f02ee02e402e904701620564194802900322fac5c4908b0286371c36c83e71c5a39040b84159829e05dc05c805d208e02c45f58b891e1632820a7c05d0162067c641405d8e1202c464f814f00ba05dc0588159007a04d45f58427200d05660588b88829f02c464f805d02ee02c40a781591ca62e220acc439010602c405c83c500b614d409a8137144231cc7688041016606047988ed7095205641af81a708fe162a0a7c05d02ee02c45c48fcb1941017638480b1029e320c02e87c104a9017605c836300ba2fec2c8897c829f02c405c83c50a6a320c041805b0742))) (q (q (ReplayFast.packedGroup 6 0x7240c780c103de31cc0a2866f060a0e94344822909de094c144925d02a9094e00c81ef18e605143378689207a04f40af825303be0c2c5b48429052242cc29889f90f11094e1d284eb12c108a604c8b88828b0c145e2813321161b647169231028205142be41ef8d1200640f7866f093607ac0e641ef83d6094a0c7c6890182126c01581970d12072400c8cef0cde07bc6398305031d07be55182c08393065c01581ef01821a2424c81c9193e1a2400c8c73060a08a409b8709003209b45a541c98566065c01581ef18e607241858bbe8393072419081370c761f220e4c0191a2e2f1421181370c760722159c197005607bc639830501821a2424c8019045233ba136c14923523e9c5ee42298cde063a0f7c0c10d1212640cb802b003207ac0e6866f1a2e089c0f78bc4844f04d44bf41cd8d12063c4f383011b5e45ac88c8713044d065e060802b1855034e1d2803d21aa077c2af922522c900ae0158aa1005608a406086890032034c337849b0d1209b2069c3b117020f4477081490eda01343818af101a62e841828bdd02ea04a407784b716e2010486684b282ab263c0aa89c481a728b4160402b84520304344801909321a24015866f04d900ae61a88bd032e1c24069802b0575065e1d883d10ec635543b28e2b117a2f340cb90bd029242ec0f581cd133d065e5e691871741034e01581970e122f345d08149026e0acc069419787622cd45788b51060a04dc1d481ed084605240cb8172857707bc57842298576030419c82290cde0e941d8868900320f443b28e7d21aa077c1a042c983d60b22114c0c105760ce41d880c100320d1c61383d10ec61db43ae87030cde1a24859822917ee48bc17b8af4868f19bc1d280c10d1200640f5834189d62bd219cc019068200f41d88019068e0f4474387650266049c73e874121aa077c1a58c0106721e421a5d21722c63ffa1a3c03d1bd20f440ef87650e820f2432f81e1187d0d061d88c4b155a0f447708149024a00040998de9199a077c16c432d8936344a185c2290266369a160c1eb05b10aee06086890032126415d866f13ce1a14343867f0cde279c17e898d0bea01a409e85b70b4e02cc94d42bb8182006415d8019186a398c65842bb8762312c67b83d3029204d409242b38e763a9213ac4eb134909b60c789e7060236bc2b3911884a7006456782d8845b46cc658420580323232101c17f0cd5063e4f39259137903067c080c1171200640608a05031e1a245c28b93171a19bc10184ef040a0acc66089d706ca2e1a102ca11142a2b7c01d826c84072e3400c8b930cde285c1288b83074a1a24144809507a6275c3b58373046217fc3b88985138a0aec34940c1840a23f400c8689031e0e9414482050182329c65080950cde08b405585ff13da361441b8d81040508b600c830a840b320c060c20509de02646438019031e094413a910f191a19bc06042058032063c128822d04a6081463b803d19720ecc5554205807a094410292211bd1094e00c8689031e08b41d2828904a20b04592825319710b061d88019058219bc1b989d6858348846f0422d990e09d411642898c4619fc6d7890c84eb0814646422d845a321a128c6890cbe483c0f58315244e188c7aa89c0845b08b4646866f076203066378b1d00720f3c7438de90ed60b0415c80c0845b0e94344865f241e485c0f583150c4628042ec89c0831f063c128822d00322f045e282058cde0812128c22d194208b413a825118e60a2464f42058156081449c4275990608b60c78019045a09d2159d25922d63bd2156cdaf13cd09d61028b8d0156444c5c9422d831e00641288205045a31dc13a83b3190e00f41598caa84eb33f48e48d2a845b02ac8898c8d196200f48f7420581561a2492c867f1b5e45ac77a85a7040a37441164251831e1a2453382ac831f09d4190818f003209445738bbf178a2f0421183c1009a14c40fc85ba84a309d447e825086332e6c8a190b284eb320c0c7c25109de006413a832106320ecc04c8adf171a2e2c50a8a11007642f4847818f14c10c6604c8b9284eb006488783d10ec6355419642518d120ab41288c7304ea2c846508b89193e00ec09c863b22d909d66738ba519d218ec211831904e90c2e6538b2104a708ec04a42518d1200641568251012a0f543b287631cfa094c5c982ff971a3ecc5c54253a1aa0d4411d922084a3443c1e887651c5631bc6438c8509922e12101c25304a2080c11642ad855a0bfc18a80191b5e0c2a196cc8d1c162c7217fc31503d60ab400c82fe855b006415682b1874207ac18a84eb13821eb491342ad803207ac18a855f23be19fc6ba89c085570aac4b58997055a266a155c2ab057a0ac44d442ab92e60aac4b6432993421a3c4ce432785720ac44d84319807200f459b430f839626d217fcd9f05fe36ca185c49501fd03464c180d112ed0bee342867f04a2169c30542f980724312170c43707f50b6616c8a5280af0d9c02b42dd8596478211bc3af1c5d020e0418236853b0cec51e428b98d210420bdc36302f5038e0718166851307846b8427582723cb212fc5a90b6e199212dcbb70132338212ac13d188a050c604420f93c6083c4f2424987fa38ea123c2830d6508ce4f389e50d1a26f2107c68b13cd081649b89350d22245a0e4c03d1e59069e49e88fb08d624820cfc5f92425) (ReplayFast.packedGroup 6 0x1dd427642b18db235bc91540d39cfa1d04069416587ce05920b9c3d31dc21d940068ff2828f00ec7d24053877e108c88180530eea14946df40538292108c88181370eea1dfc6aa875d1b7e1c0c7d08147014211c4294817300a619c41758302855b34e402f80f680fb029407e807c842f04d41d887c71d0e0afc2a2821683070f4c3b28e7d0a56085c75441459e42016c1b18043210e05141c0818306b10a562fb835c851b0e442518e0684670ec411942898c7e0afa143c8bd0f1509d60028c9a84db00145c3425f80023d320b2ced11dae03e40b24255876e3142129c3eb1e563b22128c3c5249508ce7868ee080b301541db8ec901223d9402c4229800a2e8a113c005190108761f083e30245085e00390bc841f28d45f4418392ca060a106ccbf1c4105f67c2817c83df3d4c1eb41cd870246420e4c1392222093a0d0c5ab0b79065e27c8f72831f108c31f8446830f0d9c0c38edb031e364c1d58fe3070213f487f418f808646441a183811dc6381a0c3c05b06ce1444284835b21fd060e6c9910c82ff03f4784416f86c2137c1e289e11e2d055624b8926828b43fc843829d232103fe0028c9481a3009419740c18742471414e8f1e816330d46588135172501e62aa833b073100ce0158689003202c401980d1098607bc24d89e70cde01e4113855e80f33d7c261853f01120e8434488e7018203fc493821d042e2a6c4cf8f6900f2178451c40c18d12239c2618f7b09de14fc04483a10be6175c8bc8dd71ed2077c0f681c901822e84578830507390346019868900320344337849b02a9034601980b10d1200640688daf093605140b789e30bfe02520b7c6590d1218220a2c9270c5e14fc0448689028a03fc10b899f1b4a26bc63e8cb1057a0afa0a2c25f11ce18bc2f987ad0bae36cc0d085c3135e0a344de8621129e26d41528c3f02de335a068c019005600cc344849b0d1205540a2866d041e0a1c1068196806700ac344801901a219bc0bf81ef13ce3d7c019417f81a219bc0bf41558d12279c92c8daf02a905fe344801902fe061c6d789390306254c019865908ae18244ef841b13d9061e00c817f00560e84344818f039a061c33f862507ea11820e6d1a3199e3f120c7c019006605fa0c3c939030e27020bfc689039a0ab410641458d1205fa068c02b00320344277818f03be0512113c927042e08ca068c02b07421a2400c80d1044e249c10682171b5e155c7e280fe844f03440ef802b1e8202c41d8801900662e4c1e887651cfa38640668b2a841b1a24493821702ff08cc0aac2fb223103460158f4101620e84344801909d6063c10682290cb2089c3048ebb02fe1a24275818702aa034463e832705720af416e89aa844f3d041134229803200ac0588f410d121254113c079133d083603c899f1202061c4d141ef8c4636bc41d4145800a3d040a281c99ef60be4595418f8056063c0e48032831f00ac00c80b1031e07267af8094831f00147a08689031e3c8c26185390abe3c9419e80c3133d063e0028f4119b62f546868d2f0c763d1421181391e5a00e45ab40b18d1200640f580b1031e19bc24d81cc831f02c401583a10d1200640f584eb031e126c0f7418f800a02c401583a10d1200640f584eb093222f40c78f230a4642f468483611391063e49381eb133e1a240c78313041a269c0cb820f058e0c3a0cbc9151b66131c2af418f93ce1a244de823301fe1a3432d860b051a253c61a8cb102df05bc15f41558d120ca413a40b182aa0064128802b07421a240f584eb092a07ac26180b10abd0556015801904a20e8434481eb09d60ac424a80b1862a1a2405880fe828b30c45dd40c1812630c463540b19aca0654058402b831e2a840c7802b0182051462a8bc1032e31dc18281c902aa33a20e4c02b028a2f0467480c118aa065c63b813321161b4c6a886db0e2a30540e481e110a5072e1e08fd08393050c62a41978056051456282c1031d05160c7802b01821a2400c819703920cb463b8305028a072c113813301661e447108141095a0ecc63b830507aa1db4381817501de41fc5758041219a3b72113c02b0392063c0cb868901820cb463b830507aa1db4381925d02e5072e63b8bd302ab00f40998155010d05161828ba907aa1db438181448393065c0c7802b018200645be8c67188a00f41d98a630f21065e0c7802b018200640cb81c918ee072c113813302522db2113cc77060a405c5b6814311d60f520e5c30517520f543b6870304aa48c20e4c0190056063c060819703d607240e583b307aa0b243b18b6d1aaa050c8c741ef83d6197c91283a50d121164107912f0465072e0f58ad905b1072655282d8832f2df46338c4517b60ecc01e82c90a2a3a1a0c7d09d01821a2424c802b032e063c68882271781063e0cb80c10d121264015818f18ee0c144de81c917922ea409b83d50eca38ac1f582948393249c10b81e1133d063e00c802b01821a2424c8197031e07ac0e681c912fe2f2433686890932267c45e83b307aa249c3b181ef041a269c2b681cb0e4e26d422182c713c9072601580c10d1212640cb81c9007a472c09a8caa83df1a244de823301fe05bc6eb894e83932ea41138cf2832f0304015801916fa319c62a8c5f23ce31120c7ccfd17a6398c695402b83922a8401541558db238b40a2d25d246100ae00c802b032e)) (q (ReplayFast.packedGroup 6 0xe8419d910a816b30c405a40dda4d6318a05ac347007207ac1d083b5079e1d8c6aa80b5015a125c0aa859d06ba43c40c8892d009202cc5f8891312520c3416782ed0366031c06e918a832334b48d48c64816b07ac18a80b5021f1a1c878865505ad02d618a814d06b500ce01980b518f600e41da8aaa816b2f641ab8e0c806702d40c880e9076a043c0ef83b500723a1c1d0803307ea194c2ce8c5a81d30fd4074403383be0e841fa8ecd044a131c25f802306da36542ac8033064e36941554191816a0ed401c8190816b0d1c1b5834d07ea0e847668225098e12fc01180b5060a0db43248d950ab2156c7ed803304ae4034155436d88c2358c0cf8e4686d70d1c1fa83a11f210d1e3a4834686a7168424d892683770dac74e8315076a0fd478d85a107a21d8c6aa8039009a434c1a981bb22350dae6948fed18410d7e5b78bd117360d5e6aa876324c10cee1d0845f08ba0e3466a833b06ad0d760af84991d0e23e409e8c1e86b70ed424a8353809a43ec879434d87aa1d8c6aa8b8d069704f450343479c1a2f3213cc12b084e078c13c41f583ea0f52083c13702622f6a033c067020e0a4a125c12f084e092a16dc439078e0c1a058c1370162014a123cd55048d0a4e0028b1e850b0014572411983f215d2083c0670232041a11ac23507a9092e29881e105220de43d24119835a046412581a3076a096414280190526096414281ef878a011c1d18e891e0e0c1c04b83f9072e10e410d82091b9e161427181ee850b0ed414282db03462cd216dc25916320d2c1e6424b8232092c16d8adf16520ed40f287c716190b6e08c824b15be0ed459482db20060c6e86c8af685b72ca40c18b248497006459541198232068c08c83b30942092c12c829385260ba41e887651c56376416d42e9961e20d457c42db80ee0b6a149cb17106a2c1a125c1190942092c1e183a3068d092e1258259076610fc1e887650ec638ac14982e517c62c3c16dc4ed17b50a4e90f843f0896031431f8f71161e3b8463b428798ee2d4c1498b02849710fc12c804707463a2424b8097023e086c21082871651091e0a4824b0625046656f8247023210e47688141233d04661d982db07a2001c3b2811915ed0b6e1e887651cfa287457b4247876641a43b182bf164905360f586550b3a091c16d40d981b20532165c3d30ec60afe6aa81f9229e3f0a125cdc12175089602491971f0e40340674067a4d6019a105c0c91f0e3bf418d41ed83da0e8c04083c3006224ac1fc83f11ed63f6c2b285610b3a3c920fac79f0a9105f64f58224821b0fc475540f584b22e1a058c637057d019e083824b00ce2e4c1a88b93007201341da81ad19862a3c84f8ddf21e61d943b1804903be03bc73e8d55147e3b3c04e8bf5027205040868c7d23163b441658fdd23d900ce63f803318ed019e02683b500ce006405880f500da077c0be8597213e1d943b187671cfa35543668ecf1c02383c09c81f3035e4aa463d417d809a0ed421f909f21e61d943b180ef1cfa355451f8ecf013a04e40a0850518f6125418a818c823b05f408e40f586a202c600c8067049603d45c881ad016206b404a826d023b0f141b08357023902c600c8005009a0ed44ee83cf170e285c5c681f30eca1d8c1e28e2b1aaa02745cd804902822d848c58ed101660e141cb843d03ea165c2c385850cea139427180f7016107d60248b8d09de10fc24a8b9517e218dc2ff8e2513d20f9c54c866681eb00641258b9100ce092c0d680f5012a09b40bec595078e0d8478b84df06ae10242038f850b02360c33c8d371d66147207ac04d076a05a44ee83cf03e61d943b18e2b1aaa02740a0817d172a28545088637058e400c5b0842709da0ed402683cf0ec6355404e82e903ea3b1c00390df01ea082a0e4c263054105f62cb845a823b16541b087cb02f904260f381c881633bac0644067849610fc056834d06a6019c5c0909f0eca39f40588ece80cf01341da843f00322dfc01c909f21e6377c3b287630ece012407781df1cfa35543668ecf0a1e380404e8067021202cc0f98141035e031c4f9811c86a70d4c875801917210d4e8758b92869b092c1a68351876a1bf21a6cb732082013481f8ee102822d8470f8b8c84f309e41ec424b874640ec023824b069a20d41a78d4d18d90d36125909f0eca38ac276904103463092125c24b069a0d3c84e8c6c869f0064619434d869a4274661434d8032013481f8ee108250d2e1c1876484970ed4125434788720c1a125c24b08e5041e58e926b020d0ce65488c6e820f041c58e4313884636fa13cc2910dd5041e189827906720cf4083846508f240fa1a1c387068334d42c0433d867a2f9a13cc3410672119413c83b506522f9c1968c6e86730ce41a0cc8d0032322a19cc339190e01347708c26867b41046134339876a0ca41258c6e865b078c149432981523512189cb85163a49ac1028c4700d908e60fc8238861f0f0c1b291210617016c0dc42fb83ca0bea0e6c36300b6381c7f183dd03990c16329849306070fd422e42fb9a960df40e442198852052c10c42f995ae41a217bc00519bd06c61da81b1079d0bae0028c9285bb3ddc89d80c882ff01040bf42d9a51244d2126c24d0f460df489542c9800a338a163c5ff0d320f52160c3eb0a2d0af619183bb220d0aee19083eb06fd0ace19184270e4e) (ReplayFast.packedGroup 6 0x3fb404d8019076a416c71c814105a613bc198837300da38845fa406d80da077c277801900760c848eb906902321d943b184d309261cc427a8daf22e62764234856d246d044604c81110135046603681df074a00ec8eb9069095a1d94944818b20c10446277801906620dcc65c806d03be13bc01d91d720d212b43b284d319a639f439881af09ea422c32f917318ee264448e82b9044626ea081c63922a9037e010800f002a026c00c83b520b6037c70580f1807605f206fc3b501360e94216848f2512413200ac01524d62e4406ec0191725005600790a100760ed486783cf002a28540fb40d58a4a0ecc834876b0f524a143b18d550076433c02684d3211a005483b8e3901aa09dc0fe81fb1ab9019e295827880c3137c030847a804303740108067001e00ec07880de81f70ed401d8e1f02821b7c71c80ef0dc240440e340f1803240ec6f28caf00760cdc1da80052156324c9458e1081bf1d6c6164067801e008400c809b00ce037677c800e80cf008400c800f0076289c5118bcb076a433c0fb83d4806714c42138131052230f47994021801e49ac77c8cb0802f0e9c04083090a760f14701848f1bda03ec1a4840704d500461cf873d1e2e0d8400b80210bf20cfc541816e801f00cc58e8033052600cc03381ad00222c8c007811d01b9028e05183d481bb0064023827b1b1a3fbc22a80dd162e31ec583810316a503766c48db50412086c023827b1b1a2c3422a8ecd07ea3fbc1e28019076a0f543b287630eda37643ae8703093e161c2c2866d09c6132c2f380cb01de2bdc0a19255072a05c2007c011008e019c0198b2304f636347f78db51d9a115484e81df095a037406f8b5918f62d4c58381f9001d037e22a8257166a2d540818b0881bb2c6454e8b168147050c5358764802300cc03380111646028c56f8019076a083406e83b50635037658386e5162d028e5918adf1b1e0ed400c831b165100460d6803300ce004459140738a620462027c14b08520ed41e9878b22ce1d8a009c1f90a4a0ed483490770eca1d8c00587111aaa3dc40ee8111014100461da80110026083403980dd009e028c57b812d024e055458740dd876a2d6458b8b0720d2049c84140a3a13e049409e8b2480e7004c1068add15e22b6c00fc143233d004e0088d8f0d7a004c03980a3062a07ac32f801f05ad028e35e8d8f076a0f343b18b1b15ee43b4592407396b22c1c5a9814b233d004e35e8ecd07ea27dc5778073098e12fc1128e470e523e32008c3b51d9a12b474e83f5073e004c008820d06350046578852503ea18bc8df86d10021004e1da8ecd095a3a746c786bd063600461da89f513e22bb456d8af115d6052c214852507a61e2c3b2876b0ec6004c0068011064a376437686c11aaa1d74051811b1de211c423781fd03f618642b7840301e100ce033803301ba006406f81bb0592011417b827b1d3e024c002816119920ed402680e9180506ee0d6825d05d5037e033803301ba037c0dd8c848393137c2ca83a7078a02046c480451b6a09ec10982091c8a09fc2c183970a7a0fbc6678f970d361a7462640df835a0a540e48019008e09ec63d8d8d078a07bc06f8c3317e607b465b4295835a0a8414a42a7854e18a475e42a19d9a36d425681df076a409214ac259034607bc6168bed0ae60ed40c8c04d01d304a40a1903714d61b8206ec03300ce03740c880e9052a00140238d4d19310a560028c9b04af3b346da84ad03be2a7206ec03300ce03740c841cb82863ea47e84191832206ee1d38045207609ec0b0833c821b0114054808e81bb06b406e810d03760134023827b1a9a3fbc0e541ed82523f3a0e5cee1196d06ee0238e9f1a9a30ca086c10d009a06ec7708caa8377068c6578a7503d9043602383a32076353463040dd81ba04340dd8ecd1b6a12b40ef8a9d009a3b8465c41bb808e3a7c7668db5095a077c54e8c34821b03741da825907961d8c6aa8c2d235232aa06ec04707860e4c12c80dd196241a43b18d550766072c71c8df917d900ce01981bb021a00641a88c8a821b00cc03381bb021a0d4401c875b069d043612b810d0d7a00646c78cb71fda2fca086c257007214ac086425786a2072600c8cae8377019c5c28b8b03760ed41e787631aaa38e40a08e21076a2dcc7e88b6083772e2c35e8d8f076a0f3c3b18d55171a2e6c5b04033806649ac646418b809a0ecc01c906921be44a43b180ef044635547d6818a83672b34298929c832349ac67b4073873e07ac32f8072830b167c24683110309043675481e517bd03a6002926b1a1100ce033803301d2043493580390d7a05f63ad8c34821b49ac65840e9809a0ed41a3926b079e1d8c6aa809d028212dc35e8fd1170102d60a99232809f3b341fa810d085a0e7c1e180e9098e12fc133831f0b860084324836c806700cc002926b193500ce03381ad00660d4405a804d02fa49ac1e987631aaa281c5cd804e82fb325c5e940b586a20d1a03cc5f9052900ce0198191015a01e405a81b31d3a0ed41e887651cfa38640ef839f0ede0fd41a98657062e0b5c230843105420bcc0be41b38ede0d7a0c8c079016a064401c83b51bbe077c6c781ba8323363c1af40b5a4d634c203cc0b500f2055632f81eb04e2126c0aa40798cbe07ac18a82d70cbe363c00fc3a11bf60fd47668d63073201e400f81c882ab)))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c5818b070466072458240b582be0e9c0408b0d0252050c1538e4c8013007c00c81ad001e0054015803301460e9c040842d0612148c0048b0f15f231ec1da814307aa04fc3b283e71bb237fa004c081074e0c242918019000a002457e8b0701ae0ed40f18b0b02060f2a004c081074e0c242918019000a2c3409480b5167e0ed40f18291001102d609480b48013050c25c86e1206e002c004870103b5035e21683c704ce123413587330b2e19cc204840702ba193c08f40b580320cc46c48db50392086c1b9897c803f003c00a802b0066028c00280b5003e024c57e8b4102262cba05ac321016a2be459a8c7708521e2c0228d4d18f502d657b81191632035c58a401f835a0054015803301462bdc05a8b0f003e2cd205ac3c3085a099c05a80fb023336d40ef8b2b07660f34244876481f72c640098b16816b0e9c040842d01f60bc2051c0b5003200ac00a800f017600640748adb15ba2bbc09480a2816b003c00a802b016a2c3c57c8ae1166a045e873814323261b4a05ac0b515b62b74578811382520a440a18112816b046405a908b0da6354436d871515ee078408b411994ee2c62036cae521422cfa019c01500662c8a030c149233d00ce030803300560054007806d025a04f40aa9027076a04dc1908119213e0504202876482ab00640a9d01b16a504f600c8b17248e2c52096c00f006603ae70f80b1828240e2036c0610056005403680eb025a0ed409e8b59166a282c50480b116a904f61e68763027a091c63b413d848e1d1c5a9412d835a003c015803300c210e470f8fbb02b60a6c70f80b3008a0cc42d78d7b041504661e687650eda1d04381817101de071c1f383350002204a075d09d00c101b658c8b0f213a1d1c58b4061802a003c0308ae900da006408c406d95d22cc40108b5080c300ac00a800f00c2006403680bb81362b82036c0bb003204dc074806d15dd03a600c809a8177006409640618056005400780bb161e2b8495880608177003c00a80bb026e03a409e8af081d302ec09b8e5281772b7401e80ea806700ac00a803316022cc41488b1301760ed40a1811316a200645a781e301d2002c00482ae822714c40fc918f0dc21bb43888c3d022500ce00a802b0176003c0198019018a054c036c63f076a01b20a9c02b002a0ba2019c00f002a00ac05d8033161204f60fc909f0ec63554869800106e900ce007801500560c8441a8b19161e2f6c1da842703f214c47808032825b026c56e411b95d204668508b4e817702ec5988b1302522c0205dc10705ca2c3a036c3eb1f3d01867468b511cc62c62015c015001e018403680bb02c242bc219890900560ed456f803d0866242459684ef074a0cc47ca83730c12046488e402b866202640158154823302cc94c8118817701843df80ba81af0a4406b40bb80da005400780bb15f231dc0db83b10852006459a85310ec21ba40fc8f78817701b400a800f01762b6c5758291076210a40a580d715e2006457781e30a561d843798717220a046a06bc429076214c40fc87610dd21bcc10c40bb80ca02d45948b2515ee00641d8842902fa2caa05ac12d15ed00ae2cd802a80db0184216848f01ae01b40a980b504fa02dc05d8d35209e121c242838f22f9035e00a8b1a80db018400a800f035a035c29f813d00da0e9c74f8e03002e077c6f6803707ce18bc595844d066904f600780d700ca018400a828500ca078c56d8291027a14ac0aa8d8b122235ca09ec3c315b60a44247842d027a05bc57887ab0b2a25344da416f878614ac0f18adb052207e494681d915e61c3c18e90590b3e1e744a68f67136104f656d8291085a04f457887ab0b2a47da09ec1e315b60a449468af320b2167c8fb40d780c21efc00a800f01ae026c57740d780322b7c53b8b2a80c3005458d816f027a005400780d703aa2c8c594863f0662043481d80b303be0e041c283871f1e3eec76b80b71a6a0a6c2db8f8b164a06ac022833116560184855837313a106ae6a38fb30f3901862ca81ab0b02066403041d596462bdc08681df02620ed40ea828681af400c00a813d001e2c8c06b83b5065a2bda06bc0d7160d05be09e8015001e062c0db816f2006026c57583b5084606ee8d78aee836f4404570416f801e005409e816f03172ba40328b4e82df026c0b7413d9f0204f20bec29103c214c4168416f81ae2b6a09ec00f002a04f400c900302de2ba4578802d805a2baa015c02b15e505be00c83b502de05f45a88139166905f601e8ddf211e481c22080d482df422c7468e7d23d62d5209ec015001e2bdc00c816f02fa2bc401e813c82fb3a341608ae882df414c097813115c1055604c8aec827b0dd45a8411f85de1ad208cc2030ee503ee1958db481e301143cd808f070a047a075c13906e9037e855855081ab0c847ac906880770c8483485250ec62e349028b60804307842974015801e28cc01d801500421efc0db903f027a30ba036c3a720dd00ee0108015154206b40078021002a01b406a81e90f7e03c41d3808109820f1c216803b096203ec246826721be0fbc0778f5122e2032a06ac0151b6a0082036c7bf007603543ad8c32802f0e9c6f68e03091e10b404083c71c260d2400b80ea802b008400780df002a026c1da806d20b638e40a081191c420d2a08cc01924d643ac633411185720b1a036c0990222) (ReplayFast.packedGroup 6 0x18600580191722002c2d68061023a09b2030cb83001200c40308b8b00160064136805b06c6389c02183c51c0e12a42718a4307120cbc0728a2b0b5a18fc03b836300b601e465e90f9216e1f140808eda80ef199c24e89cc80c300240558f4300121e9c018800b003200145d98bb9058a2e62028c597063a19cc24885028063002c00c80090056421c009402b801200142da8b86801700ac13a8005006200ac004870900160ecc0618b8711ea0f32005c00b1d9a131c0048a3507ea00ac29f80891ef60e7c32f81eb234a0c0c23082711ffe03e4307842f085a33546fa8abd081e126c55c8263157617fc0558167034d00c60158c990056002c004839f20e200c2015c0091f9a002a009c39f238a15041468a428017004c00582ea801b029c6ac400b8016004c13a400b80c200ac005801320d200147a080c311ea2e1a005c00500c200ac03b9069054605a43b18d550eca1c4473e83b30a6207e415f918f013e002c000800d00a2077450e80d880ef3d040098b8680c300ac0098093076602ec009800500121c245c3402b802609d400280131932004c015809300121e9c0098031800a075c5c3402b8056004c00480051a1e0ed40188bbb014e35fc0ef81e908ee3342018c005002600c410b8d0a8063004c09a83b5000a0f4441a81251bf23042015c0130056001400480a71afe07a464c83b307a21d946ec8e2b000a01dc638402b80260ecc0028b870a861f1a009c015002630b4009802b196201846554013805600540098031017e30d400480c11e3e0f9c0e98cb8818304d402d83631a66074c1f39191070209241ac40bf80560ed400a80bf059630ba05fc239006102ee1e690630ec600045454031801200ac1da80bb002a004c034836300b601e40188bd317022f6478f83a107ce37cc25f8eeb07a62b542528b71026e0a5c5d040318056002405d8015076a00c41658b7c806300ac00480bb002a004c01880c100120d8c78f8f7b00b6125c1f89069106a1d8c1238b6d0302272410382211a723822018cbd1048e48fa015c02b196200ac00a8c35002a004c01580bf00120d8c02d83c306b2101c0348079026a03141d08f19103e00c2062c015002600ac66140bf8786002405d806906c6016c03c83b517022f640bd816b213e2b545b8402b87860ecc0048e0709aa0f443b587a90a623f9a00acf450011004e0098009017600540158d2b179a318c1e98ee10eca000436a402b83ae005400480bb00262f240308b7a802b004c1da802b017e00541da8235017f002405d8bd31702108c0b9402b83ae00aa05dc363014e350414e8a928057004c01580bf0a7e002405d81df018a38f205fc009028a029c5b9402b80260ed41e6876b0f521d946ec8e2b0ec6002401580bb03be02fc062c0a71afd02fe1238b8c8177002402d836300862a742568df307020e2470380d106b100ae29f800900b60d8c0a281c3014e382401581df016212b462782cd172a070495681f324da135407040b180b60d8c656402b8012051405381c30a7e0d8c6828a9d172a12b42cf81870a41004e0158cb1005630d411a801280db0c2c70340138056002400980091702016c1e18e070952002441a818116e100ae1d9852500120f0c70384d520d23b7c3b540158306319a009c36300b60f0c70380811a822a4c69d8e091fe202fa007c5e30cd10026007800900261f540154013802a2c8c03683b5002a004c05883cd0ec62c342958313164902c6009801508ca2c3441a801501620e2a036c01500da004c58b8b4f02a600540368013169e03ac06240b980461ca4713825106e502d60fc8525064241a43c590770eca1d8c210800b0e2235540ee918f051e0504090406da13a00aa019cb6104de2e2a016c0052122324a015c01300120054007802b005a42bc0198add15d6052400c919f15e100ce32f81eb00321cc43b283d320d22d52016c00f002a042a015c01300120054007802b215e00640168add15e20f543b18d55231e05040a18e2115b500b632f81eb0e62385a015c0150026003c015811b01362b7407690391bf22b6a015c019005610e476881412072467c5a8402b803200ac5898ae91602045c5a8402b95ee109c730812b08a62b72010c1eb021e19542ce82df19b1004e0048329001200540078013005642bc0f580210cbe0ed41e687650e622b7a010c0b915d22bc4801802c8027003c00a80090042004c015c019215d004e015809b15ee2bc40098aee8057197c8a881eb076a2bdc1e687650ec61d043988d550792097c5754021802a003c01080190316006404d8adb084e0ed40dd4021802a003c57b802115d20ed4578842701a900865958e8d025e2c8a004c033004205840044021800a00540078021003201b40108019001200cc00a800f017600640748aef03c614ac1da802b15da028e8118d7280570f142ca84df245e0d0c00f4021800a00ac00a800f0042024c90e8ae5222e2cba010c02b002a028c5868021166a018463b4021801e005401580a3161a0084578806115d50086099908b1cfa1d9401083d316a9028e0048033002a003c0518e2102820ed404d8af120b6463a051c3c3074a007e219830680130014019802b002a003c0d680a3003e006400480b5161e2cbc63b8c7b0466072459940b58032001419080b501262bf459f9219246a2cf205ac019016a)) (q (ReplayFast.packedGroup 6 0x240558005010a0da48a282d9123a096c2ff8ce4802b0024055831d231900360068015001200cc0154015876a00240158709002a006c01d83cb05fe1d8a00ac009002a38cc004802b0e1200645c9801b001200ac3848321015614fc0448a17171a0f4c2988763240a03545b08eb906a90056004802b0e120e6c5c3400d80120034015801500671c245b940158012016c1e1819f01820ed400a801b001200ac3848032802b01e4004400d876a00ac00480930e120034533801b002a00ca01dc0dd0055006e003800900561c245c2400d801200ac00380ab06d200348a8801a801b00ac004870900760ed401980090156003201dc0090056001c3848228805700ec04d802b00c231ec004846701390186030808f026e00ec1f5802b01da40e42528412811f00ac004809d014e362465740618076026c05a8061011d02d60158c3300120274051c03f21a102760158b9080c30ed401d843f005631ec003800904de424401b8c3317e603f48e880b305ba3b5c030408f805632bc015800918663a3c5c8403b8056001c645402b8056026c01d404f8cea1f1201dc02b076a001c1ea90d90eca25e45f3402b801200ec053808f007e0454015804f013a028c04981490012029c81c8d8901d1028e00480a7007e04547478005248e324a04ec009014e00fc08a80fe80c33ff4091404f8012029c01f8115000e089a01dc04f017e023c015806102d20c8404e878b1dc21084000803a813b00241369087172500ee00491f102ca00ea027c02b00c2023c5c6809d0012024c8438b81009e02d45ed409d80562e340478009038600240bf8cc1170d0186047802b000e2ea4003809d16ee00240308149210e467c5d6409d800e00240e18cc102fe2e8a047c02b0176027404a8009014e038404780d70012029c05180f101b2041c14440d9846630b2047c009014e023c6a28c76811f00240538d89011e32aa06bc095096a002401f90d1014e001c266810d01aa15cc07e81bf0422062410a84b3137e0a644c082a9136d035600384510011027605d86dd076a027483c833307d62e2a04ec0bb0dba0ed404e8009015600241e587650ed61d043608333012a0f9c54f80fd035e1ec427d85ff172902fe0158b8c817700ac05f80a30176125c00480a7076a001c2668925190a0a2c64383d10eca38ac88180e48177028c1da8009007e43441e5876501aa035c2b940a38b6a0022015c0090176029c01f80a3022a00ac06c809301d2002405380e1001218fc09b91ab03be0932074c009014e00fc08a82ea81b302ec06c8009007e4344162857281b3002405d803f014e028c08a802b05d5028e06c80a30175037e0f48572811f0024053803f011e18fc0ef809501be1e843a182e281470024053803f011e077c1da80950a56028a06cc0bb0056035406c80e58012029c070cd450ae5036670b80d785463764003833881ab001c64240c581fa45a422240bb817e02ec01580c5171600241368b7301da0c3c5b040c5817e00ac36e81b1171502ee05d802b01ae00240e180ab01aa031206bc0bb001202ac00386dd099a24641b4805b0786067c06080bb0056031206ac007001203040e791b48037001c004804101fa030400d81b481a316942d884d1153503161da80339706400c01940bb805602ec0038009143603063e08041001502ee0038ba7000e0b145cb402b801216d4004802b017602fc1369087018902765b983b5018101a60038c26805700240158069007e09ea034cb9300120ed401580bb00d202740e1826d00b60f0c1b283ab033e44841fe84070812135427084dd0c9a0614020830f1e1203bc5b9852520d21dac3b3876d172a2d843d4875f0e06050c2b8841d0d1e05d204ec3b5017602fc36e8a6120d200043b1809d16e500ae00485b500120ed4015805b017602fc5b980c506ca070c020830f00f603bc1e7876d17062d843818129210903165b983b50dba03061e78a610ec6000404ecd55013a40dc25e40bf800e2e1205dc009002a01e602d83c3033e142a030c007045100560048e8f000a287c285400d801203f4003848f0a1646341b485f90f622522005c0ab062a29f407e815700f245a2003c0bb00c2002400a836300160f1470384e30032421c0218245070a00340038135076a427c56a812502823b445f9406180160184003834e8177001c0058019001200548438013195d01860048f45002b0014005800700323262003c0150012002c030800680ef165c18a821f029e02fc32884e880c3421c04a4031828649fa00ac00d076a0024005800700b60f147038f45095200540f28e5b21b206045ed4015800e002400583c51c0e12a402d801909de004c00683b5001243640c08bec800f0034002800b0032150c00a83b5213e377c6ee8765000e37647f984431b2d00560068005076a002484f82eb0eca1f74107400d80160064018800900c2003403b8bcb0176016c1e28e07002a2dfc41a81b916dd005600a80ba817f0c54248819280ef0024030800d006201dc00580bb00b60f147038b8b09520024030800d008611ec5b9883516c102ee0048061001a09b203bc00901563d0c05d800900c2003411b807707961d8c5c6852b233a03d205dc07700c2002400683b507961d94295900301ea2d84191901c80f3008c0cd4077801201840068031171501860308ca30011) (ReplayFast.packedGroup 6 0x240878015000e01cc0538d45023604dc38483eb0782041c03f85250272305c15984210efa1de40628fbb0e2a1d0c8d5828f066a077c82b410f820a00aa071c0bd000e00140048709014e35146c4811b0056005409b810721561b8a05ec007006e328c0044091827e041a002c0e3021e05a40028085001a02f41908091028a040c938810a828b05a4042800d0642024429280330b961cfc777800682730f04292863f0575043e00280a3023605a4042800d017a024408383eb0642149431f83bd006502f605e803681230244071cf81000902460838169000a021400680e307820c8429280911dde1cfc393842720060312048c091000d038e07183290009038e08d8169000a021400683c104b2039c801832d01ad02f612c800582d20012048c09102d20014042800d07d600fc86887090236400c08383210782149431f8b63084e0312048c03702d21e9c002408786460952039c0a7037901961db809080430c843ac401d83f237ba002c0050029002e05e80e3031100160028009005615a400580070072007408d83150042041c0f585311c161b843738e7d0e821ea450e8eef018a00dc80180490066043c62b807f12b60534039802c804300e45c7401d807204e47a58086801700ac0d6801d078215a402080fd0156051418a800b0de229f401984950282108c01081070a4a019401b8f2100fe0c8c7ae9008828b03f4020802b078215a408d813903f214c412580c523a2400c25983e7006606547978423102e3f62002c00502aa10fc0a9800c800b05540028095047600da002c0150ad202540038145003a010407e80050a1608c426c87b10066062401689690cba17fc337892311d224f420b91a3123d05560aa8e9d002a0e7c1fa91cd02af363c01980c503a201fa0aac43f001a055400a80391b1e0fd41cf91cd009200cc062814b035203bc06480cb0e520a0c4a58493063200b20aacecd095a0254003801d002a3f34518850b00fe06bc0cb803282a713bc0a7c099006d05160558014820b00340048aa10b6a0f04022827b0236058406280070322041a06dc0db020904fe1dc8094800300040bb413d8002480a099c001250104b600089fe824b00046914121800228ea08fc001157d046e0008c72823300045e1411780022b0a08ac0011581044e0008ae6822300045b4410d80022b4a085c0011691041e0008ca48207000468e41018002316207fc001177d03ee0008d1481eb000468c40eb80022d12074c001166d039e0008cec81cb000466e40e18002339a06ec00119d103660008c4081af000460240d580023062069c001183503160008bea8187000460a40bf8002304a05dc00115fd02d60008c0e813b00045a3409380022b1a047c0011a0502260008b3a80ff0004648407980022ec2038c0011a0101be0008ab280d30004683406180022d0a01ec001169900ee0008a02806f0004641403380023282016c001195100ae0008c9e803f0004653401d800229b200dc001144100360008c9f000200346154015800230aa006c7bf001300045c4400780022c82002c2311d5d00060038005007a0ed40069063000200ac00c8cb1000a0004003800d076a00f401580191bc247c45308e8703be0f9c2568133085631f2002c00900561c2406e800180120034002801500020ed4003803d20c6324c02d8169005647c404c8e8d14c20f9c2778133024e12b40208c7517da11ec66c80b3003a32cc24e80c9050601ba000c015000e00240158709076a2e2c1e687631aaa42440008e04802b001c00a803d001a05a41da802d00660f446f48e870eca077c09981270e82007c24d801a803f049c09983c303be00ac1d282f90cbe007c5f240338056167432983d101a61d92016c007002a00f4004802b0e1200141da8de123e229840ef80e70185006e01583a505f23b0432f843317c90056004802b0e1200341ea87631aaa463c0a0814306a9001e0158019000e323400d800d000e0f5401687631aaa0052016c239190900560068007231e05040a18e2117cd0036016800d11fa0054006802d007a0ed46f4908f07ce00cc8d98c2c806700ac00c8c35012a3a340ef803d23ae12b417c8cd302f218bc61b8111184900b60348015801a005427780990056001c0048a67015600141da8019191a320408a80370365005600683b50056006400a8033045a00b2019c02b213e1d9473e83b5005a00f48478a6121aa0f9c25681df0aa610ac019402d800e08140154015801a0ed400a802d007602640308495001202ac8d98cb32292360406a4061801202ac015859d063a245c01e83b50056475c6f08e87095a0ae466c91b318e900ee0168009015600ec24a802b0032001c6438095191e19bc8a48567125900ee015859d000e002405587fb190a1f34643402d805a0ed401e802b23ae41a48478de9095a1d941f381df0e6205e4019c009015603f403880d4805b00ac1d28007001202ac00c8c87012a0f4c3b587630ece1dc43ae875f005a323c33785ff21661a4c34b8be70c5e0c0421991db08c20f9c8d191e5127a03bc4b48188805b16742804015801a0054019803d00120ed4016805b0786067c00480ab005614fc0448041018900ce01983b508ca001c0048a5f190a323c17380c102b231ba019c009015601fc015401580120034216848f002a01e401583a5000e))) (q (q (ReplayFast.packedGroup 6 0x1eea000c01100160034014801b0002022403083230776400c05d8427005e00f420c9012805f0eec191859709223e6c7eb40018016003401780310086046c00082fb017e03d431c81e70a560a444ba4043801a010c04980c08087003402180c10b4a16bc2f98121021a198409786370bfe261a021c11f018100c600690030015006e014801100160034089807901fe0eec801811100360cb4060811a805f02ac028807703e100a60058047002b1af40064011801a011c7a280068017041c004800d047a011c00584ef023a015c0088117022a0794047867b01d50046006823d023a0044009c00d00ae001a005c0330012004c00580118f761b4c3a5919500fd002e00584230012004c084811b009a00e412180c5001a0c541df843f047a004424a80b3237a07943dd823f0da607cc6aa8a0702823b440c6843b138e0ab2008c597078a002c21180090026042408d83bf001a08f4023804901660a5c8de81e50f7608fc36981f31aaa09fc50381411da20e5c21d8585004e138c00840138016108c1df8009087e011c0068013002a02ac014849501fa1bc408d86670c7e093c4618418802b00540444029805214ac017814b006202d2017c4230ea201fa014c00d008e010c21180fd1df60504014875100dd00a607e8efb0b2e0c740a880b301fa02ac11e8eb90089004e00680070156004a008ceeb01ee37f2005c02b0012003411e8047001600440ab400b801600bc0148046805f0314019804b1735002e0238007001a02ac00980330052003405580431bf60fd406680fd153e014c06480cb062a38d40358263005e002a029c00d015608f476683f5019a03f454f91a5046212b407c87c5034a42dc0c482fd05ea160c0f2821505ae18bc2a8879d0e963b2403f404b84e61b82001c3eb001a05a4211825300b2399c0328a791d921004001863f0c7a18cc09d85270e9a0f6c37b85a2808f002404d8036808b3c0c1178f3103e100963a5915d21b60e5c012403180aa019200ac0550a560192009c3c500b60d8c79083590162068469c400d802a003400c801280530e7c02483f501661dbc8df80cf1f0e45ea009c00d0062011c47f8013009602041d384c120620114258827b091a046c16d829f018a00a4016404b8062004c02385b5000e051c01940478062004c1d39031008a09ec838803702c2046c022808107ea3b347fc815f02c635e402382611dfa253425380db05020314094895912ae0a944aa40478236032c8af808d008e04a407980ba808f25144a08415128500c60158031009600140098053024a029c19880051a8a019c023811a80a70cc4029806701da0352033c0a71a8a00fc05980f108723b5c091829b0b4e35ec1618e6c80a70fac0538d450236305c3bc875f0eea1d2c09b863f089e12b485581c3210e1654029851b09aa118c03f4053814e351401f85fb083e03bc03a802322be031a010c4b50a560082025c02b0b66001a018c0310026328c01b404780ce034a020c3870a7a14ec77583448027004c0044031806203ec01880130232039c08580f3009a0e8c00281250d9e03540d1811b026e3eac16d8102806b14f40b64031801a00dc01a80130062018408983a30346046c16d8067017500c601580090746011c01883a301e6068c08d82db018a050c80a84ec806b004c24b8033006a0184089812d007605240d1811b026e440c029873b17b900d601591a90dc23f3c1df8423026e046c0d180ad0fe63fca018c097026e037a012c53b1c920ff415b401d8b5a0472009c09b020e009400e8037006200ac51a801303ca00d40458127018900d63698d55018a28dc03f4031826a3a4c00680410da635440188035018a067403f403580e6016c70384e30952290c1c48035015e12ec06240319aaa02cc018852b062600cc6fb807e806301cc0364025820e00740d680371cca00c40128e6501de1b4c015804106ce070c03d804b1aaa3e84784800d0b2a147c277808305c204cc0ce8ffb02820242041cd55011e06747fd8141010500c6732802503860d9c0d6800d0b2a147c73286d30db238b4015800d210e04d401881710282052404182e101233b440624083811e030c295832307763f24768402589e600aa00ec00700723e243658e7d0f76041a006c01f000b0034002802501e60f0400e402581060094003800d012a02440838f7b029d0246006800503ca00ac89f86db0e2a07942928b8f03f239c2041c025012a001c00680991cca00da012c083004a00340028037234e00aa012c083004a00dc0068005078207e453b8acb0236077c32f87310dc202840a081431c420312041c0250122027c00383a100b6471425f80bd010612a40cc8265039902f60068005005640bc062409f81223f3400340918eaa01fa012c00d013600dc0068005012213bc2b480071f9a0d8c02d8073004a020c0838525005635f4062409189de024403f407387020e442a0400d801a42740044005800a0052006c09f00e60014006810101ce16cc082400d813e01cc006810f0b6600da006c525013e01cc00283c1001a03641908eef0e7e35543938421084e2f6c7f28ed0813f002403980050782027c08080f30346046c0828137017a038c7e78412820b041407d409f801201cc02683c10346046c08781f91522376c04f40e39f5238e205ec12b039501ce07180bd000a) (ReplayFast.packedGroup 4 0xc744dc82a9056a26cc00789ac802b0004008c3a7001740ec0064009a15600da001c003000e328c000400380020024001800b000e13bc00680a3023600ac00980330c7e0164099400b80060024005800d0002028c08d802b027a004c31f801102620312009c0dd01ae0efc1964011a1560172001c00900020214006801100260e1400a801b01d203ac01d812d00c2022402a8002803702940e180a3007e1654068811b0036125433390190055006e2ca81c31d4e02dc8ff831d252e07fc85b81c50c0e008c0918f8f048100560068001001200441b4800b014601f2009c00d1e2a001a008c00d0002002400383c51e2a0294419803f00b60e141c3819f10c602dc85b8011092a473c13484e500be009c2c58da1043900462cb8ee9009e161a005c0e901d6018404e83bf07d6108c01040098002003474780068003041c000800b008e004c004801b002a00b43698015003a003411e8595078e00a401a8011004a109c090402d807228740624029807202d450e86d91ade404c915822b00d1005600a8039003a003411e8595078e047c0388035212a0096024802522ba1314020401187760c8c393852322b900060008029001200c40088039018a00ac50e86d91ade404c016401ba0060032008c001001600347728029043e18bc062802b0562)) (q (ReplayFast.packedGroup 3 0xac01b863f00160312008c00d06520002007c1ad07ed002e213813124e5001e000800d01523a240068001047a000c19480170236400c00584ef0056001c06282bd0265002e08d802b0c7e00dc06290ab07d6109c09882d48007000400180098746002a001c00300020024007801b0236004400a801301c1006e194800c801f1654031800d0f7e003c08d801501ba0384211852b010e03941e280b909be40ec1c283870682048a00ac02b07d63bbc3a28d6f031e00ca007c23d015216540f48315040208bc8378381070a0e1c05b8dcf1a6d002600a800300c600040068373099a0ca408d802b001218fc4bd89d10cce) (ReplayFast.packedGroup 0 0x5003e006408380010012004408d800d0002000c003800f2006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28934 : (runProg 6 (evenMask 217) (s28934,get4 s28934 0) p28934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h48 h56 h71 h74 h78 h82 h85 h88 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s28934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4044 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1183 88),(R Z5998 u104 104),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2175 44),Z7351,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4516 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1423 91),(R (R Z6389 u18 18) u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R (R Z7522 u18 18) u82 82),Z2429,Z2429⟩,Z3259⟩,⟨⟨(R u74 Z605 74),(R (R Z4809 u8 8) u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1606,Z6773,Z1606,Z1606⟩,⟨Z2677,(R Z7770 u104 104),Z2677,Z2677⟩,Z3472⟩,⟨⟨Z813,(R (R Z5179 u56 56) u78 78),Z813,Z813⟩,⟨(R u101 Z1889 101),Z6944,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2853,Z3750⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4152 u36 36) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1246 88),(R Z6072 u104 104),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2276,Z7385,Z2276,Z2276⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R Z4576 u36 36) u56 56),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R Z1499 u85 85),(R Z6538 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2511,(R (R (R Z7541 u18 18) u82 82) u104 104),Z2511,Z2511⟩,Z3297⟩,⟨⟨(R Z668 u78 78),(R Z4880 u8 8),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2699,(R Z7813 u104 104),Z2699,Z2699⟩,Z3572⟩,⟨⟨(R u27 Z954 27),(R Z5503 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1937 101),Z6990,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2906 u104 104),Z3813⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4244,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1307,(R (R Z6293 u18 18) u82 82),Z1307,Z1307⟩,⟨Z2336,(R Z7445 u104 104),Z2336,Z2336⟩,Z3180⟩,⟨⟨(R u74 Z499 74),(R Z4664 u48 48),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1520,(R Z6609 u104 104),Z1520,Z1520⟩,⟨Z2578,(R (R Z7563 u18 18) u82 82),Z2578,Z2578⟩,Z3326⟩,⟨⟨Z724,Z4928,Z724,Z724⟩,⟨Z1761,Z6854,Z1761,Z1761⟩,Z2758,Z3633⟩,⟨⟨(R u88 Z1033 88),(R Z5747 u56 56),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z7011 u104 104),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u121 Z2944 121),Z3868⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4412,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1388 91),(R (R Z6365 u18 18) u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u78 78),Z7476,(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3205⟩,⟨⟨(R u91 Z548 91),Z4724,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1559 27),Z6720,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2630,Z7737,Z2630,Z2630⟩,Z3384⟩,⟨⟨Z773,(R Z5072 u78 78),Z773,Z773⟩,⟨Z1847,(R (R Z6918 u18 18) u82 82),Z1847,Z1847⟩,Z2802,Z3670⟩,⟨⟨(R u21 Z1103 21),(R Z5820 u48 48),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2102 121),Z7301,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2978 121),(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4084 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1230 88),Z6021,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2214,Z7357,Z2214,Z2214⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4532,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1428 91),(R (R Z6393 u18 18) u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,(R (R Z7527 u18 18) u82 82),Z2433,Z2433⟩,Z3264⟩,⟨⟨Z619,(R (R Z4839 u8 8) u36 36),Z619,Z619⟩,⟨(R Z1628 u24 24),Z6777,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2682,Z7785,Z2682,Z2682⟩,Z3510⟩,⟨⟨(R Z824 u78 78),(R Z5212 u36 36),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u101 Z1893 101),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2857,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4164 u48 48) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1250 88),Z6082,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u37 Z2291 37),(R (R Z7402 u18 18) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u88 Z393 88),(R Z4596 u48 48),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1503,Z6556,Z1503,Z1503⟩,⟨(R u121 Z2529 121),(R (R (R Z7545 u18 18) u82 82) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3303⟩,⟨⟨Z674,(R (R Z4886 u8 8) u48 48),Z674,Z674⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6803 u18 18) u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2708 37),Z7834,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3578⟩,⟨⟨(R u91 Z977 91),(R Z5594 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1941 101),Z6996,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2932 121),Z3824⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4288 u48 48),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z1352 74),Z6305,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2351 u38 38) u48 48),Z7450,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3192⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z4680 u56 56),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1531,(R Z6618 u104 104),Z1531,Z1531⟩,⟨Z2588,Z7688,Z2588,Z2588⟩,Z3351⟩,⟨⟨(R u7 Z733 7),(R (R Z5014 u36 36) u48 48),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R Z1786 u36 36),(R Z6860 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z2774 u38 38) u56 56),Z3641⟩,⟨⟨(R u21 Z1043 21),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z7022,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u57 Z2948 57),Z3883⟩⟩,⟨⟨⟨Z174,(R Z4444 u48 48),Z174,Z174⟩,⟨(R u91 Z1393 91),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2398,Z7483,Z2398,Z2398⟩,Z3209⟩,⟨⟨(R u91 Z557 91),(R Z4750 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1570 27),Z6725,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,(R Z7743 u104 104),Z2642,Z2642⟩,Z3390⟩,⟨⟨Z777,(R Z5091 u78 78),Z777,Z777⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6924 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2806,Z3692⟩,⟨⟨(R u88 Z1135 88),(R Z5850 u48 48),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2122,(R (R Z7311 u18 18) u82 82),Z2122,Z2122⟩,(R u121 Z2982 121),(R (R Z4010 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1238 88),(R (R Z6045 u18 18) u82 82),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z2221 u108 108),Z7368,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z295 u78 78),Z4548,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u21 Z1455 21),(R (R Z6398 u18 18) u82 82),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2471,(R (R (R Z7531 u18 18) u82 82) u104 104),Z2471,Z2471⟩,Z3277⟩,⟨⟨Z634,(R (R Z4849 u8 8) u36 36),Z634,Z634⟩,⟨(R u88 Z1641 88),(R Z6785 u104 104),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2688,(R Z7803 u104 104),Z2688,Z2688⟩,Z3519⟩,⟨⟨Z828,(R (R Z5378 u36 36) u56 56),Z828,Z828⟩,⟨(R u101 Z1897 101),(R (R Z6956 u18 18) u82 82),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u88 Z2889 88),Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4188 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6238 u18 18) u82 82),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),(R (R Z7407 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3160⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4624 u48 48),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1508,Z6568,Z1508,Z1508⟩,⟨Z2547,(R (R Z7555 u18 18) u82 82),Z2547,Z2547⟩,Z3310⟩,⟨⟨Z681,(R Z4891 u8 8),Z681,Z681⟩,⟨Z1712,Z6833,Z1712,Z1712⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7840,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3603⟩,⟨⟨Z999,(R Z5659 u56 56),Z999,Z999⟩,⟨(R u37 Z1960 37),(R Z7001 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2936 121),Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z1379 91),Z6328,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,Z7456,Z2356,Z2356⟩,Z3197⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R Z4696 u56 56),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨Z1544,(R Z6626 u104 104),Z1544,Z1544⟩,⟨(R Z2592 u82 82),Z7703,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3359⟩,⟨⟨Z753,(R Z5039 u48 48),Z753,Z753⟩,⟨Z1797,Z6872,Z1797,Z1797⟩,(R (R Z2779 u38 38) u56 56),Z3647⟩,⟨⟨(R u21 Z1051 21),(R Z5777 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z7028,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,(R u57 Z2954 57),(R (R Z3978 u8 8) u78 78)⟩⟩,⟨⟨⟨Z186,Z4472,Z186,Z186⟩,⟨(R u27 Z1399 27),(R (R Z6378 u18 18) u82 82),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2406 u48 48),(R (R Z7513 u18 18) u82 82),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3233⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4764 u8 8) u56 56) u78 78),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1586 91),Z6729,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,(R Z7747 u104 104),Z2649,Z2649⟩,Z3447⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z5127 u78 78),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6930,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2827 u56 56),Z3727⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5953,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u74 Z2152 74),(R (R Z7316 u18 18) u82 82),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4022 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4140 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1242 88),Z6062,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u44 Z2233 44),(R Z7374 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4562 u36 36) u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1494 u85 85),Z6513,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2485 u104 104),(R (R Z7536 u18 18) u82 82),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R Z643 u5 5),(R (R Z4862 u8 8) u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u88 Z1649 88),Z6791,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2693,(R Z7807 u104 104),Z2693,Z2693⟩,Z3563⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5443,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1902 101),Z6983,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2896,Z3792⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6261 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),Z7434,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3173⟩,⟨⟨(R u65 Z447 65),(R Z4652 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1514,Z6584,Z1514,Z1514⟩,⟨(R Z2563 u18 18),(R (R Z7559 u18 18) u82 82),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3316⟩,⟨⟨Z691,(R (R Z4900 u8 8) u56 56),Z691,Z691⟩,⟨(R Z1737 u38 38),Z6847,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2734 101),Z3616⟩,⟨⟨(R u88 Z1021 88),(R Z5711 u36 36),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u37 Z1970 37),Z7006,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2940 121),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4368,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1383 91),(R (R Z6361 u18 18) u82 82),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,(R Z7465 u104 104),Z2376,Z2376⟩,Z3201⟩,⟨⟨(R u27 Z531 27),(R Z4710 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1551 u78 78),Z6684,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2616,Z7727,Z2616,Z2616⟩,Z3376⟩,⟨⟨Z763,(R Z5062 u78 78),Z763,Z763⟩,⟨Z1813,Z6881,Z1813,Z1813⟩,Z2790,Z3663⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5787 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z7034,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2974 121),(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z190,(R Z4500 u56 56),Z190,Z190⟩,⟨(R u27 Z1403 27),(R (R Z6385 u18 18) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2416,(R (R Z7518 u18 18) u82 82),Z2416,Z2416⟩,Z3251⟩,⟨⟨(R u74 Z593 74),(R (R Z4777 u8 8) u48 48),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1596 91),Z6768,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7758,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3463⟩,⟨⟨Z808,(R Z5146 u78 78),Z808,Z808⟩,⟨(R u37 Z1882 37),(R Z6938 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2839,Z3745⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z5966,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u74 Z2163 74),Z7344,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4034 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4048 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z5999 u104 104),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2177 44),Z7353,(R u44 Z2177 44),(R u44 Z2177 44)⟩,Z3074⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4520,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1424 91),(R (R Z6390 u18 18) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,(R (R (R Z7523 u18 18) u82 82) u104 104),Z2430,Z2430⟩,Z3260⟩,⟨⟨Z608,(R (R Z4828 u8 8) u36 36),Z608,Z608⟩,⟨Z1618,Z6774,Z1618,Z1618⟩,⟨Z2678,(R Z7771 u104 104),Z2678,Z2678⟩,Z3475⟩,⟨⟨Z821,(R (R Z5187 u56 56) u78 78),Z821,Z821⟩,⟨(R u101 Z1890 101),(R (R Z6948 u18 18) u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2854,Z3752⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4156 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1247 88),Z6077,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u37 Z2278 37),Z7392,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4580 u36 36),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1500,(R Z6540 u104 104),Z1500,Z1500⟩,⟨(R u121 Z2516 121),(R (R (R Z7542 u18 18) u82 82) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3298⟩,⟨⟨(R Z669 u78 78),(R Z4882 u8 8),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6800 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,(R Z7815 u104 104),Z2700,Z2700⟩,Z3574⟩,⟨⟨(R u91 Z964 91),(R Z5504 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1938 101),Z6992,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2929 57),Z3814⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1330 u10 10),(R (R Z6294 u18 18) u82 82),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2339,Z7447,Z2339,Z2339⟩,Z3181⟩,⟨⟨(R u74 Z500 74),(R Z4667 u48 48),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1524,(R Z6611 u104 104),Z1524,Z1524⟩,⟨Z2579,(R (R Z7564 u18 18) u82 82),Z2579,Z2579⟩,Z3327⟩,⟨⟨(R u7 Z726 7),Z4929,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1762,(R Z6857 u104 104),Z1762,Z1762⟩,Z2760,Z3635⟩,⟨⟨(R u88 Z1034 88),(R Z5748 u56 56),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1995 101),(R Z7013 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2945 121),Z3874⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨(R u91 Z1389 91),(R (R Z6366 u18 18) u82 82),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2381 u78 78),Z7477,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3206⟩,⟨⟨(R u91 Z550 91),Z4728,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1560 27),Z6721,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2632,Z7738,Z2632,Z2632⟩,Z3385⟩,⟨⟨(R Z774 u71 71),(R (R Z5078 u36 36) u78 78),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1848,Z6921,Z1848,Z1848⟩,Z2803,Z3689⟩,⟨⟨(R u21 Z1104 21),(R (R Z5847 u48 48) u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2106 121),Z7304,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2979 121),(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4096 u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1234 88),Z6023,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R Z2217 u108 108),Z7358,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3100⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4536,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1429 91),(R (R Z6394 u18 18) u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,(R (R Z7528 u18 18) u82 82),Z2434,Z2434⟩,Z3265⟩,⟨⟨Z621,(R Z4843 u8 8),Z621,Z621⟩,⟨(R Z1631 u24 24),Z6778,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2684,Z7789,Z2684,Z2684⟩,Z3512⟩,⟨⟨(R Z825 u78 78),(R Z5248 u36 36),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u101 Z1894 101),(R (R Z6953 u18 18) u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2858,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4176 u56 56) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1251 88),Z6090,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2299,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2299,Z2299⟩,(R u121 Z3150 121)⟩,⟨⟨(R u88 Z396 88),(R Z4608 u56 56),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1505,Z6558,Z1505,Z1505⟩,⟨Z2537,(R (R Z7552 u18 18) u82 82),Z2537,Z2537⟩,Z3307⟩,⟨⟨Z675,(R (R Z4887 u8 8) u48 48),Z675,Z675⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6804 u18 18) u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7835,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3589⟩,⟨⟨(R u91 Z980 91),(R Z5604 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1957 u104 104),Z6997,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 Z2933 121),Z3830⟩⟩,⟨⟨⟨Z88,(R Z4300 u56 56),Z88,Z88⟩,⟨(R Z1355 u82 82),Z6310,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7451,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3193⟩,⟨⟨(R (R u74 Z508 74) u78 78),Z4684,(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1533,(R Z6620 u104 104),Z1533,Z1533⟩,⟨(R Z2589 u82 82),Z7693,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3352⟩,⟨⟨(R u7 Z739 7),(R Z5022 u48 48),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R Z1787 u36 36),(R Z6861 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2776 u38 38) u56 56),Z3642⟩,⟨⟨(R u21 Z1044 21),(R (R Z5771 u36 36) u48 48),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),Z7024,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,(R u57 Z2950 57),Z3890⟩⟩,⟨⟨⟨Z177,(R Z4456 u56 56),Z177,Z177⟩,⟨(R u27 Z1395 27),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,Z7484,Z2401,Z2401⟩,Z3210⟩,⟨⟨(R u91 Z558 91),(R (R Z4751 u8 8) u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1571 27),Z6726,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R Z7744 u104 104),Z2644,Z2644⟩,Z3441⟩,⟨⟨Z778,(R (R Z5098 u56 56) u78 78),Z778,Z778⟩,⟨(R (R Z1866 u104 104) u108 108),Z6926,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2819,Z3694⟩,⟨⟨(R u88 Z1136 88),(R Z5869 u56 56),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2128 44),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4012 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4122 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1239 88),(R (R Z6046 u18 18) u82 82),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2222,(R Z7371 u104 104),Z2222,Z2222⟩,Z3105⟩,⟨⟨Z296,Z4552,Z296,Z296⟩,⟨Z1470,Z6509,Z1470,Z1470⟩,⟨Z2477,(R (R Z7533 u18 18) u82 82),Z2477,Z2477⟩,(R (R Z3285 u48 48) u56 56)⟩,⟨⟨(R Z639 u5 5),(R (R Z4852 u8 8) u48 48),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u88 Z1643 88),Z6787,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2690,(R Z7804 u104 104),Z2690,Z2690⟩,Z3521⟩,⟨⟨(R Z829 u78 78),Z5431,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u101 Z1898 101),(R (R Z6957 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2890,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4194,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6250,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),(R (R Z7408 u18 18) u82 82),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3166⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4636 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1510,(R Z6572 u104 104),Z1510,Z1510⟩,⟨Z2552,(R (R Z7556 u18 18) u82 82),Z2552,Z2552⟩,Z3312⟩,⟨⟨Z685,(R Z4892 u8 8),Z685,Z685⟩,⟨(R (R Z1733 u36 36) u38 38),Z6835,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7846,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3613⟩,⟨⟨Z1009,(R Z5666 u36 36),Z1009,Z1009⟩,⟨(R u37 Z1961 37),Z7003,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2937 121),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4332 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1380 91),(R (R Z6357 u18 18) u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,(R Z7462 u104 104),Z2358,Z2358⟩,Z3198⟩,⟨⟨Z512,Z4700,Z512,Z512⟩,⟨(R Z1547 u78 78),(R Z6628 u104 104),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2593 u82 82),Z7719,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3372⟩,⟨⟨Z754,(R Z5053 u56 56),Z754,Z754⟩,⟨Z1799,Z6875,Z1799,Z1799⟩,Z2781,Z3649⟩,⟨⟨(R u21 Z1057 21),(R (R Z5783 u36 36) u56 56),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z7029,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,(R u57 Z2955 57),(R (R Z3980 u8 8) u78 78)⟩⟩,⟨⟨⟨Z187,(R Z4476 u36 36),Z187,Z187⟩,⟨(R u27 Z1400 27),(R (R Z6379 u18 18) u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2411,(R (R (R Z7514 u18 18) u82 82) u104 104),Z2411,Z2411⟩,Z3245⟩,⟨⟨(R u44 Z583 44),(R (R Z4766 u8 8) u78 78),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1590 91),Z6730,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,Z7754,Z2651,Z2651⟩,Z3449⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R Z5134 u56 56) u78 78),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6932 u18 18) u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R Z2829 u56 56),Z3739⟩,⟨⟨Z1148,Z5954,Z1148,Z1148⟩,⟨Z2160,(R (R Z7317 u18 18) u82 82),Z2160,Z2160⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4023 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1243 88),Z6064,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u44 Z2239 44),(R Z7375 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R Z4564 u36 36) u48 48),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R Z1495 u85 85),Z6521,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7537 u18 18) u82 82),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3291⟩,⟨⟨(R Z644 u5 5),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u88 Z1650 88),(R (R Z6795 u18 18) u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2695,(R Z7808 u104 104),Z2695,Z2695⟩,Z3564⟩,⟨⟨Z936,(R Z5450 u56 56),Z936,Z936⟩,⟨(R u101 Z1903 101),Z6986,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u88 Z2898 88),Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4208,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6264 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),Z7438,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3174⟩,⟨⟨(R u65 Z450 65),(R Z4656 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z6588,Z1516,Z1516⟩,⟨Z2568,(R (R Z7560 u18 18) u82 82),Z2568,Z2568⟩,Z3317⟩,⟨⟨(R Z692 u10 10),(R Z4901 u8 8),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1752,(R Z6848 u104 104),Z1752,Z1752⟩,(R u101 Z2738 101),Z3619⟩,⟨⟨(R u88 Z1022 88),(R Z5714 u36 36),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z7007,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u121 Z2941 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4380,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1384 91),(R (R Z6362 u18 18) u82 82),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2377 u78 78),(R Z7466 u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3202⟩,⟨⟨(R u91 Z541 91),(R Z4712 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1552 u78 78),Z6715,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2621,Z7728,Z2621,Z2621⟩,Z3378⟩,⟨⟨Z766,(R (R Z5063 u36 36) u78 78),Z766,Z766⟩,⟨Z1814,Z6882,Z1814,Z1814⟩,Z2797,Z3665⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5789 u48 48),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2086,(R (R Z7293 u18 18) u82 82),Z2086,Z2086⟩,(R u121 Z2975 121),(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z191,Z4504,Z191,Z191⟩,⟨(R u27 Z1404 27),(R (R Z6386 u18 18) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2417,(R (R Z7519 u18 18) u82 82),Z2417,Z2417⟩,Z3253⟩,⟨⟨Z596,(R Z4781 u8 8),Z596,Z596⟩,⟨(R u91 Z1597 91),Z6769,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7759,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3465⟩,⟨⟨Z809,(R (R Z5151 u36 36) u78 78),Z809,Z809⟩,⟨(R u37 Z1883 37),Z6940,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2841,Z3746⟩,⟨⟨(R u7 Z1167 7),(R (R Z5974 u18 18) u82 82),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R Z2164 u108 108),Z7347,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3052,(R (R Z4035 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4052 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1228 88),(R Z6000 u104 104),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2181,(R Z7354 u104 104),Z2181,Z2181⟩,Z3089⟩,⟨⟨Z247,Z4524,Z247,Z247⟩,⟨(R u91 Z1426 91),(R (R Z6391 u18 18) u82 82),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,(R (R Z7525 u18 18) u82 82),Z2431,Z2431⟩,Z3262⟩,⟨⟨(R Z616 u108 108),(R Z4832 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1622,Z6775,Z1622,Z1622⟩,⟨Z2679,(R Z7774 u104 104),Z2679,Z2679⟩,Z3508⟩,⟨⟨Z822,(R (R Z5189 u56 56) u78 78),Z822,Z822⟩,⟨(R u101 Z1891 101),(R (R Z6949 u18 18) u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2855,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4160 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1248 88),Z6078,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u37 Z2284 37),(R (R Z7400 u18 18) u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z390,(R Z4584 u36 36),Z390,Z390⟩,⟨Z1501,Z6552,Z1501,Z1501⟩,⟨(R u121 Z2519 121),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3300⟩,⟨⟨Z670,(R (R Z4883 u8 8) u48 48),Z670,Z670⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6801 u18 18) u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2703 37),(R Z7816 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩,⟨⟨(R u91 Z971 91),(R Z5505 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1939 101),(R Z6993 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2930 121),Z3816⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4272,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z6295 u18 18) u82 82),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2348,Z7448,Z2348,Z2348⟩,Z3186⟩,⟨⟨(R u74 Z501 74),(R Z4668 u48 48),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1527,(R Z6612 u104 104),Z1527,Z1527⟩,⟨Z2581,(R (R Z7565 u18 18) u82 82),Z2581,Z2581⟩,Z3339⟩,⟨⟨Z728,Z4934,Z728,Z728⟩,⟨Z1763,(R Z6858 u104 104),Z1763,Z1763⟩,Z2762,Z3637⟩,⟨⟨Z1035,(R Z5749 u56 56),Z1035,Z1035⟩,⟨(R u101 Z1996 101),(R Z7014 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2946,Z3875⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4428,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1390 91),(R (R Z6368 u18 18) u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z7478,Z2382,Z2382⟩,Z3207⟩,⟨⟨(R u91 Z554 91),Z4732,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1564 27),Z6722,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2639,Z7740,Z2639,Z2639⟩,Z3386⟩,⟨⟨(R Z775 u71 71),(R Z5089 u78 78),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1854,Z6922,Z1854,Z1854⟩,Z2804,Z3690⟩,⟨⟨(R u21 Z1105 21),(R (R Z5848 u48 48) u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2112,(R (R Z7309 u18 18) u82 82),Z2112,Z2112⟩,(R u121 Z2980 121),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4108 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1235 88),Z6038,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R Z2219 u108 108),Z7361,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4540 u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1430 91),(R (R Z6395 u18 18) u82 82),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,(R (R Z7529 u18 18) u82 82),Z2464,Z2464⟩,Z3268⟩,⟨⟨Z622,(R (R Z4845 u8 8) u56 56),Z622,Z622⟩,⟨(R u88 Z1634 88),(R (R Z6779 u18 18) u82 82),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2685,Z7792,Z2685,Z2685⟩,Z3515⟩,⟨⟨(R Z826 u78 78),(R (R Z5294 u48 48) u56 56),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u101 Z1895 101),(R (R Z6954 u18 18) u82 82),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2886,Z3767⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4180 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1252 88),Z6096,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u101 Z2304 101),(R (R Z7405 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3155⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4612,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1506,Z6564,Z1506,Z1506⟩,⟨Z2541,(R (R Z7553 u18 18) u82 82),Z2541,Z2541⟩,Z3308⟩,⟨⟨Z679,(R (R Z4888 u8 8) u48 48),Z679,Z679⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6805 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),Z7836,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3593⟩,⟨⟨Z985,(R Z5611 u36 36),Z985,Z985⟩,⟨Z1958,Z6999,Z1958,Z1958⟩,(R u121 Z2934 121),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4304,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z1377 27),Z6325,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2354 u38 38),Z7452,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3194⟩,⟨⟨(R u74 Z509 74),Z4688,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1535,(R Z6622 u104 104),Z1535,Z1535⟩,⟨(R Z2590 u82 82),Z7695,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3353⟩,⟨⟨Z747,(R Z5029 u48 48),Z747,Z747⟩,⟨(R Z1788 u36 36),(R Z6862 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2777 u38 38) u56 56),Z3644⟩,⟨⟨(R u21 Z1046 21),(R (R Z5772 u36 36) u48 48),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z7025,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,(R u57 Z2952 57),Z3891⟩⟩,⟨⟨⟨Z180,Z4460,Z180,Z180⟩,⟨(R u27 Z1396 27),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2403 u48 48),Z7486,(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3211⟩,⟨⟨Z560,(R (R (R Z4758 u8 8) u36 36) u78 78),Z560,Z560⟩,⟨(R u91 Z1580 91),Z6727,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,(R Z7745 u104 104),Z2646,Z2646⟩,Z3443⟩,⟨⟨Z780,(R (R Z5123 u56 56) u78 78),Z780,Z780⟩,⟨(R Z1867 u104 104),Z6927,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2821,Z3696⟩,⟨⟨(R u88 Z1137 88),(R Z5870 u56 56),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2148,(R (R Z7314 u18 18) u82 82),Z2148,Z2148⟩,(R u57 (R u27 Z3012 27) 57),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4124 u78 78),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u88 Z1240 88),(R (R Z6047 u18 18) u82 82),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u44 Z2226 44),(R Z7372 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z297 u78 78),(R Z4556 u36 36),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1476,Z6510,Z1476,Z1476⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7534 u18 18) u82 82),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R Z640 u5 5),(R Z4853 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u88 Z1646 88),Z6788,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2691,(R Z7805 u104 104),Z2691,Z2691⟩,Z3524⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5432,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1899 101),(R (R Z6958 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u88 Z2892 88),Z3786⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6254,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z7409 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3167⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4640,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1512,Z6578,Z1512,Z1512⟩,⟨Z2553,(R (R Z7557 u18 18) u82 82),Z2553,Z2553⟩,Z3314⟩,⟨⟨Z686,(R (R Z4898 u8 8) u56 56),Z686,Z686⟩,⟨(R (R Z1734 u36 36) u38 38),Z6837,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u101 Z2729 101),Z3614⟩,⟨⟨(R (R Z1011 u18 18) u24 24),(R (R Z5689 u48 48) u56 56),(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z7004,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u121 Z2938 121),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4356 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1381 91),(R (R Z6358 u18 18) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2366,(R Z7463 u104 104),Z2366,Z2366⟩,Z3199⟩,⟨⟨(R u27 Z518 27),Z4704,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1549 u78 78),Z6654,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2594,Z7720,Z2594,Z2594⟩,Z3373⟩,⟨⟨Z757,(R Z5060 u78 78),Z757,Z757⟩,⟨Z1811,Z6876,Z1811,Z1811⟩,Z2784,Z3651⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z5784 u36 36) u56 56),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z7032,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,(R u57 Z2956 57),(R Z3983 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z4486 u48 48),Z188,Z188⟩,⟨(R u27 Z1401 27),(R (R Z6380 u18 18) u82 82),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,(R (R Z7516 u18 18) u82 82),Z2414,Z2414⟩,Z3246⟩,⟨⟨(R u44 Z585 44),(R Z4769 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1591 91),Z6764,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2662,Z7755,Z2662,Z2662⟩,Z3451⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z5136 u78 78),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u37 Z1879 37),Z6935,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2830 u56 56),Z3742⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z5955,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u74 Z2161 74),(R (R Z7318 u18 18) u82 82),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4024 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4148 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1244 88),Z6066,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R Z7376 u104 104),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4568 u36 36),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1496,Z6522,Z1496,Z1496⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7538 u18 18) u82 82),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3293⟩,⟨⟨(R Z665 u78 78),(R (R Z4865 u8 8) u36 36),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u88 Z1652 88),(R (R Z6796 u18 18) u82 82),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2696,(R Z7809 u104 104),Z2696,Z2696⟩,Z3566⟩,⟨⟨(R u27 Z941 27),(R Z5460 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1904 101),Z6987,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u88 Z2900 88),Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6270,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),Z7441,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3175⟩,⟨⟨(R u74 Z488 74),(R (R Z4659 u48 48) u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1517,Z6600,Z1517,Z1517⟩,⟨Z2570,(R (R Z7561 u18 18) u82 82),Z2570,Z2570⟩,Z3321⟩,⟨⟨(R Z694 u10 10),(R Z4902 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1759,Z6851,Z1759,Z1759⟩,(R u101 Z2740 101),Z3620⟩,⟨⟨Z1025,(R (R Z5734 u48 48) u56 56),Z1025,Z1025⟩,⟨(R u37 Z1972 37),Z7008,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2942 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4384 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1385 91),(R (R Z6363 u18 18) u82 82),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2378 u78 78),(R Z7467 u104 104),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3203⟩,⟨⟨(R u91 Z544 91),(R Z4716 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1554 27),Z6716,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2623,(R Z7733 u104 104),Z2623,Z2623⟩,Z3380⟩,⟨⟨(R Z771 u71 71),(R Z5064 u78 78),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1815,Z6883,Z1815,Z1815⟩,Z2800,Z3666⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5799 u48 48),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z7296,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2976 121),(R Z3994 u8 8)⟩⟩,⟨⟨⟨Z192,Z4508,Z192,Z192⟩,⟨(R u91 Z1421 91),(R (R Z6387 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,(R (R Z7520 u18 18) u82 82),Z2418,Z2418⟩,Z3257⟩,⟨⟨(R u74 Z602 74),(R Z4797 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1598 91),Z6770,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,Z7761,Z2675,Z2675⟩,Z3469⟩,⟨⟨Z810,(R (R (R Z5153 u36 36) u56 56) u78 78),Z810,Z810⟩,⟨(R u37 Z1885 37),Z6941,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2845,Z3747⟩,⟨⟨(R u7 Z1168 7),(R (R Z5976 u18 18) u82 82),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨Z2170,Z7349,Z2170,Z2170⟩,(R u44 Z3066 44),(R (R Z4036 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4080,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1229 88),Z6006,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2207,Z7356,Z2207,Z2207⟩,Z3096⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4528 u48 48),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1427 91),(R (R Z6392 u18 18) u82 82),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,(R (R Z7526 u18 18) u82 82),Z2432,Z2432⟩,Z3263⟩,⟨⟨Z618,(R Z4835 u8 8),Z618,Z618⟩,⟨(R Z1627 u24 24),Z6776,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2681,(R Z7775 u104 104),Z2681,Z2681⟩,Z3509⟩,⟨⟨Z823,(R Z5190 u78 78),Z823,Z823⟩,⟨(R u101 Z1892 101),(R (R Z6950 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2856,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4162 u48 48) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1249 88),Z6079,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u37 Z2285 37),(R (R Z7401 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u88 Z391 88),(R Z4588 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1502,Z6554,Z1502,Z1502⟩,⟨(R u121 Z2523 121),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3302⟩,⟨⟨Z673,(R (R (R Z4885 u8 8) u48 48) u56 56),Z673,Z673⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6802 u18 18) u82 82),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2706 37),(R Z7817 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3577⟩,⟨⟨(R u91 Z973 91),(R (R Z5568 u48 48) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1940 101),Z6995,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2931 121),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4276 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u74 Z1345 74),(R (R Z6296 u18 18) u82 82),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2350 u38 38) u48 48),Z7449,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3187⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R Z4672 u48 48),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1530,(R Z6616 u104 104),Z1530,Z1530⟩,⟨Z2584,(R (R Z7566 u18 18) u82 82),Z2584,Z2584⟩,Z3341⟩,⟨⟨(R u7 Z729 7),(R Z5005 u48 48),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1765,(R Z6859 u104 104),Z1765,Z1765⟩,Z2771,Z3639⟩,⟨⟨(R Z1039 u82 82),(R (R Z5761 u36 36) u48 48),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1998 101),(R Z7015 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2947 57),Z3881⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4432 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1392 91),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2395,Z7481,Z2395,Z2395⟩,Z3208⟩,⟨⟨(R u91 Z555 91),(R Z4748 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1565 27),(R Z6723 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2641,(R Z7742 u104 104),Z2641,Z2641⟩,Z3388⟩,⟨⟨(R Z776 u71 71),(R Z5090 u78 78),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1860,Z6923,Z1860,Z1860⟩,Z2805,Z3691⟩,⟨⟨Z1115,(R (R Z5849 u48 48) u56 56),Z1115,Z1115⟩,⟨Z2117,(R (R Z7310 u18 18) u82 82),Z2117,Z2117⟩,(R u121 Z2981 121),(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4112,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1236 88),Z6044,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2220 u108 108),(R Z7362 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z294 u78 78),Z4544,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1447,(R (R Z6396 u18 18) u82 82),Z1447,Z1447⟩,⟨Z2465,(R (R Z7530 u18 18) u82 82),Z2465,Z2465⟩,Z3271⟩,⟨⟨Z628,(R Z4846 u8 8),Z628,Z628⟩,⟨(R u88 Z1640 88),Z6782,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2687,Z7794,Z2687,Z2687⟩,Z3517⟩,⟨⟨(R Z827 u78 78),(R Z5309 u56 56),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u101 Z1896 101),(R (R Z6955 u18 18) u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2887,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1253 88),(R (R Z6237 u18 18) u82 82),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u101 Z2307 101),(R (R Z7406 u18 18) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158⟩,⟨⟨Z406,Z4616,Z406,Z406⟩,⟨Z1507,Z6566,Z1507,Z1507⟩,⟨Z2542,(R (R Z7554 u18 18) u82 82),Z2542,Z2542⟩,Z3309⟩,⟨⟨Z680,(R (R Z4890 u8 8) u56 56),Z680,Z680⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6830,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),Z7838,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3595⟩,⟨⟨Z989,(R (R Z5634 u48 48) u56 56),Z989,Z989⟩,⟨(R u37 Z1959 37),Z7000,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2935 121),Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4308,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1378 91),Z6327,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z7453 u104 104),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3196⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z4692,(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1539,(R Z6624 u104 104),Z1539,Z1539⟩,⟨(R Z2591 u82 82),Z7702,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3355⟩,⟨⟨Z751,(R (R Z5038 u48 48) u56 56),Z751,Z751⟩,⟨Z1791,Z6871,Z1791,Z1791⟩,(R Z2778 u38 38),Z3645⟩,⟨⟨(R u21 Z1049 21),(R (R Z5775 u36 36) u56 56),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7027,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2953 57),(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z185,Z4464,Z185,Z185⟩,⟨(R u27 Z1398 27),(R (R Z6377 u18 18) u82 82),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2404 u48 48),(R (R Z7512 u18 18) u82 82),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3219⟩,⟨⟨Z565,(R (R Z4760 u8 8) u78 78),Z565,Z565⟩,⟨(R u91 Z1585 91),Z6728,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2647,(R Z7746 u104 104),Z2647,Z2647⟩,Z3446⟩,⟨⟨Z789,(R Z5125 u78 78),Z789,Z789⟩,⟨(R Z1868 u108 108),Z6929,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2824,Z3699⟩,⟨⟨Z1141,(R Z5871 u56 56),Z1141,Z1141⟩,⟨(R u74 Z2150 74),(R (R Z7315 u18 18) u82 82),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4135 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1241 88),(R (R Z6048 u18 18) u82 82),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u44 Z2227 44),(R Z7373 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z298 u78 78),(R Z4560 u36 36),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1483,Z6512,Z1483,Z1483⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7535 u18 18) u82 82),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R (R Z3289 u48 48) u56 56)⟩,⟨⟨(R Z642 u5 5),(R (R Z4855 u8 8) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u88 Z1647 88),Z6790,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2692,(R Z7806 u104 104),Z2692,Z2692⟩,Z3525⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5439 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1901 101),Z6982,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u88 Z2894 88),Z3789⟩⟩,⟨⟨⟨Z35,Z4198,Z35,Z35⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6258,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z7410 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3172⟩,⟨⟨(R u65 Z443 65),Z4644,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1513,Z6582,Z1513,Z1513⟩,⟨Z2558,(R (R Z7558 u18 18) u82 82),Z2558,Z2558⟩,Z3315⟩,⟨⟨Z687,(R (R Z4899 u8 8) u56 56),Z687,Z687⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6840 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u101 Z2732 101),Z3615⟩,⟨⟨(R Z1013 u18 18),(R Z5694 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1969 37),Z7005,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2939 121),Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4360,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1382 91),(R (R Z6359 u18 18) u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,(R Z7464 u104 104),Z2367,Z2367⟩,Z3200⟩,⟨⟨(R u27 Z522 27),Z4708,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1550 u78 78),Z6678,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2600,Z7721,Z2600,Z2600⟩,Z3375⟩,⟨⟨Z760,(R Z5061 u78 78),Z760,Z760⟩,⟨Z1812,Z6879,Z1812,Z1812⟩,Z2788,Z3661⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z5785 u36 36) u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2067 57),Z7033,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2973 121),(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z4498 u56 56),Z189,Z189⟩,⟨(R u27 Z1402 27),(R (R Z6382 u18 18) u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2415,(R (R Z7517 u18 18) u82 82),Z2415,Z2415⟩,Z3247⟩,⟨⟨(R u74 Z592 74),(R Z4772 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1592 91),(R (R Z6765 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2668 u36 36) u56 56),Z7757,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3456⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z5144 u56 56) u78 78),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u37 Z1880 37),Z6936,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2837,Z3743⟩,⟨⟨(R u21 (R u7 Z1162 7) 21),Z5956,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u74 Z2162 74),Z7343,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4150 u36 36) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1245 88),Z6068,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z7383,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4572 u36 36),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R Z1498 u85 85),Z6524,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),(R (R (R Z7540 u18 18) u82 82) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3294⟩,⟨⟨(R Z666 u78 78),(R Z4875 u8 8),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1655,(R (R Z6797 u18 18) u82 82),Z1655,Z1655⟩,⟨Z2698,(R Z7810 u104 104),Z2698,Z2698⟩,Z3568⟩,⟨⟨(R u27 Z945 27),(R (R Z5490 u48 48) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1936 101),Z6989,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u88 Z2903 88),Z3811⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4240 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6282,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,Z7442,Z2329,Z2329⟩,Z3178⟩,⟨⟨(R u74 Z489 74),(R (R Z4660 u48 48) u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1519,(R Z6608 u104 104),Z1519,Z1519⟩,⟨Z2573,(R (R Z7562 u18 18) u82 82),Z2573,Z2573⟩,Z3322⟩,⟨⟨(R Z697 u10 10),(R Z4904 u78 78),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1760,Z6853,Z1760,Z1760⟩,Z2753,Z3632⟩,⟨⟨(R u88 Z1032 88),(R Z5739 u56 56),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z7010 u104 104),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u121 Z2943 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4408 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1387 91),(R (R Z6364 u18 18) u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2379 u78 78),Z7474,(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3204⟩,⟨⟨(R u91 Z546 91),(R Z4720 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1558 27),(R (R Z6717 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,Z7735,Z2626,Z2626⟩,Z3382⟩,⟨⟨(R Z772 u71 71),(R Z5070 u78 78),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1817,Z6917,Z1817,Z1817⟩,Z2801,Z3668⟩,⟨⟨Z1095,(R Z5813 u56 56),Z1095,Z1095⟩,⟨(R u121 Z2096 121),(R Z7299 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2977 121),(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z193,Z4512,Z193,Z193⟩,⟨(R u91 Z1422 91),(R (R Z6388 u18 18) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R (R Z7521 u18 18) u82 82),Z2427,Z2427⟩,Z3258⟩,⟨⟨(R u74 Z603 74),(R Z4807 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1603,(R Z6771 u104 104),Z1603,Z1603⟩,⟨Z2676,Z7765,Z2676,Z2676⟩,Z3470⟩,⟨⟨Z812,(R (R (R Z5174 u48 48) u56 56) u78 78),Z812,Z812⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6943,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2850,Z3749⟩,⟨⟨(R u88 Z1181 88),(R Z5997 u104 104),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2172 44),Z7350,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u44 Z3069 44),(R Z4040 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28934 ok28934)
