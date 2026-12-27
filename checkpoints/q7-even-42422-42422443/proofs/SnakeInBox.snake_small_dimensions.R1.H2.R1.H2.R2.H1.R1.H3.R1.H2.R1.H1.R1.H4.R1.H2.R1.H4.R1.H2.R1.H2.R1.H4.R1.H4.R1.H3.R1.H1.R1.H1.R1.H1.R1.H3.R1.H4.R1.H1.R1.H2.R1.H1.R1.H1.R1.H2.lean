import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150539907251877609496) (lf 57349) (lf 57349)) (node (lf 1564823) (lf 17180917828) (lf 1564823) (lf 1564823)) (lf 6510223393) (lf 3293467)) (node (node (lf 918828891447050372) (lf 1117024661063794740) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362592287) (lf 891816085010546748) (lf 4362592287) (lf 4362592287)) (lf 7449976939) (lf 3318163)) (node (node (lf 86441664369572614550798358) (lf 16577822828) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1794255) (lf 16980582645) (lf 117660831105052)) (node (node (lf 3959808045) (lf 8707583855704349605900) (lf 3959808045) (lf 3959808045)) (lf 6241869851) (lf 9445872513900345131196) (lf 16107765955))) (node (node (node (lf 1597587) (lf 1026919677798285340) (lf 1597587) (lf 1597587)) (node (lf 16711688377) (lf 129757136912476) (lf 16711688377) (lf 16711688377)) (lf 1876069) (lf 3326251)) (node (node (lf 116560313335940) (lf 1080987068756918336) (lf 116560313335940) (lf 116560313335940)) (node (lf 70922862567457) (lf 122052099571780) (lf 70922862567457) (lf 70922862567457)) (lf 139104127590573) (lf 3539321)) (node (node (lf 53328528793629) (lf 129750358917200) (lf 53328528793629) (lf 53328528793629)) (lf 7449862223) (lf 2023655) (lf 109964250382376)) (node (node (lf 15906349229) (lf 8781541968785162420236) (lf 15906349229) (lf 15906349229)) (lf 53332555767837) (lf 9445881518900173848766) (lf 131956428505155))) (node (node (node (lf 10134560903) (lf 1144046257351671838) (lf 10134560903) (lf 10134560903)) (node (lf 35738222026781) (lf 7305757414586021543962) (lf 35738222026781) (lf 35738222026781)) (lf 108203214782563847118798886) (lf 3309885)) (node (node (lf 10805780631) (lf 1135039062526099552) (lf 10805780631) (lf 10805780631)) (node (lf 1728707) (lf 1153042459476590672) (lf 1728707) (lf 1728707)) (lf 8855513644349823500462) (lf 107214464483380)) (node (node (lf 1008894837821472912) (lf 130851011411976) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 5704933445) (lf 8523833403) (lf 131954482987054)) (node (node (lf 11611218065) (lf 120956614574106) (lf 11611218065) (lf 11611218065)) (lf 1826911) (lf 141304358969585) (lf 1135043458626453624))) (node (node (node (lf 7379382255801213173892) (lf 1080987067414741036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95509714830349899516968988) (lf 87966299488288) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 136904835916005) (lf 3195211)) (node (node (lf 8043618172539877081226) (lf 12013748250) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 15570903238) (lf 2007251) (lf 107212584484888)) (node (node (lf 6912598055) (lf 108861046964236) (lf 6912598055) (lf 6912598055)) (lf 6510272597) (lf 68726792364093) (lf 1144021520219095098)) (node (node (lf 1532083) (lf 12617023548) (lf 1532083) (lf 1532083)) (lf 53332690051153) (lf 3162371) (lf 136352864796792)))) (node (node (node (node (lf 1161964988953313284) (lf 9150593950447406153752) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 1515577) (lf 127556637229126) (lf 1515577) (lf 1515577)) (lf 123710025212065) (lf 3490079)) (node (node (lf 10805715081) (lf 1080969476167958586) (lf 10805715081) (lf 10805715081)) (node (lf 4228243487) (lf 1071960072789721148) (lf 4228243487) (lf 4228243487)) (lf 15906726115) (lf 3195245)) (node (node (lf 122606352326811) (lf 1062952873400696883) (lf 122606352326811) (lf 122606352326811)) (lf 1925339) (lf 16980549861) (lf 136352529055772)) (node (node (lf 163834346553388) (lf 8707709956493916209164) (lf 163834346553388) (lf 163834346553388)) (lf 14967087323) (lf 2089087) (lf 963886881576763476))) (node (node (node (lf 73733) (lf 1008911876090232860) (lf 73733) (lf 73733)) (node (lf 1531963) (lf 129757271130206) (lf 1531963) (lf 1531963)) (lf 7047258181) (lf 3424565)) (node (node (lf 5838675991) (lf 1144046259633373248) (lf 5838675991) (lf 5838675991)) (node (lf 12953575585) (lf 1044956066809086020) (lf 12953575585) (lf 12953575585)) (lf 9298240007368015970476) (lf 3416479)) (node (node (lf 10625756967207516225564) (lf 630578719991365640) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 130856783569094) (lf 113643749955258445950943288) (lf 131954482937896)) (node (node (lf 1433647) (lf 1071933684510752780) (lf 1433647) (lf 1433647)) (lf 12839492374438441861148) (lf 70927023841377) (lf 1144037463741677664))) (node (node (node (lf 13356032135) (lf 1008916278968844328) (lf 13356032135) (lf 13356032135)) (node (lf 68723570860085) (lf 990876586591420442) (lf 68723570860085) (lf 68723570860085)) (lf 131407277777063) (lf 3440961)) (node (node (lf 12416458905) (lf 1144050660901109880) (lf 12416458905) (lf 12416458905)) (node (lf 1459221259480481796) (lf 1153049056546455632) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 141303419363565) (lf 13422952587)) (node (node (lf 1008911880453030032) (lf 8707709954294892953608) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 134155184283858) (lf 16980598971) (lf 109964250480692)) (node (node (lf 16174653585) (lf 130852219371546) (lf 16174653585) (lf 16174653585)) (lf 105784551419033653416149022) (lf 141304358904001) (lf 94567664025628))) (node (node (node (lf 7379454317793767399556) (lf 8264979113515059462196) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 139100906021045) (lf 1062937480237973536) (lf 139100906021045) (lf 139100906021045)) (lf 136905372803301) (lf 3211601)) (node (node (lf 33537051025421) (lf 1466436) (lf 33537051025421) (lf 33537051025421)) (lf 127556839325832) (lf 2056419) (lf 963877532842246168)) (node (node (lf 15503581351) (lf 127552744914956) (lf 15503581351) (lf 15503581351)) (lf 6510272537) (lf 139105067180253) (lf 1008913531800387648)) (node (node (lf 11363716799950966136882) (lf 122058407919676) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8657838175) (lf 3383707) (lf 131956831551590)))) (node (node (node (node (lf 1597573) (lf 810742494416699420) (lf 1597573) (lf 1597573)) (node (lf 4362543129) (lf 14764703824) (lf 4362543129) (lf 4362543129)) (lf 123709958095008) (lf 3195173)) (node (node (lf 1269907) (lf 1144046259230720058) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 8560280145480326545468) (lf 17114341567) (lf 17114341567)) (lf 1941613) (lf 3285391)) (node (node (lf 999887088878043286) (lf 135804584968260) (lf 999887088878043286) (lf 999887088878043286)) (lf 14832738445) (lf 16443547829) (lf 109964250300446)) (node (node (lf 892973) (lf 999876089398984716) (lf 892973) (lf 892973)) (lf 14967070931) (lf 141304358887647) (lf 1117009268907638868))) (node (node (node (lf 565253) (lf 123158724870172) (lf 565253) (lf 565253)) (node (lf 855787295844221082) (lf 130857453863016) (lf 855787295844221082) (lf 855787295844221082)) (lf 134706081112293) (lf 3473719)) (node (node (lf 14429659287) (lf 1117015866312949856) (lf 14429659287) (lf 14429659287)) (node (lf 141300197728417) (lf 1044957166320730180) (lf 141300197728417) (lf 141300197728417)) (lf 69826438324271) (lf 3309953)) (node (node (lf 123705863954585) (lf 103363220307976) (lf 123705863954585) (lf 123705863954585)) (lf 184724396580942) (lf 1153058410315284712) (lf 878307491996762156)) (node (node (lf 130854635823270) (lf 8781650055176219508748) (lf 130854635823270) (lf 130854635823270)) (lf 139103322218715) (lf 70927023611969) (lf 1144039662764933220))) (node (node (node (lf 1188972293469052934) (lf 900818893063749676) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 35738221977629) (lf 8191246166121964421146) (lf 35738221977629) (lf 35738221977629)) (lf 9076870068535266394310) (lf 3195205)) (node (node (lf 32437673631771) (lf 9395658764) (lf 32437673631771) (lf 32437673631771)) (lf 12027664488512300269574) (lf 141303419347177) (lf 123154967126112)) (node (node (lf 6778429481) (lf 999873890375827464) (lf 6778429481) (lf 6778429481)) (lf 122609976631495) (lf 16846250171) (lf 131954483036212)) (node (node (lf 1080969475363537064) (lf 108862389141536) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 140202833862815) (lf 141303956250849) (lf 131953878761530))) (node (node (node (lf 147336437276676) (lf 8265006135112823734324) (lf 147336437276676) (lf 147336437276676)) (node (lf 139100905971885) (lf 1062937480238071840) (lf 139100905971885) (lf 139100905971885)) (lf 136905372803273) (lf 3342673)) (node (node (lf 51129505521677) (lf 1466448) (lf 51129505521677) (lf 51129505521677)) (lf 745539) (lf 1728691) (lf 1135014318682636312)) (node (node (lf 7046766601) (lf 7305604284502109274124) (lf 7046766601) (lf 7046766601)) (lf 8120868889) (lf 141304224653533) (lf 1116999922857476160)) (node (node (lf 93696104730989123072213014) (lf 140750105870396) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010329633) (lf 3178765) (lf 1135043455203901560)))) (node (node (node (node (lf 1204363) (lf 1026915279751708700) (lf 1204363) (lf 1204363)) (node (lf 12416622761) (lf 15972810832) (lf 12416622761) (lf 12416622761)) (lf 6913040483) (lf 3162411)) (node (node (lf 98966248243332) (lf 1026930679088971840) (lf 98966248243332) (lf 98966248243332)) (node (lf 12819226783) (lf 990900775847247940) (lf 12819226783) (lf 12819226783)) (lf 13429788191944845590572) (lf 3252619)) (node (node (lf 999903581552459926) (lf 1112516664597741638) (lf 999903581552459926) (lf 999903581552459926)) (lf 6376005711) (lf 974951) (lf 878296496611885096)) (node (node (lf 4094009357) (lf 891789697402585100) (lf 4094009357) (lf 4094009357)) (lf 16846119067) (lf 140203773386943) (lf 131955758227542))) (node (node (node (lf 1105927) (lf 1117015860944044060) (lf 1105927) (lf 1105927)) (node (lf 1126004372998078618) (lf 140753461313646) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 134156258156770) (lf 3506491)) (node (node (lf 14429708439) (lf 9150548947436481200212) (lf 14429708439) (lf 14429708439)) (node (lf 9445602264933595545760) (lf 1071965570347958342) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 140203907735727) (lf 107212988088350)) (node (node (lf 123705863905425) (lf 120955406614536) (lf 123705863905425) (lf 123705863905425)) (lf 14430150867) (lf 1153058410315186360) (lf 1116999921515298860)) (node (node (lf 16174669993) (lf 103364428267546) (lf 16174669993) (lf 16174669993)) (lf 1135030266232520916) (lf 70926620958785) (lf 1144040762276560998))) (node (node (node (lf 110511187435657) (lf 8264979109117012951084) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661785629) (lf 8707908122574102265882) (lf 33538661785629) (lf 33538661785629)) (lf 66527500755045) (lf 3342661)) (node (node (lf 10404369013426366930962) (lf 98415686483980) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 7896134315035445444742) (lf 111830139851395718072385586) (lf 16107724944)) (node (node (lf 1315106070263595012) (lf 84671790792716) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 1108007568553951382) (lf 70926889607277) (lf 109964250529850)) (node (node (lf 1080969475229286544) (lf 127554087092256) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 9371954918371161129118) (lf 9482770506747171700928) (lf 1144019868133081152))) (node (node (node (lf 774698310208405636) (lf 8265096207105371308084) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1135011022429913260) (lf 8707863089876363362336) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9150666052579048063144) (lf 3195229)) (node (node (lf 10478164998020239958028) (lf 14899634270) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1679555) (lf 8121131109) (lf 107215269134364)) (node (node (lf 15637881001) (lf 720652910756888588) (lf 15637881001) (lf 15637881001)) (lf 1794139) (lf 139104664527037) (lf 117661167542358)) (node (node (lf 1515671) (lf 14898937924) (lf 1515671) (lf 1515671)) (lf 70925010313297) (lf 3293453) (lf 1008916277895102488))))) (node (node (node (node (node (lf 155653) (lf 8265105198911463276568) (lf 155653) (lf 155653)) (node (lf 2023615) (lf 13288210502) (lf 2023615) (lf 2023615)) (lf 8657838113) (lf 3375389)) (node (node (lf 88520417976457) (lf 1135039059573309492) (lf 88520417976457) (lf 88520417976457)) (node (lf 8523358271) (lf 990895278289092668) (lf 8523358271) (lf 8523358271)) (lf 893035) (lf 3514795)) (node (node (lf 10551960982613844549654) (lf 98416626106394) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 1925327) (lf 16712114405) (lf 123158389325852)) (node (node (lf 163831125229612) (lf 846753700323491852) (lf 163831125229612) (lf 163831125229612)) (lf 6376087635) (lf 9445872513900345000124) (lf 136352865214584))) (node (node (node (lf 1597603) (lf 864793387331960860) (lf 1597603) (lf 1597603)) (node (lf 12416524441) (lf 130856648556636) (lf 12416524441) (lf 12416524441)) (lf 7315693667) (lf 3440943)) (node (node (lf 116560313385092) (lf 9150593972437638709312) (lf 116560313385092) (lf 116560313385092)) (node (lf 11806208975238779568160) (lf 127550328799300) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 35736342749209) (lf 135805658841168) (lf 35736342749209) (lf 35736342749209)) (lf 14966972615) (lf 2023639) (lf 963877533915988008)) (node (node (lf 15906218125) (lf 990868890010124300) (lf 15906218125) (lf 15906218125)) (lf 68725718556701) (lf 9408965512754617893054) (lf 131956429316192))) (node (node (node (lf 11208302727) (lf 7084360464600666636328) (lf 11208302727) (lf 11208302727)) (node (lf 68723839311931) (lf 8707709964190497603610) (lf 68723839311931) (lf 68723839311931)) (lf 131407277777123) (lf 3350935)) (node (node (lf 10268893321) (lf 1144046261780856928) (lf 10268893321) (lf 10268893321)) (node (lf 1859779) (lf 1044957166320730192) (lf 1859779) (lf 1859779)) (lf 9372026984762365821102) (lf 102264246198330)) (node (node (lf 1008911880453079192) (lf 140746616209416) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6241820741) (lf 17114833147) (lf 1116999921649516590)) (node (node (lf 16174653609) (lf 122056126218266) (lf 16174653609) (lf 16174653609)) (lf 69825498701911) (lf 141304358969569) (lf 1144050657881211000))) (node (node (node (lf 7379454313395251101828) (lf 1144046258291195948) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106115557187765) (lf 990879885126303776) (lf 106115557187765) (lf 106115557187765)) (lf 132506789404873) (lf 3293515)) (node (node (lf 18143888236557) (lf 12013797408) (lf 18143888236557) (lf 18143888236557)) (lf 13490503816) (lf 2007219) (lf 878307490654584856)) (node (node (lf 11745419427) (lf 9395896332) (lf 11745419427) (lf 11745419427)) (lf 8120885333) (lf 114852675792889672658419772) (lf 109964250579008)) (node (node (lf 1466531) (lf 108864268189756) (lf 1466531) (lf 1466531)) (lf 70925010329693) (lf 3252619) (lf 1026943870007279712)))) (node (node (node (node (lf 1106053) (lf 864777994168942620) (lf 1106053) (lf 1106053)) (node (lf 4362543157) (lf 129755660517446) (lf 4362543157) (lf 4362543157)) (lf 141302345490593) (lf 3211553)) (node (node (lf 87970662154376) (lf 9150449853951027707962) (lf 87970662154376) (lf 87970662154376)) (node (lf 8523341855) (lf 1153024867290349628) (lf 8523341855) (lf 8523341855)) (lf 16846266603) (lf 3244397)) (node (node (lf 122606352326807) (lf 135802974158916) (lf 122606352326807) (lf 122606352326807)) (lf 1794187) (lf 16980549845) (lf 138551552344092)) (node (node (lf 1417261) (lf 891789696731480076) (lf 1417261) (lf 1417261)) (lf 14832853203) (lf 70927023726687) (lf 1008922877850550356))) (node (node (node (lf 4630585349) (lf 1026926274868150300) (lf 4630585349) (lf 4630585349)) (node (lf 4094124059) (lf 130856782774366) (lf 4094124059) (lf 4094124059)) (lf 7852630117) (lf 3359031)) (node (node (lf 5838725143) (lf 9372062987713613070400) (lf 5838725143) (lf 5838725143)) (node (lf 17248559295) (lf 1062970465587003460) (lf 17248559295) (lf 17248559295)) (lf 9298226494919463764140) (lf 3383707)) (node (node (lf 10625756967207516225560) (lf 8190984947447971807240) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 184724396580942) (lf 141303956283625) (lf 1116999921246863400)) (node (node (lf 1360147564766552102) (lf 8191345237617185357836) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 12839492372788973043740) (lf 70927023841345) (lf 131956697751652))) (node (node (node (lf 1122313) (lf 131954818482216) (lf 1122313) (lf 1122313)) (node (lf 33539064438813) (lf 1044919782925172762) (lf 33539064438813) (lf 33539064438813)) (lf 128108608413863) (lf 3522881)) (node (node (lf 12416393353) (lf 1144052859924365436) (lf 12416393353) (lf 12416393353)) (node (lf 11953940565910645915652) (lf 8781650099156684619868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194349) (lf 13423370384)) (node (node (lf 124256760676515) (lf 74772159954952) (lf 124256760676515) (lf 124256760676515)) (lf 1761367) (lf 17114816747) (lf 963877534721294388)) (node (node (lf 16174817449) (lf 140747824168986) (lf 16174817449) (lf 16174817449)) (lf 140202833862871) (lf 141304358772929) (lf 98965710602268))) (node (node (node (lf 1155211) (lf 1080966177230372916) (lf 1155211) (lf 1155211)) (node (lf 139100906021037) (lf 990879885126402080) (lf 139100906021037) (lf 139100906021037)) (lf 132506789388489) (lf 3244369)) (node (node (lf 51129237069837) (lf 974916) (lf 51129237069837) (lf 51129237069837)) (lf 15570903176) (lf 2056403) (lf 1008913529116033048)) (node (node (lf 8486285992611741450374) (lf 129751768203276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8120885273) (lf 139105067180221) (lf 1026927930309902400)) (node (node (lf 12685090997) (lf 127555966140476) (lf 12685090997) (lf 12685090997)) (lf 6510338081) (lf 3211529) (lf 136355549151352)))) (node (node (node (node (lf 1138823) (lf 837764092583575580) (lf 1138823) (lf 1138823)) (node (lf 8120639529) (lf 14898937936) (lf 8120639529) (lf 8120639529)) (lf 1153045214564941984) (lf 3227941)) (node (node (lf 1728659) (lf 954873085050912832) (lf 1728659) (lf 1728659)) (node (lf 12819325103) (lf 8781641074365243818044) (lf 12819325103) (lf 12819325103)) (lf 68726792429613) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 127555362160708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15906480269) (lf 16443416757) (lf 131954482855966)) (node (node (lf 4094009357) (lf 1044912086343778316) (lf 4094009357) (lf 4094009357)) (lf 16846151899) (lf 141304358756543) (lf 1135023667417153620))) (node (node (node (lf 9463472261) (lf 1008922871206674460) (lf 9463472261) (lf 9463472261)) (node (lf 1126004373065261234) (lf 140753058660456) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1099008067021611234) (lf 3506487)) (node (node (lf 10671546515) (lf 131956697792612) (lf 10671546515) (lf 10671546515)) (node (lf 12953526433) (lf 1071978764487606340) (lf 12953526433) (lf 12953526433)) (lf 69826438291503) (lf 83572548526104)) (node (node (lf 123705863954577) (lf 9127362568) (lf 123705863954577) (lf 123705863954577)) (lf 184724396580942) (lf 9445854497302812360888) (lf 109964250415148)) (node (node (lf 11745468585) (lf 9445732841830971326476) (lf 11745468585) (lf 11745468585)) (lf 139103322218709) (lf 70926889590881) (lf 131956831969382))) (node (node (node (lf 1188972293469052932) (lf 8264952087519248678956) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 68723839311925) (lf 9445624763136495632410) (lf 68723839311925) (lf 68723839311925)) (lf 9076843046387410583718) (lf 3227973)) (node (node (lf 50031738707987) (lf 12013633548) (lf 50031738707987) (lf 50031738707987)) (lf 12027736546106338197510) (lf 16175177961) (lf 123158389719136)) (node (node (lf 6778429485) (lf 1044909887320621064) (lf 6778429485) (lf 6778429485)) (lf 118211661586583) (lf 16846119099) (lf 1116999922052169780)) (node (node (lf 1080959579624636560) (lf 10738073632) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 140202699579551) (lf 141303956250817) (lf 131954281414720))) (node (node (node (lf 147337511018500) (lf 1080969475765305396) (lf 147337511018500) (lf 147337511018500)) (node (lf 864795044787683500) (lf 1153009474127659040) (lf 864795044787683500) (lf 864795044787683500)) (lf 136905372803241) (lf 3211609)) (node (node (lf 51131384602653) (lf 2023504) (lf 51131384602653) (lf 51131384602653)) (lf 876611) (lf 9224480056518695862450) (lf 107213658325020)) (node (node (lf 11342766217) (lf 693631313797922828) (lf 11342766217) (lf 11342766217)) (lf 8120967193) (lf 141304224653501) (lf 1135014321366990912)) (node (node (lf 1515699) (lf 13288128580) (lf 1515699) (lf 1515699)) (lf 6510321745) (lf 3195149) (lf 1144050654458658936)))) (node (node (node (node (lf 1335435) (lf 131952938418204) (lf 1335435) (lf 1335435)) (node (lf 12416622745) (lf 17180917840) (lf 12416622745) (lf 12416622745)) (lf 15504023779) (lf 3195179)) (node (node (lf 116558434287748) (lf 1117002671636545600) (lf 116558434287748) (lf 116558434287748)) (node (lf 17114325167) (lf 999907975236206660) (lf 17114325167) (lf 17114325167)) (lf 1639378441399468076) (lf 3408249)) (node (node (lf 1318945) (lf 120958292295760) (lf 1318945) (lf 1318945)) (lf 7449747535) (lf 974935) (lf 878300894658461736)) (node (node (lf 7315365933) (lf 8117459182130410602508) (lf 7315365933) (lf 7315365933)) (lf 1810525) (lf 9445881521099734106334) (lf 1117010368419266646))) (node (node (node (lf 1543577607) (lf 7084360459103108497438) (lf 1543577607) (lf 1543577607)) (node (lf 1548349) (lf 720660608143589402) (lf 1548349) (lf 1548349)) (lf 134156258181349) (lf 3522875)) (node (node (lf 7895918115861830975622) (lf 9150593983432754987092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 565315) (lf 8781650087062056714310) (lf 565315) (lf 565315)) (lf 140203773452463) (lf 107213659177000)) (node (node (lf 123708011454617) (lf 122054918258696) (lf 123708011454617) (lf 123708011454617)) (lf 14698586323) (lf 2056315) (lf 1144021519279570988)) (node (node (lf 12953444497) (lf 10335322138) (lf 12953444497) (lf 12953444497)) (lf 1135030266232520908) (lf 14167680482238421270592) (lf 136355549569144))) (node (node (node (lf 110512261177481) (lf 9150422824656682041388) (lf 110512261177481) (lf 110512261177481)) (node (lf 68723570810925) (lf 846764695439769632) (lf 68723570810925) (lf 68723570810925)) (lf 57731273498665) (lf 3162439)) (node (node (lf 837756402512576650) (lf 135799081828364) (lf 837756402512576650) (lf 837756402512576650)) (lf 8486430125394151096454) (lf 2023669) (lf 136352529252472)) (node (node (lf 1368103) (lf 87970325725196) (lf 1368103) (lf 1368103)) (lf 1108003719927611542) (lf 70926889492573) (lf 131954483085370)) (node (node (lf 434227) (lf 129753110380576) (lf 434227) (lf 434227)) (lf 9371950412022486253726) (lf 9482770506746634698944) (lf 123158725263456))) (node (node (node (lf 918813498284261508) (lf 8265105214304626065460) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1135012671898681516) (lf 8781650066171335786528) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 8855486620552901755048) (lf 3277149)) (node (node (lf 1302559) (lf 15570722920) (lf 1302559) (lf 1302559)) (lf 1794253) (lf 8121131061) (lf 13422911516)) (node (node (lf 15637749897) (lf 720652911562194956) (lf 15637749897) (lf 15637749897)) (lf 6376104027) (lf 139104664395965) (lf 123158725681248)) (node (node (lf 2023609) (lf 15570108484) (lf 2023609) (lf 2023609)) (lf 53332555735073) (lf 3326221) (lf 1117002668952191000))))) (node (node (node (node (node (lf 548871) (lf 9150548914451132366872) (lf 548871) (lf 548871)) (node (lf 2023575) (lf 120959567364166) (lf 2023575) (lf 2023575)) (lf 70925010214945) (lf 3490077)) (node (node (lf 9731940489) (lf 1144046258828066868) (lf 9731940489) (lf 9731940489)) (node (lf 4228341807) (lf 1044938474622844988) (lf 4228341807) (lf 4228341807)) (lf 909419) (lf 3408231)) (node (node (lf 88521357615255) (lf 98417028759584) (lf 88521357615255) (lf 88521357615255)) (lf 1794243) (lf 16712114389) (lf 125357412614172)) (node (node (lf 163834346455084) (lf 7305757406889440149516) (lf 163834346455084) (lf 163834346455084)) (lf 8255168603) (lf 9445872513899808129212) (lf 138551888470140))) (node (node (node (lf 7158066364012550996100) (lf 109964048203804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16711622825) (lf 140752253354076) (lf 16711622825) (lf 16711622825)) (lf 59930430971973) (lf 3375413)) (node (node (lf 1237015) (lf 1117024661869101120) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601592) (lf 130849266335812) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9298240007368016167084) (lf 3219847)) (node (node (lf 35736342732825) (lf 1112519964743286878) (lf 35736342732825) (lf 35736342732825)) (lf 16040714439) (lf 2039929) (lf 1008913530189774888)) (node (node (lf 130304812884109) (lf 999876089399083020) (lf 130304812884109) (lf 130304812884109)) (lf 12839492374438441861204) (lf 2105473) (lf 1117015865977405536))) (node (node (node (lf 13355786375) (lf 7084387486198430908456) (lf 13355786375) (lf 13355786375)) (node (lf 33539064504365) (lf 8781496940485470027802) (lf 33539064504365) (lf 33539064504365)) (lf 128108608643271) (lf 3375425)) (node (node (lf 88520954929289) (lf 1144046262049292388) (lf 88520954929289) (lf 88520954929289)) (node (lf 1459221260487139394) (lf 1071978764487606352) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 9372026984762097385646) (lf 107214867136570)) (node (node (lf 1008911880453079184) (lf 693629113969360904) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14832804051) (lf 16980599019) (lf 1135014320159031342)) (node (node (lf 12953428113) (lf 127553684439066) (lf 12953428113) (lf 12953428113)) (lf 69825498701855) (lf 141304358969537) (lf 1144052856904466556))) (node (node (node (lf 7379454317793297612932) (lf 1080987067548958766) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 139101174472891) (lf 999887084515262496) (lf 139101174472891) (lf 139101174472891)) (lf 136904835915977) (lf 3342667)) (node (node (lf 33537319477275) (lf 16577200160) (lf 33537319477275) (lf 33537319477275)) (lf 127556839325832) (lf 2023651) (lf 109964250251288)) (node (node (lf 15503515811) (lf 120955675049996) (lf 15503515811) (lf 15503515811)) (lf 5839167513) (lf 114852675792889672658288700) (lf 954870336271843392)) (node (node (lf 1466515) (lf 12617121852) (lf 1466515) (lf 1466515)) (lf 53332690051105) (lf 3318163) (lf 131956428898400)))) (node (node (node (node (lf 1138821) (lf 864783491727163420) (lf 1138821) (lf 1138821)) (node (lf 8120639541) (lf 130855172161606) (lf 8120639541) (lf 8120639541)) (lf 141302345474209) (lf 3277089)) (node (node (lf 1204243) (lf 1080987068354265146) (lf 1204243) (lf 1204243)) (node (lf 12953575611) (lf 8117459208518689669180) (lf 12953575611) (lf 12953575611)) (lf 16040943843) (lf 3309933)) (node (node (lf 122608365609119) (lf 12013142084) (lf 122608365609119) (lf 122608365609119)) (lf 8634058124478226382986) (lf 16980549813) (lf 139651063988252)) (node (node (lf 499757) (lf 76971183210508) (lf 499757) (lf 499757)) (lf 16846135515) (lf 115457138711704186634616894) (lf 1026937276360065108))) (node (node (node (lf 106501) (lf 1035933474257109020) (lf 106501) (lf 106501)) (node (lf 94905178124558541550665754) (lf 140752387571806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7315693637) (lf 3408183)) (node (node (lf 10268893331) (lf 1008923977697722454) (lf 10268893331) (lf 10268893331)) (node (lf 12953559201) (lf 1071977664975962180) (lf 12953559201) (lf 12953559201)) (lf 9298240007367613317292) (lf 3408255)) (node (node (lf 10625756967207516209176) (lf 84671522357256) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 184724396580942) (lf 136905641238713) (lf 1135014319756378152)) (node (node (lf 16040452263) (lf 8560280119092047478796) (lf 16040452263) (lf 16040452263)) (lf 12839492374438441811996) (lf 70927023808609) (lf 1117018065000661092))) (node (node (node (lf 1188963496369373188) (lf 6862999537914772619308) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 68723570860061) (lf 1062934181703090202) (lf 68723570860061) (lf 68723570860061)) (lf 131407143526599) (lf 3547567)) (node (node (lf 101715631349897) (lf 12013600776) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630279) (lf 9445732885811436437596) (lf 1630279) (lf 1630279)) (lf 16175194345) (lf 116561319952468)) (node (node (lf 3557138473) (lf 1071931485487398920) (lf 3557138473) (lf 3557138473)) (lf 6376054855) (lf 17114816731) (lf 1008913530995081268)) (node (node (lf 16174620817) (lf 103364830920736) (lf 16174620817) (lf 16174620817)) (lf 123710025162911) (lf 141304224751857) (lf 138548129792028))) (node (node (node (lf 1269899) (lf 9150422829054728552500) (lf 1269899) (lf 1269899)) (node (lf 106115557138605) (lf 999887084515360800) (lf 106115557138605) (lf 106115557138605)) (lf 136904835899593) (lf 3260753)) (node (node (lf 51131384569883) (lf 2023492) (lf 51131384569883) (lf 51131384569883)) (lf 745551) (lf 1859795) (lf 131954482806808)) (node (node (lf 1384489) (lf 130851279847436) (lf 1384489) (lf 1384489)) (lf 8120967253) (lf 139105067049149) (lf 1035935129564659776)) (node (node (lf 16443220149) (lf 129754989428796) (lf 16443220149) (lf 16443220149)) (lf 70925010329681) (lf 3227913) (lf 138554572406908)))) (node (node (node (node (lf 1204359) (lf 864785690750451740) (lf 1204359) (lf 1204359)) (node (lf 8120639513) (lf 15570108496) (lf 8120639513) (lf 8120639513)) (lf 140752589668512) (lf 3309861)) (node (node (lf 10403111059) (lf 963880284305670208) (lf 10403111059) (lf 10403111059)) (node (lf 12819325087) (lf 8707908141265799938108) (lf 12819325087) (lf 12819325087)) (lf 1639370194860933164) (lf 3391859)) (node (node (lf 999903581619609754) (lf 135805256138820) (lf 999903581619609754) (lf 999903581619609754)) (lf 1695823) (lf 991351) (lf 1116999920575774750)) (node (node (lf 7315365933) (lf 1062926485121695756) (lf 7315365933) (lf 7315365933)) (lf 14967070875) (lf 140204578824415) (lf 1008923977362178134))) (node (node (node (lf 1122437) (lf 1008923970718318620) (lf 1122437) (lf 1122437)) (node (lf 9224227824150620029082) (lf 130857722298476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 129757943210210) (lf 3359035)) (node (node (lf 14429642899) (lf 136355549610104) (lf 14429642899) (lf 14429642899)) (node (lf 17248559289) (lf 999907975236288582) (lf 17248559289) (lf 17248559289)) (lf 140203907735783) (lf 107212585435160)) (node (node (lf 123708011454623) (lf 108860778528776) (lf 123708011454623) (lf 123708011454623)) (lf 22549364817) (lf 1153058410315284664) (lf 1026927928967725100)) (node (node (lf 12953444525) (lf 8707908114877520871436) (lf 12953444525) (lf 12953444525)) (lf 9298167940976811344076) (lf 70926889590849) (lf 1117019164512288870))) (node (node (node (lf 84122371432581) (lf 9150395803058917769260) (lf 84122371432581) (lf 84122371432581)) (node (lf 35738221912093) (lf 1062934181703188506) (lf 35738221912093) (lf 35738221912093)) (lf 9076870067985174806694) (lf 3260741)) (node (node (lf 10404368998033204142098) (lf 9396215820) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 113812943986823) (lf 17248952557) (lf 125357412974692)) (node (node (lf 1315079681447624708) (lf 1071931485487497224) (lf 1315079681447624708) (lf 1315079681447624708)) (lf 122609976533143) (lf 9372081034554964132026) (lf 1135014320561684532)) (node (node (lf 1080969475363537040) (lf 120957017227296) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 9371954918371161194702) (lf 141303956119745) (lf 1116998270368809024))) (node (node (node (lf 147337511141389) (lf 9150449850652492824628) (lf 147337511141389) (lf 147337511141389)) (node (lf 1135012671898730676) (lf 8191345248612301635616) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 132506789159081) (lf 3227993)) (node (node (lf 51131384569869) (lf 14765416540) (lf 51131384569869) (lf 51131384569869)) (lf 1486246157188972610) (lf 2007157) (lf 107214463729692)) (node (node (lf 15637749927) (lf 8191048000041778364428) (lf 15637749927) (lf 15637749927)) (lf 1549304248956272724) (lf 141304224522429) (lf 1144021520621748288)) (node (node (lf 1564857) (lf 655428) (lf 1564857) (lf 1564857)) (lf 8657838173) (lf 3244301) (lf 1144052853481914492)))) (node (node (node (node (lf 1597579) (lf 864790088797028380) (lf 1597579) (lf 1597579)) (node (lf 16711622837) (lf 122060555403356) (lf 16711622837) (lf 16711622837)) (lf 15504007331) (lf 3244331)) (node (node (lf 116560313385106) (lf 8265096213702441074752) (lf 116560313385106) (lf 116560313385106)) (node (lf 17114325151) (lf 1044943972181000260) (lf 17114325151) (lf 17114325151)) (lf 139104396091627) (lf 3424633)) (node (node (lf 18144022470681) (lf 129749620490291) (lf 18144022470681) (lf 18144022470681)) (lf 6375989319) (lf 2040055) (lf 837761898996252712)) (node (node (lf 7315234829) (lf 8191246158425383026700) (lf 7315234829) (lf 7315234829)) (lf 68725718605853) (lf 9445881521099734106302) (lf 1135024766928781398))) (node (node (node (lf 2617319431) (lf 9150449838557864919070) (lf 2617319431) (lf 2617319431)) (node (lf 35738222026805) (lf 8707583863400931000346) (lf 35738222026805) (lf 35738222026805)) (lf 1892455) (lf 3195197)) (node (node (lf 1253401) (lf 9150593984532266614870) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 999920069864292432) (lf 581699) (lf 581699)) (lf 9372026984762366017742) (lf 107213927612460)) (node (node (lf 123708011454609) (lf 127552476479496) (lf 123708011454609) (lf 123708011454609)) (lf 14295916691) (lf 8523849851) (lf 878307492130979886)) (node (node (lf 16174817455) (lf 108861986488346) (lf 16174817455) (lf 16174817455)) (lf 1135028616763703500) (lf 141304359002361) (lf 138554572824700))) (node (node (node (lf 110512261243017) (lf 900825490133614636) (lf 110512261243017) (lf 110512261243017)) (node (lf 95509714830349899919622172) (lf 8707709967489032486944) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 66527500754985) (lf 3227975)) (node (node (lf 981871590588432522) (lf 1112497969007476748) (lf 981871590588432522) (lf 981871590588432522)) (lf 8486466157489704943750) (lf 2056437) (lf 138551552508028)) (node (node (lf 3154452519) (lf 103363488743436) (lf 3154452519) (lf 3154452519)) (lf 1108007568553853078) (lf 70926889492541) (lf 1116999922454822970)) (node (node (lf 483379) (lf 130852622024736) (lf 483379) (lf 483379)) (lf 1843297) (lf 9482770504547611443392) (lf 125357748519012))) (node (node (node (lf 7527046280383705464964) (lf 1080987067951611956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362592315) (lf 9445732852826087604256) (lf 4362592315) (lf 4362592315)) (lf 9150666052578913616040) (lf 3342685)) (node (node (lf 18144022454295) (lf 16577790056) (lf 18144022454295) (lf 18144022454295)) (lf 1925325) (lf 8389566549) (lf 13423370268)) (node (node (lf 128105521160329) (lf 8117288045344570212364) (lf 128105521160329) (lf 128105521160329)) (lf 6241869907) (lf 139104127525053) (lf 125357748936804)) (node (node (lf 1564851) (lf 15838576708) (lf 1564851) (lf 1564851)) (lf 70925010313249) (lf 3162395) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 548883) (lf 1080987066072563736) (lf 548883) (lf 548883)) (node (lf 9076653869361316282518) (lf 122059079008326) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 141302345490653) (lf 3359007)) (node (node (lf 10805715085) (lf 8265006138411358617658) (lf 10805715085) (lf 10805715085)) (node (lf 4228341791) (lf 1062952873400762428) (lf 4228341791) (lf 4228341791)) (lf 16040960235) (lf 3457383)) (node (node (lf 105014166282395) (lf 135800424103968) (lf 105014166282395) (lf 105014166282395)) (lf 1925315) (lf 16712114357) (lf 16107724828)) (node (node (lf 1342130966965370924) (lf 8117414146134136815628) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 6376087579) (lf 9445872510601273245884) (lf 139651400097918))) (node (node (node (lf 872488965) (lf 954868679756480540) (lf 872488965) (lf 872488965)) (node (lf 16711622809) (lf 127558247841886) (lf 16711622809) (lf 16711622809)) (lf 7315726437) (lf 3391797)) (node (node (lf 2080579607) (lf 1135039060378615872) (lf 2080579607) (lf 2080579607)) (node (lf 96718788228421268288241696) (lf 999920069864292420) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8855504637150434525356) (lf 3391869)) (node (node (lf 53330676293661) (lf 76974940848136) (lf 53330676293661) (lf 53330676293661)) (lf 16040845519) (lf 8658034793) (lf 1026927928699289640)) (node (node (lf 129754989961356) (lf 1044912086343876620) (lf 129754989961356) (lf 129754989961356)) (lf 12839366271999406669852) (lf 70927023841401) (lf 1135030264486920288))) (node (node (node (lf 13355901063) (lf 900825489865179176) (lf 13355901063) (lf 13355901063)) (node (lf 33539064504349) (lf 891797393312874522) (lf 33539064504349) (lf 33539064504349)) (lf 131407277777095) (lf 3408193)) (node (node (lf 10805780617) (lf 1135043461646352504) (lf 10805780617) (lf 10805780617)) (node (lf 1459212463387459588) (lf 1153043558988234832) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132507192107241) (lf 107215269789760)) (node (node (lf 8265006124671624741008) (lf 846751501300236296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16443482325) (lf 16980599003) (lf 878307492533633076)) (node (node (lf 16174817453) (lf 129752707727386) (lf 16174817453) (lf 16174817453)) (lf 105785658228184424664186958) (lf 141304358904033) (lf 109961364504600))) (node (node (node (lf 7379454317793767399558) (lf 7084387492795500675124) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103916399665325) (lf 1044923081460056096) (lf 103916399665325) (lf 103916399665325)) (lf 128108608430249) (lf 3178833)) (node (node (lf 51129505521691) (lf 557107) (lf 51129505521691) (lf 51129505521691)) (lf 127556839325832) (lf 2023635) (lf 954870333587488792)) (node (node (lf 11745419399) (lf 122055186694156) (lf 11745419399) (lf 11745419399)) (lf 8120967255) (lf 141304224768221) (lf 963877535526600768)) (node (node (lf 1482805) (lf 120958896275516) (lf 1482805) (lf 1482805)) (lf 6510338129) (lf 3547567) (lf 1135032460087623780)))) (node (node (node (node (lf 1204357) (lf 109962437394460) (lf 1204357) (lf 1204357)) (node (lf 4362543145) (lf 140750776959046) (lf 4362543145) (lf 4362543145)) (lf 140752589668572) (lf 3326241)) (node (node (lf 1237139) (lf 1135039059975962682) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 1062952873400860732) (lf 12953575583) (lf 12953575583)) (lf 16846282987) (lf 3342701)) (node (node (lf 855771900802187414) (lf 16576544836) (lf 855771900802187414) (lf 855771900802187414)) (lf 15906611405) (lf 16443547861) (lf 878307491057238046)) (node (node (lf 368653) (lf 990868890010025996) (lf 368653) (lf 368653)) (lf 14832853147) (lf 141304358985951) (lf 131955624009812))) (node (node (node (lf 4630618117) (lf 1144019866924613660) (lf 4630618117) (lf 4630618117)) (node (lf 138001394393243) (lf 129757942218856) (lf 138001394393243) (lf 138001394393243)) (lf 130307766132963) (lf 3424567)) (node (node (lf 10671562903) (lf 1117010368754810966) (lf 10671562903) (lf 10671562903)) (node (lf 17248559293) (lf 1153042459476590660) (lf 17248559293) (lf 17248559293)) (lf 1957999) (lf 3539327)) (node (node (lf 106113677910169) (lf 87970057289736) (lf 106113677910169) (lf 106113677910169)) (lf 22549241934) (lf 141303956185273) (lf 878300894926897196)) (node (node (lf 16040583343) (lf 8781641047976964751372) (lf 16040583343) (lf 16040583343)) (lf 123709890978005) (lf 70927023808577) (lf 1135032463510175844))) (node (node (node (lf 1188972292462395396) (lf 7084360466799689891884) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35738221977645) (lf 1071941381092048922) (lf 35738221977645) (lf 35738221977645)) (lf 131407143297191) (lf 3178821)) (node (node (lf 828750302635278472) (lf 16577003528) (lf 828750302635278472) (lf 828750302635278472)) (lf 12027736550504854511682) (lf 17248952559) (lf 117660831580246)) (node (node (lf 6778363945) (lf 990866690986868744) (lf 6778363945) (lf 6778363945)) (lf 52232641470535) (lf 17114816699) (lf 1026927929504596020)) (node (node (lf 16174817425) (lf 10737975328) (lf 16174817425) (lf 16174817425)) (lf 123710025097375) (lf 141304224751841) (lf 810742500590780460))) (node (node (node (lf 1155085) (lf 900825490670485556) (lf 1155085) (lf 1155085)) (node (lf 139101174472885) (lf 1044923081460154400) (lf 139101174472885) (lf 139101174472885)) (lf 136904835899561) (lf 3293521)) (node (node (lf 33537319477261) (lf 13289021510) (lf 33537319477261) (lf 33537319477261)) (lf 876623) (lf 1859763) (lf 1116999920173121560)) (node (node (lf 3825541129) (lf 140746884644876) (lf 3825541129) (lf 3825541129)) (lf 6510256153) (lf 141304224719069) (lf 131954483134528)) (node (node (lf 1098981675520925874) (lf 130854501072956) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 53332689952801) (lf 3326217) (lf 139654084034686)))) (node (node (node (node (lf 1597575) (lf 1008900880973791260) (lf 1597575) (lf 1597575)) (node (lf 12953526453) (lf 15838576720) (lf 12953526453) (lf 12953526453)) (lf 140752589652128) (lf 3326245)) (node (node (lf 14295670937) (lf 1008916280579457088) (lf 14295670937) (lf 14295670937)) (node (lf 17114325179) (lf 108857020432452) (lf 17114325179) (lf 17114325179)) (lf 1639378441399517228) (lf 3539315)) (node (node (lf 999903581619609750) (lf 135805658841156) (lf 999903581619609750) (lf 999903581619609750)) (lf 5436465223) (lf 1040503) (lf 1135014319085289502)) (node (node (lf 7315234829) (lf 1152998479011282956) (lf 7315234829) (lf 7315234829)) (lf 14698569883) (lf 140204578693311) (lf 1026938375871692886))) (node (node (node (lf 1155205) (lf 131956428505116) (lf 1155205) (lf 1155205)) (node (lf 1126003273486450842) (lf 140753327095916) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 134155989721314) (lf 3440955)) (node (node (lf 10671546503) (lf 8265105231896812109908) (lf 10671546503) (lf 10671546503)) (node (lf 17248559265) (lf 1044943972181082182) (lf 17248559265) (lf 17248559265)) (lf 132507192058031) (lf 13087408156)) (node (node (lf 106113677861009) (lf 9127460872) (lf 106113677861009) (lf 106113677861009)) (lf 5839167571) (lf 1121531563521933496) (lf 131954482970668)) (node (node (lf 11745468561) (lf 87971265249306) (lf 11745468561) (lf 11745468561)) (lf 1008927827197329612) (lf 70926889394241) (lf 1135033563021803622))) (node (node (node (lf 92919001391241) (lf 7084387488397454164012) (lf 92919001391241) (lf 92919001391241)) (node (lf 68723839311901) (lf 1071941381092147226) (lf 68723839311901) (lf 68723839311901)) (lf 1908841) (lf 3293509)) (node (node (lf 10404369013426501156891) (lf 16577036300) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 127008023060679) (lf 17248952553) (lf 126456924602470)) (node (node (lf 1315106069726691332) (lf 8707854069482969071624) (lf 1315106069726691332) (lf 1315106069726691332)) (lf 1108007568553951430) (lf 2072701) (lf 878307492936286266)) (node (node (lf 1080969475363504272) (lf 122056528871456) (lf 1080969475363504272) (lf 1080969475363504272)) (lf 8265145767599913156766) (lf 141303419248833) (lf 1135012668878323776))) (node (node (node (lf 1206988891270258692) (lf 9371810779537410097204) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1135012671898730668) (lf 9445723845626832846880) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 136904835670185) (lf 3178845)) (node (node (lf 10478164998020239958042) (lf 16577691740) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1695949) (lf 8389599349) (lf 107214866432028)) (node (node (lf 12416524425) (lf 8707556834106585333772) (lf 12416524425) (lf 12416524425)) (lf 1549291054145634328) (lf 139104664527069) (lf 116561655914580)) (node (node (lf 1515687) (lf 14764703812) (lf 1515687) (lf 1515687)) (lf 6510321697) (lf 3260685) (lf 963880281621315608)))) (node (node (node (node (lf 1335443) (lf 1008905279020367900) (lf 1335443) (lf 1335443)) (node (lf 12953526425) (lf 127558113624156) (lf 12953526425) (lf 12953526425)) (lf 8634112179769926238370) (lf 3309867)) (node (node (lf 954862087250788484) (lf 8265105220901695832128) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1581121) (lf 120952453726276) (lf 1581121) (lf 1581121)) (lf 139104396091621) (lf 3449251)) (node (node (lf 35736342749213) (lf 129754385449040) (lf 35736342749213) (lf 35736342749213)) (lf 7449731143) (lf 2089207) (lf 878307491728326696)) (node (node (lf 12684992653) (lf 8560181039900245147660) (lf 12684992653) (lf 12684992653)) (lf 68725987057749) (lf 9445881521099733975230) (lf 1026943873429831776))) (node (node (node (lf 4764803079) (lf 1080987066475216926) (lf 4764803079) (lf 4764803079)) (node (lf 35738222026797) (lf 846761396904886298) (lf 35738222026797) (lf 35738222026797)) (lf 61029942616135) (lf 3277117)) (node (node (lf 2214797321) (lf 1117024664016584800) (lf 2214797321) (lf 2214797321)) (node (lf 1630403) (lf 1044956066809086032) (lf 1630403) (lf 1630403)) (lf 9372026984762366017710) (lf 107214061830190)) (node (node (lf 864779649745617040) (lf 129751499767816) (lf 864779649745617040) (lf 864779649745617040)) (lf 1744981) (lf 8389615675) (lf 109964250431534)) (node (node (lf 12953428137) (lf 10335420442) (lf 12953428137) (lf 12953428137)) (lf 1135030266232471756) (lf 141304359002337) (lf 139654084452478))) (node (node (node (lf 6198790635083801870468) (lf 9371810775139363586092) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95509714816837451367415836) (lf 891800691847757856) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66527500738601) (lf 3162443)) (node (node (lf 981886983751221386) (lf 98415686582284) (lf 981886983751221386) (lf 981886983751221386)) (lf 128106595147913) (lf 2007267) (lf 139651064135806)) (node (node (lf 6912548903) (lf 9395798028) (lf 6912548903) (lf 6912548903)) (lf 9076798001593970114710) (lf 70926889361469) (lf 1135014320964337722)) (node (node (lf 1482931) (lf 140748226822176) (lf 1482931) (lf 1482931)) (lf 6510338141) (lf 9482761497348356702400) (lf 16107765904))) (node (node (node (lf 918828891648401546) (lf 9150593965840568942644) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362592303) (lf 8707908125872637149216) (lf 4362592303) (lf 4362592303)) (lf 1925227) (lf 3162463)) (node (node (lf 52229017165851) (lf 15839158380) (lf 52229017165851) (lf 52229017165851)) (lf 1695939) (lf 8389566517) (lf 116561319460892)) (node (node (lf 1044936279962468488) (lf 8191075021639542636556) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8255152219) (lf 9445872513900345131228) (lf 126457260564582)) (node (node (lf 1466519) (lf 15972810820) (lf 1466519) (lf 1466519)) (lf 8657838161) (lf 3277083) (lf 8265096191712208519192))))))
set_option maxRecDepth 524288 in
private def p18080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x894588441b88c2106a2c3c06d0b0d2b4e28e8b00959f147457f46738a3a19ca400c51d1001036e03680da81bf01b406f40e180da038216ec2bf05b9168e15f8ace8b37147c2cd423783c208da2d0c51f0b45167628f859c81bb01b406e407f80d601fa040c06b010101e603580788a6f147429b45338a3a14ca298c51d0a61115628f85a082d314840b444518a42115220fc52108a10b6615f82d883c70b0c20f414b83c6052a03ec06b00f901ee035807a9007148c56943578a460d5a1afc52306bd0d66291835886bb148c1ae446f88de200a2f5c6510bd5178e15d85e2871b0c94186438b871a0e2a5d1c17702e6041c082820686030bdc18083b6974310345cfc2b7173d126e213849a973f02245cec0c702912e460638b9097370acc5ca45e3805e06742f14b9580822e525ccc19d00e52e5e15481af03ad11ee21e847a80d3020c0344b958086081a5c8cb9101352e4e01680709723005402f45ef8d161252034c06b062200cc03d40678c8617ba005c067001601a25c7c5090b012b962b083a8958b00fc5c3462d83e21364572862c956b086404c438b871613ca51dcab5063a0c7c5624973947603bc4b94a3b92f603a451d46018bca18022f9c6a50be52e36160830c95172a0c2ad8a8a95ab078456a46918ed21dd42d687708cf719ec34886548a9b15342cf4b8b8ac2125a5c4c03500bd08d60f0829504692e1e05f804c970b078411a4b7989e62de4161830c9707180430fc6810c3e062234ac69509b12e0601b8b7f81220282304c6830c1125ce072897284bb039412e4b7d817e00025bdc2ed06860cd41d386898cf219a2029c6890d4a19a2028c02f16ae01ca000c0530002014258ec34316392c260358b0896472bf42128b2284670784119460f8c86183a590c52316412de6247848d09e52cee1c48b3a95730c6450345e3885a178a55acabb15720c8455a4abb86360c6455d4b4788162d1a2ccc59907b12dde2c884c296eb15241194b73858613ca31ec6a50c792dc61f183a896df031c0304b6d8352061231fc6910c7d0976115825c8bf7190c2fd460d8d22183233cc6a50cf10d6e291835a96d719a45b4c40106692d9e34486a516a52d961ee8334830f0bbc0d4822b030d2d8e1c48591080e0f625b0c3f906692d7e202833496bb03cc1d44b5b80da02442c34add804e2b725acc3ff06692d5e2fd86430ce20cd25aac02700e52d4e334833495bb0bbc56e4b518a46147c1ed4b4f8a46147c1ea4b4d85fa0bdc22384cd098114b629684f29697009c0274b49862e27ca2ffc6910bfd25e62008978968f16441ec4b4587e6259256ecadd00e52d0e0f281e300492b7656e849696830fcc2008a74967f0c644fc43f58d02187c0c2417d82fa0fd41f383f315990fd60be8ac107be2b1a0bec3e907fe0fd455e406582fa032c0324b3d82be1102346c6810d19088e11180ce8c57147c14b862a8b3f147c2cf41ef83c2099c0f74b3b88120eea59cc0730bf6190c338832e8ccb199417a4b378ca219a259ac02f166701cc598c32d0c6b17ec32186708a6b147429a46038c6a1aac30180f69607147458145ed8d3217b229cc51d044211c429c4b2f8a3a14e2596c6a50d112ba628e8ae89657089c5744b2988e62c92116c1dd01a208b2593c1dd04592c9628e82250a651946352865096471a2c16440d581aa17f42f84b1d857600bc58e8070960711dc5814b2186720d6a58fc2bb00e62c761638b1b8bf6190c32c4b198cfe1a8c33346298d3e18a258bc6ab0c692c5628680a0962710bc2794115822a07a2322c51d044a1912588c51d08de14ca571c51d0c891a7614d84c083d3076c0f446938a3e150c2cd423983c2153c11c464b95c607a2313c69f0d390456313869a8223044410081148b0714342c145e78bce192a343c6930d0d106e28e8503083607dc29944538a3a141c10e85328837106c22946278d52189a315c54f0b3d17a62f4862b03e11916280853285471914151484583c22112587c1e10a3e153c2794ad783be07ba422c54f15ad161e1c780dc8b0b161c26e858490872034421824710892c360f08549046d200e28e8503100108c60f08230887714744014435886a137c21d48c7914a231c2d588c89617143c2194b0780d62c1a15ac0cf021a081a155c2b50556081a345c68b0ca71a643294b0986222c1e01b807a8ce7088429c46238ca21a9433941ab835607c4311869f0c5d0b6e15f82da960b1474581c2250a71202626e84eb0691201611180b1019d200611285368fff1ffc400880506c22022580c2270a71200e11385368fff1ff440183630ffd1ff61b3836d0ff92bfe28185308c331a8c30c45e380e617d42f1865305912bf6212849495f717dc57cc6910cf52bde15d842d05912bd615d842d00620b222f2c5e50c3d2bce063809895e300c415d82c902b22bbe32b86158d0218521c8c39109e5186e352861a95db0e541864613805a184c0394aeb807e013a574c5010a692b9e214815695cb1aa434a465b8d46196a571c1f10c4a1aac3154ae18c321a8c2f84adb853a150c56d4adf818a081a2fec6a30bf92b7634686810bf1184e0ab85f50d32184a1cfc39f09fa159256dc51f07a216fc2cf4ad9864e131256bc29704712b5614b854f046905a60b4845495a702c41ac4ad182f205d41034acf808e0b72220c4190881) (ReplayFast.packedGroup 6 0x31b62bb856f146d2fe60cc8072913315f42bd84328aff0ecc285857e909f0f4414e8454902b2054214842d145d20564fe842713f51786188808085d3145410a80a70bc1017602e847505d1204e12a82590496219a408c813109e204411e8814909f204c1208247109d21361f3832c9027204c426825110ad211e44d889908be211a5d4c02b175201325ebc2c911632cdc196404d80560132457c02f00e515d62ba83b88cdb10b421389928bff17fc33648ad899231121c5c42f07151fee0178bd68ff310b44da47f78fee22b43fc83670ff522b61b5836911611fde45687f706e622ba58fc3e7117b0c6419948bb966e0cba45cc4fb17f122de0178b1e8fff148428f84bc8d071ffc34188b706d20d9445d48b791720dbc45e468386e21a0c1b588b698d7212c459845f116931a6240831b0c61319e3348616983b307419842f586f60c6417a43bf8bea17cc3298669058e0cb419f83dd07730ee417d83be98cb0fcc1964c63805e30ca630caf90759151e019854698bf0ab40ea4c5d819a2ef21d5c67b0755316e163867b074d3166063803505520ab41598b75172a023c5de4c5786262c1a065c0cb03d602625dec08917793156241818885a300fc1684c5387e60d0c1968c51966e0b1a5fac02f00e1151e1898bf4895b11542cd81f509ba14d2252c4a505fa12b20b1c0251686058c10345458a8a151c1864c4f844e033a626c45908811a9616f80450d4920062ee85db0a022002625c5430b7e15fa624c28d1709159627e83a30ac90a9e2d58283054d311e26e84e107960d64100859e963312d422a43c786562c641e34c45890e12a2621c5430b3d2dc61bd8b7080ff021c03f4c4187120c9c1864c3f805a2e6261ec31b065d2b662c88ad88c6b03c431a861698770fe41954be5890e2f941864bf797ee2d1a61cc309094d30de1c783b6986b0c241db4235880e08d260cc40118322e1a619c0f100e130c618b8401065a19ac01485ed1589306660c832c846b0c9c11a4c2f865a30b633485f3169530ae0848b469853147423c4c278ae210341dd8c258612128a611c109028930862f98c210cd20cb2610c03f0be217d432d85ed009a0da41684c1f856e076260ec6310ccd306e0438b0682af06440ab461787f60cb20abc483084e12540ab86170d1d2f660148bd90d323066033867095d72bac169461382e2063c3094c178ae20ed260ac65d0cd518d631a80709827014c34c4c118d3218d40394c0f87020bd2606c31713c52bae22d8aea96470aec5914c0b872a045a5cdc02b1735302624384c295df2bbc1644c0783521302577caef02ad06ae14281aa980b019c027414b82c6052a601c031085a0b2a600c80904652ffe08b81f9015e2dd25fec48305e92fee2c884bc97b7037c5ed80dc97f3083429442978a9e0a5c2ce4bf7852a037a5fac0850c47068c03e441d86c20b420b2c165083a052a1aec0b906b90dde163862306ed0c86190863097e72c6c03b4bcb868a2f2a5f8c0fb07b52fbe04880de97db0c3406f855104652fae1c4830c96c712140c2431f863e2d8a5f4c0cb17290e3615f838c97cf01241034aed80da0c3c24384c7064e2bb45f2c2c3177d2f8e240849497c30c3c2bb834707792f7e01780710bea194c5d84aed80da2bb25eec3bd01be2f6e14a868097b305c45754bd7963601c2352c3250d492f5601b8080871b121c1c64bd38626021c0d1807e978b141c5e242cf869a0b3a5e8c0990a26026a5e7c40d07750b3e18f843f059d2f36214807316372c6c1644bcb891612242794b7581322dd404d4bc9869a0b425e3c16d009d28ee2438325098e28ea5e2c21d0a69028e0f3809d8146003c04e4bc3859219642fd8b4b831e01ca2f5c02702e22ec42f58b4a97830e5c2794bbf861e128c5c6c5770ad20e2c5c684f2977b1a8c02f4bbb8ae2128a5dcc5f100ed168614b854f0b412c4e2188b1286730ce41ac4bb7890e132c2534adf890e131c25340cd819a2b7a5dac35501752eae1bd8baa976717ec0384bb188520b222a9c65b05a50f5632982c6846b16441ea40b78aa608d2059c207016602dc0124baf802a01825d6c083160d2eae1ef83a695db0c9c5764ba98bd60b225d3c21b15ad19960c286210cc92e96044817b03ad2e6e1a182c68d2f0e5434b4b898b22176a5bdc0c50d452dd62898ad696c710fc1694b478122037259ec2a917352cae0638b88962300bc1634b01890618c255dc3251477111c26047fd8182032410346b1864a0b62355c09101351aa6224816a8d4f153c14b82328d4b111c16d46a382e605dc10342b5815e0ad234fc3f316f51a6618b832e80cb00d40324697864e2d1a2ccc3270b311a5628c8b3c8d070dcc3fe44418a321102163c2bb058d0b2e15d82ca858b0aec16242c985760b22294c5150a51163628b858c859f0af416742d3857a0b4a168c2bd05a11a060f08b748c9b28ec18b8aba8c870c9c5b1463b8c9a18ea2f0c69f0bc1188632186208c2f190c30b42f58d4a0bd2308c6a50c21181634186048cff1aa434a46758d521a9a303c6ab0c0d198e34086b08c831a0432046618d3219d232ec6990cb918c6351863080131a8c004465f8d4619fa26cc69709b10bd633082f48c67198c17a46318cbe0bd20f8c63303e118be31881f08bc318bc0f840098bc2002257fc51d165514e62e9853888c3)) (q (ReplayFast.packedGroup 6 0xab40ec487b966e0b2230fc5f9090a187a43cc3ed066121de2be806090eb0b2424ecb3718790d4e0588353093914462888432820f00d443480c700862cf40834871806a031c355469d8d3a12f20a2c2a9028921be20483b6809b00fc0264209862e0822030c38f0779010e021806116f6018a021c04300820334351800a90db04241ca80dc90d300d45b74867844e14d242fc035172121760178c5290b717cc5c94859863222ec57a4857863231ba42ac0f11639214e214861290a30b045b945418a8217d2423c311108702441c78bdd168d20f60158c52906b00a441a45318a0a14c241dc4c106060a74247883987a2167a41ac17102ad20ce1ca8c2a906300fc41644c5980a196225fc12f10090c0e2628303097d20be1898080905b0c745e444f988aa18ac148827688bf13e422f82130a5107a627f81e8905711cc5824217842e20a62868ad6904f01b44e6822b136d209631481e8904314fc593481f85361152409c5ab0b1b14f42c64811821604345de42cb88420cfc16545378a0e14da407c28f057114de10e8536901b08742838ad68c7f09c41de425f81d208ac03b825f0c7e17da405c02d185d198e02984968c9715f42544633857e0b042d1460b8da61b4401245bb8b7a2ba22c3c505087515ee030847500bd15be2bd84f28a9b19ac5b445418bda2df228bc04500c513d6115818885e70bcc19744e1876602821cbc091168e0e5c2c3849d97a20d2404d42f38cd217cc1794467808a0b6a179c02d16950bc61568148820f041c09f400785e2001c17980d904562e0a082c19f00f1036611580ed01b1025604a810501b9100e1f088bc87d30c6c18c8ab287630bec61c4359805619a4333866b0ca2196c2f68aeb05910d0618d83308667121c1878c410a9a0c3212cc483032a08ac31982558bca3152128c03115ee195c2f2868d085a06442418af118aa12640f382290aae09e2127c0f307ca0dec572424b8662014c24a424780560b1a111c30f061212741de4209807e0b4a100c2c70cf60e920d5c3a9176619f209bc573094904861c48407182d03f60d5818880ab011c5f3405187fe0cca01ec57b0aee143463680550242142c01e89fd013a08044f680c1026e0ffc07e838918560ffc4e380e91052207c1278050840315dc50b41218aee08044b540fd8a1a142c28084e106b203f4090825110fe21e41b1887a8403021c02a4121914622741b1889e816f066403a4055807a31b428685770a1615bc2bd809d00aa0edc1c4838f13da143426e8209016e04841008871038a3124429824b10d1080612a887d0392214a090c4dd04a2091c12c8121110e2e1444b820103ea01640674121838a312442c40b78a1a140426e8223016e048443a82551102072442a4121838a312442a824b10d902de128824704b202dc0e28c4910b502de44580b70c5620f44558121078a29e2111c50d09ba16e42d68223048e09641a083b10c5622240e48856876322a40e4885e8683201462481cf05222242111c223100a073c1488884844721dc621862b053a219c41d80d1024228f2104c0fd08060fa453c40fd8a16140427088391066200c1b1883480ab15ec284850b0aee1434636803d0a02027418880550115015e2028b5717e9015602c80550142024402b8a5d13ca2624202880f1061015e02c805701fa29c44c08a3d07fe03a441840fd8542209407280ef12ed015e02c8057039e11f46358a2e807b1434285803d013902b65988070807b31b428685770a1614242b7857b0aae04e43058821007a2a1c15080fd150e088c0568805104903f6636857b0ade14242bb850d0aae142c3058139104200f454382a10446105417182eb100a0c8c233880d015b03bc07289951702293201ec5010af615bc28485770a1a31b41d884f50aae142c3058139104202f41ee84dd015a088c20a82e305d620141918467108e214462380b105ae0f340678479168e08245c28341066a19bc33586710cc617b430785bb025604b428b828b0a8224244a48a43009a034407e803d0c96219a2a0c50d102607244084341951e248448e8a5510860394413882b105e202c411882d06820a2c07e854102be18b620c862c90a3285c1918557066a19bc33886630c1e16ec095858917e1211e15089ec903b038c5fa40ad8a0215ec2b785090aee143463685570a16182c09c8821017a0f740568223100a224c40e882510a203bc072884710ba11f44da8b8114b12176437825903922172428c0bd1292211c54a885108f920761508949103a214601581c9066a19a433586510bda0b240008151029e2142449c57b0aee31b4410889305422792449c57b0ade04e42ab85010a12142c2bb850d18da0ec43058223100a138441088251136224c1b1889510060f345a38a8f01ca2952402c21f0571168e058835a844708040fa80ce815b04e42ab857b0a12142c2bb850d18da182c11180ad014200dc045446788ce088c40285a2904304e44ed460b827201543058a5d14e22d9433485f3104202144c080e916fe28f2410ca6917ea02144c0481d88fa31ac54a460b80aa182c4f680ef01ca02145bf8976901f038c5bf8a428c17016402b80bd07ba27b4150812d0c1618f4407881d104220ac0e2814d103120760a7815104c1203640e882b02a2203230cc619030531ce18b8c7188020cb2637c3ef0659) (ReplayFast.packedGroup 6 0x9b4064826703d60f74098840902762cd45ad89e91386061c0eb41eb913e0c3c0f5426d89a600bc03985f50ca60b242108a79187222dc19f809d101a11e423e82d7088e1a0c1ee8409166a09ae18d8a2a84cf227c448830f019204e40f5ca4d06020edc574830b06120e2423c88f9088a2efa0c1c42108f5050e14681d68147028c0c785e3028628ba0aac03501122e420a1c8b70bc6285c0a1802f00de01cc2f9866919162cd450b83430802288413389da82870c6c18b8a350d4a282a051c5e3145e063c01780a300ee17d432982c7059217cc33485ed0bc624fc0378a171916050c4ed808b16fa05b40a887c9034e05541a18a2082ab17e42f287cb04e209b41df81d705de2db20a1c5e3142e00bc05180770bea194c163833f00de32240aa8143034d05562f18a17005e028c03b85f30cd2322c40d40a38bc600bc0378a1700e6028c0d3818313b6038c07889c7144205545664183805e01cc2f98669116e0cfc2f18143144203ac20189c7106628a20a1c5f30cd217e42f28575146e29f451a814303060c6418b8a29141610241c48b4c830715d451b85f30cd201420aac5f90bca08a4135818905de0efa0a1c1a9030a0bbc02840a3805e178c50b8073014627b407780e901ea276c4e38a21159a20cc5ad8a29052a0c6434083be8147178c50b802f00e617cc3348c8b0bea194c164806f014605b40a8814313b6022c07180f103b21f3c4e38a2104c62b320a1c2ad02860742051c02f127e01cc2fa85ed0bf2185445b833f0002055405e80a282870ab401780730bf2179445b833f0bc6240447f81a9030a060c5b182ef045228d459a8273035e06b41ee83a103d61ff40a18a21040e15d40858a3707da28a2648c55f0759099e0448266990f108452142d985be0b62630c0891243031c01a800b18c2017a48ec4cb06560c6c51847f5923a0b22255c57d061e12ac6438309067e1fd44904c3d899630f451844ab8afa0c3c2554c8f8452155c13b44e789ce0d22646ca2314fa2892645c4cd187a28d2644ca21173624fa538c4d314e1321e2be822297d300d40318be90015320e0d68c82990b0abc0ec4c83835e081a640cae90a6a14141de4c7f88022cd263ec33507fe28e263dc66b16b131e615b84d717492ee619080f517710d661ac869898ef15745c14c758cde30f2637c42d17cd31b60268c3c94af156c5c1405580aa0d5416e43d587aa18724bbc51f06050ebe4bb849485672d6c52b4267806a031c0bd805f002a026404d804105660ab443e82f104ce075c09f8409075e037c14c811885672dd40d382b2969b2d341db4c6b8ca619ac53e4c6987fe1f92631c2d70d05177628e851f0bb9318602282e09293022416f804510d1025604a8ad081c325240704c5198a20cba28bc2df0a2d313e1a189e6989308a456689be8c3308ac07486191771310e1c783ba966f204c58dcb3706810fae2108b1a87930fac1e44c3986320f9c59a4c2b80e62dae2f98b6a98530a341328680984f194c40943ab86860eac5cd459988120e242cc4c15963e30544164c178ac203b41d44c058cd62c7a412c8250c6d2fc61148acc97cf0b24345c68b09312f7607d8b5a97930a4422a484d95ea194c335884c8aa3318432a42378aa208da5e0c22b11012ed616c82dd088e0baa168c0e501af08ac06b424786860fcc490404d8cd21944123866b0bda199c32d831705a20d940264bb3970a19a43288b9a972700ac18b8c52904708ac0728822970b0fcc19a4b838902125a5c0c3110779116e33f868508b52dfe1b58798916322c457a4b7b8b22101c2ee45ef885a17ba5b9c42d0f552dbe0188c52818700d4061808f01352d9634c8b57966e204a5a3caf50ca619ac6394b3d83522cc21e4c34d079122ee57a8317117502ee061808f01752cee57a86570bca2cc624181910309153601884290a9a0b222f7c4810bdd2c761c0825895ef2cdc58f454d8ca61532423c38115ed18fe5c08311071e09bc31f884695ef039c1d34aeb8702185c6348666879303fc1c383c895cb03bc0944acd871e2fba54ac2a102512a3e57d807684f70ab413d4a8785f60c242544223861e129411184aa94fb0c6c028461f805e03a4115861f00ed0ace159817903b129e60d08a718afa12921f0c3e107f229f252ec4291129296629082dc94ab06843254a4d861e128c18483b486b30c5c01f8358948721ec42b432186f6121419040d7870e03fc06b427983be078413c4a3d83ca078406f49b587de10145664989868622da4c0c18912ef0bbc196494987322f02490c2c7123b2cdc19a469f98c603c42f986690d3e185a484c31b10b922f631086709157137427484369147148c05c8206913f1484614489d861e15f459d489b8b161fba44bc0f10ff521d659b840286a710a443a40b5816a0d4a083c089020d010e0448042912b00c4577425f8326097a27cc69309f1224e18b861691230c3c613488b863630ea443c02b170d03661c080d8819700d4065481380622ec225fc0291761011e0238bb4851f0a3c25f46978506204a34ac087020915d62068574816302c4627410982121a5a22dc45b0d2917be2f782c884df0c445ea421784de085a2e7c5cf15fd22160588b2088c3140c2304881890a06223fac3dd0775019603285348fb31fcc3ec85b50fe921fe43d832e8c970c3c325487d8112))) (q (q (ReplayFast.packedGroup 6 0x28f227ac1e109ea2b3447044f58f8e233447088f511a601b430f88ef062e13d23e3c8e911a61cd6429808c8e5f068c01b882e8e3b05e45a542798afa09e21c6c30f07191b0e0ca80068d67009c617461f857e011430f40cf806e033c04c461f806a2d0a2fec1930c3d03662fe80d88d07064c5dc46818322220232ec0e3147d12ae1fb84aa8b27024411780de895703cc25542f58bbe176c2978593040d001600282f48c472b041f28ac68be315840ca8b828bdf00b460843ad816e2bec1d6457598262e0a195c401065515be0ca83be8adb216c33444f5805a18d21c5c4310715122e0718a48820b00dc08242b5861e0ad2029c88b00a6295a112c48b106105fe112817e89cb0c4c31144c3831a2f02255c5610759092e0c88483084e092a003c381000e096224ec0e9016d0b3e167848b8cba301223ec72f02a21cd2195c8bd065511ee20a88c2888b014c5f141d3833e074a1a9c03106a510762008b3687d7127457a43bf806217ba1dbc4e5086d0ec60c6898487431014195431586360c644d8430b89521294244843686030adc206814885af068426a8c84856b15f462142958ada15ba146c3fb1369099e1fe8abc81270d14049809a84bf13541e7841484470c3c1db421d8a1e0d24276843683d7309c2fa41b3811a06c60c7802f1799059e41989c682c70b241638421067e088a096c16302ce081a051c1d103ee028a064c19313c902c6406809e814707d40d8408d831e028c05880c9011a262450f408d8146063c05880c9005e285409689eb011a276407780730ff617e42f984210bca19a461e80c1138a05561158c7f01ab0bbc0c4408d93d623f447d8035005e02240638c59027e31845ce80fb02ee10245ba8a27011a02444e280e9070e035403b412d831e028c05880c9142a00bc0d0807307d612aa06bc17b09a6068443e40c9819222dc1a18a1101ae275463f81eb062e288c3528a0481af22dc1a1802f00e617c432d817b006a0224063851700be281401c8317083a2cd2064c02f00e617d432982c9084222dc19f817b09a6055453c80c1005e01cc2f986690be217f4064812d036603bc06b821d04cd06ce4e98c3913ad0326187802f00e617d432982c90842227c2fc85e5071203240d9821d04ce23c44df8a190456121c19384a317ca155c586871d02a2097a133c02f00e617e42f28c7f05de0c5c13386a509ea26f2133c4f5139108760f5861f137d07ae18d8c7e8367279463f82ef062a0c6c18b81eb13c5032601780730be619a42fc85e513a627344db80c90c3208ac4ee81a90312121c19384c305de164402889de816300bc0c780b1127a285403985f50ca60b2421085f30cd222dc19f88fd11f6028c0378b9b187205e41758a1f144e28241878389064606cc4ec808b080231fc364891d06362f9451841b3871221ba0c3c02f01ea2a3c0a2c55f16e1035e50980d7137d03061878acd16b60a54060412d93ca273442b89e8818329e411986810916128a058c0c10146134c0c7802f00e622dc2fc85f5068617942f680b1127228445628c7f140a0bbc18a831b028a288a058c02f031e01cc2fa8653059210842f685f90bca01bc060811b0116028c269830f14f204b449b89e5017e2e1c56280391406061c15f8a19090e111c1928bb703662ed4251869d097a02c42b886b3066504b6051830f00de030408d808b031e30e463f831506360c5c09682e3141a281c36586c9090e2faa096c18f018231fc18d8c3901460c3c01780730bea194c1648421116e0cfc037811b0116134c09688cf119a24ec4a0838904ce121c5db81b3071a08741138019001a027a096c18f18fe0c6c18a82ef080200bc03980a309a617d432982c9084229e42fb860d0bda17e42f280bf16fa05b40f580ef025a0a7c5b681d683d727bc0a2c487088e301c0c240c18146134c0c7802f00de01cc45b85f90bea0d0c2f286530592108406088e513a62754045892f11c630e40bc830f14f2275c4e889cd07120c8c06489dd090e2bb45f284a3161a209c36140c98c3e22045f889b6818300bc0c780730bea194c16484210bda17c432d85f90bca22dc1a1833f0146134c060893714220c3c53c80c913ca061c50c8487176e06cc50182e3007e20b40a241b3888e0c9426081b308f1061e30f8c491101030601780730bea194c16484210bda22dc1a18c3901820b8c0a28939140a05e618b8c20828b0cfc26980c908fa05e40f581450fc20dc43e340c989a6224418782b501922bfc6128c80818330e401780730bea17b445b8343030e24e447a88f7143a03040b681790002099c1b78a2306362cd2060c187116e0d0c61c8a1d005e01cc2fa8653059210842f98669067e134c06082b50519099e19184d3090e111c133869d00a90ad6269809d101a09b45e2428d88f20a34223840b19190a3623c8c6308f9030641989c1064623dc47a802f00e617d432982c9084217cc33488b709a60324060826714463234136861f189d09b60d0813684cf134c2438447190613020c3cc39005e01cc2fa8653059210842f688b7067e134c1878a79030e05e40f58145013a20a4251817586120ef20a2c17902ea05b405e80c10002233c466893b15a20ad4204814483d729e418781c1076212941db8829027202720c3c02f00e617d432982c90842134c4488a79187217e42f288b7067e) (ReplayFast.packedGroup 6 0x95251bc783144b0d9c3bc49df8dca0dcc3c1494385820afc36d837306ce1ad42d186ce8bd7008c00880170042182a12ac25512dd139617c82c305820a5403042559436280412a81a30a8e0afc2f58a0f128600ac27286530cd6224c1378a2489cb09542a381a30022139415f830705f20b2421084a709a607341728733029e1c8212ac2f900222ce44f8818d057e277c042825505c61cca12ac18b13e2280412a8a3697730dac3b349df85f2004403d45eb8bd6277a55ac2e30f0117ae2f58bb9010e25ba2f5c06f14022ee415f808912862ad4507803f0bd52ee650082f9160e06cc4b7456b860e0be40d0856a976b11ac3654baf857e0b8c3654b8b857e0b825c4c7790c661b925c2c78b0f222df616082bf06e60d9c37385a30f112de600b801103ee00840638b7496ef1be43ab824d0ee52dc601a808500f10106022804106b50b6602282d8871b01b41c7838c96db10245ce4b6987f232423a2c0f3028916f62a185010b7a16022b2c5a70a7a15920fbc1f503ee07cc0fd81f918b91d0e3a285b50e85208605382810bd1002e01a800a8e0b118425246038c062082080c0d10201040e1e081028de71bcc37a81510e092c8e0188c50955711ac17048e5805a2fe2470c487098e12f21a2c345068e2de2300c60115551f7e018848303222c8a325c57d0c96113c3ef48c787ce231a43cc31910f1224645f88c10b6a2282268c8e509a22242158c2b111c122461c58890969b132c6224b4b83f207d408b4b438afa1f7a59cc19f010115ae2b584a884a7094c3a8487f805621fa577c50b069115ae2b5857910a118260158aee875312a4253855708420ea2080c287164e04043048638905f068c4174b378622306a2cec5c50b3919f629f822c889f0c245f08bca85b7101c33e40498092113c16d45518ac22e6c1a1855095e7120c0ca8b8a92370c6c41e490d884221fa481c1a304dd237e0c78bcc91a7121c2658a54913f00bc075838118b51ace1f986b290df0c9c2648b76853308842ea889e81670a6405948198a0a219a28bc54b0d2612a2277c17b0a2d138e18d896c83cb2b7459c40cf819e24340f2886e83c30adc47040db87660d22067caf311a6237c4698af113ca078424884ef09c610e421680db120606440cf8905019e246c073881883c3078459b4af1832a0952469c8d303ca07f212ac42d09062bd426f8af10cae092412a4b41831e297259ac82716692cde48688df8bc6237a59ac1fd11e1236647881fd11b2079604381e491b3216c43788d38bc6234a437c86f11b12c363468c74822b083408a4af390b623c2275c31916710f4e1e9829d0172167c275835e81a7034c62a43fd87f20ff4530445d88ba1faa185c30b08691f7e0ba864a8917122c4c7458d806601e2245c48b14c50f1617187de845b0a1c116428b878a0a2c2c646fb8df61bf40124ac787ce2d0230cc1930c312b060468968956b2804046896e951f0bec5f74a8b92d229fe04689fa94e303d407589b882eb0bf40ba497392e62792534cb09038a09ba52bca57151627b252bc55f0aba2aaa3f4c3bd082d117622e87e893870d8c36748e986c21b3a1cbc0c7072d002e00588fd156a270a463c02d166522e61fd80f10d1d20a62b8841490370b84005454b8a96166a347c3431036314a33ec30f071215c41dd432185760c82310c2fd18691806216842715510f3611582d10c023152118c23114cd0d761e6835c89f7120c27d849889db10b41188a7e89bf00c4637429389da137c1a44113815e0f440894231884e10a4534414384620a4c0a144fb8c421a3a222c6210cf90cf6222834086770cf419d80de834b0c4c0d24219843220a208ac4fb022a22e23fcc8e9118e1fe445448e98b1223a2472c30f11c929360d08a7087c30fec1f04a3d81222fda136c4d504d9166608685988177010405d433981720ce2482c1fd1209247e42d891e945f01b45f649d7863230b4632456d8ada0cb24e1c8fd16e926d62f98669170926264198a3e928300c43fac4290fe90ea6164867b0751247622681e286730f3419c49018ab623fe2b089f091fb003c5d748fb913e027a47cc0c7027d010e01a804291eb2f1404c48ef89720a6c2ce48e9918e23a43fcc5af0ff123a62d388a68ff316d4465459388521fe21cbc035072d0e661cc859291cb15c45e748e39156128a0d2c1a517a91f4611587d091c3102c5c448cf857e0b8436548cd86363192090c30f02411f5e11085030baa14d222dc5190832116a273c4db09cd13c627884e3069112262d387d683c712240f148ad861e15c445648bd81d601c244fc5050a6918863108188911707f4486486f90b6178c4744827806a209a0f2c0371612079242dc85b11d1079627184f103be07941a480a090d7115c046485b91fe216c4358429011921ae47f885b005e2f0a42dc1fd17a6234a1dcc57d077120c6243830f188120b607587fa904f077c0f28af284e7020c62b41e183c2077c0cf82728bdf063c2f74273855a09ca344c6890c2d206e1768c5a8ffb1d443f0c23d0eb51f3e129824310d51f2e1248c5483fb238c0fe88ff16d219a43288af511d11f260cb8c2a8f8f009c59c40cf819e187e0428b08819f07cc0ff81df03ca033a0fec8e30e5e07f446980e3005a2dac03844f5897e02320fec72f09ea238a06dc1fd03fe07840f280db1816)) (q (ReplayFast.packedGroup 6 0xa5444c8521122a1ec422c87b88a93086c38f44a784aa19041298691003a129c2a486f70e3d152600880210e15129e00e801100421c2c2c2426984a6007412a80110042129c348854904d219022a4c25504a6129c348801d002200843b887750b4e1dcc134c54904d215fa348c6f50d21129e129825505860b0458787010e3610fc3b884a70ee51c6e00e8011004209a43b647018e1a2112245c25304aa1a9c24587710ee6169c2d987750ed21c3442281e704a61a9c245877304aa1dc42d38775003a2f844fe855d0ab2156c2d987690e1a1bfc38784cd0b051bfe3ab830505f203441168a3f149218e413a83bd0c0a03dc08e80970dc5122e12a82530d4e2f8417c8011091601ee04081c900f5122e12a86a7087e1904386884509161a9c12982750e35122e0f382550d4e10fc320870d04a62f840f6871b04ee13344278be10c8207b400882bf0386072437f809709162e44380448b85f20c141de848b0dba0e8c36646ff827e1bfc3d3471b83ce0954353843f0c821c341298be108fa1334427447d8e3616d43ae847d0e291c6e3af847d0e2d07b616182c115aa07b4587470d860a008406f874301b9190632085b50b5e1f12353c6a704e31c3410dc01d04a6095417c801104361614138871b01021cf42d787308437077c28683fd00420be4008821b0eea16b43b483b301362e9c13887e10e6104e609c86c68437077c28683fd004200442d786f50766026c10d8ad70e37077c28683fd05f2004413880810e7a1cea386c25304aa004401082bf0142026428588850e3e0ecc38686f50e33147c2a188d910a11c363b383670ed11c1e28582c1069111f6120847c8d4f094c12a801100421dc438386a70e170ecc050825504a61dc438383b3003a0044010870b013509a6286854904d21602385c21b0a1a2b5c37bc2f900221bda353c2c115de00742c282f900221a9c37bc27101021bda383c01100421bd428f854311b221442858b148a230b0c288470185c6019237fc5b50db91bde39e87388deb1bd43d485af0f491bd62dc85b10f851bce3be86e1857e11c417044318f561d440a8872916061e020a9c2c1057e10c20a6c6e1029a1c6c0a987268dc3053438c41e78dc21c240f38bc50de9079e008802103ce0264370870915a6219c281870708e61bca370c6f704a61be400e82550b6a16e42d7870b0e061c34625850b0dfe0dc437084170e0604e435b46f784a61be412a830505860b0401088db0e021c242dc85af0e061c3428f8adb0a86236406e829510a22b5428686f70dea08f44f0470184a61be446d801d04aa0b0c160851d0e021c0c2d8870d11b20a542de470184a61be446d85cf0dc20ecc37f830505f20b0415f8c8103f20d6c1b2870091b7095418282f90022008438583bd0b6a1c24445c81911e920161b287988ffb1eec3df85a70f791d3e12a801100420264050813b10322f32129c74f003a094c39b82f900221f86040873c8f6f2e3c23c457f8afe028239ec1910e791ed640c80a08f4f008418280df0e121d7438a86ef01a204744db474f803a27f40e781c70e9d1db628580a08e9f064435e474387a218aa39ec18f1329107e16182bf083d139639b87ab09261ef21ccca671226245407180f114962aa41cc84e5068e214225bc6ed06e21e3a0b4c2c3057e12dc0b4447d81a228fa0a6c47d029a053c3a7472d8e5a1f142d887a68e5b16dc2d587a8887f10fc3e085b90f4d1cae0088021013d1c7e1608aef0d4f004401080a081b7142c06d46418f8616ac3e0459784aa10fc2da85ab109e1f0a2c1c2550ee61dc42d385b30eea213c3b4456b80be0b8a254c3630ec9129e2d98768887f16d42db87a4883f12d420f44378f5e0544396443187960d5a1fec51f0a86214215cc77108b21daa147c7430e79085e10b872c847f0b0c2818436803b0afc00e82c3051e107c4fd823f057e0b843bf423f847e0a3e00e84cb057e0b843c0423f857e27fc21f89f283f707ec3db42178e3e16d439541fb8f6a16d43b640658ec61e0c2da8784803b134c00e8065111615aa032c1a10e6e068417c80110102063c46d401d89a60954183830505fe00740fd82030a3a147c3ff89170f7e1eec2c585ad0b5e24443d1876f16a204d415c401d80ca134c12a823f0346260c00e821704a7071436c42178f7a2f843b7880d04a50076032823f0346260c18382f91116134c161801d05fe2e3425082550f56085c3b7828f0f7616bc3df85430d4e160c3fe428f901a14043a888510a921f8210bc1bf042e0986394824582a21d4211fc88b09a60c1c17c82c1094e12a4589854904c21cdc3ad823f048a1dbc10b875084c30afc4c18547156901964f0825516f20bfc17c888b05860c1c00e8065171a0ff40cc802d09a60afc39b826105420a3a130c0730bf219042ab84a1177e09840f38bc287fb0ff454f840514c50a3e52f8bcf14c101965bc806f1116134c18382f9058212a425184311626095418280110582005c17f82bf17aa05ec0328bcd082a2f840e2805f0b462014147859707b52f863de87bb0b6a1dba5eac08b0db101962368064979b2f343d14bcf862e2cca5e6c7bd0b661eea5bcc4d3057e2de455a488b819e222a5e5c7bf0b561ef25e1c6f9037e1bca5dfc30500422efc5ed8a83178303ac51f4bbf860a008407a80e917b6292212aca010366) (q (ReplayFast.packedGroup 6 0xb0c08180650eea029c58780a5178a1dc412a85b30ed21be418282f901f6034408e86e3012e0ef420940a985820b0c08180650eea029c5878bc50ee209542d987690df20afc1e583d310061c3c068811d0dc5029e03280a5178a1dc412a85b30ed20c1417c85130fd1029603280a5014e03dc3b4876f0152089c3b18471165d02a63b786e301520dbc3b240a981521d8a07bc0a700ca029408981030eea054c3b381390eca0d9437140a7814a029c0898021002204ec04d40a7855a029c052880d0e9d029e15680a504420044010880d11f60294156880d039e04bc052801100421ed40a040a584aa029407b81690b66040c05385ea81ef073c09e8bcc814b09540b485b30a2a040c03282c317c21dd43b480f90dc60854080875703ba03dc2c1829d07a2086c25784b9096a1334265870d0232137414781fb0866029414281610ed618bc3438c4c81ef01940b482550b661da407c86e301ee040608180650eea18ac1e58bb881f309540b485b300ca1da40818775023604c4386884501a103de08d80d180ca1c3c3ab853f0df22ddc11680d10c6e18e4314860501ee0e8c3b280f90dc6025c3a3820d03d103e614381dd020601943ba825517c203e417440a784aa16cc0dc811b060a008409a813d0276037435c86df0d6a029c0f386c4814f029c14886d903ba14fc1268287045a040431b83c105d22f2458c84b90dae058435f41b98e0604f435b416980ca1dc412a816903722f320f3c291047106e609e86da82b7209411641038206019412a815b0b4e1dc42c487fd04aa169c0b4c1cf0db5057e1b886f082b7040c032877304aa16243fe81cf0db9040e5e282550206056c05087d70861056e3de85a90f45040e0ad86f3014214e4081411f82261dda081c0a10ce611cc3908bc502a21d22050c0650ede1b843b1406584aa01942c485ab0c822f2c370878480cb02843e28255020610fc14f87c1023e1ebc03281530f3a2f8415f836b06c60b84378879308ea025c10b81510ea9047e12a829f020601940818255053e2f8415f8aaa82070284081878508da2e2a081c0a102061ef2089c0110042222a081c0a1020611c43c241038142114c3c28b03086e1d52054c4710a61028612a85b70142040c08980a90e5a079c47784dd165207b2054c1130142040c0dc81f1023e1b840b4878702a623bc26e853b0a9e219c59487210eee1df437287790eb21dfc107815f09fa02a428d833703ba09f4316411f83e2047c3d541f184aa140c433815b17961e3c37681531009044e050810304aa044c0f881b9041608fc5e586e10f0d08fe18382ff057e054c3a1884f043614ec121823f0836056c260424385fe2e2c3708465107508fe25787810e421ddc3be87790eb212d427e833703ba116c3bf420b96061e1c10d84dd16521e020f8c2550b6e082a0f6c1f103d9044e050810304aa16dc089820b83ce20ac10581ed83da056c3cf420b84aa079c0f8c4710ef507b63928453024705443a641138142044c09141b98582141446d834882b711a411f41238206095416182c117961d04389815304fe1e6428d811f0f561184281872910ce2c3c107815d0dda1d6c09181dd04862084151411f8f022c0c3948bc50489044e05081030dc21bf2081c2550b6a1c2207cc0f9096a12e40fd8161051d03e60ad825517c20b0c15f845103f605840af828f0372085a050c2550b6a0a7c008802104ae07c45f0843f0c821c3405080990dde2f4404d81ed024a1d7413e81030e2a0a741e88b1901f1040e16080d10c060e6c1a440a184aa07c421f86410e1a095c2da82bf02261c5408f80a10502025c442875304a61e6c10581e90eba02ac312862b0c0e040a050c11f04ae004401080a10f2207b41d1875d04fa034430141f1802200840f8881904832f1405041f18022008447a40f983f6090428c8255087e1904386829f17c20cfc12b85b5003a0b0c160839b068e2c3c3ae81dd04fa094c04b86ef0422049430180d10e2a165c19c84b90f360a3c054816103e2181407c8181116d094e12b801100421d4c04c820b03d2189458b867d0e2a044e14e81310225090628c82550c8210fc14f8be10b6a0b041a488090a26311c47787530f360a3c0ed820b03d209fc0b086250bd202ac38a821b853a20e203dc3650ef1007603d801d0022008405088190131079e3de85b70f4501ee5e2801d83ce094c00e8255091609a410d829500f61a9c5f087c113fa090428887ad09261ce40e486da848310fc3ae824100420c1406f82bf04ea11f4540835d07a21e6c1a689e880f709c414a82550b6a086c2458253057e2f8420f81fb00f611643d78aab00c901ee14a81e704d21d7c120848b04aa094c5f0843f00f6008418280df1496264c54280d107321c5c09986dc852b086c01081e7060a09a406f848b04a6007412a82c3057e1dc43ab851503ba0a545f0877316ee27f420f84f70ab2156c2d981fb0ed21bfc3878583053a0f4c1e884af09721d9c2cf828f09ba0584219876b057210642208a9d15621a141a7867e852b094c13887708437094c12a82950ee21dd42d3877304361c7c129829504361dc412a87750b4e1dcc34880110042138210dc25504a60a543b887750b4e086c3b9407b85f2004403d429584aa079c134848b0c82129c2d78761048223642a482950a4e2a1214ac2c30582) (ReplayFast.packedGroup 6 0x36c02c86ed00b21e3c1b2809e8153163c1ad81ff10a1027e011801100ca026c17c83070042016425182c1057e0d0c04f8357080e288204fc0590f31026e02c802116e5017602c80230022019402e85d880b30afc00b82e10046004426b8064804301ec010846b002d008603d802100b20176011801100ca005c2ef87bb023a054c068402180f6008c008806500b21762008c02300ba005c04d80110042044c18282f90776053202ec09b00460b0415f8299002e0474054814d00ba1f04378836b0f3a054c1ab84070201017604d8299013e1eec04d801705820afc054814d00ba101c1ab809f023a0342054c09f0ea2008c04d8299002e018c04f80a90162071409a40b18f7601742d282bf05c2115c08a40a98f7a027e0e78062813702c404d802301b6027c054805c81b7047400b40b18136004401085c50481027e04f87c08153172c07b409b8136008c08085d5002e04742eb84b70f75027e0af87928137005c031810701ee008c0088021013e1474183830503be141c428855504c6004401080b080b311b400b4023802e00440108059023a026c28e80990046159c5e2409b8136005c08e80a9025d016600b8063057e016404d80a90205026e00b80110042047406d809a8227047404c40a9802e0afc054813903fe07cc590811d0b7613c41d98112823b018c083c2bf00b102a600b8063057e02a402cc05905c502a628f854300461caa03dcb8b002d008e16182c1020d005e3c088d9023e01ec00b80230b82053c032402380f6008c3bd40178ec61dec3c3801700471e0c4ef877b057e0db43bb88851449005e2d882550046004400b80210b9a1e1409185b104aa17343c280a90d5e179c35686750a7a008c008801700420e7c3bb811d054e049c37d411d841e084439086e508e6161a054c69701520f041e18711023a1de208fc11f00c606ec0e2873f0e6630a40c08758823f1e1402e811f0b921e0208fc78500ba01ec3bd80b9146e174c3c0407b8f0201ec39081cd00c501ee03d87830426008c00880170042047c09e878500ba175c2e387630f0e1bec141853d00ba169427b82c304ae0a9432486470c4e19d429485650ac6115c3bb8491161504f6284815a823f01ec3c1877d023e04f406d8784827b084c0118011002e008402e85a50bae171c22f87630f0e1a8414185e7054a048e12b86fa823f01ec3c1877706c60dc45c4407b85820afc2e8811f00ba1e142e78ae90dca07e41ad807a80c71b64091806302c21b2a031c13d00c5058636c82bf05c2004400b82e30af618cc0b0410783be1434279410381721c1c08840638db2041c12a80630b9a040a0b0c6db13861b320adc2c3093e10e2083c10702c21b1c0ad86d282c3018c28086d3020e1b1c03185b10e321b7a0adc5b90db5053e28083fc827b018c06dc2c101b504e628583fc820f1b6403182c3020e142424f8bb50865041e08386d5029e071c35e41238dc21b2a083c6bb03961b62050c7bf09661eca031c0a1020e004400b8baf00be018c36c8633027a174409c84710a6e056c474872502461e7a0adc1070022005c5d7805f00c61b6409e84710b0e1b3209ec6db027a041c5d780230042004400b860b00be18cc1b386ce827b041c0088017175e017c31980a100c61b6415f85d705c2115c09e86c701421b7410986d90d9e1adc12b85a509ee14a434d86750b8e1b7c2b2836b0d9a1ad408a80970d8105361608513069104f608386ba827700bc5f941398a06004400b806300be11b421d41358e6e096c3a841318a3a147c2ec40d181a21e62083c1070db103de5c280f706e20dbc3d240f78dd603dc377411182621ba408886e6826304c408883690f1504c63ca836f0f1104be05c8113825e044c3ca83730f3504be37586ef06ce1ba205cc30505820bfc15f835706b602e41ec411d85820afc05c835e82270dac1b487a482230d941b086ea820f041c46741038046004400b80210205041e23a86ca8207250c305406580ca01743b9410180ba040c3e240f9904e316202ac1ff00a903de1b68b7c8177133c0f040ab863a0f22054c5a905150126192804880bb155c02e40a78bba0bd202ac1f900a90296413810681431b7402ec0a104aa029c02e8bcd039e008c008801700421b6c2d9860a80bb02ac05080a501ee087c0de80a9057e017400b802305c2118c0b582e300b2105416085a311b2040c36f851f05220f4405d820681ef02a405580a10396004400b82bf039e15aa055c0a9057e0b8c05586ed0152016436c40ab8156040c3df815316fd03461b586ec8157029c3dd40a98f0202a405040a78142029c37080a9839e1b2a053c0a10442040c18382ff0f022e2c581846508da2f1429a84dd0f7e0a442ce84c1036a0532050c0a104aa019405287710b661da420a806504aa1dc42d98769014e1d1c10681db02061dd41e583d10ece1c3c05587570a7e092405440ab815601943b8851504aa2f84081877505860b042a78b0f052e23bc25784b5051e07ec14481610c5e1a1c62683630ed6143c3b240a980ca040c3ba82550ee216cc3b483d100ca1c3c3b880a70e8e083427f815b0df1029e08180650eea095416182c1178a1dc42d987690df2029c58780a90ece03dc1e8870f01a204743718097095103de03281030eea02945e2877104aa16cc3b4870d01ee044438740f78582))))) (q (q (q (ReplayFast.packedGroup 6 0x26604c815f06b224e20afc04f143e02660ac804f059a0b9404c8087086a10a43ee4099809e02620accbd300de0b340a7cb650155034e055809f062e2d5c30b4099862e20f449e404f80de0b3422b80ab01322eb4189804f13fa01bc1668457015602645d68313009e02bc510409980de0b3422b80ab009e2f4c4fe806f059a115c055804f17a60c5c04c802b18a6288204cc06f059a115c055804f17a624fa027c14f00de0b3422b80ab006e0c5c248804f175a031c04182f705fa1334082817b0ffe2cac42f80f9002a00e4149814917a2026421c83dd101a0cb423c80d30ccd013e03782cd08ae02ac0a78087020a00dc03c8153009e02c64998af11261013e0c58b93095e0c5c15e88e713c2120c0278b1d0162100c4dd8a01021227e20a9c9e702a32bc44fb4123864e048a0a7c151029e01bc166845701560c5c5e98087127e05ec42f833f164627f20a8c06f059a115c0558087020a05440a78317057a05640ad8037010e306c17d8105129a058406386ab17de28f4600415180de0b3422b80ab006e021c082807903160544586848117c6125c2b0842d13c1053e03782cd08ae02ac01b872f029e021c08280790316054c0af416195122c74527415f810e04144ff815b95e227ba0accaad15e22a4a0a9c06f059a115c0558087009615d40a9815900a623fa0acc57507d6295c557415389ae0f120a8c3eb13ed053e397806f059a115c0558a35007e0c5c15e8a2118ca305424286691452303c0b3413d899e2b6209cc29d1811048e1c9848f01f90476082819513cd045e0158a428157027c08b8123027202ac4af410f840a080c0878b50815731cc334865115ea25a463986690ca2199c32f863d03fa00c408e82c708420cfc4b5814f027a259c0558958829f25ac46b830f090e131c576812115be128c4ac896f0316155c2be895d054209720a6c191067904e604f812302722d1c4af413d861e04f209cc09f022e048c09c413d80c220a461b413992be31cc08e86690842186c4b4896b12da134c52680c112ba130c4ac4133864e0e245a7831100d6040c24783450c4104be2438bba824f00dc5848085024d04b657889e8824f20bc49f4123822e048c04f8b47013e2c2404281268247045c481812d0c3e24fa08ec03110f631ca08bc133025e048c08b809f023a257a099c123022e2592097c12312d6045e099812f013e045c08e89fa822f04cc04f812f0272045a09dc13b05f62c1a02dc05b0c2d04e618b811d027204d44f08689049d04e609c811d13f202141ca813513c21584079813b81222f6c3e64135810a04d209cc11d062e0af44dd808502f60e0457589ff099a064424182590cca27840d481d2826b067c2c64133825e0c5c5b789fc825f027c5108b4713ed0476216811c825b30c404f4117813e045c618812d013e0c5c0978c66826315845ae412f8c360c5c15e819109062ff462a8c0f06f208a45f7892c825b027c618893e8203024451e81008247048c0968547015e257a096c123013e02bc093cc311265047e33585ed007e00ac5e3811e823b04744494123822e151c4b2411f8cd2199c328865b0592060c1694107864e041c059411d8cd2194401882c8822f027c6188938822b110c0f140b3864e1ffc1c880fc813f027c4e84011802202ca089c011106104460088332820f00442a2410380223102080c011145d03f6008830c804b0044012409f8bde027a07bc3e114ed03760c7818481b7064c61c409f813e256a069c43d0aa5034621480b9833204ea004c1910011027e04f8b090171027e042809f125d02e64e889d5139e02be18b8b6e81430d0c1f98c5a813f028401489d1015e027c4ad40af815e0282058c55d0cc61a62057c0af033e02c2057c0af139902c612889ce815f2bc44e740a98a4225da031c19f0bc1013e0c88029007e0c5c15e86690cce19ac5fe80630cb617b41be837f0856082422d804e814302844e880290e3a256a050c0a11206276a050c02913aa091c4e7409f82f230fa04dc389046901ee0c8848301fa2cc2032c55b07f22b74198406389062cb4308861b09321f2c0ac405d865e016e3348b2d15e50166137838f00b100262418af50cae193c2f2863101a6002202cc091006e2fbc06e8a3d022e2d2c0578bd103de0262011c5ab0b5e1fc2010c011071e02445ed8a3d16b62c241888037145e0eec1e7813317fd007618788771085005e008829b02590046008801d00ba016c2e88307002e0afc17082f9004611b425180590022007402e805b0ba20c1c2e182ff002e0afc03182e108ca12f4236802309ca06dc01089fe80b7016c02e80170022007403d84710a56026c03287990f460da41b086ed012e1e3a04dc05d0a3a004400e82c1057e0d5c05480b880b7017400b8063057e016c23b82e680cb004400e805d0a56005c236809f00ca026a04fc74b0f2e0544391409b84c21e7c1b0878c80cb008c18282f9058202c202cc01113f9008605087408023036c008802300b2019404f85db013601ec02e852b05f20c1c01084a302620b0415f891f10a2163c1ab811100460044032807b00ba14ac160809f05f20c14058c3bb0691027e04d807b00460044032805d0a56149417c83070042016425182c105fe0afc1ee85c3013e0cfc1a48407002e119425e864d142e0cb4335866106ea282c1a68a28813f) (ReplayFast.packedGroup 6 0x3444e289eb103a06642fc85e502a903460b980d1137105ce0718bde82d700bc4ec89b7176219642fd849d11a627320afc019008603741c686a5000625a44ad89591026195c32985e50cd61004469895d031a08ac4c0401981ba234c02180dd12be0e3400189cf137627840af818f005a17e4200822b0bca00620afc02d11ca197403840dd80861a9406e815f02d600bc34f88df143d05ae06e89650062091a0afc04301ba1a94001895b0362276206ec9f702d6257c0af802d186618d42fc85f305de17943348b5f1402034c0d480dc82d7000c4e7415f8006257c4e789f713f200b418c863481a303bc0684137806a0092085c02502ca0b72066c0350199041e16b846f0bb103360b28024818700b405cc199166501ce43a8bb0809f2d2c40740438a8e00fc0218457020e2582021c03f0a8e07344b0401981aa2cca008c18f0761000e1398002801b2afc56481871585000e00688d300062364008400d801a006447880428033003400186a513ca258c50a8a11030627d2006c00d11a60062023c96912be259c4b78031003f10a443d88788033000c248885b00230c9424384cb0ffe02240228035018e2cac0fb817316ea006400f808f00210036248885b001a010e00186a5064a121c26580890342057c43e87ff014206b406686a3008e010a006c04f001a01cc04680c31382279c21480e90171030e5388bdf011900360068002816703d40564073809e27dc4f089b511c9013e248885b00060c9424384cb01121ffc02781a102be21f405081ad0d46033402380030d4a010e0218072808f0c9424387ff00aa042c1aa844d0976011c1ed801905f62a1c2bc80b280e7022420782f0809f257c001804f05da0c644b3895d12ca0d0c1f980310402155c2af80bb12dd013e352804501122cac0b68b6f02f10036022800c80870684027821d0185003601a80c703ee071a001c03f11b2000c0218457039202242658487061e003422b8ab912c202340c788c71535010e01f804313322adc54b816b026d010e26584870006295401f8043011206cc0c7802d00e617cc334803f05c21b2458f81131535010e4c5899f130a10a40c6889502da04da001c089099600fc00180430a42147446e890b123211745a04003807e115c00181c99332023454b400388ae000c083c08d13e5000e06b898b13362614083897101da000a083c0d70112041a021c8d9007e0b8404484cb039206840508042839307240e6c02d031e01cc2fa865314122ec44f941c98112262c4cf89850852063444a816d172e2fa20d1c03f12c102860d782a903a9000e1c0834307e6028400183a68273136c1db4011818e00d426580f9027e004409c8bbc82f3261c4d6898f031a2972062c4c90ae60ac204ec927011a24ca02fc219013900360bd8b97064e040c3ff8013001a006c0fb805f018a033464186a8820f0244263817b006a031c4388b9717a220241a48233067500fe0bc81a3020e09bc01f410782f2069446c8179001207344e989f500620c4c0d18b4d00d6132c5db8509090e10bc0838a1313ca072450880f307ca0dec1d441cd97a605e20e4c90302f3121c265817914aa07220bcc1790393072401f41cb87e22a520bcc179099607241c780c1159a28f4455823282f300240e489bf001227944b18a1501d205e20e4c00908ae258c06cc08d13e9000e33b800301b1071e0488b748167048c059403f801200fc50841bd917a30cc4db41b981f204fa0dac9e5030703d45ef4161811a2a8a01fc009142a12440b08009007e279407a817880eb07ac03a417980122f7c4fa403f801200fc0d084cb0922058400489f5085205a443e816b82da2d020b4ca1113ea225c4e9402580da024401241618012285c00481610a8e285401fc9f5085200fa0b0c00912c500fe0048a1513ea24dc01f81710056131416441378112031c40d412f81ea03ac4c489e88137166415b85dd0136190c5bd810b0a5e320c45184490279049e18784c9025d04861c08c16801300245b28126823f02240b040cf81d227a2055c801183d012e0c581990095013e26481368097121c4568a5513e1002600485ef009e25a2004c5ef059a02ac0678121024e0024269804b062e0b34171811f0d31013619f8222801331b4014803f009e0c5c15e8009009a01444b7400992da04244b5800912b1048606785ef009e08944b340cf824e033c0278ac0819f049c2f780cf009e249a067c2cd0bde02ac0278317117605a40448031019e05144b584090242053c4b683ff0da2044a090c0d712ba134c0188145081202240c6812118d225ba090c03118f204840d4833f07aa2d8a0b4c08902f6013c4b38c1500722caa093c5ef024d059e0658b9482c303e45b6415f8342317a0accc531355053e46b84d112dd05166298964824f013c4af411d81ea0512069c48710dd01be1fd809e809f013c06982cd00de2f64055404f809e2c24042811d01a624cc397804f04de2c2403782cd039202ac22b842505ca10d4459411d824e013a069cb37009d02660c58c54809f026402789f701a602140828547062e02bc4fe40d397b224ca057c05d13c1013e04c804f13f502660278099015e034c5108a1f0d3219a4596848315fa021408e40d380de0b3404c8313175a053a04cc8bb01a601bc1668099015605641ac895681a7026403782cd01a5)) (q (ReplayFast.packedGroup 6 0x10e0608958807f011c4358043142600340218047016602d401f858b000601544f281990b4a0c3c0518429118a218c09c84a1119601d412b80f9115102d60218047126e214c50a40b380062862023c9f50087010c22b808d13f2000c006805507da0fa4023404380060034021801f1456289c0178c6b1761007e017801f0119028e2a5859b0d26238a021c04313f101562d2857d14aa0684156827b0a962f143fc404386320fb40218047805a02e44f04043861e16942be8a5514f20684156854b0616140c3fc400d801a011c0218003134a26a42c580a2808f010c00685a500aa2a8455e804701ae27940be855f01ea0d0c1d640478086015455e8aa11586011c0da40558086015402389e501a22842051c089016a1fba02ac043153e011c02a89e4808700340018043062a02d4051899100620562051c089113625b2021c00d0006011c05a804313d228ac18d80a3005e28741fc80b281470454553812f0ad9010e044889b0146010c06d8a92816b02242d28bc90b361a4c40f8ba509ba02d459281d681472ab4544805591ca2bec08e4047801a169406b80a2801b011c4b1805510d6003202ac9f5008f003422b8003008e01540468a7d0cce259c190896480ab02344b6404792be000c08a83e9101500362d28003014600342d2800300aa0554023400d93ca003406480310576049c4a7895112aa1a0c49440c9953e26340648aa10abe0dec09b80ca801b00340cc89a682ab00c40aa8315066219a43288bb102bd055601887f50119011e2d2805507d20cc433485f3008e23944f04127885205c4304818f12c5028e0aa80a3055a000c349812682bf023402340a3855a06840aa80030145055600181a1055a1294455859b159e1fe200dc01b02aa16e42d888c882ab006c45485ad114904de013802f1295028e32280a315c5049e0be840f003504561fc83ed154d044e22a859b03ea1374299411184f2192a084c317157103de0c884fa81d713b411840dd87e61a3a06cc191079903460c98186819703d40d540198032032c068826714d903564fc80d3939e03fc4dd40198032188c53940d187e20f8c53540cb880a0f841f68a7481932a7c1f18aa0818b230c46085ab114102d63f687eb0b6a1f4a024c049111221cc12488a680ab0fe41f68a1c80471f6401184890fa9012e2918a58801b269c0068aa280931f3c441823d111d00fe0b089a68037230c45f85af1141006614680f6802f215c2ff82d080071cbc001401388222b1c3ed4011880627e2001c01112c6000c008845701b1000e00889f50022258c39a8003002206c44a940118006004401f89350022000c4938011002e000c0168013147606a422b838d11a6023400c4013805a005c1c680110922216c00184cb11a6004c00d818f09d624ea00dc38d018a06a400cc0491289004e469802d011a2ec449689310cb217ec24e4011802600440d140138022005c00c8447064a124442d88e1098e121c34e80b500260b741a5801b0b120e3402a8967063225641c383e7078d006600c801112bd006600880170052234c4b48171097e195c30a895d031a2b9a008c01100960062008c04b002e00fc469801116aa17d432984f48097012c00b40b5890e131c3ff830f01fa04441c5812680e7063c3e3404b80960c6401480b48097000c248885b0996012c08980130036015406484210922216c02581130026006c02a88d30052184c03940c58192044c0098389064a121c3ff830f181213042ca844d018a15dc28782eb076a0f2c35840c98226006c0098325090e1ffc18784a30aee15a448e80c589e60d4417586b080ab0c9424384cb0ffe28ec22381af11c2015416e859515a2320c1a88b1308f204542964073871a063c5aa85f90be6179433489c513d6186411581a901aa034c0288a32809727e4265808d02e212fc21486090ca631ec02540178006005c0398938816b0f9c617409d95ee12fa039c0c5002e01cc42989f680e702344fb40498c32251a00bc049002e03140018933005a000c04e807312750276001802d176219642fd8c33125e22f4419892c8093000c04e8017818a00b44eb8017018a02d406583f301a2132c0b8800308ae27e4175804901922804293884b02fe22d2068c9cf02e200b42a08c328197005c42980c4802f0fcc05a80c514fe28ec0d4802d031e2d5400b8b32818b25940628029048e257a064c59108160adc4008848818b000c49340b5807e281401f8961016a023400c40b5816a032401f802d00322ec421486590ca61fec2fd866b01ea03ac0de8b61148229440628a52819300fc502803f005a100c33485f3117a26f205ac019016a00fc502803f011a00b45d884290ca61fec33580f116c2027c5038109141d02d601f8a05008700b4039808c803300fc4f940178bf20bbc1fa40038a8e010c00b8019000602d41c688d312e502d605a8043002e0064352896311a6032403a8a14802f151c05a801900861a9400b89a303622afa00bc0b5002e006402186a5019621544d340cb816a0064001842902d2258a05ac01913e9005e2a3800300861a9400c8a6f14c210a4535897b002e20b44db4017808600640018a610d4a29bc4bd8a6b090e132c0da8905120e0c94022806d006a024409b80cb02ca0b7425e84c1016a005a00cc5470086000c06e801902be234c352838d02d6) (q (ReplayFast.packedGroup 6 0x1272002c0a3015e000c4fe80cd004e236400280af13ee000c054c447099a0c44192806b161200dc1378063038206dc55d80a906060c24247834502ea18842de85bf0f6d02be013800513ee0c4401b8c1b00c600844ff89cf13c226ec18d832b0985029e01b808700f101ce0cd833c804f01cc00189fd014e257c01387c9139d029e039895f004e000c4fe80c9032e2e642ab87c70be60c6433489f916b202ec500407393fe01cc4af40a195c2130a03fc4d7080e0aac053407b82de01ea032c5a109f215cc13b405b872a0c9c08040538336126a014c01913e100963978a34802328340018a0a801f030c4ed4005800a0194012800f17a627f2007c0cb001e0c6c06989ba801f2f4c00789fd13c217c4346866f10660042007cbd30d2a067c007807f10da0bec06f822913fa27e420186690c361a02012c065000a009439789fc804b009418d89cf00b62782012c19f0636273c30b81910cd2014c596861b14022e0c44082af191d001649989ff01b6019400288d9019a00944fc8319010e00a44dd86c3012b04144f0402993f20c6447680af099a021c156819f00fe076405082fb01290096043848303220fcc41989bb020a0382002c00501b627fa002c9ff00ca273c01289f9063200a42418c65183200143344025939e0fec00489f3064a0e6c01289bb01ce20d44fd84cd088e120c0c880d101c32784090822b0889034601b819f0102205c17e8bfb082d009600489f3064a00a41ca80cd099a111c2418191006e2fbc11481890c3a17942f6866f170e31945af803901a2280401285910296123425e40db800627f206ac6c3148d034e36189e08197021c082406592be24cc065806480e70c6c0394065801227cc03280cf800627fa032c73d019e27f45aa85f30cd217e42f28065166206a44ff844718ca034618c8a01027a27e2067c9fd019b20d44fd40cb86361aca064c02713fa065c0f240c586f62c02060c32305be119c02280cc817b0c6413540b980122a6205ac4e316dd02ce18c8966815b0c5c45840a3801227ca04cc6a5007d024601881448093176c2ef8ad50a6e0122041c009134101d603a8a8301d2292203ac0f5178101c61f383190495015e11480988017020c063800a809f0d0c601867b003d011e004898a807f00244b0401f86f60f7c2b083a48037109c55840198032240c00f8a130032007c00685a50006006c0278405016a27a4150803f008e015c077809101822d6c07d8421063627a4150840516be19c4307812b017a21fc495803516962dd202bc01f009e006400d85a5001a02d44f4840505422d7c338860f17ba04a2023c9e9136200bc077804700e100fe150840513222d7c338860f007d013e00d8019003e0034001897f14f62994017831b121a030200dc019003e0034001801b009e27a403a805701de03944ba405780ae259a03ac2a1080a26445af86710c1e0354572404f8006007c00c800d0036068402780750636101405c896680eb06844928110809f2444088401b92fe29ec53289b706360ffc01780b9019e02b200cc72f001a16942098019003e028c03a80a3001a16942098019003e006c4f482a11142013c4d5899101e62d7c334867906862da2027c7e5038a064c430401b8006007c00685a50032104c051804f0342032c0598837135616242d28413003221843d0831b16be1f94333801b0376219425881810c6222341ce8265118102ce00685a50032104c0d0818f10c1006e2d288a1018a006c0928aff100d028e006801f000625fc53d8a6d14ea24245324075957a26940788836809f2acc4d8869f1595007e0598903003d011e2fb860d007f2f74572401f8006007c06480b3007e003402389e500ea162c150830f0b4a034422b80d301462f7402740d38006011c4f2807512c617f44df40d1811a258a03ac2a107e226a40778bf50bee183457280fb01fe0aca023c5a500060fc4023858b082a068406540478342011a01fc5a5001a105400f80c90b4a0fc40598003154a162c03a89e5054200fa03ac90f00e902ce064801f01a200342d284130b4a000c4f282a107e202cc2c5803e81a300342d2841301920fc400f80030342032c2c58a188197169401f88c3053e1a4c40f88910e0a0742064c00d003e274a061c00313b9015622780fc803f030c481801f001a1694001896d0b1610541f685a500a9013e420804f1151030e00f800d0b4a000c20983ed0b4a030c2c5805481872774061831907da0cb4334867914461d144f740c3834a25b200fc01f001a0324061858b061e0c641f685a500060cc433485f3115e062c06540b9834200bc19886690ca202e2061c00d003e032418c83ed001a034406183310ce2183c4f080ef039603ec5ad80d481870c640618a5a81a3162c18783ed001a169400181a10197145c23d40c9800627fc017831907da000c4ee8331015a19a407780e30be61944457818b0172291464380c0817329e41658b42816b105415a40758342044200fc3ed001a16940018413003e162c46184550b422f242cd86931122044c22b83ed0b16230c14e883f0a3e07f403a808d01a501d627484dd0122038200fc003003e27fa02ac03f11860a7c34984ad1121011e0018923022100fe4618bc9114100365e9803f12c600fc006895f12ce000c4b6803100aa257443c86690c36194416484210986) (ReplayFast.packedGroup 6 0xcd40328c1d0cd210ac2118387070a0e0c2f98b2d0c36136403b8497030a006c62a40138906004c4f982bd169206740168335183a19a42f98b2d00ee125c1ce8016803718ec142824d164d005e00389f68027000447683f3023e27da003c00111da047a002c001002e02140828005000e005c0098001010a00cc27781090036009415d8af50c9e2bc406289e6804b009400b401b8002021401984ef0145004e0008085006613bc084817b13f22bd4329866b0026027c1d08a2d09ae04b40cf8c848027000400989f8802f006c00b80070002257c01d842d07de053201dc09912d9005e0028001000e257c004899d0d4a005a00dc005000e257c00d80050076257a00dc0b312fe000457a86570ca61794335805113662cf463c4007800a001c42c80c2802700cc34a812c801724840004007800a002c0098025000e10440008085158e2cfc21a87e30c0203ac00d83310cd219e41278052800f00040128033008a07dc00080330d2a2cfc0238a851552066c003808b1495011e59f824b07e60f9c5534013800a26440388992801700144af8025000202141708013000200cc17086950015009630f8000800b00040128085006601742778047000a01cc04f807900de000457a86570caa179457c8343108e01f41ca8b7100ae2fba03ec001010a00cc27780ad137901e6000808502a204144f3407380020094042803300ba13bc023869500f200c40398c0d18a501ce2b0819b00e501e6000802500661a54042805d09de011c002800915e22a3202ec047004a001402e807916e2000203cc42d03160fcc57a86570ca61a3433583ae80bb0004042803315e201e40cf805c80e7137c1778b6e80bb1f7c548404b864601140258b351022051c1eb82a906aa1a8a01fc323008a012c0428033166a00fa023c025008e01cc0008085006613bc004805d013e01f40828a8080fb00240008b49010a08ec2b080f30276035202ec05d000200cc34a89e080bb0004042803309de2d2402e4073800200940428033008e13bc00280b8808f009400289f7008e014e00080850129011e1f989fb16a615845968052807f031c40881b8804b257c01f800500e6009403e8001008e1a9427188b080fb0024000899b0d4a0fac4d7407392be00fc002802500e62a2c1a1807e80e725044d6403f92be0014039800102f6022403e8009000200fc05a86a5008f011c5b7403f8002266c352803e80ff109416286530cd62d1419a407392be00040448593086a1f7417080450646012c00a80010112257c2c98435000a01cc05a80970b0a24043f3407d80020054273885e80e71f7c4d64047862e258201fc9870ade26ba00acb35006a0052002c0010c3e000400280ab12be00fc352895b0a9a2a2a002c001000a011c0198062808f25b41f5895e800b000430f896d000a02ac1f58001008a0c8c02581fd12f2260c023834103360b7c16c866908ce0d54596844b170631dc2ab807f132d011e4bc866d00e6260a002c001000a02140574005808e028c0028001062200cc03e818b077d011e04d804703360efc04140af815e011a055c00101560114191804b023d02ae00080690012237408f40a98812308a00ac089055a23e4063810d002a204204bc1a7012d027624e89c0802b00540b3409b8012261204bc4cf056e164420580aa8117031c0e3406596ce1252030c03d081d00961f9840112f900160048a0c800300044998025000a067c000806104a224fa030c005034a009202ac2db16be28e2026c1a10afa09ec1788097077100f60d080650ae61354083826c804b00040028037105e02c449f4005800200140d9892680430c3c1c7805500c1005e1f589b080030094000890300420004012800511b20274045818b033e026c08b88150136002401e811b00b202a402683bf13da005c4e3409d84de067c59b809c813704b45144021804a00044818005004a0004045818b033e008201ec0c91415008646c8b37013a0e2405d806b06220134081847f02462cdc004809b07122c240998021080e043c1a28b810aae160426f803c817700ac18d8c71004219a4596861b0ca20b1c19f8b810aae2e0c4e384c313d902764ed8af11399026e19383231419022e000826f004901360ad8a34800300140d98001004a001446c8967009a256c08b8421011625ac021842912d1010e4b384d3149a257400b80428117259c065895a809b259c026896b00f602744b4407b89a600640a7404d92ce00ee059884c800300140d9803b004a00144b5800312da0134045800106a625a2000c95b0006138c01584d3017e31c4334866b0ca217b416382c900020cfc210816d003a29340a189590fa22572026c96b0812000c271838900560134628403b800a178c04d80bb12b6235446880bf085a2bd40c88b3b1752195c304815d0076179403d409b804a02ec00288d90bc62bd4329866b01361f7c4b4409b92da1024266809b16b225ba065c42d022d030e3ef8a26804b030c01240c995e2278a012c025019200140018a2101a6054a012c0cb0192001448d802501a227741fd8af50caa194c57c866b0c2e0bb409889ef01a7067c12840d1810e04140ad40cd86a62762065c0050192032c3978a2081970fac51140c9800a06cc4b280c39766001205dc3eb000902be00483eb13410016002893281430c6c17940278142)))) (q (q (ReplayFast.packedGroup 5 0x450b40078002286a002c96300030014000886b000d00060008014800b0034000c0a10012002c18d80050002151c04840098016003c0048007000a00042a389670062290c21080428013003c005831b000e0014000854709a61004018800917ae0cb44b084210cd229e430d895d098603044ac400f800e0014248885b0002151c4ad807b000a00042a388d7023e256a003c007001e00140018a30801f008c0038005000612444ff802f0022288c01288b9001d00960038005000600445118023000a000c4ff802f1762194c335865515f2000404483f30686227c4e48833017a28ac61d8bab147203d415b803d13dd0046002800700461244008800f000a000c4ff802f08522ec45218653145619ac02a4011800e001400189ff004600bc5d886530cd600440038005000631f2011c007002b0014001896d0002151c002400d819e0012005c0050002151c4af4007800e002c00080050a8e1074545400b86360004002854705e6257a003c31b000a00042a38007001a002c4ad885d13a9002e0008089000a151c545831b006a031c00581770122217447b8813002a19644f381c70bf60272006c00d0199005e07c8b9c801b008c017800101120014063800d034215f401282f0801b000401a80c70112002c0028023005e05dc1808b2f005a0b840138b75038e023c006802907ba0d0433486511622058c19f80168053031c0448b9d02820aa408c4027811210241c4804a801b00140008177018e00d40e380890602070c0df8b6d001a00a401389ca805b0004063803501260224002886911fa01045ba87f7034215f4012c3dd1636058a011c001011200142a38a8b1026194c335834114fa2c7c1ee896f12ce013415b84d50ae225740548048800f00044e78007008a008c4fb88cd0cd217cc00080050a8e257c4768035018e07dc00a89e1038e01d405b40158002031c044800500060ab400a806105e1008e0008007008a02244fd88ed000a000c0638b2b023e03e4180813f160a27e40a48a01109e149c2c587f2800f00044fd808905c227cc16789f9000e27dc46686670cb60c7c01c8868802f000404480c700be002a009c27b0a6e008a008cba10001001600981b30002001400889ed026a25aa008c011002e03cc009803101b9005e000800512d6187c5104011802606cc0088016803700cc34a4011800a000400d831b062e0c64008800f145200fc4b5401b96de004a00bc001000a25ac510806913b5004e4fe8005800a178c002801316d630fa009c0010026273c4a48005005a00044fd808902ae05b40054013800a027c5a488eb11ce27cc00989f907ce120c15e819d005a) (ReplayFast.packedGroup 4 0x4d4000808500262c240078561008603dc0138229151e2c1a009c42d005100460118089002e001c00d8009000600cc00882ad0342035c2be889d09f2004a008c007003600240008547000a00cc1878003005a236401480310032134c00888130cb217ec24e8027003a029401582d5065100c6016811e8037001c00d8001005200c4216803a802f008c0168017001e2e7c205801f002a000c00480390002006e00d8047800a01062f180288073013c0144017881a005a019c003003d00ae59a8089072e2e8c595401f803e0114007800d80520d0c0cf8037020a029c040808500460bdc00583f7173600ac05f83770caa19641a58af900ce211c5628887004e003401c810a803f0114012800f00520d0c000801f0016151c0198008803f0d0c5cd865515f21cbc0048561003e010400a8027106612ac0114045800a06cc0144043845603da01dc483007501061c080ed075500fe0358311020500761c7806d01fa113c00e403d862201ac56680590c7e016c1ca822f068900be031802e807706542ae8be6806b04140174033890215842168c0303361a2a00bc089002d00be578800180022792016c00111e500a600089f4804f00044df402580022862011c00113a500560008a128023000450a400f80022842006c0011405002e00089368013)) (q (ReplayFast.packedGroup 3 0xc006801c8007004400080230016003c0018009002a016400c40118016003c1888010801b000c020800880170114006800a802300dc59c400b8026000c00480010016007c01180110051007600e8004802f009400980170089007e022801d8052021c39780350011006e2578013002f005c0048903001d005e01484af002d006606c8026802f00dc017801e802303cc1fb85508017004400540138736007a008c013000a00a40468011002e00cc00440118052004c00280170012004408d802d11b2204c32c85fb003200040d0857d17be038c013811100da0ad45ad825f0041006607780b6802f011c009c5470012) (q (ReplayFast.packedGroup 1 0x420380090542001a004c003003e0044000800b0046005c193800f11b200b4534803d1046009a001c0290006009400d800583660012001c00d000a) (ReplayFast.packedGroup 0 0xa40028003003e008c00b83270016003c46c802d007e004401e8133046e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18080 : (runProg 6 (evenMask 217) (s18080,get4 s18080 0) p18080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h71 h74 h78 h82 h85 h88 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5026,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1388 91),(R (R (R Z7136 u7 7) u71 71) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u44 Z2453 44),Z3447⟩,⟨⟨(R Z298 u78 78),(R Z5647 u56 56),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1559 27),(R Z7688 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 Z2703 37),Z3756⟩,⟨⟨Z747,(R (R Z6160 u7 7) u71 71),Z747,Z747⟩,(R u101 Z1895 101),(R u121 Z2973 121),(R Z4160 u78 78)⟩,⟨⟨(R u21 Z1044 21),Z6943,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z2285 37),Z3206,(R (R Z4576 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5121 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1427 91),(R (R Z7160 u7 7) u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2541,Z3525⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z5734 u56 56),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1622,(R (R Z7743 u98 98) u104 104),Z1622,Z1622⟩,Z2797,Z3864⟩,⟨⟨Z781,(R Z6619 u104 104),Z781,Z781⟩,(R u37 Z1972 37),(R u121 (R u91 Z3040 91) 121),(R Z4276 u36 36)⟩,⟨⟨(R u88 Z1136 88),Z7007,(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2342,Z3262,(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5309 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1503,Z7344,Z1503,Z1503⟩,Z2616,Z3603⟩,⟨⟨(R u74 Z592 74),(R Z5848 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7807 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2855,(R Z4000 u8 8)⟩,⟨⟨(R Z825 u78 78),(R (R Z6746 u7 7) u71 71),(R Z825 u78 78),(R Z825 u78 78)⟩,(R u44 Z2119 44),(R u57 Z3118 57),(R Z4408 u56 56)⟩,⟨⟨(R u88 Z1239 88),(R (R Z7062 u7 7) u71 71),(R u88 Z1239 88),(R u88 Z1239 88)⟩,Z2382,Z3295,Z4724⟩⟩,⟨⟨⟨Z189,(R Z5490 u56 56),Z189,Z189⟩,⟨Z1526,(R (R Z7445 u98 98) u104 104),Z1526,Z1526⟩,Z2675,Z3663⟩,⟨⟨Z670,(R (R Z6106 u7 7) u71 71),Z670,Z670⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),(R u121 Z2933 121),(R Z4052 u78 78)⟩,⟨⟨(R u27 Z954 27),(R (R Z6892 u7 7) u71 71),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2224 44),Z3178,Z4512⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7118 u7 7) u71 71) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2437,Z3317,(R (R Z4865 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z5039,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1394,(R (R Z7141 u7 7) u71 71),Z1394,Z1394⟩,Z2465,Z3465⟩,⟨⟨(R u88 Z396 88),(R Z5659 u56 56),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u27 Z1570 27),(R Z7695 u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2732 101),Z3811⟩,⟨⟨Z754,Z6521,Z754,Z754⟩,(R u101 Z1901 101),(R u121 Z2977 121),(R Z4180 u78 78)⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z6989,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,(R u101 Z2304 101),Z3211,Z4592⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5141 u78 78),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1447,(R (R Z7164 u7 7) u71 71),Z1447,Z1447⟩,(R u18 Z2557 18),Z3566⟩,⟨⟨(R u27 Z522 27),(R Z5749 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u88 Z1640 88),(R Z7755 u98 98),(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2803,Z3875⟩,⟨⟨(R Z801 u8 8),(R Z6723 u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,(R (R Z2009 u71 71) u104 104),Z3074,(R Z4300 u56 56)⟩,⟨⟨Z1148,(R Z7014 u104 104),Z1148,Z1148⟩,(R Z2353 u38 38),Z3267,Z4672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5375 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1507,(R Z7356 u98 98),Z1507,Z1507⟩,Z2627,Z3616⟩,⟨⟨(R u74 Z603 74),(R Z5870 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7814 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2887,(R (R Z4010 u8 8) u36 36)⟩,⟨⟨(R Z829 u78 78),Z6836,(R Z829 u78 78),(R Z829 u78 78)⟩,(R (R Z2164 u98 98) u108 108),(R u121 Z3138 121),(R Z4432 u36 36)⟩,⟨⟨(R u88 Z1243 88),(R (R Z7066 u7 7) u71 71),(R u88 Z1243 88),(R u88 Z1243 88)⟩,Z2404,Z3299,(R (R Z4753 u8 8) u78 78)⟩⟩,⟨⟨⟨Z193,Z5591,Z193,Z193⟩,⟨Z1533,(R Z7450 u98 98),Z1533,Z1533⟩,Z2684,Z3690⟩,⟨⟨Z679,(R (R (R Z6130 u7 7) u71 71) u98 98),Z679,Z679⟩,(R (R Z1869 u104 104) u108 108),(R u121 Z2939 121),Z4092⟩,⟨⟨(R u91 Z980 91),(R (R Z6897 u7 7) u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2230 44),Z3192,Z4528⟩,⟨⟨(R Z1330 u10 10),(R (R Z7123 u7 7) u71 71),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u44 Z2441 44),Z3341,(R (R Z4894 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5089 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1400 27),(R (R (R Z7146 u7 7) u71 71) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2483 u104 104) u108 108),Z3489⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5704 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1586 91),Z7719,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2753,Z3823⟩,⟨⟨(R Z772 u71 71),(R Z6552 u98 98),(R Z772 u71 71),(R Z772 u71 71)⟩,(R u101 Z1940 101),(R u121 Z2981 121),(R Z4216 u36 36)⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),(R Z6996 u98 98),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,(R u101 Z2313 101),Z3245,Z4612⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5150 u36 36) u78 78),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1494 u85 85),(R (R Z7168 u7 7) u71 71),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2578,Z3577⟩,⟨⟨(R u91 Z548 91),(R Z5771 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1648,(R Z7759 u98 98),Z1648,Z1648⟩,Z2821,Z3891⟩,⟨⟨Z810,(R (R Z6737 u7 7) u71 71),Z810,Z810⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z3099 u108 108),Z4328⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z7029,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2358,Z3274,Z4692⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5433 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1512,Z7365,Z1512,Z1512⟩,Z2641,Z3633⟩,⟨⟨Z621,(R (R Z6029 u7 7) u71 71),Z621,Z621⟩,(R Z1787 u36 36),Z2896,(R Z4022 u8 8)⟩,⟨⟨(R u18 Z898 18),(R Z6858 u104 104),(R u18 Z898 18),(R u18 Z898 18)⟩,Z2207,(R u121 Z3149 121),(R Z4456 u56 56)⟩,⟨⟨(R u88 Z1249 88),(R (R Z7073 u7 7) u71 71),(R u88 Z1249 88),(R u88 Z1249 88)⟩,Z2418,Z3307,(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5601,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1544,(R Z7465 u104 104),Z1544,Z1544⟩,Z2690,Z3696⟩,⟨⟨Z686,(R (R (R Z6138 u7 7) u71 71) u104 104),Z686,Z686⟩,(R u37 Z1882 37),(R u121 Z2944 121),Z4116⟩,⟨⟨(R u18 Z1005 18),Z6923,(R u18 Z1005 18),(R u18 Z1005 18)⟩,(R u44 Z2239 44),Z3198,Z4544⟩,⟨⟨(R u27 Z1377 27),(R (R Z7127 u7 7) u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2445,Z3372,(R Z4901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5096 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1422 91),(R (R (R Z7150 u7 7) u71 71) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2490 57),Z3517⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R Z5711 u36 36),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨(R u91 Z1596 91),(R Z7735 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2778 u38 38),Z3854⟩,⟨⟨(R Z776 u71 71),Z6588,(R Z776 u71 71),(R Z776 u71 71)⟩,(R u37 Z1960 37),(R u57 (R u27 Z3014 27) 57),Z4256⟩,⟨⟨(R u18 Z1112 18),(R Z7001 u104 104),(R u18 Z1112 18),(R u18 Z1112 18)⟩,(R u101 Z2322 101),Z3257,(R Z4636 u56 56)⟩⟩,⟨⟨⟨Z88,(R Z5175 u78 78),Z88,Z88⟩,⟨(R Z1499 u85 85),(R (R Z7172 u7 7) u71 71),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R Z2592 u82 82) u98 98),Z3595⟩,⟨⟨(R u91 Z557 91),Z5793,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1655,(R Z7774 u104 104),Z1655,Z1655⟩,Z2841,(R Z3984 u8 8)⟩,⟨⟨Z821,(R (R Z6742 u7 7) u71 71),Z821,Z821⟩,(R u121 Z2093 121),(R Z3103 u108 108),Z4360⟩,⟨⟨(R u88 Z1234 88),(R (R Z7057 u7 7) u71 71),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R Z2378 u78 78),Z3283,Z4708⟩⟩,⟨⟨⟨Z185,Z5447,Z185,Z185⟩,⟨Z1517,Z7392,Z1517,Z1517⟩,Z2649,Z3641⟩,⟨⟨(R Z643 u5 5),(R Z6062 u98 98),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1813,(R u57 Z2929 57),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R (R Z6885 u7 7) u71 71),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,(R Z2219 u108 108),Z3160,(R Z4476 u36 36)⟩,⟨⟨(R u88 Z1253 88),(R (R Z7078 u7 7) u71 71),(R u88 Z1253 88),(R u88 Z1253 88)⟩,Z2432,Z3312,(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5618,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1551 u78 78),Z7480,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2695,Z3743⟩,⟨⟨(R Z697 u10 10),(R (R Z6150 u7 7) u71 71),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u101 Z1890 101),(R u57 Z2948 57),(R Z4148 u78 78)⟩,⟨⟨(R u88 Z1033 88),(R Z6936 u98 98),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z2276,Z3202,(R Z4560 u36 36)⟩,⟨⟨(R u91 Z1381 91),(R (R (R Z7132 u7 7) u71 71) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2449,Z3378,(R Z5014 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5029,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z7137 u7 7) u71 71) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u44 Z2454 44),Z3451⟩,⟨⟨Z390,(R Z5648 u56 56),Z390,Z390⟩,⟨(R u27 Z1560 27),(R Z7691 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨⟨(R Z749 u7 7),(R Z6262 u104 104),(R Z749 u7 7),(R Z749 u7 7)⟩,(R u101 Z1896 101),(R u121 Z2974 121),(R Z4164 u78 78)⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z6982 u98 98),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,(R u37 Z2287 37),Z3207,(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5127 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1428 91),(R (R Z7161 u7 7) u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u18 Z2548 18),Z3539⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z5735,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R Z1627 u24 24),(R (R Z7744 u98 98) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2800,Z3866⟩,⟨⟨Z783,(R Z6624 u104 104),Z783,Z783⟩,(R u101 Z1995 101),(R u121 (R u91 Z3041 91) 121),Z4284⟩,⟨⟨(R u88 Z1137 88),(R Z7010 u104 104),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2348,Z3263,(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5341,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1504,Z7350,Z1504,Z1504⟩,Z2621,Z3613⟩,⟨⟨(R u74 Z593 74),(R Z5849 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7808 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2856,(R Z4002 u8 8)⟩,⟨⟨(R Z826 u78 78),(R (R Z6747 u7 7) u71 71),(R Z826 u78 78),(R Z826 u78 78)⟩,(R u44 Z2128 44),(R u121 Z3132 121),Z4412⟩,⟨⟨(R u88 Z1240 88),(R (R Z7063 u7 7) u71 71),(R u88 Z1240 88),(R u88 Z1240 88)⟩,Z2388,Z3296,Z4728⟩⟩,⟨⟨⟨Z190,(R Z5505 u56 56),Z190,Z190⟩,⟨Z1527,(R Z7447 u98 98),Z1527,Z1527⟩,Z2679,Z3668⟩,⟨⟨Z673,(R (R Z6110 u7 7) u71 71),Z673,Z673⟩,(R (R (R Z1866 u98 98) u104 104) u108 108),(R u121 Z2934 121),Z4080⟩,⟨⟨(R u91 Z973 91),(R (R (R Z6893 u7 7) u71 71) u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 Z2226 44),Z3180,(R Z4516 u36 36)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7119 u7 7) u71 71),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2438,Z3322,(R Z4883 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5062 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1395 27),(R (R Z7142 u7 7) u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2471,Z3470⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z5660,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u27 Z1572 27),(R Z7696 u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2734 101),Z3813⟩,⟨⟨Z757,(R Z6536 u98 98),Z757,Z757⟩,(R u101 Z1902 101),(R u121 Z2978 121),(R Z4184 u78 78)⟩,⟨⟨Z1095,(R Z6992 u98 98),Z1095,Z1095⟩,(R u101 Z2307 101),Z3219,Z4596⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5142 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1455 21),(R (R Z7165 u7 7) u71 71),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u18 Z2559 18),Z3572⟩,⟨⟨(R u27 Z531 27),Z5751,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u88 Z1641 88),(R Z7756 u98 98),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2804,Z3881⟩,⟨⟨(R Z802 u8 8),Z6726,(R Z802 u8 8),(R Z802 u8 8)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3089,Z4304⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z7022,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,(R Z2354 u38 38),Z3268,(R Z4680 u56 56)⟩⟩,⟨⟨⟨Z141,(R (R Z5378 u36 36) u56 56),Z141,Z141⟩,⟨Z1508,(R Z7358 u98 98),Z1508,Z1508⟩,Z2630,Z3619⟩,⟨⟨(R u74 Z605 74),(R Z5871 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1737 u38 38),Z7835,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u88 Z2889 88),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z6840 u98 98) u104 104),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,Z2170,(R u121 Z3142 121),Z4440⟩,⟨⟨(R u88 Z1245 88),(R (R Z7067 u7 7) u71 71),(R u88 Z1245 88),(R u88 Z1245 88)⟩,Z2414,Z3300,(R (R Z4755 u8 8) u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5594 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1535,(R Z7462 u104 104),Z1535,Z1535⟩,Z2685,Z3691⟩,⟨⟨Z680,(R (R (R Z6131 u7 7) u71 71) u98 98),Z680,Z680⟩,(R (R (R Z1870 u98 98) u104 104) u108 108),(R u121 Z2940 121),Z4096⟩,⟨⟨Z985,(R (R Z6898 u7 7) u71 71),Z985,Z985⟩,(R u44 Z2233 44),Z3193,Z4532⟩,⟨⟨(R u74 Z1345 74),(R (R Z7124 u7 7) u71 71),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u44 Z2442 44),Z3352,(R (R Z4898 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5090 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1403 27),(R (R (R Z7147 u7 7) u71 71) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2485 u104 104),Z3491⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5708 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1590 91),Z7721,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2771,Z3830⟩,⟨⟨Z773,(R Z6554 u98 98),Z773,Z773⟩,(R u101 Z1941 101),(R u121 Z2982 121),(R Z4240 u56 56)⟩,⟨⟨(R u21 Z1103 21),(R Z6997 u98 98),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u101 Z2316 101),Z3247,Z4616⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5158 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1495 u85 85),(R (R Z7169 u7 7) u71 71),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2588 u98 98),Z3578⟩,⟨⟨(R u91 Z550 91),(R (R Z5775 u36 36) u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u88 Z1649 88),(R Z7761 u98 98),(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2824,(R Z3974 u8 8)⟩,⟨⟨Z812,(R (R (R Z6738 u7 7) u71 71) u98 98),Z812,Z812⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),Z3100,(R Z4332 u36 36)⟩,⟨⟨(R u88 Z1228 88),Z7030,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2367,Z3276,(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5436,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1513,Z7369,Z1513,Z1513⟩,Z2644,Z3635⟩,⟨⟨Z637,(R (R Z6030 u7 7) u71 71),Z637,Z637⟩,(R Z1788 u36 36),(R u88 Z2898 88),(R Z4024 u8 8)⟩,⟨⟨(R u18 Z901 18),(R Z6859 u104 104),(R u18 Z901 18),(R u18 Z901 18)⟩,Z2211,(R u121 Z3150 121),Z4460⟩,⟨⟨(R u88 Z1250 88),(R (R (R Z7074 u7 7) u71 71) u104 104),(R u88 Z1250 88),(R u88 Z1250 88)⟩,Z2427,Z3308,(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5604 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1547 u78 78),(R Z7467 u104 104),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2691,Z3726⟩,⟨⟨Z687,(R (R (R Z6140 u7 7) u71 71) u104 104),Z687,Z687⟩,(R u37 Z1883 37),(R u121 Z2945 121),(R Z4128 u78 78)⟩,⟨⟨(R u88 Z1021 88),(R Z6924 u104 104),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u44 Z2242 44),Z3199,Z4548⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z7128 u7 7) u71 71) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2446 44),Z3373,(R Z4902 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5098 u56 56) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1423 91),(R (R (R Z7151 u7 7) u71 71) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2516 121),Z3519⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z5714 u36 36),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨(R u91 Z1597 91),(R Z7736 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2779 u38 38) u56 56),Z3859⟩,⟨⟨Z777,(R Z6606 u104 104),Z777,Z777⟩,(R u37 Z1961 37),(R u57 (R u27 Z3015 27) 57),Z4264⟩,⟨⟨(R u18 Z1113 18),Z7003,(R u18 Z1113 18),(R u18 Z1113 18)⟩,Z2329,Z3258,Z4640⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5236,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1500,(R Z7299 u104 104),Z1500,Z1500⟩,(R (R Z2593 u82 82) u98 98),Z3596⟩,⟨⟨Z560,Z5799,Z560,Z560⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7789,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2850,(R Z3988 u8 8)⟩,⟨⟨Z822,(R (R Z6743 u7 7) u71 71),Z822,Z822⟩,(R u121 Z2096 121),Z3105,Z4368⟩,⟨⟨(R u88 Z1235 88),(R (R (R Z7058 u7 7) u71 71) u98 98),(R u88 Z1235 88),(R u88 Z1235 88)⟩,(R Z2379 u78 78),(R Z3288 u56 56),(R Z4712 u56 56)⟩⟩,⟨⟨⟨Z186,Z5451,Z186,Z186⟩,⟨Z1518,(R Z7434 u98 98),Z1518,Z1518⟩,Z2651,Z3642⟩,⟨⟨(R Z665 u78 78),(R Z6064 u98 98),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1814,(R u121 Z2930 121),(R Z4040 u8 8)⟩,⟨⟨Z936,(R (R Z6886 u7 7) u71 71),Z936,Z936⟩,(R Z2220 u108 108),Z3172,(R Z4500 u56 56)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7079 u7 7) u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2434,Z3314,(R (R Z4861 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z5625,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1552 u78 78),Z7481,(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2696,Z3746⟩,⟨⟨Z724,(R (R Z6154 u7 7) u71 71),Z724,Z724⟩,(R u101 Z1891 101),(R u57 Z2950 57),(R (R Z4150 u36 36) u78 78)⟩,⟨⟨(R u88 Z1034 88),(R Z6938 u104 104),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u37 Z2278 37),Z3203,(R Z4564 u36 36)⟩,⟨⟨(R u91 Z1382 91),(R (R (R Z7133 u7 7) u71 71) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2450,Z3380,(R Z5018 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5033,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1392 91),(R (R Z7139 u7 7) u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2455,Z3456⟩,⟨⟨(R u88 Z391 88),(R Z5649 u56 56),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 Z1564 27),(R Z7693 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨⟨Z751,(R Z6318 u104 104),Z751,Z751⟩,(R u101 Z1898 101),(R u121 Z2975 121),(R Z4168 u78 78)⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z6983,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,(R u37 Z2290 37),Z3208,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5138 u36 36) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1429 91),(R (R Z7162 u7 7) u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2553,Z3563⟩,⟨⟨Z512,(R Z5747 u56 56),Z512,Z512⟩,⟨(R Z1628 u24 24),(R (R Z7746 u98 98) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2801,Z3868⟩,⟨⟨Z789,Z6684,Z789,Z789⟩,(R u101 Z1996 101),Z3052,Z4288⟩,⟨⟨Z1141,(R Z7011 u104 104),Z1141,Z1141⟩,(R Z2350 u38 38),Z3264,Z4664⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1505,Z7351,Z1505,Z1505⟩,Z2623,Z3614⟩,⟨⟨Z596,(R Z5859 u56 56),Z596,Z596⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7810 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2857,(R Z4004 u8 8)⟩,⟨⟨(R Z827 u78 78),(R Z6769 u98 98),(R Z827 u78 78),(R Z827 u78 78)⟩,(R u74 Z2150 74),(R u121 Z3136 121),Z4416⟩,⟨⟨(R u88 Z1241 88),(R (R Z7064 u7 7) u71 71),(R u88 Z1241 88),(R u88 Z1241 88)⟩,Z2392,Z3297,Z4732⟩⟩,⟨⟨⟨Z191,(R Z5568 u56 56),Z191,Z191⟩,⟨Z1530,(R Z7448 u98 98),Z1530,Z1530⟩,Z2681,Z3670⟩,⟨⟨Z674,(R (R Z6112 u7 7) u71 71),Z674,Z674⟩,(R (R Z1867 u98 98) u104 104),(R u121 Z2936 121),(R Z4084 u36 36)⟩,⟨⟨(R u91 Z977 91),(R (R Z6895 u7 7) u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2227 44),Z3181,Z4520⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z7120 u7 7) u71 71) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2439,Z3326,(R (R Z4885 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5077 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1398 27),(R (R Z7143 u7 7) u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2477,Z3472⟩,⟨⟨Z406,(R Z5689 u56 56),Z406,Z406⟩,⟨(R u91 Z1580 91),Z7699,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2738 101),Z3816⟩,⟨⟨Z760,(R (R Z6538 u98 98) u104 104),Z760,Z760⟩,(R u101 Z1904 101),(R u121 Z2979 121),(R Z4188 u78 78)⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),(R (R Z6993 u98 98) u104 104),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,(R u101 Z2310 101),Z3234,Z4600⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5143 u78 78),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1470,(R (R Z7166 u7 7) u71 71),Z1470,Z1470⟩,(R u18 Z2560 18),Z3574⟩,⟨⟨(R u91 Z541 91),(R Z5761 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u88 Z1646 88),(R Z7757 u98 98),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2805,Z3882⟩,⟨⟨(R Z803 u8 8),(R (R Z6732 u7 7) u71 71),(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3093,Z4308⟩,⟨⟨(R u88 Z1181 88),Z7023,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R Z2355 u38 38),Z3270,Z4684⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5431,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1510,(R Z7359 u98 98),Z1510,Z1510⟩,Z2632,Z3620⟩,⟨⟨Z608,(R (R Z5958 u7 7) u71 71),Z608,Z608⟩,⟨Z1765,Z7836,Z1765,Z1765⟩,(R u88 Z2892 88),(R Z4016 u8 8)⟩,⟨⟨(R u18 Z894 18),(R Z6846 u98 98),(R u18 Z894 18),(R u18 Z894 18)⟩,(R u44 Z2175 44),(R u121 Z3143 121),Z4444⟩,⟨⟨(R u88 Z1246 88),(R (R Z7071 u7 7) u71 71),(R u88 Z1246 88),(R u88 Z1246 88)⟩,Z2415,Z3301,(R (R Z4766 u8 8) u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5595,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1537,(R Z7463 u104 104),Z1537,Z1537⟩,Z2687,Z3692⟩,⟨⟨Z681,(R (R (R Z6132 u7 7) u71 71) u98 98),Z681,Z681⟩,(R u37 Z1879 37),(R u121 Z2942 121),(R Z4108 u56 56)⟩,⟨⟨Z989,(R (R Z6899 u7 7) u71 71),Z989,Z989⟩,(R u44 Z2235 44),Z3194,Z4536⟩,⟨⟨(R u74 Z1352 74),(R (R Z7125 u7 7) u71 71),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2443,Z3353,(R (R Z4899 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5091 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1404 27),(R (R (R Z7148 u7 7) u71 71) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2486 u104 104) u108 108),Z3495⟩,⟨⟨(R u65 Z443 65),(R Z5709 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1591 91),Z7727,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2776 u38 38) u56 56),Z3835⟩,⟨⟨(R Z774 u71 71),(R Z6556 u98 98),(R Z774 u71 71),(R Z774 u71 71)⟩,Z1958,(R u57 (R u27 Z3003 27) 57),Z4244⟩,⟨⟨(R u21 Z1104 21),(R Z6998 u98 98),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u101 Z2317 101),Z3251,Z4624⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5165 u78 78),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1496,(R (R Z7170 u7 7) u71 71),Z1496,Z1496⟩,(R (R Z2590 u82 82) u98 98),Z3589⟩,⟨⟨(R u91 Z554 91),(R (R Z5783 u36 36) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u88 Z1650 88),(R Z7771 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2837,(R Z3976 u8 8)⟩,⟨⟨Z813,(R (R Z6739 u7 7) u71 71),Z813,Z813⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z3101 u108 108),Z4348⟩,⟨⟨(R u88 Z1229 88),Z7031,(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2376,Z3277,Z4700⟩⟩,⟨⟨⟨Z178,Z5440,Z178,Z178⟩,⟨Z1514,(R Z7374 u104 104),Z1514,Z1514⟩,Z2646,Z3637⟩,⟨⟨(R Z640 u5 5),(R (R Z6031 u7 7) u71 71),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1798,(R u88 Z2900 88),(R Z4028 u8 8)⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R Z6861 u104 104),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,Z2214,Z3155,Z4464⟩,⟨⟨(R u88 Z1251 88),(R (R Z7076 u7 7) u71 71),(R u88 Z1251 88),(R u88 Z1251 88)⟩,Z2429,Z3309,(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5605,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1549 u78 78),Z7474,(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2692,Z3727⟩,⟨⟨Z691,(R (R Z6146 u7 7) u71 71),Z691,Z691⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2946,(R Z4140 u78 78)⟩,⟨⟨(R u88 Z1022 88),Z6927,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u44 (R Z2244 u36 36) 44),Z3200,Z4552⟩,⟨⟨(R u91 Z1379 91),(R (R (R (R Z7129 u7 7) u71 71) u98 98) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2447 44),Z3375,(R Z4903 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5116 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1424 91),(R (R Z7158 u7 7) u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2529 121),Z3521⟩,⟨⟨(R (R u74 Z508 74) u78 78),Z5718,(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨(R u91 Z1598 91),(R Z7737 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2781,Z3860⟩,⟨⟨Z778,(R Z6617 u104 104),Z778,Z778⟩,(R u37 Z1969 37),(R u121 (R u91 Z3029 91) 121),Z4266⟩,⟨⟨(R u18 Z1114 18),Z7004,(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2339,Z3259,Z4644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5265,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1501,Z7304,Z1501,Z1501⟩,Z2594,Z3599⟩,⟨⟨Z565,Z5820,Z565,Z565⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7803 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2853,(R Z3992 u8 8)⟩,⟨⟨Z823,(R (R Z6744 u7 7) u71 71),Z823,Z823⟩,(R u121 Z2100 121),(R u57 Z3106 57),Z4380⟩,⟨⟨(R u88 Z1236 88),(R (R Z7059 u7 7) u71 71),(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R Z2380 u78 78),Z3291,(R Z4716 u56 56)⟩⟩,⟨⟨⟨Z187,(R Z5454 u36 36),Z187,Z187⟩,⟨Z1524,Z7441,Z1524,Z1524⟩,Z2656,Z3645⟩,⟨⟨(R Z666 u78 78),Z6068,(R Z666 u78 78),(R Z666 u78 78)⟩,Z1817,(R u121 Z2931 121),(R Z4044 u8 8)⟩,⟨⟨(R u27 Z941 27),(R (R Z6890 u7 7) u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2221 u108 108),Z3173,Z4504⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7080 u7 7) u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2435,Z3315,(R (R Z4862 u8 8) u36 36)⟩⟩,⟨⟨⟨Z296,(R Z5634 u56 56),Z296,Z296⟩,⟨(R u27 Z1554 27),Z7482,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2699,Z3749⟩,⟨⟨Z725,(R (R Z6156 u7 7) u71 71),Z725,Z725⟩,(R u101 Z1892 101),(R u57 Z2952 57),(R (R Z4152 u36 36) u78 78)⟩,⟨⟨Z1035,Z6940,Z1035,Z1035⟩,(R u37 Z2281 37),Z3204,(R Z4568 u36 36)⟩,⟨⟨(R u91 Z1383 91),(R (R (R Z7134 u7 7) u71 71) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2451,Z3441,Z5021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5038 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1393 91),(R (R Z7140 u7 7) u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2464,Z3460⟩,⟨⟨(R u88 Z393 88),Z5656,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u27 Z1565 27),(R Z7694 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2729 101),Z3789⟩,⟨⟨Z753,(R Z6320 u104 104),Z753,Z753⟩,(R u101 Z1899 101),(R u121 Z2976 121),(R (R Z4176 u56 56) u78 78)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6986,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u37 Z2291 37),Z3210,(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5139 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1430 91),(R (R Z7163 u7 7) u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u18 Z2554 18),Z3564⟩,⟨⟨(R u27 Z518 27),(R Z5748 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1629,(R Z7754 u98 98),Z1629,Z1629⟩,Z2802,Z3874⟩,⟨⟨Z793,(R (R Z6713 u7 7) u71 71),Z793,Z793⟩,(R u101 Z1998 101),(R u44 Z3069 44),Z4292⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7012 u104 104),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R Z2351 u38 38),Z3265,Z4668⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5363 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1506,(R Z7353 u98 98),Z1506,Z1506⟩,Z2626,Z3615⟩,⟨⟨(R u74 Z602 74),(R Z5869 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7811 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2886,(R Z4008 u8 8)⟩,⟨⟨Z828,(R Z6829 u98 98),Z828,Z828⟩,(R u74 Z2162 74),(R u121 Z3137 121),Z4428⟩,⟨⟨(R u88 Z1242 88),(R (R Z7065 u7 7) u71 71),(R u88 Z1242 88),(R u88 Z1242 88)⟩,Z2403,Z3298,(R (R Z4741 u8 8) u36 36)⟩⟩,⟨⟨⟨Z192,Z5587,Z192,Z192⟩,⟨Z1531,(R Z7449 u98 98),Z1531,Z1531⟩,Z2683,Z3689⟩,⟨⟨Z675,(R (R (R Z6129 u7 7) u71 71) u98 98),Z675,Z675⟩,(R (R Z1868 u98 98) u108 108),(R u121 Z2937 121),Z4088⟩,⟨⟨(R u91 Z979 91),(R (R Z6896 u7 7) u71 71),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 Z2229 44),Z3187,Z4524⟩,⟨⟨Z1307,(R (R Z7122 u7 7) u71 71),Z1307,Z1307⟩,(R u44 Z2440 44),Z3339,(R Z4892 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5078 u36 36) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1399 27),(R (R Z7144 u7 7) u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2482 u104 104) u108 108),Z3475⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5703 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1585 91),(R Z7709 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2740 101),Z3817⟩,⟨⟨(R Z771 u71 71),(R (R Z6540 u98 98) u104 104),(R Z771 u71 71),(R Z771 u71 71)⟩,(R u101 Z1939 101),(R u121 Z2980 121),Z4212⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),(R Z6995 u98 98),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,(R u101 Z2311 101),Z3240,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5147 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1483,(R (R Z7167 u7 7) u71 71),Z1483,Z1483⟩,Z2568,Z3575⟩,⟨⟨(R u91 Z544 91),(R Z5765 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u88 Z1647 88),(R Z7758 u98 98),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2806,Z3886⟩,⟨⟨Z809,(R (R Z6733 u7 7) u71 71),Z809,Z809⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3096,Z4320⟩,⟨⟨(R u88 Z1183 88),Z7025,(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2356,Z3271,Z4688⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5432,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1511,(R Z7360 u98 98),Z1511,Z1511⟩,Z2639,Z3632⟩,⟨⟨(R Z616 u108 108),(R (R Z5960 u7 7) u71 71),(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1786 u36 36),(R u88 Z2894 88),(R Z4020 u8 8)⟩,⟨⟨(R u18 Z896 18),(R Z6857 u104 104),(R u18 Z896 18),(R u18 Z896 18)⟩,Z2181,(R u121 Z3144 121),Z4448⟩,⟨⟨(R u88 Z1247 88),(R (R (R Z7072 u7 7) u71 71) u98 98),(R u88 Z1247 88),(R u88 Z1247 88)⟩,Z2417,Z3302,(R Z4800 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z5598 u36 36),Z247,Z247⟩,⟨Z1539,(R Z7464 u104 104),Z1539,Z1539⟩,Z2688,Z3694⟩,⟨⟨Z685,(R (R Z6134 u7 7) u71 71),Z685,Z685⟩,(R u37 Z1880 37),(R u121 Z2943 121),Z4112⟩,⟨⟨(R u18 Z1003 18),(R (R Z6900 u7 7) u71 71),(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u44 Z2236 44),Z3196,(R Z4540 u56 56)⟩,⟨⟨(R Z1355 u82 82),(R (R Z7126 u7 7) u71 71),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2444,Z3359,(R (R Z4900 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5095 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1421 91),(R (R (R Z7149 u7 7) u71 71) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2487 u104 104) u108 108),Z3496⟩,⟨⟨(R u74 Z501 74),(R Z5710 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1592 91),(R (R Z7733 u98 98) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2777 u38 38) u56 56),Z3841⟩,⟨⟨(R Z775 u71 71),(R Z6564 u98 98),(R Z775 u71 71),(R Z775 u71 71)⟩,(R u37 Z1959 37),(R u57 (R u27 Z3012 27) 57),Z4248⟩,⟨⟨(R u21 Z1105 21),(R Z7000 u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u101 Z2320 101),Z3253,Z4628⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5174 u56 56) u78 78),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1498 u85 85),(R (R Z7171 u7 7) u71 71),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R (R Z2591 u82 82) u98 98),Z3593⟩,⟨⟨(R u91 Z555 91),Z5789,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u88 Z1652 88),(R Z7772 u104 104),(R u88 Z1652 88),(R u88 Z1652 88)⟩,Z2839,(R (R Z3980 u8 8) u78 78)⟩,⟨⟨Z820,(R (R (R Z6740 u7 7) u71 71) u104 104),Z820,Z820⟩,(R u57 Z2067 57),(R Z3102 u108 108),(R Z4356 u56 56)⟩,⟨⟨(R u88 Z1230 88),(R (R Z7053 u7 7) u71 71),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R Z2377 u78 78),Z3280,Z4704⟩⟩,⟨⟨⟨Z184,Z5443,Z184,Z184⟩,⟨Z1516,(R Z7375 u104 104),Z1516,Z1516⟩,Z2647,Z3639⟩,⟨⟨(R Z642 u5 5),(R (R Z6032 u7 7) u71 71),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1799,(R u88 Z2903 88),(R Z4032 u8 8)⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z6871,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,(R Z2217 u108 108),Z3158,Z4472⟩,⟨⟨(R u88 Z1252 88),(R (R Z7077 u7 7) u71 71),(R u88 Z1252 88),(R u88 Z1252 88)⟩,Z2430,Z3310,(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5607,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1550 u78 78),Z7478,(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2693,Z3742⟩,⟨⟨(R Z694 u10 10),(R (R Z6148 u7 7) u71 71),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u101 Z1889 101),(R u57 Z2947 57),(R Z4144 u78 78)⟩,⟨⟨(R u88 Z1032 88),Z6929,(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u44 (R Z2245 u36 36) 44),Z3201,(R Z4556 u36 36)⟩,⟨⟨(R u91 Z1380 91),(R (R (R Z7131 u7 7) u71 71) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2448 44),Z3376,(R Z5013 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5120 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1426 91),(R (R Z7159 u7 7) u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2537,Z3524⟩,⟨⟨(R u74 Z509 74),Z5725,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1606,(R (R Z7742 u98 98) u104 104),Z1606,Z1606⟩,Z2790,Z3861⟩,⟨⟨Z780,(R Z6618 u104 104),Z780,Z780⟩,(R u37 Z1970 37),(R u121 (R u91 Z3038 91) 121),Z4272⟩,⟨⟨(R u88 Z1135 88),Z7005,(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2341,Z3260,Z4652⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5294 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1502,(R Z7343 u98 98),Z1502,Z1502⟩,Z2600,Z3602⟩,⟨⟨(R u44 Z583 44),(R Z5847 u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7804 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2854,(R Z3996 u8 8)⟩,⟨⟨(R Z824 u78 78),(R (R Z6745 u7 7) u71 71),(R Z824 u78 78),(R Z824 u78 78)⟩,Z2117,(R u57 Z3112 57),(R Z4384 u36 36)⟩,⟨⟨(R u88 Z1238 88),(R (R (R Z7060 u7 7) u71 71) u104 104),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R Z2381 u78 78),Z3293,(R Z4720 u56 56)⟩⟩,⟨⟨⟨Z188,Z5463,Z188,Z188⟩,⟨Z1525,(R Z7444 u98 98),Z1525,Z1525⟩,Z2662,Z3661⟩,⟨⟨(R Z669 u78 78),(R Z6070 u104 104),(R Z669 u78 78),(R Z669 u78 78)⟩,Z1854,(R u121 Z2932 121),(R Z4048 u8 8)⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6891 u7 7) u71 71) u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2222,Z3174,Z4508⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7081 u7 7) u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u44 Z2436 44),Z3316,(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨(R Z297 u78 78),Z5635,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u27 Z1558 27),Z7483,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2700,Z3750⟩,⟨⟨Z728,(R (R Z6158 u7 7) u71 71),Z728,Z728⟩,(R u101 Z1894 101),(R u57 Z2953 57),(R Z4156 u78 78)⟩,⟨⟨(R Z1039 u82 82),Z6941,(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u37 Z2284 37),Z3205,(R Z4572 u36 36)⟩,⟨⟨(R u91 Z1385 91),(R (R (R Z7135 u7 7) u71 71) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2452 44),Z3446,Z5022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18080 ok18080)
