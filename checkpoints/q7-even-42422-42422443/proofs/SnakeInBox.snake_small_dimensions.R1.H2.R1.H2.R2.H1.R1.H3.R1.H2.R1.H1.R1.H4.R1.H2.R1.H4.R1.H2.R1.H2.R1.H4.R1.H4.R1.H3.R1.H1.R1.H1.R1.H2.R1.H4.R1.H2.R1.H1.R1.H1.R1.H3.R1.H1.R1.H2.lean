import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s26755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135006071473012788) (lf 57349) (lf 57349)) (node (lf 61027123585039) (lf 1112467182413004808) (lf 61027123585039) (lf 61027123585039)) (node (lf 16711950489) (lf 8117450176030667472910) (lf 16711950489) (lf 16711950489)) (lf 70927023726687)) (node (node (lf 1269899) (lf 702645114417414168) (lf 1269899) (lf 1269899)) (node (lf 9076653869361316282518) (lf 14898937907) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 8117414153830718210074) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 8264852999531353325596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 8707502788712033533960) (lf 8523341883) (lf 8523341883)) (lf 16846282987) (lf 3318163)) (node (node (lf 29140078370853) (lf 1135012667535654956) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449747535) (lf 6936669403027247153164) (lf 7449747535) (lf 7449747535)) (lf 16980582645) (lf 864776899690758172))) (node (node (node (lf 1204359) (lf 1035933476740448320) (lf 1204359) (lf 1204359)) (node (lf 12953395345) (lf 639588120886624268) (lf 12953395345) (lf 12953395345)) (node (lf 14832853203) (lf 107762474844186) (lf 14832853203) (lf 14832853203)) (lf 70927023808609)) (node (node (lf 96217938927759) (lf 783713206245113886) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124059) (lf 999883785980239898) (lf 4094124059) (lf 4094124059)) (node (lf 140752589668572) (lf 8707709969688055742500) (lf 140752589668572) (lf 140752589668572)) (lf 3244331)) (node (node (lf 103914386186381) (lf 7084387479601361141788) (lf 103914386186381) (lf 103914386186381)) (node (lf 8657575997) (lf 8191047997842755108872) (lf 8657575997) (lf 8657575997)) (lf 138554371817700) (lf 3506547)) (node (node (lf 8412526037914533249156) (lf 1080966177230372916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839167571) (lf 7231970430594467725324) (lf 5839167571) (lf 5839167571)) (lf 2023655) (lf 864777999202385950))) (node (node (node (lf 11074117765) (lf 1026937272601968724) (lf 11074117765) (lf 11074117765)) (node (lf 1532083) (lf 1062926485860220940) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 120958896275516) (lf 139103322218715) (lf 139103322218715)) (lf 9482770506747171700928)) (node (node (lf 10403111059) (lf 864790094165835828) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504349) (lf 1071960072789655603) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681061) (lf 8707863092075386617892) (lf 130307497681061) (lf 130307497681061)) (lf 3195205)) (node (node (lf 52231030431771) (lf 837756396002181150) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377215173) (lf 999873890375827464) (lf 125908377215173) (lf 125908377215173)) (lf 140203773485287) (lf 92368641548328)) (node (node (lf 2751782921) (lf 1135039060378615872) (lf 2751782921) (lf 2751782921)) (node (lf 121510330785989) (lf 8781641047976964751372) (lf 121510330785989) (lf 121510330785989)) (lf 16846119099) (lf 954855489308098600))) (node (node (node (lf 1368199) (lf 1117015862219309152) (lf 1368199) (lf 1368199)) (node (lf 1098981675319574692) (lf 10335182874) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 105785658228184424664121374) (lf 122060555403356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260681)) (node (node (lf 1261038683667218440) (lf 138551888052348) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139101174472891) (lf 6936606350433440595976) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121016421) (lf 1153042459476590672) (lf 8121016421) (lf 8121016421)) (lf 3375445)) (node (node (lf 6509813789) (lf 131954818482216) (lf 6509813789) (lf 6509813789)) (node (lf 13490495625) (lf 8117206980551277395980) (lf 13490495625) (lf 13490495625)) (lf 2007219) (lf 109961364463640)) (node (node (lf 1342130966965370924) (lf 1117024664016584800) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16711868629) (lf 6051225688587089690638) (lf 16711868629) (lf 16711868629)) (lf 141304224719069) (lf 138547794247724)))) (node (node (node (node (lf 155655) (lf 963872584167505978) (lf 155655) (lf 155655)) (node (lf 12819226767) (lf 806229004821676040) (lf 12819226767) (lf 12819226767)) (node (lf 1117015867253227672) (lf 9445615749340171108366) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204578824415)) (node (node (lf 147337511141389) (lf 85771571003420) (lf 147337511141389) (lf 147337511141389)) (node (lf 8120639513) (lf 15839158380) (lf 8120639513) (lf 8120639513)) (node (lf 6510338141) (lf 9445615755937240875034) (lf 6510338141) (lf 6510338141)) (lf 3326235)) (node (node (lf 8043618172539877081226) (lf 810733698323677212) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 90169080578056) (lf 12953575583) (lf 12953575583)) (lf 68726792429613) (lf 3178861)) (node (node (lf 88253503491431971867082756) (lf 1117015860944044076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449731087) (lf 8191048000041778364428) (lf 7449731087) (lf 7449731087)) (lf 16980549861) (lf 1026906486276390940))) (node (node (node (lf 1335443) (lf 1144019867797536832) (lf 1335443) (lf 1335443)) (node (lf 105564794585232) (lf 806234502648332300) (lf 105564794585232) (lf 105564794585232)) (node (lf 16846151899) (lf 129752707727386) (lf 16846151899) (lf 16846151899)) (lf 70926889590849)) (node (node (lf 113811198828687) (lf 810740301567524904) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 1071941381091909658) (lf 138001394393243) (lf 138001394393243)) (node (lf 15772475619) (lf 8191237164420267802660) (lf 15772475619) (lf 15772475619)) (lf 3375413)) (node (node (lf 103364630364300) (lf 9371783744745506291740) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953559225) (lf 6936714436824497684488) (lf 12953559225) (lf 12953559225)) (lf 69826438094895) (lf 3449251)) (node (node (lf 6912548903) (lf 9371810779537410097204) (lf 6912548903) (lf 6912548903)) (node (lf 14698602707) (lf 8117450174931155845132) (lf 14698602707) (lf 14698602707)) (lf 16712114361) (lf 1008893187278503966))) (node (node (node (lf 1105927) (lf 1144030862913814612) (lf 1105927) (lf 1105927)) (node (lf 33538930286629) (lf 1112519959240359948) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103322218653) (lf 140750105870396) (lf 139103322218653) (lf 139103322218653)) (lf 9482761497348356702400)) (node (node (lf 2080579607) (lf 864793392700719162) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977645) (lf 135804450734160) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497435301) (lf 9445795905419894161444) (lf 130307497435301) (lf 130307497435301)) (lf 3342661)) (node (node (lf 122606218076303) (lf 9371783745845017919518) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026937276696404100) (lf 8781641045777941495816) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 8855513644349823500462) (lf 102264246198330)) (node (node (lf 11342766245) (lf 1117015866312949856) (lf 11342766245) (lf 11342766245)) (node (lf 134705007206597) (lf 9445732841830971326476) (lf 134705007206597) (lf 134705007206597)) (lf 68727732019293) (lf 1035920282600914984))) (node (node (node (lf 1188972292462395396) (lf 1035953267949748324) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515687) (lf 11006828580) (lf 1515687) (lf 1515687)) (node (lf 123710025195679) (lf 129757271130206) (lf 123710025195679) (lf 123710025195679)) (lf 3244301)) (node (node (lf 1269787) (lf 131956428898400) (lf 1269787) (lf 1269787)) (node (lf 106115557138589) (lf 8190984947447971807240) (lf 106115557138589) (lf 106115557138589)) (node (lf 197920146899044) (lf 1153051255569743952) (lf 197920146899044) (lf 197920146899044)) (lf 3408215)) (node (node (lf 4362313753) (lf 837768490630152236) (lf 4362313753) (lf 4362313753)) (node (lf 876611) (lf 9445372553860781031436) (lf 876611) (lf 876611)) (lf 2056419) (lf 1026904287253135384)) (node (node (lf 3020201997) (lf 9372063005305799114848) (lf 3020201997) (lf 3020201997)) (node (lf 15101255833) (lf 8707556835206096961550) (lf 15101255833) (lf 15101255833)) (lf 141304224522429) (lf 1035923581135798318)))) (node (node (node (node (lf 548883) (lf 1116994971498381370) (lf 548883) (lf 548883)) (node (lf 131404458745999) (lf 990890333439754248) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 8781641049076476379150) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302)) (node (node (lf 85771571798154) (lf 954848892573876252) (lf 85771571798154) (lf 85771571798154)) (node (lf 16711622837) (lf 15973376110) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 1153006175592775706) (lf 70925010313297) (lf 70925010313297)) (lf 3326241)) (node (node (lf 6241361947) (lf 131951864676380) (lf 6241361947) (lf 6241361947)) (node (lf 17114325179) (lf 120955406614536) (lf 17114325179) (lf 17114325179)) (lf 13429788191944845590572) (lf 3309933)) (node (node (lf 125905424130211) (lf 138554572242988) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040845519) (lf 6936714439023520940044) (lf 16040845519) (lf 16040845519)) (lf 16443547829) (lf 1134992877333479452))) (node (node (node (lf 2483101701) (lf 125357748478052) (lf 2483101701) (lf 2483101701)) (node (lf 1080969475363504272) (lf 846775145632071692) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 9224371956933029675162) (lf 107763145932836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14167680482238421270592)) (node (node (lf 7600842271574581174410) (lf 1134999474738790440) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1126003273486450842) (lf 90165322604580) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 999889283538616356) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 990895282651873420) (lf 1008916278163537948) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 8781388844198808289288) (lf 565315) (lf 565315)) (lf 13503584176538181550126) (lf 3441021)) (node (node (lf 11745419427) (lf 1080987068354265146) (lf 11745419427) (lf 11745419427)) (node (lf 1744981) (lf 9445615748240659480588) (lf 1744981) (lf 1744981)) (lf 17114833147) (lf 1134993976845107230))) (node (node (node (lf 1543626759) (lf 131955757768790) (lf 1543626759) (lf 1543626759)) (node (lf 103916265447589) (lf 12013649934) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232520860) (lf 129755526299716) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3318163)) (node (node (lf 10671546515) (lf 1116994971833925690) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311917) (lf 1071977664975962163) (lf 68723839311917) (lf 68723839311917)) (node (lf 1062975421309026468) (lf 8191345268403510935620) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293515)) (node (node (lf 855771350710796430) (lf 9371954882630858309662) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126458200178888) (lf 8781713103371979554824) (lf 126458200178888) (lf 126458200178888)) (lf 17248952559) (lf 16107307147)) (node (node (lf 11342749833) (lf 1117019164847833190) (lf 11342749833) (lf 11342749833)) (node (lf 14967038163) (lf 90169483231246) (lf 14967038163) (lf 14967038163)) (lf 68726792364093) (lf 1144006673658003496))) (node (node (node (lf 6198790635083801870468) (lf 1135033559263707238) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466535) (lf 13154803780) (lf 1466535) (lf 1466535)) (node (lf 140202699612375) (lf 140753327095916) (lf 140202699612375) (lf 140202699612375)) (lf 3162383)) (node (node (lf 10404368998033204142098) (lf 136355549151352) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 864795044787683484) (lf 78074452492296) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 8255283307) (lf 9445732885811436437596) (lf 8255283307) (lf 8255283307)) (lf 3195229)) (node (node (lf 1297089471254331416) (lf 1144013269854748716) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1925327) (lf 107761535320076) (lf 1925327) (lf 1925327)) (lf 9224480056518695862450) (lf 1134990678310223896)) (node (node (lf 7315234829) (lf 1144052859924365436) (lf 7315234829) (lf 7315234829)) (node (lf 15101239497) (lf 8117306060842591354894) (lf 15101239497) (lf 15101239497)) (lf 139104127525053) (lf 864790093830291508)))) (node (node (node (node (lf 1138821) (lf 954868683447631936) (lf 1138821) (lf 1138821)) (node (lf 16174669993) (lf 1071931485487259656) (lf 16174669993) (lf 16174669993)) (node (lf 6376087635) (lf 8781713106670514438158) (lf 6376087635) (lf 6376087635)) (lf 2105473)) (node (node (lf 1216014782356905990) (lf 131951865495580) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416524441) (lf 846761396367941658) (lf 12416524441) (lf 12416524441)) (node (lf 15101321437) (lf 8781650062872800903194) (lf 15101321437) (lf 15101321437)) (lf 3309861)) (node (node (lf 4093878285) (lf 7084360458003596869660) (lf 4093878285) (lf 4093878285)) (node (lf 9371810785588751483038) (lf 6936669400828223897608) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104396091621) (lf 3309935)) (node (node (lf 125906229436549) (lf 1144052852273938476) (lf 125906229436549) (lf 125906229436549)) (node (lf 184724396580942) (lf 8191093036038052151308) (lf 184724396580942) (lf 184724396580942)) (lf 974951) (lf 783713205909569566))) (node (node (node (lf 4630814725) (lf 138551888011388) (lf 4630814725) (lf 4630814725)) (node (lf 483379) (lf 990890333708189708) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 129753378816036) (lf 68725987057749) (lf 68725987057749)) (lf 141304358772929)) (node (node (lf 9731956873) (lf 13422952492) (lf 9731956873) (lf 9731956873)) (node (lf 35738222026797) (lf 1062947929356861476) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 8191345250811324891172) (lf 7852564549) (lf 7852564549)) (lf 3309885)) (node (node (lf 6375596059) (lf 1080989265364287516) (lf 6375596059) (lf 6375596059)) (node (lf 1459221260487139394) (lf 882780299124572168) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 140203907735783) (lf 83572548526104)) (node (node (lf 15503515783) (lf 9150593972437638709312) (lf 15503515783) (lf 15503515783)) (node (lf 1531287651155091538) (lf 1071933684510752780) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 17114816747) (lf 810740301231980584))) (node (node (node (lf 10134610055) (lf 1026943869671735392) (lf 10134610055) (lf 10134610055)) (node (lf 846777897163571364) (lf 98415820800014) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825498701911) (lf 14898937936) (lf 69825498701911) (lf 69825498701911)) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 125357748519012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95509714830349899919622172) (lf 5239505895649074839560) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040911075) (lf 9445732872617296904260) (lf 16040911075) (lf 16040911075)) (lf 3244369)) (node (node (lf 999903581552427150) (lf 1008898681950535720) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 126458200178822) (lf 6051171644292049518604) (lf 126458200178822) (lf 126458200178822)) (lf 2023669) (lf 756688309610414104)) (node (node (lf 7181033517) (lf 1144046261109768278) (lf 7181033517) (lf 7181033517)) (node (lf 1761431) (lf 120955809267726) (lf 1761431) (lf 1761431)) (lf 139105067180253) (lf 125353654517804))) (node (node (node (lf 7379454317793767399558) (lf 139654083993726) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2023615) (lf 974928) (lf 2023615) (lf 2023615)) (node (lf 8265145767599913156766) (lf 738675006653104154) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293455)) (node (node (lf 87421711769747) (lf 1144046256949018648) (lf 87421711769747) (lf 87421711769747)) (node (lf 1135012671898681500) (lf 7231763262812585050120) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16040960235) (lf 9445804944504986124382) (lf 16040960235) (lf 16040960235)) (lf 3162463)) (node (node (lf 11208532131) (lf 1144016568389681196) (lf 11208532131) (lf 11208532131)) (node (lf 1925259) (lf 129751768203276) (lf 1925259) (lf 1925259)) (lf 8121131061) (lf 85771235459100)) (node (node (lf 59927477723149) (lf 16576544819) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295834777) (lf 7231970431693979353102) (lf 14295834777) (lf 14295834777)) (lf 9445872513899808129212) (lf 1026919680415924276))))) (node (node (node (node (node (lf 155653) (lf 1144013270727770164) (lf 155653) (lf 155653)) (node (lf 11142328850567594819598) (lf 9127223304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711753881) (lf 8191237152325639897102) (lf 16711753881) (lf 16711753881)) (lf 115457138711704186634747966)) (node (node (lf 1155085) (lf 109961364504600) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 14899634270) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 882790194729222170) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 1080950782456741916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 8781289765007005958152) (lf 4228243487) (lf 4228243487)) (lf 1126030764565946594) (lf 3342687)) (node (node (lf 55528357437477) (lf 1144019866924613676) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465167) (lf 7231817308207136849932) (lf 5436465167) (lf 5436465167)) (lf 16712114405) (lf 109961632899100))) (node (node (node (lf 1335431) (lf 131954281373760) (lf 1335431) (lf 1335431)) (node (lf 16174817449) (lf 12013633548) (lf 16174817449) (lf 16174817449)) (node (lf 16846135515) (lf 10335420442) (lf 16846135515) (lf 16846135515)) (lf 70927023808577)) (node (node (lf 113810124972175) (lf 837756401773658142) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341787) (lf 999897533902471194) (lf 4228341787) (lf 4228341787)) (node (lf 6913040483) (lf 8781496945983028166692) (lf 6913040483) (lf 6913040483)) (lf 3309867)) (node (node (lf 121506572230797) (lf 8264979100320919928860) (lf 121506572230797) (lf 121506572230797)) (node (lf 8657575993) (lf 8707556831907562078216) (lf 8657575993) (lf 8657575993)) (lf 138554573168868) (lf 3539315)) (node (node (lf 1026919682161262724) (lf 9297996781644673400884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430150867) (lf 8117414146134136815628) (lf 14430150867) (lf 14430150867)) (lf 2023639) (lf 109961767116830))) (node (node (node (lf 13221601413) (lf 1035944471856726100) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 1071933684510515212) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 122058407919676) (lf 123709890977949) (lf 123709890977949)) (lf 9482770506747171569856)) (node (node (lf 14161240211) (lf 109963243552820) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 999906881429028932) (lf 68723570860085) (lf 68723570860085)) (node (lf 125909316706469) (lf 8781650068370359042084) (lf 125909316706469) (lf 125909316706469)) (lf 3227973)) (node (node (lf 87421577519247) (lf 131951998894110) (lf 87421577519247) (lf 87421577519247)) (node (lf 125358554284229) (lf 1062924286098538504) (lf 125358554284229) (lf 125358554284229)) (lf 131407411994799) (lf 9664815148)) (node (node (lf 31338833158153) (lf 1144046259633373248) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832804037) (lf 9445723834631716569100) (lf 14832804037) (lf 14832804037)) (lf 9372081034554964132026) (lf 963862688562855976))) (node (node (node (lf 1122313) (lf 1135030260728823904) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123072213014) (lf 12013748250) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424395685918) (lf 129757136912476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326217)) (node (node (lf 10268893321) (lf 139651399680126) (lf 10268893321) (lf 10268893321)) (node (lf 103916399665309) (lf 7231754255613330292744) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040425) (lf 1062971565098647632) (lf 6913040425) (lf 6913040425)) (lf 3391829)) (node (node (lf 4362330137) (lf 1117002670025932840) (lf 4362330137) (lf 4362330137)) (node (lf 745551) (lf 8190993956846249820172) (lf 745551) (lf 745551)) (lf 2056439) (lf 954846693215076376)) (node (node (lf 1342130966965354530) (lf 1135039062526099552) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430150809) (lf 6936669404126758780942) (lf 14430150809) (lf 14430150809)) (lf 141304224719037) (lf 139647305891884)))) (node (node (node (node (lf 286727) (lf 1008908580441292858) (lf 286727) (lf 286727)) (node (lf 16040583343) (lf 846751500763291656) (lf 16040583343) (lf 16040583343)) (node (lf 1117010369560772760) (lf 999877188910710798) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 140204578824383)) (node (node (lf 1206988891270258692) (lf 810733704497758236) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12953526453) (lf 15838666860) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 990876586591518746) (lf 70925010329681) (lf 70925010329681)) (lf 3178785)) (node (node (lf 1286173) (lf 837755296490553372) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 103363220307976) (lf 17114341567) (lf 17114341567)) (lf 1639378441399517284) (lf 3195245)) (node (node (lf 88255274378863047984037892) (lf 1135030259721961516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1827023) (lf 8707556834106585333772) (lf 1827023) (lf 1827023)) (lf 16980549845) (lf 1035913685531148316))) (node (node (node (lf 729663413244969092) (lf 116561655455828) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 131954281660584) (lf 738667312688955404) (lf 131954281660584) (lf 131954281660584)) (node (lf 14967070875) (lf 130852219371546) (lf 14967070875) (lf 14967070875)) (lf 70926889394241)) (node (node (lf 6420178585566483398790) (lf 837761899331797032) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855787295844221082) (lf 1153006175592538138) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007331) (lf 8781532974780047196196) (lf 15504007331) (lf 15504007331)) (lf 3391797)) (node (node (lf 120956816408716) (lf 8265006121918684200988) (lf 120956816408716) (lf 120956816408716)) (node (lf 17248559293) (lf 8117306057544056471560) (lf 17248559293) (lf 17248559293)) (lf 13503584176538450182222) (lf 3187075)) (node (node (lf 6912598055) (lf 1080987067951611956) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 8191237151226128269324) (lf 14430134419) (lf 14430134419)) (lf 17249018041) (lf 1035914785042776094))) (node (node (node (lf 1006706695) (lf 1008923973604081750) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337380) (lf 1153019920293822476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053717661) (lf 13153992772) (lf 139103053717661) (lf 139103053717661)) (lf 3162371)) (node (node (lf 5838675991) (lf 1008908580776837178) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977629) (lf 122052099571763) (lf 35738221977629) (lf 35738221977629)) (node (lf 134705543946405) (lf 8117450201319434911804) (lf 134705543946405) (lf 134705543946405)) (lf 3162443)) (node (node (lf 122608365592731) (lf 8265006123018195828766) (lf 122608365592731) (lf 122608365592731)) (node (lf 125358554259588) (lf 9445723832432693313544) (lf 125358554259588) (lf 125358554259588)) (lf 9372026984762365821102) (lf 105562781081664)) (node (node (lf 92919941079177) (lf 1035953272043389028) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 8781713105571002810380) (lf 1761367) (lf 1761367)) (lf 70926889492573) (lf 131952670761000))) (node (node (node (lf 9740061028098481635332) (lf 1117018061242564708) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1515671) (lf 16577232932) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 130856782774366) (lf 140202833862871) (lf 140202833862871)) (lf 3260685)) (node (node (lf 50031738724379) (lf 1117015862554853472) (lf 50031738724379) (lf 50031738724379)) (node (lf 139101174472885) (lf 8707493781512778776584) (lf 139101174472885) (lf 139101174472885)) (node (lf 197918938923048) (lf 1153052355081388112) (lf 197918938923048) (lf 197918938923048)) (lf 3490135)) (node (node (lf 6509797401) (lf 864790088797028396) (lf 6509797401) (lf 6509797401)) (node (lf 876635) (lf 84671790792716) (lf 876635) (lf 876635)) (lf 2056371) (lf 1035911486507892760)) (node (node (lf 7315234853) (lf 9372081019704308629600) (lf 7315234853) (lf 7315234853)) (node (lf 16711868617) (lf 6936714440123032567822) (lf 16711868617) (lf 16711868617)) (lf 139104664527069) (lf 131953073414190)))) (node (node (node (node (lf 548899) (lf 1135009370007896122) (lf 548899) (lf 548899)) (node (lf 1071961176664227982) (lf 999873890375589896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 9445723835731228196878) (lf 6376104027) (lf 6376104027)) (lf 9445881521099733975230)) (node (node (lf 85771370446980) (lf 963856091828633628) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953526441) (lf 16577839214) (lf 12953526441) (lf 12953526441)) (node (lf 6510321745) (lf 8191345245313766752282) (lf 6510321745) (lf 6510321745)) (lf 3178789)) (node (node (lf 33537051025421) (lf 1144000075715149852) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 122054918258696) (lf 12819226783) (lf 12819226783)) (lf 132507057873125) (lf 3342701)) (node (node (lf 125906229436579) (lf 139654083887148) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966972559) (lf 7231862344203410636812) (lf 14966972559) (lf 14966972559)) (lf 16443416757) (lf 1144000076588236828))) (node (node (node (lf 4630585349) (lf 126457260105830) (lf 4630585349) (lf 4630585349)) (node (lf 131954281611408) (lf 1112496869495832588) (lf 131954281611408) (lf 131954281611408)) (node (lf 1810525) (lf 11006509092) (lf 1810525) (lf 1810525)) (lf 14167680482238152835136)) (node (node (lf 7600842271574514024582) (lf 98965710602284) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1126004372998078618) (lf 98417297195044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778806341) (lf 1062939679261327396) (lf 6778806341) (lf 6778806341)) (lf 3424567)) (node (node (lf 120958896808076) (lf 131954818383900) (lf 120958896808076) (lf 120958896808076)) (node (lf 680003) (lf 7231970428395444469768) (lf 680003) (lf 680003)) (lf 110621361574202983892762670) (lf 3383707)) (node (node (lf 15503515811) (lf 1144046259230720058) (lf 15503515811) (lf 15503515811)) (node (lf 51132995625029) (lf 990868890010124300) (lf 51132995625029) (lf 51132995625029)) (lf 16980599019) (lf 1144001176099864606))) (node (node (node (lf 2617368583) (lf 1117010364661170262) (lf 2617368583) (lf 2617368583)) (node (lf 134702859493557) (lf 806234502782550030) (lf 134702859493557) (lf 134702859493557)) (node (lf 1135028616763703452) (lf 130855037943876) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3416479)) (node (node (lf 14429642899) (lf 109964048859200) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 1153042459476590643) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099004218327990436) (lf 8781641078763290329156) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342667)) (node (node (lf 999886538786652302) (lf 1144046257351671838) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117661570236550) (lf 9445804897225986129928) (lf 117661570236550) (lf 117661570236550)) (lf 17248952557) (lf 136349106659448)) (node (node (lf 12416524425) (lf 136355549610104) (lf 12416524425) (lf 12416524425)) (node (lf 1761491) (lf 103363622961166) (lf 1761491) (lf 1761491)) (lf 114852565098911132447113276) (lf 98965375057964))) (node (node (node (lf 7379382255801213173892) (lf 1144040758518464614) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466519) (lf 16577495108) (lf 1466519) (lf 1466519)) (node (lf 140202699612319) (lf 140753461313646) (lf 140202699612319) (lf 140202699612319)) (lf 3211535)) (node (node (lf 10404369013426501156891) (lf 138554572406908) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1135012671898730676) (lf 5682236760618164142088) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 893035) (lf 8781713149551467921500) (lf 893035) (lf 893035)) (lf 3244381)) (node (node (lf 1297089473536049180) (lf 864793387331960876) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1695883) (lf 9395896332) (lf 1695883) (lf 1695883)) (lf 2007157) (lf 1143997877564981272)) (node (node (lf 33538124849165) (lf 2023475) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711950549) (lf 8191093037137563779086) (lf 16711950549) (lf 16711950549)) (lf 9445872513900345131228) (lf 109963243511860)))) (node (node (node (node (lf 1204357) (lf 963875882702389312) (lf 1204357) (lf 1204357)) (node (lf 12953444497) (lf 1153019920025387016) (lf 12953444497) (lf 12953444497)) (node (lf 8255168603) (lf 9445795893325266255886) (lf 8255168603) (lf 8255168603)) (lf 70927023841401)) (node (node (lf 1216014783430647814) (lf 1116978479159509020) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16711622825) (lf 882803943590625306) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 7231970443788607258660) (lf 141302345490653) (lf 141302345490653)) (lf 3326245)) (node (node (lf 6241361933) (lf 8264952078723155656732) (lf 6241361933) (lf 6241361933)) (node (lf 1581121) (lf 7231817306008113594376) (lf 1581121) (lf 1581121)) (lf 1135039063399416036) (lf 3342703)) (node (node (lf 810740302977712260) (lf 1080987067548958766) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 22549241934) (lf 8707601870102859120652) (lf 22549241934) (lf 22549241934)) (lf 974935) (lf 810734803673841694))) (node (node (node (lf 9463472261) (lf 139651399639166) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 1112511163147206668) (lf 417827) (lf 417827)) (node (lf 12839492374438441861204) (lf 130852890460196) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224751809)) (node (node (lf 9731940489) (lf 123154966773804) (lf 9731940489) (lf 9731940489)) (node (lf 35738222026781) (lf 1071946878650048548) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 8707854084876131860516) (lf 6778560549) (lf 6778560549)) (lf 3350935)) (node (node (lf 2080563215) (lf 1117024659453181980) (lf 2080563215) (lf 2080563215)) (node (lf 1459212463387459588) (lf 8191237149027105013768) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132507192058031) (lf 85771571781660)) (node (node (lf 8486285992611741450374) (lf 9298167925027583557696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531287650685304900) (lf 1152998479011381260) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 17114816731) (lf 837761898996252712))) (node (node (node (lf 11208351879) (lf 1035951068926492768) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 990890333842407438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664186958) (lf 15838576720) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3178761)) (node (node (lf 1253401) (lf 126457260146790) (lf 1253401) (lf 1253401)) (node (lf 95509714816837451367415836) (lf 76974940848136) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504007335) (lf 999920069864292432) (lf 15504007335) (lf 15504007335)) (lf 3260753)) (node (node (lf 8191210140077751713934) (lf 1008916278968844328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646789) (lf 6936615359831718608908) (lf 1646789) (lf 1646789)) (lf 2056437) (lf 83572212203544)) (node (node (lf 7181131821) (lf 1080989269927690336) (lf 7181131821) (lf 7181131821)) (node (lf 14967038163) (lf 122055320911886) (lf 14967038163) (lf 14967038163)) (lf 139105067180221) (lf 126453166161964))) (node (node (node (lf 7379454317793767399556) (lf 1135043454868357240) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1368215) (lf 2023504) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194654) (lf 8117306067439661121562) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326223)) (node (node (lf 102815008792731) (lf 711654505984540700) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592315) (lf 639585919246123016) (lf 4362592315) (lf 4362592315)) (lf 15906726115) (lf 3211615)) (node (node (lf 15235063971) (lf 1008911876090232876) (lf 15235063971) (lf 15235063971)) (node (lf 128657491869834) (lf 130851279847436) (lf 128657491869834) (lf 128657491869834)) (lf 8389566549) (lf 783712106397941788)) (node (node (lf 1433647) (lf 806221308240166920) (lf 1433647) (lf 1433647)) (node (lf 16711852185) (lf 8117414147233648443406) (lf 16711852185) (lf 16711852185)) (lf 9335178535360133824700) (lf 1035926879670681652))))) (node (node (node (node (node (lf 286725) (lf 864793392365174842) (lf 286725) (lf 286725)) (node (lf 11745419407) (lf 12013600776) (lf 11745419407) (lf 11745419407)) (node (lf 1117015867253227720) (lf 8707745986390446866446) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358887647)) (node (node (lf 147336437276676) (lf 1026904287588679704) (lf 147336437276676) (lf 147336437276676)) (node (lf 3825639465) (lf 16577708126) (lf 3825639465) (lf 3825639465)) (node (lf 53332690051153) (lf 8117450182627737239578) (lf 53332690051153) (lf 53332690051153)) (lf 3277083)) (node (node (lf 8043618172539944263818) (lf 9371657643955939688476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341871) (lf 9445372551661757775880) (lf 8523341871) (lf 8523341871)) (lf 1941613) (lf 3514795)) (node (node (lf 55528894308389) (lf 1026943867054456876) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449862223) (lf 693631313797922828) (lf 7449862223) (lf 7449862223)) (lf 16712114389) (lf 954848892238331932))) (node (node (node (lf 1204363) (lf 1116998270033264704) (lf 1204363) (lf 1204363)) (node (lf 16174620817) (lf 16577036300) (lf 16174620817) (lf 16174620817)) (node (lf 14832853147) (lf 120956614574106) (lf 14832853147) (lf 14832853147)) (lf 70927023611969)) (node (node (lf 113811198713999) (lf 109961767157790) (lf 113811198713999) (lf 113811198713999)) (node (lf 105016045559963) (lf 1112511164086730778) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 882795692287361060) (lf 15504023779) (lf 15504023779)) (lf 3326251)) (node (node (lf 121508719730843) (lf 1080966175619760156) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575613) (lf 8781343808202534502408) (lf 12953575613) (lf 12953575613)) (lf 1957999) (lf 3252619)) (node (node (lf 1026919682362613892) (lf 1080969475765305396) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698586323) (lf 8781496932788888633356) (lf 14698586323) (lf 14698586323)) (lf 2039929) (lf 954849991749959710))) (node (node (node (lf 13221798021) (lf 131955623551060) (lf 13221798021) (lf 13221798021)) (node (lf 1466515) (lf 1071955127001006092) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 129754989428796) (lf 139103053766813) (lf 139103053766813)) (lf 9482770506746634698944)) (node (node (lf 945853788618670227) (lf 1008905282241953844) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 33539064438813) (lf 1153029268759904324) (lf 33539064438813) (lf 33539064438813)) (node (lf 134706081079493) (lf 9445732855025110859812) (lf 134706081079493) (lf 134706081079493)) (lf 3260741)) (node (node (lf 122606218076311) (lf 1144001175226777630) (lf 122606218076311) (lf 122606218076311)) (node (lf 116561655931012) (lf 8191345235418162102280) (lf 116561655931012) (lf 116561655931012)) (lf 140203773452463) (lf 9664225324)) (node (node (lf 2751766537) (lf 1026943873765376096) (lf 2751766537) (lf 2751766537)) (node (lf 16443482325) (lf 8707863078881247084556) (lf 16443482325) (lf 16443482325)) (lf 2072701) (lf 1008898684836642856))) (node (node (node (lf 22541666164743) (lf 1144037459983581280) (lf 22541666164743) (lf 22541666164743)) (node (lf 1515699) (lf 16577151002) (lf 1515699) (lf 1515699)) (node (lf 105785658223678075989245982) (lf 130856648556636) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178765)) (node (node (lf 12416393353) (lf 1026943870007279712) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 630578719991365640) (lf 139100906021045) (lf 139100906021045)) (node (lf 8121016361) (lf 1071978764487606352) (lf 8121016361) (lf 8121016361)) (lf 3424597)) (node (node (lf 6509813785) (lf 1080987067146305576) (lf 6509813785) (lf 6509813785)) (node (lf 876623) (lf 8707502790911056789516) (lf 876623) (lf 876623)) (lf 2023651) (lf 963853892469833752)) (node (node (lf 1342130966965370914) (lf 1144046261780856928) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15101255881) (lf 7231817309306648477710) (lf 15101255881) (lf 15101255881)) (lf 141304224653533) (lf 864786795295408174)))) (node (node (node (node (lf 548871) (lf 1035930178205564986) (lf 548871) (lf 548871)) (node (lf 16040452239) (lf 846775145363636232) (lf 16040452239) (lf 16040452239)) (node (lf 1117015867253129368) (lf 8191345238716696985614) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 140203773386943)) (node (node (lf 702640716170477700) (lf 837755302262030364) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416622761) (lf 16577822828) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 999883785980477466) (lf 6510338129) (lf 6510338129)) (lf 3211553)) (node (node (lf 1946378253) (lf 864776894657429532) (lf 1946378253) (lf 1946378253)) (node (lf 12819325103) (lf 107761266884616) (lf 12819325103) (lf 12819325103)) (lf 1639370194860933164) (lf 3244397)) (node (node (lf 88255274414891845003001860) (lf 1144037459110920236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1958095) (lf 8781343810401557757964) (lf 1958095) (lf 1958095)) (lf 16980549813) (lf 131951865454620))) (node (node (node (lf 1089541) (lf 117661167083606) (lf 1089541) (lf 1089541)) (node (lf 131953073651856) (lf 1112479277309526028) (lf 131953073651856) (lf 131953073651856)) (node (lf 14698569883) (lf 140747824168986) (lf 14698569883) (lf 14698569883)) (lf 70926620958785)) (node (node (lf 7600770206283894702214) (lf 109962438246440) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1126004373065261234) (lf 846766893926080548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15772442787) (lf 9445615761434799013924) (lf 15772442787) (lf 15772442787)) (lf 3424565)) (node (node (lf 120958896808090) (lf 1080969474154692636) (lf 120958896808090) (lf 120958896808090)) (node (lf 17248559289) (lf 8191093033839028895752) (lf 17248559289) (lf 17248559289)) (lf 13503516619794991923246) (lf 3219847)) (node (node (lf 11745435815) (lf 1144046258828066868) (lf 11745435815) (lf 11745435815)) (node (lf 14698569875) (lf 8707745985290935238668) (lf 14698569875) (lf 14698569875)) (lf 1153058410315284664) (lf 131951999672350))) (node (node (node (lf 1543577607) (lf 1026938372113596502) (lf 1543577607) (lf 1543577607)) (node (lf 11363716799950966136882) (lf 1153057303689166860) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1135030266232520916) (lf 120959433146436) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3227907)) (node (node (lf 10268893331) (lf 1026922979286351930) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311925) (lf 130849266335795) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008066820260036) (lf 990899676335702084) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195211)) (node (node (lf 122606218043535) (lf 1080969474288910366) (lf 122606218043535) (lf 122606218043535)) (node (lf 15503909065) (lf 8707863076682223829000) (lf 15503909065) (lf 15503909065)) (lf 141303419363565) (lf 13422952587)) (node (node (lf 11342766217) (lf 131956697792612) (lf 11342766217) (lf 11342766217)) (node (lf 12618104422856248672278) (lf 9445795892225754628108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889492541) (lf 1116985075893731368))) (node (node (node (lf 110512261111941) (lf 1135032459752079460) (lf 110512261111941) (lf 110512261111941)) (node (lf 2023609) (lf 12616958003) (lf 2023609) (lf 2023609)) (node (lf 140202833862863) (lf 140752387571806) (lf 140202833862863) (lf 140202833862863)) (lf 3293453)) (node (node (lf 50031738740763) (lf 1135030261064368224) (lf 50031738740763) (lf 50031738740763)) (node (lf 139101174472861) (lf 8781280757807751200776) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925227) (lf 8707863122861712195676) (lf 1925227) (lf 1925227)) (lf 3539287)) (node (node (lf 6510092317) (lf 131953475354668) (lf 6510092317) (lf 6510092317)) (node (lf 1486246157188972610) (lf 90169349013516) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1859795) (lf 131951597019160)) (node (node (lf 4094009357) (lf 1135043461646352504) (lf 4094009357) (lf 4094009357)) (node (lf 14430052505) (lf 7231862345302922264590) (lf 14430052505) (lf 14430052505)) (lf 139104664527037) (lf 1116988374428614702)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144016569262653498) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12953444521) (lf 999897532694511624) (lf 12953444521) (lf 12953444521)) (node (lf 8255152219) (lf 8707863079980758712334) (lf 8255152219) (lf 8255152219)) (lf 9445881518900173848766)) (node (node (lf 1171471) (lf 1008892088102420508) (lf 1171471) (lf 1171471)) (node (lf 12953526425) (lf 738675004706947098) (lf 12953526425) (lf 12953526425)) (node (lf 8657838173) (lf 8707854079378573721626) (lf 8657838173) (lf 8657838173)) (lf 3195173)) (node (node (lf 51129237069837) (lf 6862972507520915324956) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 129751499767816) (lf 17114325167) (lf 17114325167)) (lf 139104396091627) (lf 3211631)) (node (node (lf 125906229469349) (lf 1135043453861691436) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040714383) (lf 738667310071709708) (lf 16040714383) (lf 16040714383)) (lf 991351) (lf 756691608145297438))) (node (node (node (lf 2483134469) (lf 16107765899) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 98415686582284) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 120957285662756) (lf 68725718605909) (lf 68725718605909)) (lf 141304359002305)) (node (node (lf 79724190736521) (lf 102264245534764) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 990882084149420068) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1071946878650286116) (lf 7315693637) (lf 7315693637)) (lf 3506487)) (node (node (lf 1302559) (lf 1080987066340999196) (lf 1302559) (lf 1302559)) (node (lf 811075) (lf 8117414143935113560072) (lf 811075) (lf 811075)) (lf 132507192090855) (lf 3441023)) (node (node (lf 11745419399) (lf 8412724209487914467392) (lf 11745419399) (lf 11745419399)) (node (lf 64327672045637) (lf 999876089399083020) (lf 64327672045637) (lf 64327672045637)) (lf 16980599003) (lf 92368305225768))) (node (node (node (lf 9597689991) (lf 1135024763170685014) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025317) (lf 846754799298174990) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135030266232471708) (lf 140750642741316) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3449251)) (node (node (lf 10671546503) (lf 1026926277821235264) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810925) (lf 1062971569863491678) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008066820014244) (lf 9445723865418042146884) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178833)) (node (node (lf 999903581552459926) (lf 9372080983420424912926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126457663258758) (lf 78074720927756) (lf 126457663258758) (lf 126457663258758)) (lf 140753663541484) (lf 138548129915004)) (node (node (lf 828755251310133384) (lf 139654084493438) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1827031) (lf 107761669537806) (lf 1827031) (lf 1827031)) (lf 141304224768221) (lf 105562444922924))) (node (node (node (lf 7379454313395251101828) (lf 136355549110392) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1564839) (lf 655411) (lf 1564839) (lf 1564839)) (node (lf 140202699579551) (lf 6936714446720102334490) (lf 140202699579551) (lf 140202699579551)) (lf 3244303)) (node (node (lf 10404369013426366930962) (lf 139654084034686) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1135012671898730652) (lf 6051171642093026263048) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 909419) (lf 9445795936206219739228) (lf 909419) (lf 909419)) (lf 3277149)) (node (node (lf 1335331) (lf 131953878057004) (lf 1335331) (lf 1335331)) (node (lf 1925339) (lf 120955675049996) (lf 1925339) (lf 1925339)) (lf 8389599349) (lf 711654512359882780)) (node (node (lf 59927477723173) (lf 135800021213210) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101239449) (lf 8781388847497343172622) (lf 15101239449) (lf 15101239449)) (lf 9445872513900345131196) (lf 963869285632622644)))) (node (node (node (node (lf 1335429) (lf 1008911878976176192) (lf 1335429) (lf 1335429)) (node (lf 16174817455) (lf 639588116323221516) (lf 16174817455) (lf 16174817455)) (node (lf 6376087579) (lf 90170288537626) (lf 6376087579) (lf 6376087579)) (lf 70927023841377)) (node (node (lf 1216014783430770703) (lf 1134992877669023772) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 84667764465690) (lf 16711622809) (lf 16711622809)) (node (lf 17248821471) (lf 846766895268331556) (lf 17248821471) (lf 17248821471)) (lf 3162411)) (node (node (lf 6241624093) (lf 1080962877084827676) (lf 6241624093) (lf 6241624093)) (node (lf 8657575999) (lf 693629114774667272) (lf 8657575999) (lf 8657575999)) (lf 131957302051044) (lf 3359091)) (node (node (lf 1026919682362613922) (lf 1144046258425413678) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 184724396580942) (lf 8781388846397831544844) (lf 184724396580942) (lf 184724396580942)) (lf 2040055) (lf 837756401438113822))) (node (node (node (lf 11074084997) (lf 963886877818667092) (lf 11074084997) (lf 11074084997)) (node (lf 417811) (lf 1062926485121556492) (lf 417811) (lf 417811)) (node (lf 12839366271999406669852) (lf 107764756545596) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303956250817)) (node (node (lf 79724123619464) (lf 16107307052) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723839311931) (lf 990895278289027123) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162274341) (lf 8781641061171104284708) (lf 59930162274341) (lf 59930162274341)) (lf 3547567)) (node (node (lf 6375596047) (lf 1135039057962696732) (lf 6375596047) (lf 6375596047)) (node (lf 1459221259480481796) (lf 8781532959386884407304) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 140203907735759) (lf 86871083409438)) (node (node (lf 1384489) (lf 9371954901322555981888) (lf 1384489) (lf 1384489)) (node (lf 14832804051) (lf 8191345237617185357836) (lf 14832804051) (lf 14832804051)) (lf 17114816699) (lf 864783496760524840))) (node (node (node (lf 1171591) (lf 131956428857440) (lf 1171591) (lf 1171591)) (node (lf 1098981675520925874) (lf 999897533097164814) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 105784551419033653416149022) (lf 15972810832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211529)) (node (node (lf 1677910025) (lf 16107765904) (lf 1677910025) (lf 1677910025)) (node (lf 106115557187765) (lf 5682227753418909384712) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040911015) (lf 1062970465587003472) (lf 16040911015) (lf 16040911015)) (lf 3293521)) (node (node (lf 2080612377) (lf 1026930677478359080) (lf 2080612377) (lf 2080612377)) (node (lf 13490495625) (lf 7231763265011608305676) (lf 13490495625) (lf 13490495625)) (lf 2007267) (lf 810731505138958360)) (node (node (lf 1342104577880981538) (lf 9150612004428334268512) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15101255893) (lf 129751902421006) (lf 15101255893) (lf 15101255893)) (lf 139105067049149) (lf 16107266092))) (node (node (node (lf 1155211) (lf 1144050654123114616) (lf 1155211) (lf 1155211)) (node (lf 2023591) (lf 14764703795) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161129118) (lf 8191093043734633545754) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375385)) (node (node (lf 120407194837147) (lf 6641539521041959993372) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 8117206978352254140424) (lf 4228341807) (lf 4228341807)) (lf 16846266603) (lf 3277151)) (node (node (lf 1017911383462019235) (lf 131954280759340) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695823) (lf 140746884644876) (lf 1695823) (lf 1695823)) (lf 8389566517) (lf 810733704162213916)) (node (node (lf 3154436111) (lf 1112466082901360648) (lf 3154436111) (lf 3154436111)) (node (lf 16711950537) (lf 8781496933888400261134) (lf 16711950537) (lf 16711950537)) (lf 9445872510601273245884) (lf 131953476067380))))) (node (node (node (node (node (lf 548869) (lf 109963646165050) (lf 548869) (lf 548869)) (node (lf 16040452263) (lf 9127780360) (lf 16040452263) (lf 16040452263)) (node (lf 1008923978503880856) (lf 8781532962685419290638) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304358887615)) (node (node (lf 147337511018500) (lf 711654512695427100) (lf 147337511018500) (lf 147337511018500)) (node (lf 3825639449) (lf 15838576691) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329693) (lf 8191237158922709663770) (lf 70925010329693) (lf 70925010329693)) (lf 3293467)) (node (node (lf 8043618171440365453450) (lf 1080956280014962716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 84671522357256) (lf 12953575611) (lf 12953575611)) (lf 68726792478765) (lf 3309929)) (node (node (lf 55528894341157) (lf 131956428505132) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989263) (lf 8117261023746805940236) (lf 6375989263) (lf 6375989263)) (lf 16712114357) (lf 1008892087766876188))) (node (node (node (lf 1335435) (lf 1135012668542779456) (lf 1335435) (lf 1335435)) (node (lf 16174817425) (lf 738667308125552652) (lf 16174817425) (lf 16174817425)) (node (lf 14967070931) (lf 122056126218266) (lf 14967070931) (lf 14967070931)) (lf 70926889590881)) (node (node (lf 96217938911367) (lf 92368640770088) (lf 96217938911367) (lf 96217938911367)) (node (lf 138001528627387) (lf 1062947928685772826) (lf 138001528627387) (lf 138001528627387)) (node (lf 15772459235) (lf 8117450188125295378468) (lf 15772459235) (lf 15772459235)) (lf 3440943)) (node (node (lf 121508719730829) (lf 9297996768450533867548) (lf 121508719730829) (lf 121508719730829)) (node (lf 17248559295) (lf 9445426594857286320136) (lf 17248559295) (lf 17248559295)) (lf 69826438324271) (lf 3375481)) (node (node (lf 3154452519) (lf 9298023803242437673012) (lf 3154452519) (lf 3154452519)) (node (lf 14295916691) (lf 882782498147827724) (lf 14295916691) (lf 14295916691)) (lf 13872528070710259515448) (lf 963857191004717086))) (node (node (node (lf 882795696314450053) (lf 1135023663659057236) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1482805) (lf 1071933685114978316) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 130854501072956) (lf 139103322218709) (lf 139103322218709)) (lf 9482770504547611443392)) (node (node (lf 1237015) (lf 131953476108340) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 120952453726259) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081079461) (lf 8781713118765142343716) (lf 134706081079461) (lf 134706081079461)) (lf 3293509)) (node (node (lf 105014032031887) (lf 6862999530218191224862) (lf 105014032031887) (lf 105014032031887)) (node (lf 125357748953220) (lf 8707854069482969071624) (lf 125357748953220) (lf 125357748953220)) (lf 9372026984762366017742) (lf 95667176431662)) (node (node (lf 3825541129) (lf 131956429357152) (lf 3825541129) (lf 3825541129)) (node (lf 16443416773) (lf 8781650055176219508748) (lf 16443416773) (lf 16443416773)) (lf 70926889607261) (lf 1026913083346157608))) (node (node (node (lf 1188963496369373188) (lf 1144037459110920259) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564857) (lf 12013830180) (lf 1564857) (lf 1564857)) (node (lf 140202833862875) (lf 140752253354076) (lf 140202833862875) (lf 140202833862875)) (lf 3195149)) (node (node (lf 101165338640520) (lf 1035951069262037088) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100906021021) (lf 8117197971152999383048) (lf 139100906021021) (lf 139100906021021)) (node (lf 8120999977) (lf 1071986461069115472) (lf 8120999977) (lf 8120999977)) (lf 3359063)) (node (node (lf 6510092319) (lf 9371954888128416448552) (lf 6510092319) (lf 6510092319)) (node (lf 745539) (lf 8781289767206029213708) (lf 745539) (lf 745539)) (lf 2023603) (lf 1008889888743620632)) (node (node (lf 4094009381) (lf 9298276029010826690656) (lf 4094009381) (lf 4094009381)) (node (lf 16711950551) (lf 693632413309550606) (lf 16711950551) (lf 16711950551)) (lf 141304224653501) (lf 963865987097739310)))) (node (node (node (node (lf 286739) (lf 131953878720570) (lf 286739) (lf 286739)) (node (lf 131403384938639) (lf 990866690986631176) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867118911640) (lf 8707854072781503954958) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881521099734106334)) (node (node (lf 79174300680324) (lf 109961632940060) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416622745) (lf 15972810803) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 1062934181703188506) (lf 8657838175) (lf 8657838175)) (lf 3277089)) (node (node (lf 4093878299) (lf 1008892084880769052) (lf 4093878299) (lf 4093878299)) (node (lf 12819325087) (lf 9127460872) (lf 12819325087) (lf 12819325087)) (lf 1639378441399517228) (lf 3260781)) (node (node (lf 88255274414894044026257412) (lf 136355548954668) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695887) (lf 9445426597056309575692) (lf 1695887) (lf 1695887)) (lf 16443547861) (lf 1116978478823964700))) (node (node (node (lf 872488965) (lf 123158725222496) (lf 872488965) (lf 872488965)) (node (lf 131954281660560) (lf 846753699786547212) (lf 131954281660560) (lf 131954281660560)) (node (lf 16846119067) (lf 103365099356196) (lf 16846119067) (lf 16846119067)) (lf 14167680482238421467232)) (node (node (lf 7600842263877932630150) (lf 1008898685172187176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 1112496871106445348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1053968771944571042) (lf 990882084149657636) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3359031)) (node (node (lf 990895282651873420) (lf 9371810766343270563868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 8707601867903835865096) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13503584176538449985582) (lf 3416479)) (node (node (lf 15503532199) (lf 9298023806540972556346) (lf 15503532199) (lf 15503532199)) (node (lf 981902380739747986) (lf 8781532961585907662860) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389615675) (lf 1116979578335592478))) (node (node (node (lf 2617319431) (lf 1035945571368353878) (lf 2617319431) (lf 2617319431)) (node (lf 11363716797751741530148) (lf 9529876494) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1008927827197329564) (lf 122058944790596) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3252619)) (node (node (lf 10671562903) (lf 131953878761530) (lf 10671562903) (lf 10671562903)) (node (lf 35738221912093) (lf 999920069864292403) (lf 35738221912093) (lf 35738221912093)) (node (lf 1099008066820260004) (lf 999906875724660804) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260747)) (node (node (lf 122608365592719) (lf 1080987066475216926) (lf 122608365592719) (lf 122608365592719)) (node (lf 15503794311) (lf 8781650052977196253192) (lf 15503794311) (lf 15503794311)) (lf 16175194349) (lf 123154967126112)) (node (node (lf 12416524453) (lf 1117018065336205412) (lf 12416524453) (lf 12416524453)) (node (lf 1540295949585891350) (lf 84671925010446) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 70926889361469) (lf 1134999474403246120))) (node (node (node (lf 92919001391241) (lf 1144039659006836836) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564851) (lf 12617932860) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 130857722298476) (lf 140202833862815) (lf 140202833862815)) (lf 3326221)) (node (node (lf 10404224882845128286226) (lf 1144037460319125600) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100905971869) (lf 9445363544462503018504) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449976939) (lf 8781650099156684619868) (lf 7449976939) (lf 7449976939)) (lf 3178845)) (node (node (lf 6510092313) (lf 1135006070465789996) (lf 6510092313) (lf 6510092313)) (node (lf 1794255) (lf 103363488743436) (lf 1794255) (lf 1794255)) (lf 1859763) (lf 1116976279800709144)) (node (node (lf 7315365933) (lf 1144050660901109880) (lf 7315365933) (lf 7315365933)) (node (lf 16711868569) (lf 738668409583337486) (lf 16711868569) (lf 16711868569)) (lf 139104664395965) (lf 1135002772938129454)))) (node (node (node (node (lf 1106053) (lf 109964048818240) (lf 1106053) (lf 1106053)) (node (lf 11745435793) (lf 1062947927477813256) (lf 11745435793) (lf 11745435793)) (node (lf 6241869851) (lf 8781650056275731136526) (lf 6241869851) (lf 6241869851)) (lf 9408965512754617893054)) (node (node (lf 1215997190170861574) (lf 1026906486611935260) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16711688377) (lf 806234503587856410) (lf 16711688377) (lf 16711688377)) (node (lf 8657838161) (lf 8707863086577828479002) (lf 8657838161) (lf 8657838161)) (lf 3227941)) (node (node (lf 51131384569883) (lf 6862999529118679597084) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325151) (lf 130851011411976) (lf 17114325151) (lf 17114325151)) (lf 139104127639781) (lf 3285391)) (node (node (lf 125905424130181) (lf 1144050653250650156) (lf 125905424130181) (lf 125905424130181)) (node (lf 184724396580942) (lf 8117306059743079727116) (lf 184724396580942) (lf 184724396580942)) (lf 1040503) (lf 86870747086878))) (node (node (node (lf 4630618117) (lf 136352864755832) (lf 4630618117) (lf 4630618117)) (node (lf 434227) (lf 135799081926668) (lf 434227) (lf 434227)) (node (lf 51133398294557) (lf 122056797306916) (lf 51133398294557) (lf 51133398294557)) (lf 141304358969537)) (node (node (lf 9731956877) (lf 105562780467244) (lf 9731956877) (lf 9731956877)) (node (lf 35738222026805) (lf 1112510065246175268) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 1153011673150914596) (lf 7315693605) (lf 7315693605)) (lf 3522871)) (node (node (lf 2080595983) (lf 9298167905236374257692) (lf 2080595983) (lf 2080595983)) (node (lf 1613893) (lf 8781496930589865377800) (lf 1613893) (lf 1613893)) (lf 140203907735787) (lf 3309953)) (node (node (lf 15503581351) (lf 1080987068756918336) (lf 15503581351) (lf 15503581351)) (node (lf 12544308438262509879364) (lf 1062926485121794060) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980598971) (lf 783718703467708456))) (node (node (node (lf 1122439) (lf 1144031962425442390) (lf 1122439) (lf 1122439)) (node (lf 134702859460773) (lf 78070694699022) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 14764703824) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 14429708439) (lf 123158725263456) (lf 14429708439) (lf 14429708439)) (node (lf 68723570745373) (lf 1071978764487606323) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 8781650085962545086532) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 999903581552459918) (lf 864783491727196200) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126458200129670) (lf 5682236762817187397644) (lf 126458200129670) (lf 126458200129670)) (lf 111830139851395718072385586) (lf 139647641542782)) (node (node (lf 3959808045) (lf 1144046260975550548) (lf 3959808045) (lf 3959808045)) (node (lf 14967038103) (lf 9530114062) (lf 14967038103) (lf 14967038103)) (lf 141304224768189) (lf 123154631229484))) (node (node (node (lf 7379454317793297612932) (lf 138554572365948) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564823) (lf 1466448) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194702) (lf 7231862351899992031258) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260687)) (node (node (lf 10404369013426501148690) (lf 1080987066072563736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1135011022429913244) (lf 6936615357632695353352) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1007723) (lf 8781713150650979549278) (lf 1007723) (lf 1007723)) (lf 3342685)) (node (node (lf 303139) (lf 1135009369000722476) (lf 303139) (lf 303139)) (node (lf 1794187) (lf 122055186694156) (lf 1794187) (lf 1794187)) (lf 8121131093) (lf 756690508633669660)) (node (node (lf 59926403915789) (lf 135800692301860) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711852233) (lf 9445471634152094990350) (lf 16711852233) (lf 16711852233)) (lf 9445872513900345000124) (lf 1008905281906409524)))) (node (node (node (node (lf 1138823) (lf 1026926277485690944) (lf 1138823) (lf 1138823)) (node (lf 16174669969) (lf 806222408020246540) (lf 16174669969) (lf 16174669969)) (node (lf 14967087323) (lf 103364428267546) (lf 14967087323) (lf 14967087323)) (lf 70927023841345)) (node (node (lf 87420906365063) (lf 86871082631198) (lf 87420906365063) (lf 87420906365063)) (node (lf 1531963) (lf 990876586591281178) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 8117414159328276348964) (lf 17248821469) (lf 17248821469)) (lf 3195179)) (node (node (lf 51131384569869) (lf 9297969746852769595420) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575929) (lf 8117261021547782684680) (lf 4362575929) (lf 4362575929)) (lf 138554573168874) (lf 3391859)) (node (node (lf 1026913085091496068) (lf 7084387492795500675124) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 22549364817) (lf 9445471633052583362572) (lf 22549364817) (lf 22549364817)) (lf 2089207) (lf 837756396606275614))) (node (node (node (lf 13221568645) (lf 1008922874092453972) (lf 13221568645) (lf 13221568645)) (node (lf 1482931) (lf 1062947927746248716) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861148) (lf 12617121852) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9482770506747171700960)) (node (node (lf 1204243) (lf 837768496401563700) (lf 1204243) (lf 1204243)) (node (lf 33539064504365) (lf 1112511166368432188) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681093) (lf 9445723847825856102436) (lf 130307497681093) (lf 130307497681093)) (lf 3178821)) (node (node (lf 52228882915343) (lf 1144046257217454108) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953940565910645915652) (lf 990866690986868744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203907735727) (lf 86871082819614)) (node (node (lf 22542605918217) (lf 1117024661869101120) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916741) (lf 8707854071681992327180) (lf 14295916741) (lf 14295916741)) (lf 16846250171) (lf 109962438205480))) (node (node (node (lf 1237127) (lf 131956428505155) (lf 1237127) (lf 1237127)) (node (lf 1098979476296319140) (lf 1071955127135223822) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424664186910) (lf 17180917840) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3227913)) (node (node (lf 3825410057) (lf 136352864796792) (lf 3825410057) (lf 3825410057)) (node (lf 106115557187741) (lf 6051162634893771505672) (lf 106115557187741) (lf 106115557187741)) (node (lf 1108016365720846502) (lf 1071977664975962192) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342673)) (node (node (lf 4362330141) (lf 1035937876733116456) (lf 4362330141) (lf 4362330141)) (node (lf 1646729) (lf 639588118269378572) (lf 1646729) (lf 1646729)) (lf 2007251) (lf 864774700667502616)) (node (node (lf 1342130966160048162) (lf 9371972933313251541088) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430150857) (lf 130851414065166) (lf 14430150857) (lf 14430150857)) (lf 141304224719085) (lf 136348770959404))) (node (node (node (lf 1171595) (lf 1144052853146370172) (lf 1171595) (lf 1171595)) (node (lf 2023575) (lf 14765416540) (lf 2023575) (lf 2023575)) (node (lf 9371954918370892693662) (lf 7231970438291049119770) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3408153)) (node (node (lf 120409073901723) (lf 6862900449926877265948) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 8190993954647226564616) (lf 4228341791) (lf 4228341791)) (lf 16040943843) (lf 3293535)) (node (node (lf 1351717) (lf 1116998268757737516) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 6051225687487578062860) (lf 6376005711) (lf 6376005711)) (lf 7852433461) (lf 837755301926486044)) (node (node (lf 7449468943) (lf 806222407751811080) (lf 7449468943) (lf 7449468943)) (node (lf 15101141145) (lf 882783597659455502) (lf 15101141145) (lf 15101141145)) (lf 2089087) (lf 1116991672963498036))))))
set_option maxRecDepth 524288 in
private def p26755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da43e9843888070ddc22683cb0b3a14ec20188390c3a20ec1858d708a77061414284390eba0c2c308876d09c614e43b54439846e166c065824f186a1aa424386590dcd0c761bb844d00320d2c14282370b3620fc42c8863074206141278c3518621aa42e384b30e390c0614282370b360c0421c885910c60614166824b0d56194c33f882f0806354c06580e1063a0a0a21cc3010c5605bc6a9840310710c061bb844d1032207440f8827030a10e461a42a38802056c2cd83cb0b3a0ddc1b9808100fe0994133826b052e16a414e86e907fa0fdc29d86e3103220743af857f01961d344028301105219f440c857f103a0ddc040844d104e10e461282a305050c062cd830105051d3604082b30b6e16f4413861d10511b8e1e5802506ee0ebc135826704ca166c37180cb02de20fc2bf87610ad21d3440585b70fb2218c30f88648e9b15fc2cd874c8ec30204159880b0e9b0bec141471d8cb21c742ab46e78dce0f32371c37706e6020403f86e28a77056c1e583770dd20fdc1fe829d052e09ac1338401050a16741b9808100fe1d3429d86e39aa61d9c31287730cfb16c46b086128a77099c142853b019608dc2cd8081074215fc070867d0cfe196432986e70d561b8c1e6824d07720ad415b84870aba202a3a6c59b103220743af83a10afe032c070867d0cfe196432986e70dc60f3424383b88dd3007c00c829d00ee101a2ccc5bd0c2514ee1358267010201fc0b181510f49101e6b5874c85070a1411b81c503823454127415b82b60f9c2cc415b8b3a1ba42d6829d052e056c1f5853a82b7167437485ad0506056c1f0882c82b720bc2ce85ad053a101c14b826b04ce056c2ce85ad052e205c2ce85ad04ce18943b2829d0ec11d96064883b0b62184c23a87a282b7020403f8d5301921d9441387b10c4a056c23a887e8ecb18ac40b4763900218ac3f846e98b0e1ba43fa83eb0fe51ba601385870032160c0d085850b0210041bb86e907d60f9c226882f10561d8c0c288308ec730d421c88388ebb1dcc30e87708e83009c00f86110c2614fc29c83d71abd1ba62c185810ab61674200884d10aa1664425862b0c3a206c42888570616138c3088539109d16661fe882c85070a5c14e828307c20fcc29dc81b0eca05bc42542838a760a7414b82830ec620f440c83e702de20fa29dc291053a0a5c3ae87f10fea0f9c0b787f685070064148829d052e1004013801f050616643a0853b07d601dc50381c5033629a229dc26b04ce020403f881b02c605443d34283852e09a4133840100fe1f34374881b100e0a0c0d387e7042614ec42846e9852e0fac37488169013066c26946e987d60f9c20086e90e8205bc41747cd8dd21f323a0c29d052e099c2ce875f0ed61d941f387671aa618943b687730b6214e430846e983521ba41418741100f099c132808110120acc2de85b710ae187c42a47cd909e0fac419474184ce099404083eb07ce20bc4038625056616f441d46e9852e206c1f58816850715fc11b828305f60adc251c2630d5e1964354824c88031f342ce84010f8a128c3de8d550b0216b414e816f0eb1128e20087c50f9616740408027003e0a5c2d6855b0ac215cc2c185810b0a161c3e387cf0f821ee430e82370fa20c2c30986110566115c29f85390f761f240dd85af0b32128c14080c707ae1f0c1d086e90799100600f801908020ff43a080771ad535d62c085ac9ae70c2c2d88d71819a184a6b7c2ed025d35b62b582809ad701fc03e80bc819b0ddc1b9808100fe009c00f801908f203340a84d69817a1d4a6b3c59104bd3596040807d0255358e5788b13027e2c1a6b0c15108f1036606c82809abf06ec1404d5d82362daa6adc10d02222dd26acc08100fa2c1c0868ada9aaf11d40ad47d98482167c2de85708fa71f4c0c181810ff11f4e3ec81850fa5096e11f825a84bf08fc12f4d558f9e1ef431587c49aa71d9c3b8862b0ebd35460f884f30a1d1cce39986e69a9f16c43084d4d80fa2b7c0f88b2e9a9705e40dd45fd884a040a12cc23f04b117e62fe855b0bf127be12085b70561157612082aa89ab16840d984ab09bd1346268855d09a927b6133827503a926fe4df89ed0c3e27ba31cc6390616184a6a4c32d064e0a02383c3d506a513ae36384eb0ca319443834d4780fa01040474d458e1a1b0e39286c28d4f010c1a342038406098c35387290d65350e03e8043011d350643e88610c4a209269fc24501a233fa066c0cf019a11e469ec377005534ee03f80ae9a7306dc25284de9a6f1efc27288328fb71f6c27287b49a6b01fc05680af00ea01cc06b8313053233fa699c72b0d3934c619884b500660cf2327c0870cd2193c361833c9a5f12d42864d2d8cd634ae38b86f49a530cc425e833c9a4f0cc425e80390679349625b81c50315348e01881c500d11a8e32886a29a4313e41bd4d1f80720cc419e818f1a3b1b1c34cc7010d31346e21385708d3f1cb434f4d198136341e683869e9a2f10ac1bd4d03806a340c04346e98aae1ba4397871e9a2b098c35487330d5d344e0e880749a231a7439586649a1f0d940ef4d0d8cca19c639586709a171cac3404d098d06341e39686729a0b1c44380866c9a07062c33486978e4a1a5a680c4b70a190f361d083cc99ff16840d78280832f0e5405941918322065c0154cfd835e137a67dc05f06b1) (q (ReplayFast.packedGroup 6 0x218a3a1c6270c4221fa180c53b0602189c409821d03ae1fba0ddc027003e14e429f81ba8a772174313887682df092c0138019033614ec0b74401819a0a0c098802700320bb4175819b08021d0c3a687530c4214ec3fb47538a76200a3a6c7870c421e4a3a1c59f061616c430887430a7613943c685390f151d0e3fe85390cfb13943fd453b8302020403e8c35183a04545b64401819a0a0c09882e10f8a18843e8830b0b6219f2098c08100fa009c00c83df0802189c31083790a761f3c3dd87d10bf216c428c85f70262067c3e3858d0eee1ee416281870e8514ee20086270c420de41ef853b1026205418587528a771004313862106f214ec3a6830b0ea6089c3aa4743810201f43a147538b3e17e42d885190c2214e427284e710d11d36040807d004e00643c9887f058a17e428c819f10de060c3a1cc9f18ea04545c8453b810201f4097437986f221e443b85f90b621474284c5890bed100642e8301844e1d3a17dc6210fc50a0e066830106ee1134227808100fa0a0c09482ed0a110a0e06685a5060210241bb844d089e020403e81290a760bb417385f10dc60a0c316875f105210e40b287a08507009c00c819b0b4a102420785950f8a20fc3b3886510161fdc40e84010aee10e40c082fb06c21ea46a680c90505098611f8260860303341de83c3078a0c02371c6210c46207233ec7bb0f961f442cf86110a7e18ae0eb87b687bf020412083de88b31f741138742889708fc145825c86030ddc040807d089604a422889ef06021164315808100fa04a43fb878710160b045b78655821a307a22cc08100fa04a411f825d0516116431687d4860302041bb807d025211440138019060208fc130825d033e0a2c22c86210c5a20a441185b10afb14642fa44598ece19543c3430181020ddc03e812908a227bc013801903360c043e287f703021aa46174301804e00640cd808100fa04a4310862d08b20c0433e857c86031764180467d810227bc03e81290bea19f40c08497193a1aa616982bf0efd19f63fe88030a9e167c185861088b3020403e81290cfa1d62225c285089617742f884590eb21f1433ec16b0eed116622c862b0fad19560b4881c8c571de40b5875a8afb1d7c0b587808a131f5431687d688b30de40138459047e0bac1728509103a188c42e88650b3e15c42be825f04ce184429c84d1095d15f60138019033e1294272885a8a1308fc01380190c4218b441488051046167c2b8850904be067c25284e5104114262cf82670c2214fc0eb87e488b3009c00c819b0602100627384d110b10c0627384d10f1205ac3b4428586ee11440ad824b05d2055a125c7c50c4e1f3a0b7c7f70c4e20020adc15b10c618a440e415b8c4e18b4413415789ca139c0ab862710b21aa442d415790da1aa443840cd810201f40138019080203340ad87ff046e0a14371843302ae0c0422c886102de112c1e1812910f60ad42be862b104a0b7c3ef819b102206042d7824b0d5a195439885d30a0a1424268886a82df21843b78377010201f4226812905da05ba22cc76f0ffe08dc040807f00fa1264224815310f61ebc2be812901920ad4126867d0d550c063718459019a0ddc3a6830108991d361ff883688b303343718157010201fc224886108b20bb44128d4102ce1ebc06786e9862e054222cc157010201f40944157819a1e3c371808100fe055c22c886102d605840b6876f0f5e20940678573861205420abc78f06ee020403f844f0932054c3d7815f0ae5054e0a9827702ad1aa625286a88dcf167c6b946e3819a020403e812b0b0a1e3a354c02700322022312c6670e5a1a3230ec5890a3213342b485f288730c5c21c415b819a020403e861d0f1e04ac066861d0f1e20dc0ad808100fa04a429d82ef05d20ffc24c887b104a1dbc30f887d0c4a020403f831702ad19f6329867f01c2018c6b4416f82de2092312c1630f5d187608580cd106e056c1bb8585089e0ffc3b781690ae71d4c2b988748b0b1874040807d0b091876040807d1ab635722c2cd5b184915ce11388248a770ddc040807d025604a4177844c82b703340ad845987e220da1efc3070555056e066815b10a60f7c41b4439810201fc06b8d5682b7033443a8861047e0ddc1b980810796056c13c85630b3e0acc23b887d1a82204430e845910f62a9417582a1157d056e06688610b2608fc0ad828b087221f430e887b05d6097221cc30b087218442de8811063a08743f644398a7e1fb421c82dd0fbe075c40844398516164c201c23f04b90c760eb87de82b720940ad876f06030fe441b415b82de2182066c0cd0546056c1fb87f282b70a8c066815b07961674200837706e6020403f83010fee0c742c185ad04ce09ac14b87f10ec6189433e8802863b0a8c3fb83cb004a0ddc1d7859d06f2009c3fc831d0b5a099413382970fe21d8c31287fd100616c42b886110a7212ba18ec59d0ab616043b188010c3a1ff4401830b0c2214e427187fa86030a8c1fe87f2854716742c382910b5903360ad83cb06e6007c06683fd06a5033601382470032167415185ad0b0606842c285810ae6156c200815b06020c7406688471082187442288490616184429c84e310850336200815b0b3a0a8c2d685730b0616042c28027048e00640d0831d06020ddc226855b050a0f2c201886d0c3a21bc1858613019a) (ReplayFast.packedGroup 6 0x12640a980e10f590a6e2c2873a850b09dc0734131818e04c4142824f02dd0a1609880c704421d420d6c59d1ae904c614d813082af0f5423c4131818e04c411281568263031c127807f053604c40d687ed049a0c7414242dd877a15c214dc223018d061e0c38a66835b0c5429f81ad04250a1640888050c5a202a127c59d053635d20d4c3150a9105be42e88750c5a208a0adc5890af9055e3a7862d0e9504c61278d4081b3167414d85ac819b16742d640c7819a055c316862102620364063807f00fa05bc142815b0fa21394273883b10e621bc25285890a3213341b080bd0351056e14a830b02b60bb4197428590f220d41f686e682b70a541bb859f0dce0c2c2d883e3087218440ad844f060105be0b7824e82af04c406c80cd004e00643e2885d02ae1394273885b10b212942c485190336133a0abc13105fe033406c87c50262093c2d8885d0b3e1394273885b02ae21620b7c8230b6205ba127c6e305b906a63a786210ead04c609880cd01b206a42c287870c4e1e420d4c1311ac9056e2cf837706e6156c2b086130e8211e2098c0cd01b2056c3a1830b018e0a541bb844d07860f14142832e81b3031c066808100fa0ffc098812b0892093c0d480d8849f020403e8129080e007c00c8075106a089c17988170c4618a443f824d86221002125c237049904c606383ff0f06031c1ff81308377167c2d8860e8357057c3a54131810201fc2c2849902a61e8c070c08100fa03845bb810d184d0386040807f027a04e45e740d9907218a440b40c7819a04c406c80c70356188c30d882701c206ec3c8837708a616120ddc7cf010201fc03e8027003204ac0d484991002054c3f0819b0f62060460e813717a106ae43f8629105206ac3e8808100fe01f40138019037604ac0d484991006054c0cd87e30f6606045e8813d186d06ee1bb84530b0a1e4a0d4c08100fa0ba409440e187e220e2063c1a9018e1db41138738818f06a4063806302620a0c040807f00fa03840dd8499017a054c0ae873c837704c40d48283018e1614070c06300fe01f405e873a818f04c40d480cd051206ec141808100fe038406380c9049615cc3ba424b810201fc00f80190b0a356424c807702a60f9412541bb819a06a4098867f0ca61aac0dd857705120a0c17f808100fe093c24c815305f608dc12682b507be1aa422c424f86f208dc2c28777049e06043bc41bb835204c40dd884507720a0e22482828773007c00c87851ab2089c03842ff847e0bac145858d04b906ee0d48131088e06ec141c08100fa35ba0ddc3f10f06111c2c241ab87e220ea0d4c0d9026203340d4808100fa04ac0d585850f0106ae03e80810256188c3b981690f2506a6040807f093211240a981a90c461dcc0b187b28353020403f81530f021d7c0ae87a081b304c4066859f035216c406c81ab093211240dd86390f5a0bfc3c0815d0ebd06ae0668131035203640d5846f07720a0a1bcc5850ef90a0e06c85c50bfe1db43e5882306161d44200821b06f20ad417682eb05061ff21dcc7ad05ff058c3b641ab8b62167c3098311062a203c30e87ea81b303640dd85b10b3e0ee424c84490c1e14e41e682ff0356058c0ae8780877303640dd83b9079b14ec3ac43b9877211ac06c83cc88d7183425043cd862a01fc03e84e70aaa1464114883106be02f21dcc0d9037616c42cf84010c22184c29c853f08ae11ac1dc8289049614ec1e68239100a058c3ce453b8f7a058c3ca44a3817a04ac39d40d9837616c4185821d080203643da862b0f7503662cf863908d60874185840108ae184429c83b904960a241e68235046e0364145867c879b165427287e9101a213c0d382fd04c61ad432b86eb079a210c1f88d368353167c09880cd0be60c2c2518401086612640dd86150a76087429c85790aea06a41dcc75905ff13943b541a983521e540d5c4e50f5506a60d487bb09ca20320d4c0c90512165411c82ff03521edc3e481ab04c61ad432b86eb0f7e0fc41f287c10f860e841e741a9851216541dc86590d5e098c0d481a70fd10ee637084e51a6e0fc41f28843109e0e841dc453b901e1d4429d861d83ae1f722f9c0cd0be621dc31488228be704c42f98771104e058c0dd87b08be7033431487bd0b3e139427388171042207c29c8d3904520d7c6b545798f9e139443844a388b2128c29d8751094614ec10e87468a77086c11387ea8947128c040807d044e0d06095834089470c2c20081d70e9106ee040807f08de054a06cc59f004a007c30886130e8206ec23780d88803020412085bd05650d062c2878c85f71e6c0ae877c85070a242ca82370af216143bd877f0eea069c17e80c90945092e06580c90f4d04c609887d70262033417d80cd0c4e0a0c1258771010201f40b5812b0f21092e09887dd04960c2c2cf85b10c2214e409887db01990c062a785f28497033431687d50263033409886e304960b76414862d10c9092e066813102b60a0c2d2824b0f8a2174273874d105e216420483410c39092e066815b0b6218b4411816f8f7a167c27284e71042207c0abc539094a137c13a861082630a0c06681310802055c31382dd0a7608743f7813102de1e4416f81d71025055e066840104960a0c09885a505ba139c3a6882f10b210242c7834102ad0b7616e83008e9b1394417834d10b51d0e3a188650c36))) (q (q (ReplayFast.packedGroup 6 0x13243a9462b8cbe1d5c31547ed8016340a3f5c42d0ae11fa628d87e78bd61d6c1bd47e5861a1ab23f1c13f01311dd602284c90ee91f861a3834506f612fc26283a5085215c23dcc03f0f711c0633686650d4619c438047df86ba13243c247dd9a661f6e332808a8fb30114264834a8faf1f1c1a147d58c92191c2d886168fa7129426f47d19a1e1ca2395c3890e551f3e1b8851c8f9b13e42a7851c8f9718741b647c989fa13ec3e3c3bf078e15c23e2c41308791f0e33780848f8312ec19e418383060cf23dfc4c50a42162c1a547bd8b1617da3ddc04101191ee61ae805700e51ede30284768f6b19c404c47b38c3a19dc04c47b182ee077a3d7c3911a2d1eb61a287ab8b1e133a3d4c05700551e9e1ea83508f4b13cc365477f8efe0cf23d0c1df0d4a10e23cec1ff03bd1e6e20984388f330e3c02e879783f602ca3cac50f0f270dac21f47918986132c2b8478f8b061294267478b8c0a19123c3c7190a591cd668584170f0e03c2131c2630e691e26685841701ea1e1e00886b080e300f40e880708e9f00bc042473789e61ac2397c04b01311cb61c683528e57012c0ff809a8e53012c04d4725871e017405947238002026a390c5bd06220ab238fc13f06e61c1e0048098839b07340e982808e0b0e3c02e80ac8e03026c00581de8c07015469a45a787161c1a19dc33106750cfe198833e86730cc419c433d86620cf22cac5950b4d0f3e2cd83ce8b2f165c30146ad84821ab2372c3930e9d098e39482628d771ca437246a58d761a9234dc6bb0d351a2635d86888cf71aec33d46cb8e5a1b2a34ac72d0d291bae38286ea8df31cbc38f46d18e021cda35cc7010d71005639280148d631cac358464b8e56192a367c72b0df1155e39185568d9b1c842ab436d8d9e0db2365c6cd06d91ace368836c8d631b2c1b642638d66098a326c6b104c5005632680148c97192c00a4767866212d401987668f0b00fc1a347838b3e353a2fec0810bf91e062d08d38820b0204082410181020402083c081020d04260408108815701fc055419780fe065a059c07f0165183e2cf860e8567090415942b184820ac230bc59f0c2d18462cf861082070204081409180fa0242049c07d012518562cf8614818b091406246538b4233f226fc5a109bd05f6121817c816301fc05840ad80fe02b2047c07d011d023603e808c815f0e5405745678ace194a38bc3b1089d1bf638b86fc8eff0c7432e477d871a0dea3adc4230eb5193e198864e82af0e2c0ab477b86de113a3bcc2051a951dde10282808e331c0438c477587860d2a3b9c6010a5d1dc61ca820d0a911dbe01f83c30edb0d841a246678e5a199a327c1f10c9d199e333876b83e2021a3b4c4ef0a5d1d9e19e87659a8a14323b0c0370ec11d8e01787608cc71aec3314761873601ee36b8755010901e603c801700f51d7e2c485f4841f0f0c0228344834b174421f419d893a191a00ec1a5003a0672057c07f00b6083c057475d82860a023adc4210ae11cf607280708deb046439e46bd8d461a1a35bc2630d7a1ada341c72d0d05198633086f48e9f01fc21581490e9d1d663ac8b8102222e8a3acc10d023632023abc65d0eab1cb43334753808a0d1a3a8c6f50e2e1b123a7c103004202b23a6c5bb08d51b9e2e8850e8c7300bc31c469d8dce1a72157c241061e0aba3a5c119021e04745c3468186ca0d8c2e886808e93125421f47478b9a174460946a9874615c205ac6a901691a06340850e8e3f1c7c2ab474381ea003c0f147418046067a39ec10f17091cee0878c228cc31c5c330464f806e12d432747398d0a1b5a385c70b0e5a1b5a388c3b108a50c0669784b506011c3e22683c90de30f0436946e78e561afa156c241055902d602a80b51a7519fe302867e8dc7127c22846918d761a42309c72d0d06184a369c37b0d83140427f85708d6b00fc1b083468d5f18142a546ad8b6e0ab2355c487087d1aa60fd81de8cdf1aec337468f8e2e1a3a342c72d0de11a063878d2b087d19fe24e847c8cfb01f402a80b50159197e01780868cb3168c2cf84808caf168c2cf84768ca709c42b784de89d700cc25d81c509d60cf231cc0850cca199c395872d0d021974078800900d118b624b8cf08c5700bc034461d8e2e1a12309c2a101e518362a8854a8be70f5423b45d78bae178c2b845ad80ae0d741aa45798af2021a2ccc5d103f2047c2878d05011116161228243005515f604285799a0a143a2bac6050c7d0a0e01b82828ae7009400d80928a7f124c1cf453d9a0a143223fc7010e2111ee23f836f08f514ee1b8837508f114de29e853706f513362cf83110b3111ae2cf861288b300fc1b0834884bb08fc147825c8557090415544478976063a21cc6d306d9101e18e86d68803021c1f6c39907bf19bc35d86de85570c3c15543b987721e621e6c7250cbd0ee63cb81d70f390de6396870a818f1864063437784d6099c0a84373883a04fc07843418356021a18ec72d0d810c066a2833c85f71994042429b9a161992141c085067606ae33786bb0d91057e37c872b0da904c6686809881c31ca435640c781c204c4063808100fe057c24c844902a60894111873b03561cf20afc0c701c208946b2829a81c304c40708823010201fc14184990892054c0af878c8507020403e834082bf057c3d640e185061e34040807f0b0a) (ReplayFast.packedGroup 6 0x12641bf8c689c07120c1cf4e0184121e0a6fecdfd0906311462883210932316c634837f07321b5c36f87550d22369c0b98b79026a04e46148dff8ae617f26fec48318a2311458a811916f237fc05b8c5b1bfa2f726ffc11916f2120c0ae849918b631a41bf83990daa19c439780b717b937f602583831aea379a41cc5ff107137ee0868da69bf301741c78352852b0a541974df7807602326fac35b06850a1614a8285065d37ce69981dc9be319a43618def80721f02460c2b9118137b61c1839892ef04fc397496f83e6022a4b5c5eb0bc231c24b4c46f121b0c5c30a4909824e024a167c2cf05a60b144cf42cb85960aec48482b712190aee16582bb058225aa485c04b0f6a01a2165c90b12d20b2c4b942cd859a26044b782b712ed0b361668973058625aa166c2bd059a25a23bfc0330efe379a6f5c5e1099d37a620383989bcf00cc0334de5806e021a6f1c383013517a62f484548e3f342c33883870e3d378630e86da9bbf1d5436b839a9bbb12d419e4ddb8a9a36720d5c0370355376626c835889d70cc42754dd781a200aa6eac04b012d374e1c1809c9ba3136467d4dcf87060e6a6e6c4070735372e48d8923058624da1a0c03706820cea6e4c37506de371e2d0859f0a8d3426025806893a7017c1aa49cd8096367a1b9cd0906e525864b089cd09ce274a6e2c4ef07021ac2098c04b02611836302860c9b8704d41e5846288f304d423c4dc1822a105c0784dbf9a5a10f26ddc49d1b7536f6209837f0d950f861f083529b770f543db4dad8eaa19c46d680849b7300dc6bb4859807621626dbc60108c136d609380909b670e1427a87729b630cec3a8843c9b5f19b433c80871b5b000404c4dab89e6078a6d4c4070675369e01b80849b4b005c6d1c123012534761ca8d3a93a30d7c03b83ef06a5273e0db84de8b6b10ac08241b1805616140d882808b6716cc2da837a8b2f0c142cb4023802e008c0d149cb806a12dc68e496385d20cba4afc05d071e34ea4aec05706a60fa403945378a6e1842272c4e512c6257c270895c89cb273c27384e51395273e4e884e3139d368669887670d860d9436c839a9b3f0e0c1cd8d5f0135367627c851e9b3716c423546ab88261aaa6ccc41f1b2f0e441bd4d958eb617642264d93806a07dc0434d91800202126c7c54f072a15226c6c3650a19362e1c0839a9b13046c03d8d549a97127c6a54d8789da171428f453b86e214ec23b83170c2136161ba851c9b0710942274d8180b235226bfc49b0f6d35f61de83c5100535ee6bc83df1aa935e60178d77823602126bacd53073135ce21281068f6f0e443db47b58f6a196a075c69f0eaa13cc0f886cb0112021c075800503c52006291851d0b6620026b8c0150cd135be36b83989ad713f427d83c9078215c2686cd0d0e5535a62498d65826e35861c18d590731357e33d86de9abb1cd436a4d5b882e1ac436a4d598daa19c4397471383d61c4a6abc1370131355624983988e2713cc25b850d154a1a6e34d87129aa7198c36f447b8c0a11ea6a7c1e9185d35360e281e91a05352e2f2844c9a831ab40844d3989920d2c3e4851c9a6f0e4c23c4d3588fe1b741cd4d1d8a1a34140434d1787be021a68ac4170d95343e1c3813d013933f601c869d1a51327668e833c86030cc41804c1f885605625c0c4f90a952afe1c3841d103219ec21c4aa582ee062a3c3c7870d6529a619e86c70d921a64331818b001601a23ddc0b70f7520ce0fd8832940f1fdc22e487f8b8a148243ecd1d03150bf617e820290f7198c03448798eee21de0a680ac90eb12942b848738852109c4284871863a34c2437c3d906a515d62a885748cfb0e4c0a7867c90db11741e583528da70e3436941df89e6077a407c107101e040a432c8650675180e1c7805706aa180c1a9486b80ae0d7c2d3486982460232432c7510f89218e20f83d510ba0dec430c4a906b121761ea84df06b120de41b85fc90b71144227858b0b6615c22dec41f07aa12641ac854108ed0c462de83110c21216605d808e90af13d42964821827a12244104855885e10b4428485389fe1f1a428c4bf098a15c2427c7c5103219ec37b484d8e3219e2425c1370e5d12ae1e1835b068906ce0d984ab02f9212624c844c907700fc3c28345097e1f2441d87c681c7039407182808e7b073439e4847883e126422783c5077a209a422c589099d210e1c286b08eef02b43bb8d3a90830c34156407180aa02e4038483f829a053c140477786261dda41ec03d00aa02e468947c589121f1241dc42f06f520e609a8480906f051c1bd81070b7e0ab241ac65d0eaa1d3a419c135016520c633486c31a61064e0c9802a905f04e420e80f0905b127c226482b89ea077a414c05900b60a023aec1470eb9209e401837a8f67105c09b87b301e12096683809c904704f40b84821903205c440fc68f0ced207601e81d100ed206e030828090330e1c09e8098902f0f441d7481581323434042481389de1432408c4f90f5f02043d7480f861e1ab2406c4c90f99202e0258066835706ac04248098082024a403c4f90ef920161c3813f013906ae0d5833c900713f4400c4fb0ae11ffe2c9825a8ffb07a43cec4f502ee1e723fdc66f08711fe63ad857109fa0dea3fbc6cb0df51fd627a86ca8fe70f4c1d747f1837a01a23f1c3870fc51fbe014819e8ea7)) (q (ReplayFast.packedGroup 6 0x1d5418e8da70676046408683b114da298475ec5f11d293aee2f88e669d732a1c0f88037047208ec043866d1cdf1a8c6d54447806e08ec11b81e9088e00dc7374e9d8cda1a6474e4eb7867a101c6c54eb5866200dc11e823b0096192c332865f002a19d47548a7d1d6a07c45434eb58e562a3c73385f103da29b2759c4350a153ac6209845c9d5f13d424283311b7a35ba756c413090a149c711815f82be1182755c4871b6d3aa653a8ea78236369c3aa8e8a9ae308f411d80371ae2369a0d4c1a90a8d39ae01e8e6a9d4b12943294ea38cca36e2750c1e915753a7e36b8dce9d3b08ec11b8035031d1c5e70787171b4d0a0e19882829d3702ec6a34e998086024a211c42310a13a5e2f88e9502aa212620f88489d2b109409284529bd30e046f487c09a2700f46894e9381c601da748cd5507be394a747c31d0e293a361c5837a9d170e0c36b8d549d13012c40c4e87882610fa6a6c17709763532418c03303e220c40434837803620da742c43f09da21fa741c0b71a391c4e01887129d0301741be4e7f8cce1b5a389c1c50e2539f6246839e9c0f10f41bf8d2b1c0d39ee1c3886c8edb00fc3b64e79838a00c47164d59870635646aa487d90fa0cf273bc04307860d12719c13d070e12242098e329ceb0e0c6aa4dff824637fa43dc87b0d9139ce20988429ce3015405c8d1c8eb31854266830b05e91d2e3a587589cdf1a6433680869cdb0a2c2c6825a9cd707440cf430d81020c325e6cbcd03d62e7a734c3150c2907861c1813182621d3a07acd331a1607840ee836b001e03d2412c389104a1e72720c3891c8120d625883b1067d01a6017804b106a01a2733c54f1b3939961468591032a097a731c4b103553986184832e8fa31994338866d0d461f42148c2910805397e23585469cbb154c2f3851e861b0c342ae4e5b8be2147a72cc00d0135215e38c88569caf160c06c4e339c66117272ac67b0e05394e08d80889ca3049c4044e458bc23912727c5ef0ae1393602e802a9c970f64724c4dd050125de1c389769c8f19c436a839a9c8b17542b84e43826a3862298c05d0dba14c438c836b0a551e9e1c587a69c8338e404d447787aa11da71fc20d016e257a3c4c2a109ea1e22714c4171c511ce639c843e9c7b08344af47b583d2022a028c05102760262033c7b500cd34761068d1c9c77005c0464e15805e38523a0c0170e8138e633c87190a5d38de296871b8d4a1c6a71ac05706a938ce381867b013138c633686a30ff938be36b875506d138b61c1804b0736354c0344687882e04dc079436983d2021a1b3c36700220da471482a10d0e38ae35181e29c530a8408b80f48d1b048c6fb4097826e05cc346868b0d0619c404e809706c6002407841cb839605e40cd4e0b89ea382a713c4c7098215c2298c38f0dba1b5438c86cf08c2116c09a83cb01660d640fd84d70a6138962ff85309c4712141bf839c9c430e041bf8cd6869300fc1a44e1f872a017426c83549c3b0e041ce4dcd9b9a377270dc19f003a05ec12b85709a5313cc0f782a106da1acc30e86a301ea003c6d54247807234a436386a308fe12f40bb81eb09e6347c6d58511048e0a7c2e282f69c33105c08880f09c2f047424484130349385608c808a9c231c2c2864e0f806e0cea436c4130d9e19c42448819027a01244364a9386ea145422948a78b8a142a38bc10b0e2d02d605a8c5c8f87046c386c43f0f861bda1bec35b0b4d02d61c18bdf00ba0df454980b516f602dc69d870d1c1e351c61d88bd043207144534a9387062f7c5498b7b016e350c6298d471876079c01c8c471b6a319429f8dbf8dae0c743e04a939526385a6c1c29b01092a4e70a838317be01741bf8d8306fa2a4454981ed188e38443828d3b029a05246df877718560864128810d003a12c426481ab18a538461c18bdf06fe360c05c8e0f005e38641ad8c531c3619a43aa86c30dae384419d4e1b805e0e0c5ef807f06fe360c1be8a91152602146bc810b108e319270cc05d0b4d385e0f48c3a9c2b07c46374e138bce148a6dfca9115261ddc0f681e9188e30ec19481cf046502d605a870d162d0d066df8088816b0e0c5ef805d06fe360c01780870eaa1b5c2d3835b18a602d41a08c6f1c230ec41cf853f092e31946398767883e352a17ec2fd03c51c361bf886b1b0502d61be8365096a1d9c6978e0f0e121c3469986c3067a001401b8e1107020e0c5bd80b517bd38461be836518ba2dcc1c480b517ad383e5878381162d360e62c838118d5206e02f881a8533048c6c1406f80de0a640734e0d8e3e1992705c6010a55381624b839e88ef107c1c584769aeb044c38f498980960e0c6ba806692d7139c4bf445988b225ac2f5849718b511662f585ef08b231124c2c4bb035511662c085890bd616344b584591c0a0c844c2898903e630e400e8221044a26da4c4c10b16f2048c05b8e0b18522f7462d8383026e1cbc40f8172930b25ec4c489850442139c4ac4e0b81762c52704c309052938162f785e10b1617ac4b584591c09381e36d83989c0b113c6228321083e10946348c29091e043c09c892b120237f6184815504d60cba22cc5eb0b1616242f784831bfa11646228c51017602e45bc8c5b17ba04646d3838307d937f62c5896b0bd616242f78449090637f41a5802d0086311462d8b79023202143aa86d70732) (ReplayFast.packedGroup 6 0x17c469fc3bd08a5327653e81aa95af08d43e98acc95a308d40e781c91d4a2b365018358958f3b0455442eb8142063429182eb0a46179c2f880a1035e027c52a80a3031a073c0e48acb062e2b1a565c235140614741ac84fb09bd2b1e0a3814f15522a745558aa10942125c30089e49407168c06b8280835f083439284f9072a08342a58dc7031a01fc11a81af158e08ac56584b1098e13040d58a030eb6201a565c523003a18d43884ac789f20e54106854b062e027c6c7807f039e34fc0c887cc835f13e41ca820d0a960c5c6e38d8f15a213e41ca820d0a960c5c04f8dc71b1e063403f81cf1a7e06bc56681910a450636565872502b6063450c8abd159600dc04f8a551576148c2588ec102922b5c115832b0eb204942128ac695af2b2c0c6809f14aa00dc0ad8a19157a2aec29184b11d8208847328ace8eb300dc3ac80850cda1d5435186d7141e284a55dca19006e17c42f3875915750636565818d00ba065a569c103153106360c684f9072a2b2c2a58d8f047208dc19b83170a3a1294269855b0b220ab44d0418d89f22b2c1988e5b031a065c0248a7d1ae1063627c83951596152c6e38d8f062e0634568c22b065206bc5668d9c835f08d40a68e48831b13e41ca8acb0a960c5c6c7815b044206bc0ea826b051a06340aa8acd159f0bcc07d82f8959b179c6cd418d89f205240c64acb82b600dc0fd820d157a286456584b10d2f13d434b4acb806e148c2f88a7d1577021433687550d461b5c6c58a12943328646a68aba957b00dc55e4a9f809235c2540c239047600dc0fd82090d5a2a7c085810d0232041454c4711814208ac1458e6085b708e411b80370e22280c042866d0d461ae454082db15812af655681ed0232021c74e866d1d522aea556c239047600dc5608aad09ea07a476149f7826a08f411c80370e22280c042866d0cca1d543518d0b0dae03bc4fb8a8187022b2c6bd8a8115792b2e5408a0a85d70074175822a958f3b5401b845108a6120c1d8833f0d921b0c33786d9010e3a8470e8a1293ef2b345688aa90292388c56b4759821627dc08d814915a22b1c55a8ad3159e1d6425081e9092e2ac6300898c953f021433686a303c9284e55881e91da1283e1c08a0f073235ec24b8ad2941f284c7118a0e8ec30e043b04a7d823629f252bc4bb1d6d295611e8239006e043404286650eaa342c36b80ef105e04d4059839315ae362c5654a4f845a08bc14981d4831b06f428e84b10319280e08c811b157906360c68a95021a06aa0c6c037031927de08d810d153d063611d82370319063e11d8237006e07a425d818f1da1063664e818c8ee70e143b947dd847208ec01b8c3f159a13d40f281ed02321f72468c05500fe07340368dd68e2300dc61f8acd158e07b4540811b0fb91a5e11c823b03ca1a84361833c888f111c4fb418f8d421a5c0c7415b9406056c52b815b14061c4452a88d1151e362c36b869f150123463e684b1023206aa0adc38f1c0638242a980b900aa1c445278239046e02b469d831304323ae435985d902b61ab4466c8cd117e22ac15184e711a13ae601b8ec5187d38262a98e71017201543888ac11d722aec03881d11a2207ec0558e090451380e1c78a4f0e2202e402a8239015a34ec18981fb1c063bae35688ce9c0708e411d851f0a4613b41ba84b11daa0792688c239047600dc56081ed010e34440ee4711949e280c01b85f11dd6153c7018a8f14ae362c75b86d709621d5418e8521010a0cec1ba87109c070e3c05c80551dd6293c2f88235047208ec01b80ad1a7607ec10e8eed0d6627e427a81e50d4619b4043808503d2042c55882f900e2094406787768d6707ec11c823b06620e047018521096213d40f286a31daa10443594e0383f6380a776ceeb0a9e2a3a701c239047613b41ba81e50d421a8c361866d0dba380c38b4eeb949e17c450180370a3e3674291837509623b5476780491dd62a3c75b8a569dd717c428f84ed06e208e411d80b91a7607ec0f24ead9b161b5c3aa8db8949f280c5278a7d071e3ab2774c33d080e388a773ca03149d0b6e0f682da9d3b00dc042866d0d7208e411b81f31d3a0b6c25885c50a453ab611c823b1d593b966c58a9c9dc708e411b82331dc30b8417588be9d5b015405c8ead1a7613d40fd81e50d4619b46dc4edf823606aa756ce71151d382e05c8d3a93a30d94756487d807221f23c4c1170f111ece08887b28eb306ec3ac482583fe2092167c3851c150aee16782ba9397015c4e8495d86be257242ec1f713951a1e1c5885c8b7b0e2c2de436782221a1a009c01306cd258e14589629b1f08346c741cb807a072a6ecc38d1bb137461c68dd0902f109c40b47658eca0cf276ec393029e0c540594e6d85d639b276dc04306893b661b8851e9daf101c6e74ed5806e1a8435186c30cda0cfc6d3871182161c42769c4f50d3e0792768c239047613d40f14ecf806e0cc411e823b0c9635c435f810b0e220cfa766c4b11d6d3b2e75f839a9d93100c00e4a8189ea2a02763c4250ef93b1611c823b03da13d4761c0871a22078a760ceb715393afe203833c9c5719b427a8e2a9d7312ec74e4eb583fe04f44124daf826a36ba754c4f50d462a0274ec03703e63a740434a81847208ec0f681e294db12c42904a0394ea3aa453e8eb514063ae453686d71cfa21ac5404a6d806e)))) (q (q (ReplayFast.packedGroup 6 0x27e422785ef0eb527e62288455078a1d6a4fbc11902e527d624a89f3864205ca0ccc10d023630920c9c19903251fbe00d87ee8fe301243f887408cab046432a497380aa382a494cd2d011521de02c8876923707a4559491586ea147a02dc05b0eed23f62d085a300ba0d62468c52315261482466c1191881210e0898b06905700dc08982a11c56022a3fdc1e903da328a036c06d00f11fae20b841316411f3e1c0837f19dd1f162f885228f2f00dc3accd17073511d6237847508111c4625d817710f9180e2d0835880db02e44af82090e0a0e3c738805503a6180c036835506a6159c06b8cfe8c07074c05c895f04120814382838f1ce2015403f85850c06280c1ac85a109aa2342359c17710551a8608d87c48d2f146c1ba844c8ca7154c1c9820d09f21aba316cebf1cf9163620e86b0804700740118225043234ea294c41309ea210a149c1cf0525039603880e5088d149e20b84131919111e1c98055017221e219fc41d027203ca175c23f04820bda173c2450482041a172c38101690b8e246862c85b702b40a18776855f122c1cc425b86ca0e6212ac021015908e621787ea846b0cec0c7c407073d056e1ba852081ff1b5c71140a7891a0dfc1f6409f9a561aaa00acee7013e00544af40a38b1a100a00ac0a70a9e005404f8553047203fc0ad84b10146063c392830f028e0c5c0a78a9915562a840f6860112f1063e55481470e49056e01b87108147029c0ad854f002a027c0c785c50a2a0b6c39280a300fe0dec212841f04b605520c7c15b014e153c00a809f044a063c3a0801d006e06bc05989f70a420dd427e84fb151e3ae41c0823504d2100c2c98a93089a094e0858483046f0fb40424235846a137c1ac85a3140609541e98570831f00dc5568a1903da3ae40c6c08702cf0e046ef409f802a029c2a781fb1a223ae40fd8d11047208ec6c58ed30dad005604f895f013e029c2a9854f02b608641028209043a07ec11c823b006e00542588519151e13d40f286a10d461b0c336833f010a0ec40868ac71d2a29f200ac239002a00743a0825704a22a3c34b80ad026a063c3ac8167111a0bac17a4167951e04d40c78759046a0b940b389f5153a0a04359814d055d059e54781490ca60abc35989f8802b08e411b88cd143208f411d80370662059c0c680ad0042012400a418d846e06bc2f882e505ce29f44454167888e286411a8135031e063455d814302ce0a020c7c23d047200dc0868d8301dd059e56780fb04a6194a04fc0a70aa6153c0ad80370662089410f822702ce12c42898519151e03fc563809f05ea042c0928d710eb20abc0248393016503fe1988a55021a2a7a04fc725096201fc01b80a3013e295456380ff06f5059e0c7827902ce2a3c34b874114aa02cc3ac814f061e0abc2f882f4831f063c13681670527094400e416794320a4c52a816705c50a4e11e823b006e0cc40108049013e005600a8d710cd21b64085810d0236021c77285fd03d22ad20c7c07f047200dc198818f151e1a5c149805b14aa02cc3ac82f50a2a17c43c1837b14fa24a42088085122a14a429387fa852708d41494759806e042c04287550dae3b940a48125055d0b8e17180b30d2f0e4c0d785f1055d0b8e50c818d1576052417a81250eb1063e0c7827d00b629540b3801d04ae0b941718a8f035e02cc5308653846a052407f82af1a7e200c29042af806e29f404287550dae283c53a416794aa08dc50c818d055e194c0598393035e17c417384a114fa246c48c816711f9194e50c818d15762b3a157c23505ca0b8c0d780b3029203fc3ac84530a4234fc2c98802831f08d40c7801d05ca06bc149c25b13e60a0212dc05914aa02cc0a18a60835f0dc4290418f846a00dc50c84470502063c08580850cda1a8c3b08a12831f016452a818d02860304059836f020506360c78a9481ab164412d40a98ab615a426940a7814e08d40c680a901aa12c43cb81fb12bd035629185c5014e08d40c680a9157a056c16d85e50a3a0dc406a822d045e02c40e78e6081ab08e41048eea815308341ca84f91b1e34742a5822d045e02c406a8317052633fa053c18d0e0a06344af80a7015208d40c681af055e082410281fb0962056c329869704660ca456b4697839e2b5a329c0370d2e2862157c18d0662148c2f882af14fa35c402487cf01590abe291818d0ca60abc11747dd81a20eba329c239046e3b82157c18d0a463b8c11a81af02b6081410480a9014e2aec0e78aca835f08341ca84f91b1e3474116822f01620354149832519fd06360d7818d0ca612c415787990f2f00dc6888eb70fb9194e0c682af06623614291851d06e213b454080b3004201246b8810b02320434569418d855e08e411d818d0962194c2f88e5b06e213b41ba8ecf1daa01243cb81e48ca712c464e418d8ca6063411c8523003a17c417782e514fa2492329c2af042e1c92175c5f114f90abe0d7818d02b600dc17589f7055e194c2588711835604645608eb7187d194e291801d0bca1c42157c15b035e0bac4fb80a1013e2954051818d006e073c0e48221055e12c4563814715ad0abe11c85230a3a17642f284fb0ca62b341578a99155607b41908972959b08d40a38acc85d702840d7809f14aa028c0c68235006e0bac25884c709822b1c0a38ad104560ca456b827d193a396c092875b1006) (q (ReplayFast.packedGroup 6 0x8140fd8e8f1b662e5451b8f589b6739c47a88f4f0dba1c646d9806d81c601b26d9ca3b1b662932747c8591bd225cc10280b90aa608cc47e8d489bd328a452bc03d1e15033e03c8155019e01c45b6421590d6085234ec03914ad08566f4838f12e607ec42c80791ce208547478bb8842b3c3c6f4838f12e6086410a81d302fe082434e885900f20cdc02a80b9146e28d47868f5c9e1f37a442c80791ce22ee41c789731e1e37a40fd80791d1f21645da8bbb1bde13d47474f0f9bd202e434e8f0f1ebb079c61f4f0d85b6384c2f38e6501523c327adc1e714613d6607180709eaf0dac230478788221e1a7aac6d51c393d4e36a8e7c8d3b1a741af883c8d3b216403c8b6d00f239c47a9897303f6216434e4f5390b201e45b983931bd301e4738803910b22dec6f48b769d0f123425d80391d0e0cf2036c0b906be01b27a8c38106fe2f1a34ec4bb0d393d3e1cb8e7d092e2f226f4c48d1bd11a7601c833d0d3a1acc5bd4c9582363252747ce8f0ee53d362d184089e9711142904e4f821a30a255cc1e91571063e086811b031d246e2f8891a91a300dc3aa831d010a0cf419d810b11a1246e74a83f11e9101e61af807891b7127c2f28644919b046c46648ad8236318203ccf4b00f2086405c88dc80f33d3c7a58209040a20f405c8e7100f200dc19b891b115a07a472788db09c63adc61d4e4f8b42393a48dc91b1e993c3e2a98f0e9e9f02e445c4f4d81c616842ac85650b3a134c2724f4b8172257a7a4c5f11d39393e2b380e28bbb177472742e389260b8a7a3c11b18ad35b62b18d6c994307c46504f45823604645fd4f438236043458f4f3b90862c2a079c0ef01e6003c1b581e29dff0c8416c4dcf9b9e3bfc79d4f418236318a77fc64f006e3b4462d4efd983e041a650c1ed1941373e77f8f3b1dfa373a74fc7551d3d3bf63278efd1e7f04646224efd8c9e04340858c290236318c0f48c3918b6193c5448a8d006e3bf4258862d1ae13bf60e8803d084a3bf473582930fde05e408382a9061e386c5018f3d877a0eba6e7c037010a1d5436b864f1b9e316a77fc64f18b6193c79d8eff16293cee3278bdc9e73107c0ab4f37839e07241404707826e1c1c70c4eff806e3bfa79ac2df02113cce19e833b11a312c41d888d0836b1b5c6c541b1836206d41404d4f83da353a78bc1ed1e2d3cb61348f2c9e3f148c48a8f1f08a13cc60f68c3e9e5f045438f4f2d84ce084a795c36306ca1d0a794c5230bda2002793c5cf0d553c963e28f189e470dd42294f218702305a760c4f51d813c7e0858e62992b043464a4ca183d2328278ec4d30f993c6e09b8e189e331ab4291418f83d231ea0b5c18f0679019e0b0816b00cd3c5e0f48b289e2b388c5f94db78712107409f8db69e2717c44684f1182322f4a783c119187d081e1038f069d8300dc7604f0f865608ca786c2b305e53c2e11f824303353c261c9814901593c1e10582809e0b046408d8b349e07046c61a4dd7847e375a3bcc05d039213743bc4f01893a1eda3abc0870eaa1b5c332867107061d5c39781651bd93bfe4058dce9dfb04943f785fc9df70a846d5800f01dd3b8e6858ee301653be6195822a90170e0c36b86d50db21d5433883cd0e9e1cbc0ae880a9def10ac24e81569deb033c0734ef388620dea3edc529023e1f6a778c5c505e535be1c08d6e9ddf1c6436e8d8a9ddb12f4651459183fe1dca04fc65f023e027c335425d8b220972775c05706ad3b9e277850a9dcb172c28540678096019a771c13501dd3b860fb81f917d529f653e8d8a9dab135c6ae47578cbe1d5c4054ed38b3a167c3234ed187061d62767c1f10cbd392e1c686490c8a16ac303881b06a6392c1aa4ec5806e3b0e1c18dcc8a6717fc2994ec187123afe0ff87018e02021a6d4cda9073537560fd8dd481eb0a8408980f50fb514ce26b85328e2f1d5418e87168fbb035c3ee4eb9889a0b761e282dc9d5301741a94ea182361d262e587489d3b109409284509d0f101c70e4e49821a01ea715c4891d0d384618382e10d5938263ae87249b0704346c18e0888f7127423d493989ce24e2705c42502113826086882e9abb0e046ae4e0383e236826ebc28b0501363e1bf8cf69ae321ac6344d6f806e37322c6c3850b193576277852c9ab70f2c09a8eb09a5b13d46ad4d2980662b1a68bc1fb15551c2e38583968ecb07ac3b24cff99fe35ba688c381169d045e2e88117087d33fe19887a499fb07145524ca3867a35142884c9d86161852612c6d70a7d2b5e36b839e95a700cc6e642b18b7e0ac2568c139083a1182566c4dd06b12b2e08782a1067d2b1e1bf8dcc89d7135c2754abb957619721e8c3d10f6d2b0614f82d8957b01741ea835895770c746f74ab59d660ce23cac11d0f292ace30485c28b7b16f46cc4aad8702373207cc27b04ea05e407c4aab99fa2a52554c4171b8921f625e887c952712f45494aa18d3e077a0d0c23f0486068254fc41d14250676302819c953b101c6f74a998bfe190254ac4f303d61ec2549c4ef0ec91e6609a8798951f00a40cd48fd871e23f212ac393029209540844a81882e2a0234dc4f3154a1a6c2884a81822210f22f4c125093e17a253ecdc50da929866ae8d5494ab03040844a198272107422e4a13821e34a2503c4130912281a507c12508a903e60aa80f9005517be7088e7c889f) (ReplayFast.packedGroup 6 0x10c03e858500923a6442c8241048a2a244ff8deb1412048c5088e750daa19c463fc819013231fc50a4deb93fe010c03e8585009204dc04c86710daa39d42558a1095132944021807d0b0a0124544872f1096206409a8241048a2a0c5308a62951319c436a8e7514fe295e02184aa91b7074452b456b8ad6236c02e837d1505236e46d856b1bd6288c53880550c9e2a245028a7f0926046c6dc8d7b035619ac1b182e5096234ac2a785230b8a10fa6f5ca8314e237ac544864f14452b162b782710906125c56283d50f6e1a1a6f5c41f00fe01742b78271100e1a1a51fc5510656181424e864491b702dc2b588db1a3a005c04748db816e090446d82551505236e2b7827104de09cc77d815500ba1a1a2b5c26f04e6115c6f581551df638a4137827308ae055402a807f04860914531856b1eb20174016802a8ad704e40538a3908ae15ac137870506661c94106821b0c2e29140b88a3f1eba236c5254f5d8c02254a053c10d014e1d3a7acc4a713f5004e0f780129c5309cc137845702aa38a477dc0b70e0938a602a8e290dae39f2714c7551c52288a6f5c0551bd629fc71186d70daa1d547148a23016e023c00b80431a3a29c4198852915213aa6106839509f2153c2a44e299af228126f5c055105e042c091848d06fe281451183ed87da1d3a3d4c243048a1ea26aec123105d0956215825498ff04d4530c42b021120be21282e685d7049c2f882ea900300dc0f6808b105619940078d0b1c511f6e0f687da8f3320042f585228e3b341440944a9821a12a2370c11114c117260068dc48b1b0464267c10d18fd0eee02e838f11fa07240e783ba8953342c2c68011105d0eee41f8216866712a438241719df601741be83bb06663bec02a835b15b62c4c2468e7d099e104c58884ab005a05c2267c05d071e0d5426b8ea907960e0436e86d50e321b3c6ae879908b90eee02e8efb06fa0eea254c21f0e490eee1998efb00ba0e3c1c0850500fe0d6c75483550796135c1dd8b77091a39f429886010dba1b545be87190d9e35740fd8725026a1174758841116ea0dec1e1820f093e12a41a18deb08990eee02a802f077605c61c7835b1d520f6402e83550a0a14941e1820f02e20d0c06d87d30f02129426782750e4a160c2c48155081e109424184531c3a042c03d43bb877639fc70e43bb89261234630417180ba0e3c1ad835509ae3aa41ec85050a4a0f0c10783430fa61e0425284cf04d209d439285830b12039c0aa840f084a120c229810b1c3a1b7436f86910e3205c43cc8d5c866b12345de43339df62dcc02e837d14ea29e402a8b0f066e13bc62c83851eb2315c7a38d790826199433586b11a560cd419986a11c5615ec2e4871d0dc20eea7acc4ef10ba30cc7a7c04509553cf625484de9e1f05c475886cf0d153bee02a8efb161a0154786c64f15b53bee77d8f0d16e200bc0c64f0d9df63bfe1c08ad29df701545878b731062312a69bc3d31a6d3a3e3ae8281041202ca743cd490fa92aa655486d49ce3173c19086309c93079c3d84c85821a321271bc36f08a51f2e150841d0f960cfa717cdbd01fd0ace27e82b29bd30cb43244db3816e351a69bc0c31e79345e0a480b290f30e4c43c4ab58856052469b49738aa625ca549c5530d2d2a362f888d094d7030c40b418d83e20632512c6d907311a5e24f85e50d2e35f428d44238786127c2a985e51a961a5c210842292e7179429142178166085c05648778b8a3a5242bc29f02110b3e38c82ce8e93105c0888748906f173477f431f801e0792131c07f10d21094091883680e30c7c131406d806a01b202ac8fd00a901b67178e7c80ab01b403f805500e220f601f858480e301c45384013882e004c509467d8226140e01a896e894f392473e40b9894e140c2ad84ce80db02e44af8205041201b2178c2f305e217c40954435892e0e7216dc8570db903e627a8e370d6503960f681e91935033e1c084ef066212d424983970dae0de418e8ab50f4901e621a833880e3033c33e80711ce201e45bd40cf9ce2039461d807181ca01c4067867d1865033e038803b01ca0cc402a80b9019e13bc33e8a6714d603e416d8c3681f339f436b86d51b7a03e233ec0b91a8d033e03880e5019e02e46a38c3885b70e4c43b867d05b50fe60f78efa81f3163461a868d183902ae35e80ee80e301e45b980e500f201c41028209144a288c7ac8b6c80e325cc54684ef01ca01e41988055017201fc69d80ab072616145128b7716da39f441e80710daa14a42c68b7516d6051c1ff83f901c603e43bd4a8d81ca01e4016803d158e21ac5cc4973819e01e45bc4765951a2a24140473d897a349c363847f088f13cc0f5850c85b71cf422340e581ca00ec05c808e81cb01e473880e5177239c403c80e5019e2f2c69386c30db239f45e383931a2e25ca072c0cf00f203941c9897303f61a745558bb681cb033c03c82db01ca2eda16dc0cf00f203947438bc4842b00e454940e5807212f42778764819f085442c8079019e03940e881d3145a28a422340e590b201e45128079042a21646f480cf01ca2db2067c215071e25cc1048055017202b442c80791b6607440e98a2d14520b6c0674db3842a216403c8de91b6608541c789730412081442c80791ce22e745248f589b67015405c838f015a21644b98209042a033c0a180791bd2))) (q (q (ReplayFast.packedGroup 6 0x218a298c3850a6106860d08e1a90b70dd442d4a318b720dea312c6251b4d21b64368e330cca36421d5c42b02920eaa514c04b144707fc6f14a1f90d6310a50dc3870ce21ac400688188c1b0e443064a178eaa2b5a50ac38314232a741cd4a0d807212ec0b54a09826e24023a8c33d0ea210fa502c17b095f136425749fb8eaa30924e0c38315a5251e1ad8752830700cc1e686c3030634224a1cd1d015e36024a0c54703521d32490c3dd1bf124660f88ebe80f312d4277833106f20c7436580791dcd184618a861091ff236c4df48fb937e23ec46dc62311b523ee30d89c091b718a44f846218c3618844dd484f896a12ec5cd45438a8606dc79e46a18d42046c42786f7000219bc6bb48a582463a62371c5e50dc5228e24284131c0d22861e18697098a12fc3ad8d4a913f12941aa47c7894a1f1a236c4fd06e2015c3b6846d07460d4a3f0c017003e1f8241dc86b017916d609985b48f5710ac0408e8c8f53341c0f247a39ad60dea3cfc08110751e4e09086e48ecb0df400b84aa88fb052423e45df884e10a41ba83910c0a15346ed851d0a8e177c43a47578bce376a3a1c6b50f561db239fc1150e9d18f609088088a231e4c28842cb8c7a033215dc2cb05761cfc48b82b912311cfe16482bf124112be27d84ae87c30fdc1f04735954219ca236c8510d690c4e69d83130159119e236846706f51ace2f28dda8cff045404243ab872219fa069c3ab01a60312352c6890d4a1d0a2ccc4f30b3117ee38480051a6636aa075c7550ed6001c0754585806a07dc42e83650eb115be02e838f06a915ae68386b28ac30e0c394424380fe090c1228e4c877313e46cc436780960b9e04d82738cea09be1e68d22847f012c69140e989e6217204bc56b012e03a2109c07d047d03a60748a5083b707c40c3c02f0eb103a60c381db026e04340f0821301d103c636b8dad0da903a6137827303b603a40a88187021a04dc1c180890cca1d543388d0b0e3e1b5c04c800901e2104417383991b9e120c3d1815715850b9e0ed8137030e04343328d0b070619c404c800901e2104402487550dae1c7c0f0826f04e603a40a88083017a28541c183991b9e22941ad8ac484cb0cac2fd421383e2285c46d8ab880cf0e0c017880b1d3e0e64033874e83b7061c0ed8213154e2824120c1f106d9084e0ed8187070615bc138826f04e60b9c08583670cca1d5433886d7042607c41b68241009209940ac80fd1cea28441ea868709321edc7028a1a84cb09946aa8a10848309041228c7e86db00bc3ab4213942e012c0f08819026a084a1b3c10b0e9e28120edc18703b619941b3808105ce042c042802d0f510d9e5538d9311b62a5a132c241048a382a0edc6710706076c04c881904ca21ac5514265826a09041228a52842709041228aa714c22b520edc27104de09941398765001a0e0c137827304820914531886b02b204242088736830f288c42c81db0706061c109804b1409084e3388241048a026440c813514a5061e0c38a6283b7084c5118947030f0e0c0c381db14720bc652d83831489091e36d8d54847f00ec3d441db80fa04dc1c18243048a076c01d802b0092026433882138daa39d453f41db94fe35a4502418784de09cc074815104e209945118765030e049c7288e9914e2091c5334187830e0a845374187826e090453781ef1281025e2b5826f04e6090411f81870b0a03a40a882f1143e0e0c09b821303b60d9c2f882f705e6042c18d832b1496125c04b817303f61a2c1dc86710ac10d9e074824114620a84087812911fd076e46d8a29026e0e0c0748a39092604440ed812b11f5076e20b813704823d6c0ed83670f3e187433b836d03b202720edc417022204dc120823f03b6075c39a80970dde0c6c778843e84270bc450f8137070609bc139827101d2054412080bd13f61cfc451872f054219ec518889f03b6075c450821309f2153c72d8a39082e10e2178c2f114a11e8e02b883d06ba1e8a178c26f04e603a40a88a0d11b604dc1c1810d01d2090411f8a5d0cca19c4685809d0132002407781d7113e23ec09482f1044e250a52ec085006a299a506c10d026e0784137827301d20544120823f017a228c1508a0d05e2227c18d832b03ae286c24b809694b719c468587068b0b061c2b58584948b1b546aa45618ade158404e872f013207fc4fd8049148a236c41e8f1c85cf09bc1398241048a040460f82e6905f07fc27a81ed0e0119860f68ec08b0b16141208245144629445318383010220bc212810b024a0424537813503da02243328671013a07fc4038a908b0b16145288a2314fe0e0c73a811b0dae1b543aa8671010a000401680350132198453389ff848608fc26481a28b0b29445118ea714fd061e2b588590b0a281452d818714fe251e6ae8a62830f296c4ff826f04e603a40a88a5b0066090c120823f14a229fc1c1813710960bac485867314de06f418e82a103360cf44a08187128d27fe1378273048201045288a7f14ce0bac53781e71aba0544531813713fd296e52d8a631ad2294252dc241048a29446ac8135027a294e084842b150527fe15089408b0b161453846618482091409a8137027a2a6c5308ac28b0b216403e80431d321614085804915120d8c1c1838106fe27fc52f8a5d101a13e42a78a531b32367452d85c51a46124c330843e9513) (ReplayFast.packedGroup 6 0x47c0d2450f8ba2143c340870a8f0707fc705879c881b103c354840c8e0707fc4e6464b87361b5c1bc86e68a8b02f4444423d8e42191a11dc23b047a192a18ac3150a8a1e0a37dc5e51e3d19ee3d6878488cb107409f84650df61c0c341867b01ee00243f148cf810210bc36946a98b1e1aa2463cb6f16e501ee03d8f82899b233c44c82c1118d0a3618883b909990356146819501a919263a68a3108d5190e32186489dab01744af838f03f63b541ac4f87823207e40444815805e046c40a44058b4610127c2cabb0da918de18582970c6e0cba7a6cb23168e0bc45804f39821e309a69cc121012527fe2ce8f4c8b2b1fec0f38b9c85130a242ca453b86ea14ea143c9ff1a71092e143824a9a6f015c69b499f80aa2c2a168c2d1133d23fe18d88fe9e1f00dc19e49eb871a27aa31dc4991e7116062c0863a9dd70e347754e4b9da6392a69fc4891e1d10862108d3e90c716f44314d39808a34e23cfc3610f3d200608988009f070e0421a49f5823a27d2415c1ed10553e0601a84009eff0c5c3c14929925210fa40ac13d10293df633986830d3e0fe27bdc2a101e53de62c982609eef0f942404f758dae37b234dc1eb0d35245e0e289169ee71b547b8c6711edf07fc6e94df5878637d27b6c081084a201a7b5c49702d53da602b8f6786be20727b2c60b1701091612280c31c4d100e134840303950abe1bf82ae890f0b8c62b8c5f090e3162528ca511ec7046408e8b7486df005c00d83d3075e0dbc1a94f61884e389a7afc2dd102d3d762208449101d10162ce840490e721cc1a3460784ea181c26f4b6f83e2316a528ca5116de2e8a23ec42b072611f2174c2e9089518ee31d8e6e9eb7104c3fbc7f708c1160e72b85228597160c1654ddf9bbe02227acc81b06b114de5188536905320a405941b78a8e06dc2a54b6f823a2dba7aac6050aa21edc1f586469e3b00d40f98086877b17942a98a930a3e24542638803077a352a4cbc4d3035d25fe4bf89969dfb00d40f48ddb870610024fcc4f30af118a64f089e30c5226da4f5c35f09b238d2321c5390c85113e4fc844f077a17724dec5a30b420d424cac9e913d618a44de46f18eb61bc24c0c26b04ce056228bc51706f525fe4ca89810c3625fa4cac6230c3e26524cbc999130618a44cb4a898be2376a439c873151129a60198a689de7048474c47518a3e14742e284b10ea1361e2478db68e5712ec55247018d0a1b2c6c3843e8a5b10ac08141df89de0e0c0f881ff0e0200140008e0b03bd08c679b823089c71cac33c871909ea07fc1c484e30a593bc623081fb0bfe152a2b5c1ff1bc63bc42b5437386e625da561c8d10dad126e24d8ac29de3012c0c186751bc53bb618981549dd7018426e83549a8702ec6a14ec783da1d62689c05706be344a373c4f303de1b9a760c67114453afe248839e9d1b174438646af872215343574e6f852e03322c3c32f1cc20c1c08242918b0e0a42726cac50376147a714c38307022d9a70dc5c50e1910e627783890871347e13e8898895b07bc0bb84bd09e6349c2568d1f0d8e0b0c7374e1383fe00d40f487008e2307a43884a35842628d22f9c49d0be53836706808689c700cc39586730cea0c741e684e30679341e05b8d428ffb1ff4683872a89c7138c6844a77812e29da705cd071bc524d604b8a34904f13144134627926a189c49d4e07821a29926f8c11b1bd707c46314ddb9e46396a6ebc34509a532166428ba89b8b0c2c2354dad996a07a45dc4d97823631926c8cd6b16e109f60cc827d16e928260888a089b030444610427d82222daa02dc27d00b535ae08d8c4c94230dfc508411598ce04545be4577912215dc44d4acd92462b3449b4d3b884a113207ac1ed01e90c261848154959b0b1c487493d80c20e3456646278c4e24f20bcc179033d24661c484ef12311bd637a8c3e9a6f3bac1a9838d09a934862ce859f0c7d33f62cf830b1bad325e3278c4498ff3bf40804c41860e0ab2405c02f10151aae2e586aa984b11c42a341b986a20d4c25281b90ae21f4c21785010ef9307e276852094ff29fc52d486d870e21b223cc6710d620264208847897d319ec7444ad7838a1c4256ac9fb1b712b162dc860e9587107c2f2876708a20ec408582828fc30e2c1be835b0fc2018479e87a695770cc42944ab987023552553c07f072a3482374cd330e12340202fc05f0dd11af61508acb02ee1af46d54aa3992e04f45f44aa18ada15a421845118d0a0de42884a9d806233f2256c0391dd905f60be856d0ad212b477949ed93da08c254dc13f1215209e43988268d4b1a9437b42f187060bc254bc4930e7239d2548c51506f52a2627c8d9695070e1c08d886c94c704345314a7f80023732538c7f50dad29be01b84a694cf37147aa4a638e3e19946fd49bf89ea1f2a4d1c1eb0f39249e6f88502923f0f1442442118422065a33fc67f022a383248bcabb1a110b5e16b82bf05aa0b4c49342d7923e245c16b89a2923f0b1c162891e933f0b54163899e91f70ae416882c91345236e47d89bf11b6270a530cc45194207ac5c84a5f80ae0d7401f87b900ea0f8c7528eea94bb12fc3fc4a5b9032357c73e4a53807e0d7402b807694a3046c62048fb8bfe23ea310c6230c4127fe02289fe940b020476344c189822812165c2970595292e2168d369473154c70948638716)) (q (ReplayFast.packedGroup 6 0x133e0be80c5099e1dbc65244cf82fa3db4062876f17fe320c5d38ccf006a1c7c33287b4869737cc349417d90b205f4062834b195e2ecc7a38984869721ac0be80c5071a0d2c5ca8bef196200dc41e8d76869703141a5811b16e50d2e0be84bb035603145b9417d818a05f410984cf189505f6062817d06962e9c5ff8ca5199a0e34493434b8f7229dc1a547b98eda015c1ae872d025e03561f180c5187e0e341ae89bd00ae1cb435a84bf0eda00fc3dc8a5301aa088453b8e67057616dc354417d818a0e3427c817d194a13e41c6817d018a2e9c6668bff124f00d46bb883d10d6333a41ec9270cc905f60408057107a05f41bd40c590b20312504c35f0e59249e1af8e7a8f3f0d7c71a477d870604f4246845c899f13e403e877d00760e340be84cf071a0d744de8872899f13e403e877d00760e3402b835d0e5a3bac1ec8fd082fb1ad41ae89bd10a9031606284cf02fa1e7c75d8f6d14122f844938be2941304346fd81ab0d661d5425d86d71c0a2fda3cfc17d099e21ac3cf417d90d605f426780c51eda28245f68be5180600d425344cf90d6285426780c51eda13e453683830ffe31d409b810d01e21acc6628dec98eb0e0c63a8c7d023204f40788e7c94db17c45364a1590d603147b684cf1d7628545cc8b7f172239f40878f1e899f21ac2674901871a3db420f86590eda1ad41e483c1097e24042b844cf818a05f45048f6d19963aec2674ccb870632a463b813d1cfa043407844cf9eda3a7c01a8f1d099e0212504c76f018924062ec8e6682fb03143b78b70818b21ac062817d141200dc6658bf112023032665c0371b7219a43aa86c30dae1f0478a4a0982fa03143cfcb5914222d8a062c86b02fa03145ae8bed1802300c08d803509260dfc11b40c5812e0d2c062417d90d605f43cf8a090706332c65c813d1cfa3c0c0784ccb806e12ec3168c60924f04644934a09972e28445de4901897618b23cfc17d1d4e0e341af8e750dae1b5418e8e7b1bde2e620bec09702fa0d2c435879f19a22ea46538d91006a12341c182368f3f0e0c1c6805709260d7c39683cb0f3e046c4368ca9006a08da3cfc38d120105f6435817c8f1b07ec5c0417d8f1a2dd40628ccb19a2329c0f9848d006a376a062c35f071a26f477580970f3e2944062802702f91e3604b838d00ae124c7a9835f0e5a26f41e5878d023621b4654876d0f3e0f740998153141231f23c6c78d17253d4e1c18f53006a36227a9c493012e0e3402b835f0e5a1e34480cbab1cf63d4a3c6c35f137a1db43cf83dd14a204cc0a98a09120204f45c4434b871a0d7c4de834a818b015c1af872d07a60f641c689bd012e00fc3b6879f07c603143dc8a530056089404b838d09f2371c7f0812f0f193f867ea86b49fbf2604730434b8d6a0d2c2ed88509f1319b433286a31a1603ca550caa108620ea449e4a6d806e0e0c5368eca8fff0e0c01b8f88869700fc1b083bf0689074e27c83910bbe0dea06ac1d301aa1ffc1a54d418a4636146a049f3891e27ca7eecde5011600d4652459384c2164c2f584529fb704e409e8be685370a6c5654fd9821a308a7e9c6cf0f7d3eee7d08d1a8f7f0e5409a80a11f7611822a6c4f90f7e1474290854d1fa53b7e25d8ede815302a42af4aa1886205f41d6802a8abf2a84218855f09a53f5e550837a9fab020442a837a9fa716cc2fb48ab858622aa7e8c17d00560eb4062487b806621ec19e4fcf83be2c5a7e6ce7d169906c60d888289f9704646234245848a1fba6efc1ed1bbd3d7e7af85709113296c5e244f7896a222220dcfa10ae10ed620d84f6867312e41da83389f931d4c1f887d8822f105c08b442989fa10a2143c553050d105620a84f69f8f21441a14fc595da01545b34fc3966201545fa4fb19f6230727e0c1f11d2122863b78a0111422c127dfc29f02093ef600d880e96572fc402a8b2a9f7717fc5c0443b8b8a1a1421d46af89f21aba7dcc57302053ede20984850e72388a7dace4918893ece42c8b169f6330ec61c8811186d340627981eb1a013ebe59881e7133d3eb64cf8af6888f12dc36b8379088d3eae42c8b109f5330243d68c0281e704dc150810f01e53ace0f38a9c8f4b12d419c837909e63acc3d24fa187223e82214c42906f53e9e59884ad166d345e1c98d169f4b0c5c5c04fa388563c027d0c4290a020dea7cfc0330c59196613f827902a219627cec497091a2f227cdc6830d3e03ca7ccc2dd1a951a5e2f28d210d2d3e5e24f85e50aa6245428f8d211f2b35f4226471b8e361dca799c6d7063a3cca7c9c497091a33e248fc5eb123d3cce2f88909024e00b47994cc5892e123466247958ba2124c6aa86d70d0a0de43ca4df7817604846fb423b84760bf26e4c3911b92195a27bc4f70d953cd62968f3502653e461c885b31a370e446e38d1b06f5367608e81111631176e2a785db1b393e3e2d98430952b11a423986468dd313cc3748a949e6b10ac79a852c9f1b07ec07a4f8b9b0a203a3cec1e70f393e2625d8eca95532aa46c54e0b8542107409f88050ce61a0c34f8e0b01ed3c7e38f86d49c17003c0ee4dab815636aa6bfc413090a10fa6a9c6931a66078a518c1e70f05273601889168beb20fc414445988b217d2444c4f303de14323d6c41f1afd1e162a688a084df09bc36c42fd82ee07ac27982fd15291c2e6a98e22834b) (ReplayFast.packedGroup 6 0xd42a7838d09f201fc02e820d154e177c0cb8b8108222d0409a83170c92046c6bb84891cba19b4332866b0e1a30fc35186cf0d1e07cc4fb822d057a05dc1b281e282c307a40b04189871a13e46e380811faa0dec28d83470686005c2c5835509b208e20b0c1c5006a021c33483cd1a46002c68184b10f9905060f38ad681ef00e40bb872b0542354a072c04f16e63534062804f161d01a62e789f5064204d442b82d8809f013c0728069012e03245ac83831c8e031402780e515be025c03480c916b2012c2a78f6d16fe1f8c6f18b9903f608d2072c04f018a2c240278069071a025c27c854f1d76371c0a081610d66399c3e685eb0bb2039401384bf10a203dc3ad83c1004a00646eb83af069a06a472f4161871a13e42a78dc7012e032432f86650eaa19c436b8161004e06242b081fb0a92136407b80190955062604b8bf3055e1e145fb41618282025c064854f1eda2fb463b856112ee07ec11a8ca88283025c0648ebb0a9e3db41c684f9066e399c3e685eb0962134c78781ab094a1afc2a4867103f615845f0811317d501b609e811913e5013e062806d009e2b6a07bc38d09f2201c3f484c50eb5009e75d854f09f20ee420f8027046a009426284bf061a0622036c161006a01a47b6804f012e03142a78ebb00da050478b80f706fe0e3427c854f1b8e3aec7b68097010e1004332848b031607744508f3b0e3d07763c28b2683172be458d8d75166505061c684f91b8e3db41dc841f004e08d401281fb061a050426284bf03133d7c2ec8ab282831ec458d40f79d762bfc78b8ed080db3aec01a87ff0f822bcc57b86c90cde19f2027c1610696062c034806d071a13e42a78dc71d760dfc7b68031012e14940e284910f0a12bc15786d70db21a0c34a869f079a34246918a21143a2d6c5ab800b00120134027841d054203dc0a081e7031207741248202895f2da454d8b8e89232d7454d8b82869728440c5c16100da01a401880970a9e3aec0e2818b0706012c0188d090cb619c404d81fb046a2dda0c5cf6d16c62d6c5ab8027046a05dc0f382a1096207ec1a5818a82c301a404b80c880db01a403680970192153c0b08027096207140f487ed0c5508d61dc8025071a13e46e38b810a92182426c891f1ebd009e1dc8027004a0e3427c8dc70a3617ac2ec84af1ebd071e0258099026a18ea0b0cebb18863c7433483cd006207146848bda81930e3427c854f1b8e01fc75484d90fce147a034c0c500d22c242a780690192071c5f88383071a031427c8160838f01a40648b97038e39f436b87551e061d3a0e3c0c900d2177c65c415f8dae1d546fd40c980d2057c31c8b59019207060258a5a8193153c5cc8b59145a025c0648503172503260258383071a289c51580331c8e378c04c81fb06061abc5c08b9f0bfe124475f898902d638b411a86dd019212e425981c70382139c1d986d10d6e18bc2e385568c731194034815f0bbe2e62267c04b102908b6267895e82bf2b541c6802f00d2025c062854f02be18e471186d70daa1b643aa8671079a1cfc34985611a1207ec0de80bd04591a4e27c854f1b8e2fb45f08fd50f9918e60348ad50d26057c1c684f90a9e371c04b86390a062fb2349c06902be2fcc31cc3831af5057e2a7838d041a1c945c081350bfe18e4242841302bd18e62ef8c3682fb0dfc6bd41619c8e15840fd854909ba1e32034c0c50d262c440be806d00d1057e1bf815f073101a60be80350c720e0c02581c51a4601a448583cd0db205846f6463982fa1a4c6a681c5071a13e42a78dc7012e18e42ef8503180118e61c684f90a9e371c04b8c0d19a201fc1068ea906f61c945c084d9082204d418b86491cba233431c8c9306b6169a3d8c0f516651e3605e8a4e8e173afc604425b83d200d4043866d0eaa1a8c36b825b0f611a4e0be803513f635da0bec17d16e9169e7ea842f0fad133e3df872488b70f2c22d417d899e169c03f838d09f2153c106817d0e4a152c1bd847316ed169e26780c50b4e2ba42efc07f071a13e42a7820d0e4a152c239837a8b4f133c232c413090a0dfc02e854f041a1192267c4cf0e161e343498031071a13e42a78dc7012e071448b8def09762d8c3618a6910f61b640248ebf16d2177c0f38b5b065612747aa85a68f1b39e45ae470b899e0e3427c854f1b8e025c3498e790a062d8a349c4cf1c461b641e68031038a34245aa44cf818a2b642678ae90d262b8c01c8dbf1ce91a4e1c684f90a9e371c04b850386fa0d6c00b801f10e5133e2098485018a2b642a7838d09f204f426786d51c45133e1c186710d9e3bc46e9417d882612141bf820d0a9e05f402484659c4634740cb8fd30da905f63858d22818b015406240ad9dda02b206ac3b1114503160be8f6d018a01f4403803b071a015c1af8e350e5a034c0d98d3c818b05f406280d51eda3f645b940d590d603540be8f6d018a119463c8b9517de298c658446582fa3db40628465099e3aec61f44cf97ce302c5af829b0a0511960be8ebb018a05f406a8c3f1eda0e3402b854f06be1cb41e584651b4e3cc433686650d46342c0798c2288cb2e145da83870542079c2328e0b0bfe1e3206ac0d502fa3db40628ebb0de9035626780d502fa031452c890117fd03560be8ebb02fa3db406280570d261db41ae872d02520352349cc3f19062e9c0728f891fb9))))) (q (q (q (ReplayFast.packedGroup 6 0x9c09980cb051e09741448f6901790a3e29181a90146073c3f74289898e0654225823283533e2c29140cb8266294406580d1071a13e42a78dc714ee009c2608239007a07440d44239817a15140e9888b05aa0afc44e86ad111907ce2a7820b0511072e18d88fb0599064e46288bb05aa0afc47686ad1195032e04080d1004e20342a780cb03e6015c0e8813303963da412e828f0fde064a0e5c027007a07441c684f90a9e371c53b84c10353072c00e819b098e00a411c810313020d7c0d4428997020c2c11541f395ee2b845998ea71669032e621848d01a2018c05e8a510266223c44a84a107ca0fc41fe83ff0c32224c448889b0aee22041d0828901961c9c39983ce83a7153c1058b81061608ba0d4c38d09f2153c6e381a904163e920d4ca0310361cb2068c0270a9e0e3403f805d041a1c945c083170e4206a43a5812f020205540e9826b01a2064c15b80551886119459a4101804e153c1c6820d17021c8439283170ef229dc1dd86090ca60534237822b052a18dc67e84750f7a04040f98c4883a706a4013812f0e96153c1c6820d17021c84392831700ba01fc0aa826b01a2074c0c982b785760a2c6fe41938326028c291428b857618d40f9c2d71221074e62184651746029c64041a9804e153c1c6820d17021c8439283170ef213e46e38a7702921d740e7822b065a18dc2508d9b0352294409982e3159906a610687250a9e0e345c083170292366c624810194a204cc31340c58152099c1838d6705f102a617b82f50516359a013c027015229dc0d440a9818a040458781011866009c53b8e3f020202a40f982d9057a273462540a9804e29dc03e838d1cce16cc3e6880703a602a40138a7703a6040471f87cd1cce16241c684f90a9e371c03e88070472215426c8549057a012c0fd82b7070e0b9a15ec10117ad0ade0188c0b122e333a124ce7d1bc22b2a080c027012e04040d4c07d100e0e341dc84f90a9e399c6e386b30fce13644a04101849206a4013810100fa201c20880971cce07cc15b85c5002e024c08582bd18690abe2e082ac8203009c1578101018a06a45844101804e01f44038411071a06a404b84f90202010c2a68e9902160c3464f8ab719723f5463d8e3f17e225dc09f86130ce50c36080834b004e3a64085807d100e10440d48e670b8a124c21f8d2b0db60c321a5c02702023a6403e838d0086153404b84f911fa3f54096430d9c460e6c1c18bf284070ec410141018352009c03e88070822025c71f81010f9a399c08584b10b8a0af46538f9f19710af654b8bd0856f13e403e839106f6153c73385ed1f2213646128dd883530314013809703520adc16c82bd012e13e403e839106f6104440887570a9e38fc73385c50bda3e4426c85490a8e07ec233847108e60d6400b80490126042c1868b4b163e2bf424b8137129d0c36249843f0dde1bcc33886c31bc637bc57c42bd812e0adc15e82d9804e13e403e839106f6109c2a787cd1b8e209a15ec2bd004e13e403e82b707220dec7d081a9012e153c71f8e670bda346c26c85490a8e07ec2388dd90092348c32e865b063a19c46f78de318010af601382b7035213e403e839106f6109c7d08757012e153c71f87cd1cce371c25885ed0ae213642a4854703f611c46ec8049038a348c43d865b079a19c436c8de30e150ade01381a9012e07ce03e8807071a1d5c27c854f0bb61f347338dc7128217b426c84d3047215c402183a503e60d3c76d42af812e074e27c807d07220dec7d0854f1b8e074a124ce3f004d08d602e856f07ca0d620eec12d0121074e0e981dc845b0d6c6fc41f3871a2a820eec51d0a1224520c2c8c5115e061447241a9804e03140d48097020201f41c684f90a9e371c40389150b6614742c485f703a607742af807d100e025c1c684f90a9e371c48a85b30a3a16242fb81d308620e9410141dd8216147420880971faa2c3428e84b1007207743168b4483bb124c3a841a9804e025c080810b03b9040603e838d09f2153c6e38807122a16cc28e85890bee074c71f80931d3215cc00b855f0b120e346e38239094a37640d486ad18fe035c08041dd804e01f44038097071a13e42a78dc7122a16cc28e85890bee074c71f85c503ba07cc054c431074a02a4101c35b1db507ce27c8dc7012e3f5411c84a50a9207ec0f9838306cd07ce6008fb71805077604b807d071a13e42a78dc7100e24542d9851d0b1217dc0e983370abe13e42a7851d096200c419e86bf0ce21b1c34c809700fa0e346e38807122a16cc2c485f703a638fc11c84a50a9207ec0ee85611d662fea0eec031067a1b1469585c51afe245c5ed404f8a9e0e3410685df0e4a2e0418b8d9a804f013c0138c32831712cc37c416180920d62072c239100d032645988b5056e22da013c027009e2dca013c1611d7603240278c3f02c23db41c680c509f2153c53b8dc701ca009c0c581f3006a071457d8b1d1682044c706418b809e05847b680e5184630fc0f980350226022c3368699154a06262588df481cb29dc0b0854f0192013c61f81f31eda03940628b3919062ffc08981771fba19943e8871f03f608d466740c982c229dc0644161809e2dcc072804f018a058459c81e9167e062c57d8035071a13e42a78dc714ee021c0c48503168106263328b3f03123cbc58e41898a9e29dc1ad81888317) (q (ReplayFast.packedGroup 6 0x13ec00b822101450c2e300837f091618645ae813d06162e8419082d9061a32744b4894c861b254c7ef89c28617396c27681ff1c723dba0ecc0150c32007c25081d9091618641a7848b16f60bde05b88e883b3122c30c834f0916076442c82f7162d07661bf848b073a1b54338885f17822d9c717813d1ba607644c342f786fe0e6436a86711d122f7a00ac30d002a0bdc1bf848b003e0c2c191c39d00db0e3c02e860106fe122c036430b806e0dfc1d242f7802a0dfc2458619003e314c300839d003e393417b89e480db1b5418585310d9e07ec26b87251b860d6200ac30d06fe122c30c801f075201b400a803700f639341b38f1104030dfc245839d0daa1b3c33886010c32296c09e805100a6254c6e9846108c6260473082010832166c1e789c30dda0c8c35b4367806e0e7411b86d702160c741b3406d861a0ea41bf848b075a0e7436f869117aa01b461e43ad86fe122c72d84ed073a1b7438c877303fe2f521d4c01f18a600dc1bf848b003e0e961ce82370dae042c18e8fcb06cf1f1441a8a8886a701b408c8624861b122c30c801f09420c341a7c601069b279464e81bb06970a2c314430d86fe122c00f830d069600dc1bf848b1b2e08da1a5ccd300aa046c1f68b3c861b007c186801f15aa3192186c37f180e334c711813d023603c2185c38f00ba122c1c286010dba1b5429887190d9e135c3b9835906d6116a17bc53105db135c0f942e79c9a264a15cce4d05710b8e27a81ff0e361e7216cc9e5193a26da16bc04b146104062e7810085ab1a745cc42d192ee0b3672a8db684b707fc12d42c9931e264c162c61b13210afe4d882bf13550b06162891112da0b044ba42c585920b4c16289a08593249415f891c857b263c311897c857700dc3ed42b983da264a157c1d713610a36157855d01020dea145c6150c1e099c2ad80cc804f009c3a94277893a0f42138c8fd1c11093624a8e708497127c34b4239856a165211ac38b0be508862d186a8842307ac374405b84e2016a0f9c38f046906e6126828c835315fc125416f810206e20b1c5030fc1016e13d805a825b07ac35e411586ba11b2080c11f0e1903960198e2c81c725ac4ab40cb854606a2061c59f0b7615c41d483a50815009e1fb87d8804b0844470401f803e0e3427c854f0f9a371c01384c709820e3427c8e6714ee17643f3875b1c4e0b7401287f280ef01dc6018137190d01de09e813917c9013e1c6805703460d7c7758e92803f009c00f81d1003e009c01e8f0b071a015c0d1835f1dd601dc0f980e28053278411c89e2803f013c014802709820e3427c854f14ee371c06580c30bb61f3471384c707b6109c7dd8025003e0ae2065c38d09f2153c6e3807d100e3e847b087cc818700a402780c309f2153c53b8027098220443e68e670bbe131c7dd80c7022a128a061c54f0656179c3c540c1806600dc56d406f871a3bac4de812c809f013c01380290eae13041c684f90a9e176c3e68e6714ee371c6e284c705da03942a588090436347a027c0290eae12840138e670b8a00a43ab804f018201f4404880702161044037828b18be319c21f8d2b0db637b47118bda80df009c53b838d09f2153c6e387cd0052176c71380c100fa201c7338d470982131c0728757009e030c065838d0a9e0a3c6cd827703e601bc11040c3835a0a7406180cb892e123c62c40c382a626dc4a7816311ed030601384c1071a13e42a78dc714ee1f3426380e500521d5c15d80c3022a13e42a7838d004e1f346e38a770181030e01387cd096200a43ab880d01860aec0138a77071a13e42a78dc70f9a00a4060c5db1c4e05bc40383ad071a13e42a78dc714ee009c06580c102010aee2a787cd00521d5c72b81008573028c1d740d98546036400e42b791d613844734115822a30b214ac8f111ea186c479429193ca278c30f89b6825b206c43782808053009c3e684c700522024260838d09f2153c53b8dc701ca04b2145c2e318bd030e0618c5e8513230c16a88e084bb006c54742398c362792072c08101c9065645488ab116103260ca80c884430ea41d284088423237c30d88e283a7051c10841a9932a18844f3861f1371068e2d18602832b065415f88c0832b22fc16488c881470fc41a940298266032c05180288197153c1c6820b03a63e9439240a394a2009c051805704ba009c05181d10522153c0d440a3804e153c0518523098e0654144844b0195028e05182ff039e040611980cb8456083405e402994a2032c61f838d09f2153c6e38a77004e068c26380290806038c7b48026805329440658c3f14ee009c2a7838d04720834080872517021c8415d802905160cba014c26b065a05543a68029020d068e53b80270a9e0e3429181a3003a27bc0e882bb0472088471e428f93ca278431189b68353241c49c893a81a3248c48782b91255032e0d480270f9a131c065838d01a2074c27c854f1b8e0a3c53b840301c63da212ec25d1ecd0a3e0a9812f0e96009c2a780bd0512221c11c8c43027a2f4a0e9c02703a607cc0e880bc83970f5424040cb819606a60998a5101a220ec2a788988347153c0d4828f0051066e0e582cd05a2269c15f89ae8187030c0d58c5481872f245d88bc315de00cc77440c1839e206c0c8402989f2153c6e3801b00520304061819b0346389c0e78f37040e3d92065c0d10a9e) (ReplayFast.packedGroup 6 0x294a063cdf50f0215ba061c5b307ba18fc2dc80c306f50296300828e8053009c1868601091e007c1474027804e122c00a8619003e00a4300828f0942029422084491d32007c30c81bb002a23d4063876f017a37d41c78516814b186400f8e4d0c32007c14588f511b6086c4ce851f035213f462081d7136500a6013837f0916005430c801f00520334250844108923f24063876f1d3202940c18e6d1c22038416081ad1749060e00f80e103050296127858105220a1405e8517014a08aa066c48b06b6271a014c01f002a009c24586190052128430c848b005203347e481a914ae03820d4c619047106064c8861b131d03361e1828507ce0ff42628345019a005c13487d306ad00a630c828f035217fc014829703010a46127858104650a3e30c834c85170a2c1fe89d4850b0fcc1fe8342835318640d44239931e0b1417341ad873a1b5c3aa8087006a30ea0d4c34b0521038611c87fb1749009e2458505012e005419b8619003e0ad472680270c020b6425084330be2396c3e283c3122a27c42628a89035a275c2bd88db05d20b7c4d689b30b5e174c39880e10d7606a41db88f907420fa44ec4027802a186400f8e4d0916025c01385f11cb61f1416189151db213143b783c315123af409381ad11b60a541928329043602f447e880310521f7418441ad8b3a0f9c1fe8803075e006c1a24027802a186400f8e4d0942122c47489870c32009c194821b1336060401482e1055d060673781ad098a148a013c48b13ca18644db8291051e187c2f68027049e0a8c066896513560a740c088f7197a05a47db41838c320af417340a382320d9a00ac01518b20a140c18a77002a186400f80a3084a048c40480910ae617f405b8d7313020c3c79281591ace09fc1918c430b0e0c84496897d05a62692051c49710b218640628c4306423ce405184971f061b7c3488173026a0acc59081371df62bfa159cc271aca3bec5ed40a390b20b1c05b8db3011e005c05140c58be2396c3e28e51024e02a406282b2850b00541428c5885ef07b47bd42bf8712212a142c183002a0afc1428c4305ee04645bb430780663b2a17bc015003e313c635836716ed0a1653b85f11cb61f1475e82851db213f427d82210b42246c1a8428594ee0a1215fc015003e125c15f8c4306420bdc183831b0232043c5c4431b86ce2e2462183210c3204a4496831b1bfa0154481813716c50d9e01b807a8637030403d8b76860f2f1c64c80371bf619ac34789f7026a04dc60b8f8d0e490bde19084971756335c08c807b1f0600bc36f8b3b0d22015403b89f6857f060c53b80150be2396c3e282bf02162a24210858f1006381c51d42bf803e00540c18c4f0f8a12c415f830700aa0bda183c381092e3e0c1b386d517122d8c33881371edd0bde1c080c11d950b0e2f880290b3a0ac215fc7c5096206ac5e342b18be2396c48a8f948307005430c801f090e12841588c590c320b0c6278c6b0306310c19089b7057e278c2e78c60857f261c17f82bf060e16dc2848f188307261c42c863d0242024405b8f830db22c4c61b818317b50b1e64c8b4f1aca305a161c859058e31ac17b82c30222309a17bcc93168a359417b8c0c85870e0419882c3082e309a163ce2119ae33446438d81082e217c161c7010dae3e0a158c01518b200545bb8015003e0ac46278037115a01ea15cc4370fe90ac666b8bc719de00dc6bb87550dae3afa142c5f11d7a049472d85230842163c40140158636123c00a8619003e0dc41d28c3f06420ae462e8601056202dc6d982848563007c7268c3f0562109409188090ae6164c2fe89811cc224bc4c182d313510ac661f801f0e763f6c0a982b107510ae618d801506e2007c62e82b916e503ee4c1891312c6112407d897113320b0c4bc42b98c3218041d28c3f003e0ae2158ce4d128a2414224851f12aa0ac41638948875b0f2c26b835687533f6c0a983a9193a252a1d4cfdb02a625421d2c7c51cb613ec27e84ed14ee123c1868601070a0e941d683310752308a1d6cebd123608846fc43a9883a04e43fb43a58c32007c18686011c9a0e9448d89d4874b3f6c0a9895286e30054625434f827a3a2440f89f286371864250848f002a007c16c860106190b6630c82d913ca0c6c0dd8e690c52160c115430d803e3172100cabb1d450766562860f0b760dea00ac1d90c32080400a80b71b6636d4142c08f0122005c09180a380aa0e3c4af8705015a08146fe826b03aa08ca00ac01503b2028c1008055050a025c185809506fe007c5248fc5174a3e7c21a84b10dae1a0c3cc8acb14962e32142c7c509623e7c56d4201814607641bf8619003e0d3c42c8e4d06e218041d2820106420c344e18139027a0a1447c815d127e048c5e7420197a6122c09e82011ac2282a1d2c9090f8a00b42588eca86e321641bf848b073a1b543388bdf1d122c5a1a7c1d9002a122c30c801f16f618041b886190c02122c00f8e4d06fe0e7436e86d1074a2d6c19086310b8a147c76c834e874b180430c813d04020c341908a2e86e3007c2f88e5b1db239341a7c4ed06fe0e7447a86dd017a1c6429584d70f3d0c8e72d81271afa2a22051c01f18a6028c185c37f09160c8a051c01f091600540ec8c530c02025c30c830b1c9a27940518c3d06420c3409a8dff00ed028e72d89090f8a049c544837109fa))) (q (q (ReplayFast.packedGroup 6 0x3560b88aea813309bc030809314ee2c5c04c8171162902661c08493071e23f403f835b1bf20f4c1e8409394ee024c04c8fb3061a280474c810b06b60b0476d80d515fd0c367d9830d1de63a64085838309260e341ce86d70d0a0d6c76d89bd07620b043f5843c861b0e0c7d9838d003e0d6c4de82c106cd080e1ad806e8133024c10180bd01322c5c58a83fd03e222f47488e530aa20d8c3358b051a563a8204cc0bd040610cc5768ad915d60e341c18d5505e21b5456e867109e60c34574842b06b60df43d383d50042012404c8de3026a07ec79a84810a7208ba1fec3831f810d4656c8aeb04b70e0c3254203803e2c5a049c25b01263bcc74c810b0406124c1c0839d0dae1a141fe835115e5080e3f5849307020e7436b8685040610f21d0cfad05e22c62049c25b14ee024c1d0840a881b047458543a18a4a0e821b3c49306cd102e249838106cf0e7436b868516162c4c70b8b148127058c02180930216102c1b38afe8817251c24980430126042c1c0839d0dae1b5434f840b07da2cb2205c36707e71e7462143db827a0f6c186425b87e6124c1ad8af104b61d4c0ef8b1484b72c2412d8af0852b2c0414a8af488132cbc201c4f51c250fce56c83f315d20ff61c08d550daa19c40ff809b00920df21fbc17706950fce1c08e230daa0fb633881ff1cb214a21f3c38114ce001c11b43df83be2bda1edc9d11ba505764de817c80c309bc0ae80611a0e0f6a1dcc705071e017403f83b887b709bc0ae806102e2149421983db04fa0ea45bc8493005e0e0411b43a986b637e41ec856f1d020e3c03f83a906b615bc1998725040a0f021edca77060a0d6c6fc83d3071e23f403f838109262de41e8c17d06860ec43e4839d06f6148436b841108750ee61dc80ac8753055413a83a882fb13140be43c18fa63cf428e43b984f6035c1ac83a989be3cf47eb428d855a16fc146406187521c0c74c810b06b63b6c1d886a70a4a01844518bda80c30d6c030837c87530c14173c70316a9058e1ad816282fb200c7ea415d84de0574173817d1a0e2dea0bece8102fa31aa173c26f02ba0b9c1d4805d1d063a045bb43b78e262db21d7c5cb1f6d0ea6106849304730dfc73e86d50d9e0d6c11c40ff8eaa03fa1d3c71317390e961bf84851d6105760ae826e82c70e2c4de8162804f31240138c42874707146604397979225dc5c7416f801a1cda0aec16f017a05741cb83a3070635ec00f804b071a0d6c1788d5914b62e2c09a8bc508560f543d384810a7223721cbcbdf0926007c5b28d790eaa1b5c00f835b1d7e388c46b8c1b093a30520aec16f072e05741d1c3831af62dea0aec16f017a0e5c1208e791ab22db409a8493008a0e8c0ae835b11ae220c1fa83448747124c219838d06b6237444788d70aa212841ea87a70a721204215812a872f05bc05e835b16aa07c445c416f872e05ba1d0c35b06fa1a9c030c7a700c21f4a1cbc4930a7e1b5c342835184062a02160c35b1db61a9c03e87a71f421f1a0b7ca77058205bc615801f185105be1a8816f009639d452d86d9079a348c1ad8c6f0ea63ec20b7c01f009639d452d86d9079a348c61c816f18d10d465ef801f17b90b0653b82c106a21c4c60e4351979e012c52d807d06b61a9c76d8c2b14ca309c26584c3077e106a160c351023a07bc2e8849305810d4677983510e2630ba1a8cef31d32042c1a88c4306cf080c451435194ee05be1ad838b07aa1a9c76d89bd09960efc0b7426f84de2c321a5c1ff09ea10ac2968107026a0a7c3d48f6e85d3300c654804b069909be13782e906a20d9c1a54371871e01741ec83d501590da61c0864a86cf02dc61084f507021c1409a86e086970d2c137435186ce02dc1a8808f002e3c241b4838109ea05dc4af81fb187a313c0f384130e8a1e821b4c0b71a8e30c21b3c3811aaa1b543388a2917a90d4605b812101210d360f5878286971c0c5ea426f84de2c321a3c1f50f290c362098a1a84df0d2c174834706a20d34603804b04de0c321a8c71306970d2c629834d803e31421a5c2e9068e0d2c629834d18622f5431e83830c9630f21a6c34d1ad230821a6cbe50926105c08884f3069a2fe408bc117054207bc352434d8222105c249853f0dae1a143a4843f1812171451f434b868e313c0e08bd4868f02dc71e8c52868338f44af83bb157a13543c0819e863700d47188368861b39d46034305870235ea174cb71161a0b9e4fd8d7885c3357c6c542d982ce1d3a169c6a31a163caa14bc37f052d0b365618d8a858f1d1c5fd42c590d62eaa161c2cd10090b06287868106d61ce41cb42bd87060dfc5b142b3896a05aa157c5c50c890a761ba82770d810a5e1c18f2080e339ec522405380ae2822028c3870912104c70b80510dde13bc50d4051827a104c70b811d0dde1bdc33886cf14361a4440c8051013a1184278817300a6165c18280708487046c246837f1d2208dc7db850704850a5670e83df1b250a460fb8186851716841ab428586fe29fa11ecc410479093e1c384ce8487001c71742399bf2356c39240c380fe0d6c0228347068a132c06141d780ae0e9c1d18d370055030e47e8243018506ee2eb8e4a835b37e470f83d30bad030e1c7805d1bf215bc1f083dd07c61294061840c8353150c1ac41918826046c2448340830700bc3e140cd919e015c1f180d30322) (ReplayFast.packedGroup 6 0x30c2092c06d02490546036812517aa314c0258181024620240a8818782461094525838b07aa12643d58da50cae218442d41818706030c03b82e10e5d054652d82e8818701f41c583d5083e196431d818d06f60ddc18b8f5902a209ec79e406d808612ac5ec804309561c0c632402580c229dc012806d03c2030c00f8c51030e06042468c4e830307c40c04187841a1c9402e88fd072a01fc00f83d5029a052455e893d107e31441ea893d0b7a32143a7866d0eaa11fc36b8d511c0a0e7c2e28cd5090616ac6a486428303285c32f40c3804a0784036806114ee030a07dcf370455030e106839500fe007c02e88fd06b61c941aa8e1f0186074c0c38c63078637d41078425108a1e3c1bd870f105a114c74a85350a82042c6388c45194223fc0c080fa830f007c1ad8e1f072a01fc0c383c31bea083c21284b1108a0dec22984ed021607c429e874e830f0d6c740818706fe31820c3cdf907b20f4c7758e1f11fa09042418487091a15446a481bb030e07e46214241805e007c1cd84010dae1d546f8874e81873a0400f80c318d2029c61440c3818637d4258825281873a0476787550dae161473e8e05197233c42a880c283c301b4012806103c2007c1208067180909060178241180207c43b581870eaa0dfc36b8c031c0a0f547d441e180da0094030824b0786007c1c6835b1bea1d94255820f0962005c1aa84d9108a07845ee825383e2197c336847f1b1a061a0f0c01f04820db46508e951c9e078409b8aa2849702f4017801f06b6092c60788dd0aa2304c73f8e048497007c6f5836c80db00940308b7116ea007c2558045076e2de2012c06114ee0094133806d0496314c47e828b0512094c14882cb05620b5e48d8f4912423af2165c02f014e043403d8cd88563321c1858c888523154c24f82b084a70e041c788fd005e01fc148842514960dec27d84fd10060b742f58f2304a634ea148c58d05b10a261c78288851705c4628424b99a60e041cd86d70eaa36443a7406d975228cc5d78171175a0a2c5d5848d073e1b5c03686951762154c24f824b077a0ac42588b931d662e82145c38f14660a2603f841f08520dec27d849907aa0b743b3853a84cf00945ea870318a507de2ff818d893211da092cc010e06334a012c02500fe018453b838f11fa04940c68e8103ee070c017822909560d6c6fa83c3018e01142b78df90f1e129439287d307b2211413482751dea05542078e9509063cfc11b42298702363a0fbca7711fa0e3c03f8b79038712ac1ad8df507860dbc2628a5c831b04940c68f4f1d0205c40f8865f0eaa1b5c73e81c283b73bbc76a41c38b0a330a0c6cf4f02e20e9a063c35b018d049653b81251d0223f4631838f00ba01fc1ad856f1bf20f641e9823906f60ea42d3815d09b60d0c74783e107ba099c0dc8487031906e62a98e86831b272446b89c509ce0f04112895a824b049474087cf03b504960b88bc0804b00940308a77024a06343b28163181d063603080250eca049453b870302c633ca092c12503721d940c641c183860bf20c6c02f031a30420dcc765024a077c63241258eca2dd2012c06114ee009453b81b9052e07041e184ab06b637d4107801b002e0dbc114812505222fd2092c4b1005e0a240fb8ee1024a2f842538bf285131c7432f422986b6083c0ef82291cf2330a114c35b041e3a2433987551b2630ea0e0c1b916aa0d6c107804b03822f1c1a68b9883730a5c0ed8b6103822ef2013c5a30515009614b8027004a03841e184ab06b637d400d801706de2de409283d1090606e4085876283731014227877b113d049621281251d2a040c6b9830f02b209fc06b85dd094a0d5a070ccf30e06303a012c29701c217c41e184ab06b637d475e87d9002e00b41b784c5097e02f41b382890906127c221810b046e237428981b9193a0b2c16f85c3004a293442841b98be208a416b81b905e50b5e46988e1073e1b5433888e30c3e0e5c5b442299cca359c796822881c30a5c070802f06b61d4c1cd8759101609860f48bf081c32d843818bc0804f0a5c0138c4501c2098414b84ab008a32840c3426196ca2f2c0258a311e9e2e6a070ccf3177e303c017882e804f0a5c01380e107861f646a7818681c3038401341af8a4206bc0d1880281c30a5c1ad8753005e3b1c1b1402785ae03841e184ab06b637d43ec801706de131425f826106ce127c05e8129051227bc28c84cd004d0d9e25f84c5078610146ca88508513114c71b81a30eb5038616b8425017a0f0c255835b1bea1f646a5801b098a09847ce83671eba3e741cf88b90daa0a24070867114522d6a1b3c36711d10b5e4a382d687a30e7436a8671185231a44bb8bdc875f123467643678a3234ea16bcba316c22f0416b8b9686c72fec73c8c9e861b0d9408bc111082e045a137c38f029210ac392848103f638920d0c791034108e627e87c91f8d004e5708add00262baa0cbc7891641026608e83af00a1024e33883da80c3018413780931a0e09bc0308093013208e4740801f061a01741068197026a007c5748add15d60dfc27986e08473024c02e820d032e007c0a48239061b2c541218b128473124c11c8ae8813309bc030809901260c345768e81012610cc1d48b4f04862d42186ce8108660ea406a84331e861fac24983e7169a2c8c09c84a70006370430e86db1571)) (q (ReplayFast.packedGroup 6 0x4ec0e181b907020dfc63541b9816e0244382813512be081402e838f062623f403e8331077204840a180fd06f613b479e856f06b20fac1f281b909260e6436b86df1b7a1a4462189f518d9070e0dd813b045231bc6aa8f8518d106ee05b8c651a8e02dc09d81bb037b024409083b8837702dc4af820503f60e3c02e83130e0a04ec3e788fd00fa06140a181bb012203f41bd8f3d0ade0d641f583e50372121c15b8306837733b465d8e7d09ea1b5c34f8fb4830b02dc0ee413b872602dc09d80b70e0a257c10288fd03760e4c03e81bd03862af43e98f3d139e15b463780910a423ca41bd82ef043211a424981851875070e05b895f03f60e4c1c08abd09ae0b6c6c541bd816e017478481dc837731940cfc0b712be08140fd839300fa0cc41c08abd09ea135c79e878706f50386033807b1c7e038208bc4f3022d038600c80e100663bfc5638c6a831712f47cf40e1803206ec070416b955630ea070c07b0726019c05b801914ee038409dc0410681038677f873d197901ee03d801f02762f740e180e08277038403d801f003203941c1804b1c8e1cbc6f1830300660cc42498e75027626245458a870dae037c0fe831d082a19346d4830706720ecc0c540e593820062070c07b003e006401980e1181e03945638c0c81cb007c0708c0f006603941b284b51a6236840b586c703de120c24b847f17f6304c28585510c0a0cac15740e5803e2b4c60740e1803e2704631407b80f6019c00c80e101ca2f7c14b8d550daa2aec5ed40e597be00cc198838101ca05ec02088090216124c6aa86d70db20e2c1ea8eb7079a12c40de87f1179e0d643d584d51e7a07240cf41bd8d0a105c7428d1482f71a745e840e5870200cc6e68bdc81c30384381804b14b631aa070c01900ce01ec38182f11ab239d461581350dba0f541c589cd08563bdc3688c3b090231cc31e85ff049a311a03dcbd900f6012c3818a5b19dd01ee00c806700f601f4019833103c203840728c1107163adc6c5869d09621b5c36c8bf1079a01043f884f50d9610441bd84fb0d0e05e60e4817881cb08fc020830701ca12c40de819f02f21d040bd8686847f27343818cbc841f012c2b541e195a601ee1c183811821019e53b801900ce01ec56a801f1c06078411f837f19d90786701801f1b9e083439288fd072a05240a68abd192a13746d3883f0eaa1b5c1ea8e0519ea154424e87b71a9216ac54a407b8032019c03d820d003e00cc19881e1041e1c942498135042228f45208bc506fe3ba471184b909661b5c36a86d9063a1b3c1e6833b074a0ed41d986cd0dd60f3c02680dd1bcd084601982b2841f007c0198bbf158e2ef20f0c01f16f206ec1ca801f00662efc55e8ad31a6212d426b83650d8e05ac23f86510906125c28584e9178617142d2857480f7019c00f807b16f2070e0dd8018816b0af4569407b80ce007c00c803316c23b0c5df406780ce070c00c8a77041e01ec18280b4831f0a840f68f2a816b02d46bd407b8422319403d818f1b1612c436b87551b4e233451c8c610616319a0c7c0331d6d01ee0c7807b077600743f781e104fa1d820f0c149066614b429182ef03c1063e0198ecc80f70f541c7807b029210ac19987251dee1204700852280f70e04019824114721e5c0f4818f00f632fa120c74b0ec1084667982111b1508fe1d7839904231b5c3aa8f411b4d083e033801916ea2dec1c0820f09260e6436a8abb16ed083e1c7838106622af41ea84d709ea362c36b86dd1a2a1c641378b6a83c305242da87250fca148a033c01903c2083c56a80671821083e5bd81e187020064019833105ce362c36b8da90eaa369c15c870317b1070e00c8e031dfe2f040ddcd31080e14fa0a8ca770187061c06140f9827a01862468f731c3900960f388248033009400c8b0c8087123452d80011bb5006601280610032010c2558b10803300940308b1100323d3c07c801f162a03a458440f981f2007c575876515d2111c73e40c78d46342c17b401994ee01840128b110032031c578807f071e23f40e140c782a20d6c1e18df50eca083c0dd856f1bf23a941ec80c70fa61294392826904ea21140aa84251d2a20b41978555045506ee5818aff091a0a520a8c9fd15b201fc1c7815103862baa0a8c17115d9006653b802500c22c441c1815103760d6c25583c31bea083c00b8019005a0dbc01381e106ce131425f885109061fe42ec8e37021608da0f0c40916a106ee4fe8aeb15da07fc1ad84ab078637d43b284230ea60dbc5748aef1f3a2b7c42882c305c6176456e8e9515c1060627a859082a300940308b111f9e2bb40ff821101f33d3c56f40ed83fe13bc1c18d8b1b3e1b5c36a800b0d3e19c42e481e501da027206acad901aa2bb2036c07d1b323e8424c84ff05ba0a62012c06d003e009403080f918a20184012806d01f238fc6268bd50706012c0a880411ca2368c61e8077184105463898c30824b1cd404d40f994ee010c71f84ab17b20e34025835b137a0b0452d8c6080ef043c09b8f7d1aad01b6012806d016e01f4030805d071e257c0fd82051a0e31346da82631b66218c1b8835909ae30c47108c3d03ce03e4629406d804a018453b806d02a20494629807717aa061c0258a5b189d01de061807717aa0e0439786750cee0f3437e818118a229cc6278c21077a361c62a4181847e) (ReplayFast.packedGroup 6 0x2ba41bf816682530474106801f0352052439240778026011c00c807702522b8478281928253006402383310252054c5768ad915d213d46de8e8a82a704740238193003104a6215812907aa0e2c5768ad903fe13d471484931bda1b7436a87190ce214bc41c8f6e825304740c94077812a004c023801900ee04a47e28f511d5e2ba2094c047003236e43aa86d7034d01de1c9842b029216d439081ca80cf0e4c0a4842b0395004e023801300ce2c7c59a82a1032a061457e8383026e045c5a4801f168e07bc03b800b001236aa08bc4f503fe3dbc33986830d3e03be18f80ee80cf004c023818500ce007c7a68129022e096c57941178926045a094c0470741019e0238b070032011c009818500ce0bc45814013808e065400c812f0026054c0948b35163e2b9c5a2816b8536369a094c19502d6007c0ca812882d702540b5833116322c8456e82bb164905ae198816b15c22ba47e28f51137d05ae6dc86651a1605ac59b8acb169d05ae1c08a6f032e310a009c12f008e065400c818f017a004c59a8b1f15fa04dc150816b110d004e0ca81b5003e004a0dac1950369063e02380190376007c0c781bf95ce193c5a3418f8032011c0dd801f032a004e0098add0c9e2c8a009c493031e2b84009830d15d5063e01b8da70c9e36243368665188a1a8c685818e83770e4c0ca81b5166a2c7c5738b49006e369c02e82a1105603d4332800f03f63b8a0dac1b515ba3ab459241b9870236220dac493036a2bb459b80371b4e0a840f68d890cda0b4c33241b586620e04696839883672bcc5808aa91605054e05e81531ac6221a094c1a915ce2ba424987eb06fe04a20d4c64f1b4e2d1c07f8b4c834f124c7118d11073106566ce8b35021e2c7a0c9c76116923a9c581418b962a3e9c10a8b0882f72bbc1de8ade82d70aac4464167882604a667f8aea81cb2c0c38f8b4e81c301f41c9842902921e4c12a88410161028e0a487ab00db0e4c02e83d503521c92033c41707020132023c01900ce01b4051804681bb109409188691f7a1142051c0b71b6a01fc71f805d071e257c382831304c60814051809101a6055406b8cfb0fa6150c7a5837a814702dc4af820503f636d41c782631c7e36cc06e80a301c23e4c0b58a0d198d03861c7805d06261c140aa826b04b2035c6fe855d03b6032462240dd816e257c0fd8e3f1b6603740b58c6e81bb02dc6da8db3071e0174189870504c6034c0aa826b04b2035c67d855d12be081403f81db093e150c0ea837b188a02440c98445091a0e8c0ca40d3816e257c10280a380ba01fc431404780da019c00c8a77008e029c00f80d301ba028c7c982e5003e0e6436b80df91a21d542f88fcb1b4d028e06f830b01463e0c6218a8d0dad037e01981b50eaa0c746d3833b067a042c08c83b109623c4c62440dd91fa007c2a980b507020dfc6a683bd1985034e053801f01a62dec5be830b16ed034e05388fd003e0ef454984b11f3e0b545e340b58bca1bec2418ac30731029e00f806591fa0a22023ca770032019c036804700ca2de463480a71f3e39f425886d70eaa369c08c8c45185212ec61c8293016a31bc106877904e102d673e86d7188a00cc18e833b07620c2c2f48c7080cb34a47018b76809b0cc45388d8a808f011c036839300ce006453b88fd009a019405a8499031a0f5431d8317156a393c14181ab076212c4637820d0ef238f430286090bea0a4c094845908a901965bc804d80da019c00c8e0302e22dec0c686050422125c5be404780320cdc023806d072601fc033805d009a2de405a8abd036600ac032820d0e4a052472780d31b4e1eb43aa86d701ba381466440dd9c9e261205ac49907aa2ad47278760809b0064033806d00ba0cdc0238393012a01fc0198e0302e201341068725157a213c0a481b3067a00ac36180d30db21eb47028bcd1b4101966a68cc6809b00cc1988a47173a290c0f581771a4e013443e86c70d7e037406f8065037e1a8c11d407b83da059c6f2406d80ce006403d806d016a0384072801f02f62f7a070c01900ce01ec03680b501c203960208e511b462f6c5e98249179d03865ee8bdb03162f4205ac06d00f6019c00c8a77009602d452d8a8501c20ef40208c6d1b46125c6b28c2681c3007c61b820f18d502d603680190096296c1c18ad318d101b653b806700f6107c03e849901860e4432b806d00bf126420f81570b7a017c0c6407b80ce006403d80b51b9e007c07080e5027639f436b87551b4e234408c85f117f904ee6e78d8b0dae1d546d388d10be23c42072c01f182e362c36b87551b4e234408c85f118850386019804b1dae0cf4258897314b6007c3818cf91016381205ac07b00ce006401982bd01c22d8c7cf8e7d091a12c436b86dd0daa0c7438c86d10d9e0cec1d880b516ca007c5b3897316d218045688b571d7a2d6c19086330c6213842e28c1f0a55038603d82bd003200cc0258dcd1112007c3818a5b178d01ee033801900f6373c00f80e117be107c6c586d709321c5a03dc07b00ce006401980e516ca007c7148da907621d9c0c6863b1efe212207bc1c503ce03da072c06701c30e0c72381c680f7019c20f80191c0601ec0728b670422125c6dd8b68809b12f469381eb15561dfc3638a69034e013435181c080f73bfc00c406780ce01ec71f80e100ce01ec00c8a770376)))) (q (q (q (ReplayFast.packedGroup 6 0x11e0238b1100f2002c1c1839b0dae0c7419887a48017002c0238039162e38fc578407789261234606400b802600e41c08079001600b6484802d1b99002e03c8013007201dc090807b03fe13bc1988d8b14fa367c36b86d50822002c34f867103ca3dbc14f8135020901ee03d8047011e2bf203bc07b00ee01e4023808f01da2c7a047c0cf00f101de023852500ee0cc40d98afc80f7004c01c80b700f201ec090808d005a2ab203dc039016e01e41b881da80f3011c58a807780ee007c0238b1680ef00e403b80131e66362a03bc039003e004c03b8079008e007c07e8afd01f22d1203cc0b7037901de01c80130702011c198807700f20e6436b86d50d061a7c338807b15fa13d40ff8f6f0d62378c09a81370822002c58f81e502423efa03dc381008e2bc43838b071a72048431e801b07ee2c2203cc04709263eaa03bc039003e067a032c01f16f5018600f8bde8073004c023801914ee019401c806100ee2ba41bf8aeb0182373203bc07900c301dc574807b15b204f400f806115d901ee03b8ae9003e2bb41858f9715dd01de2f8801f11a21b5c73e8d8b169d01960098047003229dc01c806500ee0f5420f8f01018201e45758aef096a3daa03cc64f162901de032818d0bfe12641ea833100f2373c5758aed01aa38a42778d8b07161b7436a871908f201dc295407987aa025455a80d50c9e2d44591815f1b15019624c841f003e17c4053844d01820ec40328e291b51019600f88d109361b5c6c58e0516a500e6023801900720194786808e80cb06fc0328aeb15da03541c08e7500f21b5a032c0370c9e06e45a840399622007c0608adb05ca3622009c01300ca02ac0918809008e006453b807b0186007c01c8b290e7a311201cca0509da048c40480c7030e00e457a8285165900e601c81f50601031e00f812310122cbc0c38a111699030e00980650156048c404804700320cdc53b80c31f5a2cdc59480ad03fe2aac62240c380f6048c4048337015a030c06380c916622bd407c8b2c819307d425e8b1709de204c2f7870915fe34cc1f940c796a22cbc5808b4d03ce3ad2056c123101210942b98103101e35cc18782ad051a156c2b4899680f702dc1c7826280cb019400f80ab008e00640a9801f00f602b45758ad903de13cc1c18d351a5d02b6094807b803e01741068d1700f62bac57484f303de12d42f7407b803e04646d387550dae193c7e6406580ca011c585406594ee006402380130156019403d80ad01a6373c57680f915d102b604a80ac80f7031c03d89fd15da2b64574813d1ede19cc338869f0daa1e747c1817a80f704646d387550dae01ec06b40c78102109447e838f06f613ec27e80c715da2ba41858f9915dd031e0648da70eaa1b5c06380d79cfa2d3a063c0c90ec101960558013008e006453b806515c22cdc0638c4502e20f7a032c065018e034c1c1818d0c7617fc09a8dcf15da2bac0ff8f6f109a1da2069cad9160635bc58040c982322b6a063c7ab09f60e2c040818d1496247c2cf87f880cb025403280ad81aa046407040ab8026011c00c80c70192007c06980ab1f5a310c1428c448157007c05680ab1642035c57940ab815a043c072838301fe0a840f784f3015503fe00f82491699039600f833116022bfc1bf8a9e81a7032400c80470026031c056807d00bd02ae09b8f9b0ce6355c00580090156078a064ca770032011c00980c701922c2c05680d3164a2c84579813d01ca2c9c7b98f8281cb3e5c06bc2851645034e05682970662043c0698b03169e039409b841d0d16284c4f98b511f2e2d4a069c10f022e2bc2064ca770032011c00980c7018602b671f80d3016e36cc4cf838f00ba257c38280ad040a0aac13580d704b20d643e980c903163ebc0ed8b14819325cc6fe80c8818f03fc00f80c7008e00640a9801f0252058207fc019008e031c07f8b1915c22bdc59b8dfb026e3dc433240ff81fe2b745768ad9021e045e1508137022d03fe4218da70cca342c33686a3160e1d840f680f31605031e023801901fe083400f8725026a054c063816195ba2bac15084f3096a07bc18085fb0a19031e4218da70c9e19b433280c71645054e64b8ae081ff004c023801914ee025407f80d50caa03866d387550dae193c07040ff91fa0a2407f8b1915c229bc62140ff81fe2bb45928b4f108605aa07fc331070213d407f815315ba043c3e54153891a0e0401b8843046d03fe1c08b2115d2044c6ef40e19b162d42009c04700262c4203bc4d702c1004e00c804700ee004c71f840d1616023c57885d1092637b436b81ef096a1442047c01f1629004e0238b170026011c0708b0a80270064023801300ee023c07f80fd162d03fe03b80471f66004c03b87ab09f613b400c8047011e0e042158d5516162bc436b86d503fe1a7c18e86711c9202746f18b09026a002c024800103ca0cf414f84b102121a1c0e487ee81fb069c5788b1301261b52047c99f011e2c5c070c3691629023e05b808f01c2024400b808106620e3c382895f026a03f41bd84ed0a860d641e582e5140e2c4a03bc047003201dc57380371e0a369c33486c301fe007c6ee8b4681ff2b9c5a48f050ec101de0098047003201dc00f80ff02a6373c5704153803e0d44094c01f1b9d03fe106812915c236e402e80ff1a2e310a094c20d003e124c094805d1a2e) (ReplayFast.packedGroup 6 0x5d40e887ef0072042c4668a39008d0136016809700ee3e5c01c8007006e002c75b84b106be029a023cc6703020d2c63040078072011c055800700720e0c0ff804c800f001c0058ab91cfa21ac6684047805a025c7cb809907060e7436e86d50e321b3c04c8383000e002c62a805710d60d7c0238c4e8157001c6b5404d8dae1b543aa86710e46021201cc0391b161b54338804d09623adc0008a22809b00e403b800b10b2074473587ef02ea362c36a86710dae1a7c1c184f503fe01347b781e5082204d409b829f02122daa053c02d0016074400f8e6b003a135415184e4812700b400f8493091a33ba03bc077014e1ffc049802d003e30ea053c09300ee002c0168859003e2e744358a11178d024e03b869d014e01dc1c1800b012600dc6c4886b197212347818236814f01dc34e8077014e00dc1c1802d001621ac05a8cc51bb602ac6a740b5805a154c05a40ab8be20b32053c0770d3a024e005885910d603e45cc4047827a18040234077801600b442c801f000e024c5d78cab10d601dc66b4093870600e420180928133001c005848d092e21ac66c409380720e0c0168097000e002c557805710d60d7c654848d027a39f40788093023604643008ca719360a4465640398016216400380391762125c02b838310d60d7c5d5813d0c023e0c049c6dd0daa1c6436780479eae011a01cc007001621641c180391752355436a8093058900e601680971f2d00b6005803900aa373c04c800b1d3600b45bc4099801601540168bdd005a002c1c180991ae21b0c2468a24813300e40168def187100e6016800718a100b601c864f005a002c02a808f800e2f52016c0391d8a00b2021c5511a92181c323402d807200b400381f10086313a03dc00718a501e614e85e30c89011e29583ad08c500e6023802d0072002c02a8b77050a2d52038c6c708fe13da01cc039008f21640054039800e2dc2013c41f0932195c2274019871a16b426c805706ba009c396803f00fa1a9c76d84cb03ae03341104007800e007c005805500322f74005835d008e015c003872d00720e3408d83cb10da006400f8d708073001c00c801f0072318a00cc047003201c4005804700aa1dbc35a84b109e607c42f7886b181901c60058057008e0d74003872d00f201c40e88383004e29dc01f84f303e2018c1e986b504160c940d084b10c160a9c286831908fe36ba03cc00b000e0e342d6803f06ba136400f867a80e301c400580470b32090c50f40718016001c02b835d008e015403881f100f2074440e876f00f62fec6828f8680f713cc02a850d1aa212c416383490aa20fec4b040798016011c02a876f01d22fc2038c00b008e01e40f884f310d601c462140798016001c023808306ba015c39681f900f220743b7886b07d2233409989330aa2121c4874079808e0e0c005876f1f0e19b43aa847f0dae0e74246886b1a0232e2031c3d900c5011e0058055000e007c01c8d43008e2efc5b2838310d6014c5e283cb08261df437e824680c7073402740478016350c02a8b5500c6001c0058d4300aa21ac15e8361071a01e40e88493073a1b5c36a8379008d01e6005800700a6294c1f1876c808f39ec0234063800e002c02983d30796018c6a1805510d60af402b8361004e00e453b803f16c22ef419a813d1cfa1b5c36a83790d9e11742318a1906d610442ff8b871a022e5c0e881a10d6a140415484b1114e170a031c03900160154003801f00c6074474d8079177e31145b2811d070621ac0298a53178a0f2c06d813d1a7d01e6005836100c63a6c0e88007007201e40298a5307d2124c5288133126101e60058ba309e607bc4358bbd00e31ad425885ee80c7002c6a1803900160154003801f06c2018c5df8b6507060e3443580711789018e005803900aa001c00f800b00c62e4453084f3096e21ac2f78c4280c7001c031800b10d60af41a38a2714562d6404c8b9880c7002c5b08ba3172e07d425b886b00a62ef41e585ef1cfa0dac36a86cf0ef900e63b7800a800f002c3b78079000e002c02a802d052e00e43ef806300f633bc65e8077891a3bf2031c00b00aa0a5c0318077165609847c0407b80161f7c07c8403197100e603c8007001601540168297007233b41d78c0f027a0e747a080f080f3001c016800b00f2015401c809706ba015c0138bbd16c22f045df813d022a1f7c5cb882509ea07fc0f38f6f174619e472e87190ee62f0a003c02d007201ec003800b00aa018c047876d0fbe0ec40538fc3182e07a40c840a789261a8477e8cc2811f306467b80358d420ec43b6400780f6002c02a802d052e001c3b687df0762023c08d8d89114600d45f9400780f6002c02a802d052e00e40538c151aaa362436a80070a51029e0058055052e023e6aa8d890daa0004760407b801601e403d8b7a807300b401c800b00f2023c0538cef1782304473e8a5b0dae000433340a7811e002c03c802d00721ad425880a709de02ac0f885ee8157077c60640a7977a03e45b0408f807200b404782970032002c03c806309262f1c7e28413073a296c0b786d4811f006403dc00b005a00e403c84931c3a1b545bb809316a900660f8801880f30d7405d86a714be3b6a023cd0117310066249801880730154005402d90d6002a00cca171ca5004e21382768017006403c8013008e002c1c1802d0071)) (q (ReplayFast.packedGroup 6 0x226070803501aa00bc0258079016a03ac33f810509ea035c3ba81c301d100d6070803501aa00bc03c8e890ce619e43aa87190112001600281048113022407483c30fb23af40ba804c811310946d3810b0dc606040674035806a035a03ec4131d5501e600180de80e735dc0d9866480d33d241fa8ebc80a7023c4358098808f0efc535403f82be05c40b0403d83da079c023401980fe06c2009c0b71b69000e03e80830032007c04a803f0006059c0c5801310d600f40558129026e35e433686650d46342c089403d810610cc097818b02ce07e42a24013807a007c034803d03f2022433686650d46342c07980528007007c082801900fa00fc0648a77016a000c24e80130c0a15441958dc90c8a178c2eb829d00e60f5c6e84003819e105c08d84950b963a8438686ef0006342c78d40698eca03fa029c765012d00fe03e803d0032007c21580e5007e059c0298079025235e41be83d50cda19ac0108fa30d721a3c08781ed00d101e603e80e5007e059c0fc8053023610cc041809502661512029c86b003100fe03e80e50032007c082803d14ee00fc1368279040500fe01f8a7700a6020c00f80d5005e0652029c49d0c0a1544195807900a500fe066803d14ee00fa072c0190193035c3b2803c80fb034c01e8a77003203341604031809a00c406a405380fa3e8a01fc361007e02043d783451f42214a028c10d0261006600c80e0806b093c06a4019803200d400f80d5005e3a2433987550326021a01ac01900a2038401a803c80a300f43b780d68033061c00c80d3007a0d6c76d83b100a2038474486730d0a035c2448a810169014600f803d1de6059c06b80e1009f04741a7810501ca0324028401981aa007c01e89eb009e00643a1404f80a60f2c0c3801f01e2057c0818e33001a013a088c1110169061e01e835b1cee034a02fc38717d2017a076c119106d01f61eb807280e301c4698405f86621e6a01ec01f01d200f408240438086033a01ec03d00be20c4069405f807a01f469884b50d8e1afc23f867109e6017c06b8ee5019e18141ea823508f60dd409a8dd50c19017e03e809500bd01f601e80e110e219cc74440759212059a039c6050aa20e442a581b7040e35242d5819c80c7193c082404389e606f201ec0d5020a00f4021805307b20f4c1e589eb10d60d7c1c68057034629dc070804d1b260e1c09e8a830cca035c3678073019e123c031885c80e73bac2a8849f1a923914725406386d61172021c03d01aa03a4268810500a60f641c6835f1c6a3bac4f5886b00ae068c0c884b501a6038401d80bb00c6257403a807307de010c067848f13b6277429c822313be188c4da404f870e040c279813d140d00f603e818701aa29dc041838d007a015c0e881a306be21ac4e589eb00a6013c7758e35103a0f2c1ec83e9008603b401b8195020903b654180ec830f01f406a886b071a015c0d181d1007a29dc1af89cb13d6014c0278eeb1c6a20741e983d907d20f8c02180e101ae29dc07480cf14c60d4c05a81d702cd01f606a8d130176034a02fc07d030e017a0ebc5dd141d07562e685d101f901ee25a84b700f506962e881f9034215f4335836b1a5606920e6c1350225072627981f10af1071e27981f10b9615e20cac0cf032a172c4fc40eb870e02d44bb80eb0ce5070e1988abe83830204212837a837f3e3c1bd41bd83de1734651412d820a013405a812d01c1049625b81eb153900161c481ff123207c40028001024905d60b3817512dd06ee216842f1c4e36120dcc12102cd06d668a86731aad00c625b8031038a1a6a0d6c8fd035906ce1c483ec815b2294056411382260bda0d4c2eb064500661098018830f35740c3402988ae00a202dc26900b501a608e8068834f0f24378419f8712067a0d0c1f9011505de1c484f503fe05dc3d4809c833f07fc68c89a283330c442da419784f6137c4e94007800e149a0cac007118d064e0038b6e8323001c51a418f800e3d1a0c5c0070de906160038dac82f7001c7984175800e3c1a0b7c00719cd05ae0038ac882cf001c61f4161800e2ee20afc007176d054e0038ae48277001c5dd4129800e2d0a08bc007196504560038ce2821f001c6744105800e316a081c007176503fe0038cdc81fb001c67040f9800e336a078c007176903b60038cce81d3001c62540e5800e29e2070c00718b1037e0038c5c81af001c62b40d5800e2c3a069c00716e5033e0038c5e819b001c53d40c9800e29d2063c00719c9030e0038cde8183001c67540b5800e308a055c007191d029e0038c788133001c6464097800e322a049c0071921023e0038b1c80f7001c6524077800e32c2032c007196d01860038cae809b001c6194047800e2e5201cc007196900b60038a3680172f5c003c00b00aa00e40038061005900e600580550016011c0328039009a0d7c01b8007005a3adc3b084b11e8a28e405340658072011c003813a809b00e434e800717a1011e0058055001621640038b548073023c003c039000e01dc016801f0016015c435835f103a036c02680470126365c6d3866b0d1e208c6354047805a0134005886b000e025c00f8f971f26011c7ba404d800e00b400f807a808f00e4003802d003e037a01cc00b10b2001c032802c800f013401c8007006e362c75b8ea70ec21b7425887190332002c03b802d1cd6) (ReplayFast.packedGroup 6 0x25404cc12500ed02560f88009005e021c3358d2b0cca1b3c209811b091238ac22f85c515310246000835b00ae012c10680cd14ee01741168eeb03a60f646a480fa80e3012c00f8104809701c4025407b80020e3c1ad822d07a60f740be834280e3000402b80cd14ee0e3c1ad822d07a608e40be851c80b73a0400040578aa61544025c00d00fd00c600081710185003602b80010062154400280e90096013c0b3810501ae00242e8800d01bd012e07480050012016c0b381210656012a02dc0710282045a025c00509a20414020c001016e01ec46c889711aa05b40b488e507fe2212018c001016e0014020804b0122016c018808f9b660002018c00100aa127408280cd14ee352404782810b5607cc4af89cf0ad2185c32085c50061012e00080cd016e29dc02a80af041a012c527408f80020154104832713d901060008005011e02dc53b809100b601046a48209045d016e00080b7071e016a048c001016e050c3824041800202dc53b8d49050216ac02086470b62024471e808c8123000412a87930479023e2ac85631da60994690408d850235242d587d48113047401781a4810300bc494407f800204140b880de806f00040f6803680f301fc000407589520bea039c4c90fb21f24290406d829211f439085b4806f00dc04580f50cda19940fd86a31a160734058406b80d20002012c433004900d601a80d280d33a0401a802a80a723f425f8781032e137c2b3872504ea3f540aa4035800236cc029800500ae03a400f80df016a00d4026400580ae001402982b50159017e1c788fd0f45015e683800080a70004683800502ce004c0004005800a035a020c5ab1bd100d600484f501ed009e0d384ff0381001600080e9000a009c0158081006a03841c9842b029201b41bd403595761afc6f7805e801710cc005402b81d2009c2198525000a015406a80d31af21994051800a804f001407480df003e0414013864f01a5009e000801f020a3a0c05b8017004e023425681b8800b03a4002800101be007c082864f1c7e034a002c0b5000a002601a80d4800b10cc002805301d200cc20b8525000201fc1c7805d067636c443286bf0d920384685866f0cc62af46bc84d501a6015c0b28e19017e00240158d230082013202bc00100ae017e6d9804c80af00cc6f781c50d7e1b243888d0b0cc6034c03580b70012390c382405381d2014c02b804c80a703a40008433076200140298167100236cc069405780020e3c29284331bde1afc00584eb1579014e02e8a770066105c6d980d31af2080433480e10d863c3c69884b1020a0eec51c801d0fde033c12b8817092a386c0d7404f82421eea025c551041a0e5468e80b1128601640a38230807703d44198112806b01540004025831e034a008c0d3021a02d2005c0df01c22aec06b400782e2031a000c0010015001608880d68007149422b848f01490006001800101c1000e0278005000602540a840018002034c027845700221414012804f0082001c25580e8804b013401a803b004a01d201ac0110006037c03980d4800f0cc474d800700960352003c00701ae004400180df09de20240918abf0169009e6a3804c804b02ec346812c80370dd427d84fd0a2a3ae2008c0050022041400380d70006037c00d81270246059c05a81370049006e42c80d5009609cc1c4801b02ce02b40ff80530049006e0488573012a05fc1c48a770be2006c01a8227053e0be401381ff02ee014e3948d0f026e014a024c27f04da039c4ff40278be23af474e85fd078a12644c0825e8037242400d81270be206a40628ed904fe09e42b285fd004e056201ac5f105ea02a411387c4802301340828049000224d400381031f2e04ec01a800302c213d40ff83891a26054c02587291c82004402b403580060004024816103fe24d40038103012a3e5c09d80bd10d600d4078405783ee03c2024c049009f001c06b40499012042c0208e511b46059c02480b50006037c1c48137109619cc341869f054207fc27a80ee80933a6c06a40359a1e004633b86fd0cf21c641c48601091e04f47ab8772801b015c6a28d30800f0004069800708ae00d403c80b5001a01a2003c03500f20e2400380e1016a0444244885901aa0afc1b9800d05a219cc00881050112033a01ac859011e059c01a811d00f2033407080d500be04f4027834f004a03a40678287009900d6215808f02ce01e401a86e706f20122047cdf7011e026402fc07909ea035402f80e0811f04842158fb9011e026677980e8811f05140a58df7006a10ac53b8079019a035402580330092067c18e804d067a0104258829302f20a02039c04b033d015e25a8ee6801b01cc006838900ae01ca044c5530e0101ce20b84ef071206d421c80090d123c6a034c03501c1015e00887b2806b041403c800510b200d406a404989ea07fc1c486730e2a026c04e8049026a0e2c1ea83590a66014201ac05714ee058a002c0d30003000406a800501ae01e401a876500af138c07440058002001406a40518716072a002c0791a1a35e2000c00301be000418d804c8003001406b800500ae0d7c435881d01c2063c06d807300022082002c86b01c21dbc074800514c602d2002c00506be015c3b780e906361984026816700d2207201ac0e101aa00d409f80790712014201ac089006a035403c87fd014d))) (q (q (ReplayFast.packedGroup 6 0x1406940038006007c00980568007001403f800d019e000c0038003004e0062001c0010026005c0018333004e0052001c00100f2005c212838f0006004c0b3800d0292051c4868015051a012c548819b054607b44bf4017801a033a003c0010006059c0a4800d090e12844868009002e001c30081ed1319001e0008149001a121c2508013000a000c0b38007064200540f6804b12f50066000800302ce00147b18013001a0024199801500a9005e06180c70b9e07b404f401380f200040098425000a000c53b801700be1f640b3800901a6353c0268e150cda1a640c48a9c802f00340678001001a017400b820d1a2e004c1c781c10a02074c2358a77000a000c03c8001071e0704280805d03a623f42128167095637d4525835b008a1d7c369856f00de00f42d485350591005e0098425002d004e00080790026051c0068a770006001400c801f019a00a4250802102ce3d8c1c7835b045a0a34099875307a6057411c834306f63de41e3842f0bee372a009c001001a29dc00180050032007c0668029094200840b38f6300261c94382821b02660342009c00100060e3c0098724805301e40008393029210ac02385b506f60c440368f77047100860008483090e11f40a48198803300040018005001a0064241806d090d0066002800302ce00340048029003203f4044813a80330004006800302ce001400c802903aa17e41908031007e083401984a10292345c01081330a5900ce4dd822713c500c6001816700120034002832103aa3d8c01781f9034219b433586b90d1e03b40b9829f026a16d4250898a8053000c0b380051ec60034004815f021e03fc0178031010a104c33681150d72012200cc003001a17e40b380050052043c07f85cf003100a60068003000a17e40b381d50033000452881330dca12842438936800b001408280010012341c0748033000600340b384b50085000e0008019000602dc74181211c75000e00180d28033000453b80cd071e017401481430032001405b8d070242013c3bb810509a20ca40204019800200a40a48135019a000c0068a770276058401f80f1091e18041c284f5007203a419880511e92006475e40519eb6040a01cc00102c203c41c2813b00f63d24081835b00fa15bc37f84d7059d00a600080cd0006003453b83330e0a02dc09d803f004e03c400a807b0051009e00083330e4a0e3c006842b157a00ac3c085228007000403c80390006007c1ca8009005e29dc066810500c603a40e4802710ed00e6001801f00120034067802f01ae071c082402d819e038435580d6803300041f88920802f000403c838f095637d41bd80450171000e005800105ae000a005c08300fd000e0008a770006002c1c981490856033401681cf042e008400b805902120a9400c402d800210ac0a4800d005a0c4404381090042097468b8edd04a208146b68610805b019c000402b80020e4c55e8051062a1c92005c0030106003425084870056002c2e2803901fa030c07c802d0c0200a42f6851911de03644ef822513d2139c4b340398012060c20980e080170384000802b001a020c24384a1001603f401680290666012c0658ace8017020c00180091af219940668a7700fe002c03980e8805700040068e69121a1c92001c00100f2020c0068a77000603f40b580c300c200b41c7808d01d207a403d8e8101f2121c0ec8ab08007000c041806b00fd000e0008079001a121c2508003010600240c2802b09ea07a40328d790c020e3c33281d910ce39ca015c1e900ed000e0068009000601dc0e284a1090e22ec4c3822512b1000e041800d0826128424380810aaa00ac045800300710206000800d090e23f41c78a7700120244074835b045a0f4c0c7815d047221fc040408b801a00242aa802b051e1804389816e80ab059c017817b011619b4335847f1a56015408780ff1e4e045202ac1d51aa100ae000800d00560302025c001043a089c4af4049800200940a481670b6a0c840f685cf158100c6017811f1d1a0404087402d806203fa015c171021d004e104828c800f00040038114801b003424f802b000202dc00980dc80570004006849f00aa00ac07483c30092000401580e9001a012c2f085d514ee0d6c5258df510ea15ba015c001001a012c2f085d5005629dc04a802d007e154452585710d8213643b840958056018a038c8310209012e069802b001a1094025805780c603a2025c3c3105900ae0068a771f2d003600080570aa61544025800d001203a401f8831005603fa02bc00100ae052477b4057801a034c02580e900ae01c404880ff1dbe045a048c3310012007c0468d790cca19a43618def00ee14a401c408d8012353403040718002012c07480cd00ae003453b808d01fe06ec038408d801a012c015407180e21c940a181471e6e08ac77c832d02ce0464046855b1cc63b22046c2ad048a04cc0834071800229dc0dd801f0412081403884df0f0215a451c82ad010e3cdc6a482330fde02846a040878002050c52a407180020814104805d071e07cc1ac83d9011900ae015800080af012c006800100ae00ac0814057801220c4074404b80020244006807106b6015c02583ab041a033453b822d1dd61c941e583d904e2352409a85ab01a6002401781f1010e19b434c8095024a018204ac1f1001200bc043866d0d32) (ReplayFast.packedGroup 4 0xc6fd80b4802b03a40668a77001a19b43328719002e01e40008385000a0cc41c78a77000613d410086b1012e10441bd84fb09fa0b746a58093002a180400d82ed0a55005e0028009005e004627a810d00e90036009800d01d2002c000805d000a00240178011002e0084042866d0cca1a8c6858001096200141c98009005e000c03584bb014e018401d87c502cd005e0028009005e0cf4364866f00420212008c001000a020c00183bb002e12c400881aa802f00042918d85003a0bfc119822b0142055c24e802a801b00340748017004200144c280188043000403c8393000a020c001810b004a043442380968033000403c8553072601a4199801900c1005e000800501d2008c70783b11e1e005c013839309620a4c004802f004219a41e687f110f2087c059814d029e3a5c03580d6804f000400180690666025c0a6814f1d2d008e0028009005e020c00186c90cde004404240219bf6001200bc0010aa60e4c25880230546001404180030316059c004802f010a19b433286a31a1607b400b80930642012c1dd80e2802f001400b8225006d00660a7841f0a6e0632005c00b0009005e0008009000a00bc3a0803a8027007c006c0050012016c03880e8800f193c002c035000a034c082804d0002341c39e80e8800b023c06940038006)) (q (ReplayFast.packedGroup 3 0x2c00080071b06003c3368699032601340048005005e3492003c009000a043401780850cda1a6400980988003002c00980e10002002c0048005021a00bc042866b1a561994685866d0d46004c1068a770106000c09c833f053e001c074804507f2059c116835b0e4a12ac1ec802d02560c240d682f4801b00040028083000614940b8800d002a00440554015800201e41ad856f000608b41e98e81071e033453b823906f6014c6fa81bf02b500460008005001a3a040418171001200bc0088114801b00040668005010605c40048a77005e000c0068015022a00440554015819a29dc00680e9002e00540704017800a) (ReplayFast.packedGroup 0 0x602d4000801f001a037a000c105000a0434004802f010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26755 : (runProg 6 (evenMask 217) (s26755,get4 s26755 0) p26755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h36 h38 h52 h56 h74 h80 h85 h86 h88 h99 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s26755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1168,Z5960,Z1168,Z1168⟩,⟨(R u108 Z2268 108),Z7131,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3219⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4733 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1393 91),(R (R Z6213 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,Z7347,Z2434,Z2434⟩,Z3441⟩,⟨⟨Z665,Z5066,Z665,Z665⟩,⟨(R u27 Z1566 27),Z6745,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2740 101),Z3756⟩,⟨⟨Z894,(R Z5462 u86 86),Z894,Z894⟩,⟨(R u37 Z1961 37),Z6921,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2973 121),Z4146⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1244 88),Z6031,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u101 Z2307 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3270⟩,⟨⟨Z334,(R Z4770 u8 8),Z334,Z334⟩,⟨(R u21 Z1455 21),Z6273,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7519,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3521⟩,⟨⟨Z705,Z5127,Z705,Z705⟩,⟨(R u16 Z1622 16),Z6774,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R (R Z2804 u86 86) u102 102),Z3840⟩,⟨⟨Z933,(R Z5594 u56 56),Z933,Z933⟩,⟨(R u57 Z2067 57),Z6982,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3040 91) 121),Z4210⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6091,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,(R (R Z7242 u10 10) u74 74),Z2358,Z2358⟩,Z3312⟩,⟨⟨(R u65 Z443 65),(R Z4827 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1506,Z6525,Z1506,Z1506⟩,⟨Z2574,Z7558,Z2574,Z2574⟩,Z3633⟩,⟨⟨Z740,(R Z5210 u86 86),Z740,Z740⟩,⟨Z1752,(R Z6858 u104 104),Z1752,Z1752⟩,Z2843,(R Z3986 u8 8)⟩,⟨⟨(R u52 Z999 52),(R Z5748 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2148,Z7025,Z2148,Z2148⟩,(R u121 Z3150 121),Z4278⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4662,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1358 u74 74),(R (R Z6169 u10 10) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2406,(R (R Z7278 u10 10) u74 74),Z2406,Z2406⟩,Z3355⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4866 u8 8) u36 36),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1530,Z6720,Z1530,Z1530⟩,⟨(R u52 Z2649 52),(R Z7807 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3707⟩,⟨⟨(R u16 Z781 16),(R (R Z5378 u36 36) u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u108 Z1859 108),Z6895,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2934 121),(R Z4082 u36 36)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5847 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z2252 108),Z7054,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3196,(R Z4362 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4482,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1182 88),Z5966,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z2272 108),Z7136,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3251⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4753 u8 8) u86 86),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1404 27),(R (R Z6222 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u16 Z2439 16),Z7361,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3449⟩,⟨⟨Z670,(R Z5089 u86 86),Z670,Z670⟩,⟨(R u91 Z1585 91),(R (R Z6750 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2771,Z3810⟩,⟨⟨Z904,(R Z5491 u86 86),Z904,Z904⟩,⟨(R u37 Z1974 37),Z6927,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2977 121),Z4166⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R Z1248 u86 86) 88),Z6046,(R u88 (R Z1248 u86 86) 88),(R u88 (R Z1248 u86 86) 88)⟩,⟨(R u101 Z2316 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3277⟩,⟨⟨Z346,(R Z4786 u8 8),Z346,Z346⟩,⟨Z1483,Z6285,Z1483,Z1483⟩,⟨(R u121 Z2525 121),Z7526,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3563⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5137,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u88 Z1643 88),Z6795,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2826,Z3861⟩,⟨⟨(R u27 Z945 27),Z5607,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2102 121),Z6995,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u108 Z3094 108),Z4226⟩⟩,⟨⟨⟨Z88,Z4618,Z88,Z88⟩,⟨Z1318,Z6096,Z1318,Z1318⟩,⟨Z2371,(R (R Z7247 u10 10) u74 74),Z2371,Z2371⟩,Z3316⟩,⟨⟨(R u27 Z518 27),(R Z4838 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1511,(R Z6608 u104 104),Z1511,Z1511⟩,⟨Z2586,Z7565,Z2586,Z2586⟩,Z3641⟩,⟨⟨Z765,Z5257,Z765,Z765⟩,⟨(R Z1762 u97 97),Z6872,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2855,(R Z4002 u8 8)⟩,⟨⟨(R u88 Z1016 88),(R Z5771 u36 36),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2160,Z7030,Z2160,Z2160⟩,Z3166,Z4294⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4674,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),(R (R Z6179 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2412,(R (R Z7284 u10 10) u74 74),Z2412,Z2412⟩,Z3375⟩,⟨⟨Z618,(R (R Z4885 u8 8) u56 56),Z618,Z618⟩,⟨Z1538,Z6726,Z1538,Z1538⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z7816 u104 104),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3718⟩,⟨⟨(R u16 Z789 16),(R Z5431 u86 86),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 Z1883 37),Z6900,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2939 121),Z4098⟩,⟨⟨(R u21 Z1101 21),Z5851,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 Z2256 108),Z7065,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3200,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4502,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1194,Z6006,Z1194,Z1194⟩,⟨Z2276,Z7161,Z2276,Z2276⟩,Z3259⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4759 u8 8),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u91 Z1424 91),(R (R Z6226 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,(R Z7376 u104 104),Z2449,Z2449⟩,Z3475⟩,⟨⟨(R u16 Z675 16),(R (R Z5098 u56 56) u86 86),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1592 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2778 u38 38),Z3816⟩,⟨⟨Z913,(R (R Z5504 u56 56) u86 86),Z913,Z913⟩,⟨(R u101 Z1998 101),Z6948,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2981 121),Z4182⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4566 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1252 88),Z6058,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2325,(R (R Z7205 u10 10) u74 74),Z2325,Z2325⟩,(R Z3288 u56 56)⟩,⟨⟨Z350,(R Z4797 u8 8),Z350,Z350⟩,⟨(R Z1498 u85 85),(R Z6369 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2541,(R Z7541 u104 104),Z2541,Z2541⟩,Z3574⟩,⟨⟨(R Z722 u74 74),(R Z5150 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6804,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2831 u56 56),Z3876⟩,⟨⟨(R u91 Z973 91),(R Z5689 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2117,Z7000,Z2117,Z2117⟩,(R u121 Z3132 121),Z4246⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4634 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1344,(R (R Z6102 u10 10) u74 74),Z1344,Z1344⟩,⟨(R Z2379 u102 102),(R (R Z7254 u10 10) u74 74),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3326⟩,⟨⟨(R u91 Z550 91),(R Z4846 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1515,Z6665,Z1515,Z1515⟩,⟨(R Z2590 u116 116),Z7754,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3668⟩,⟨⟨(R Z771 u80 80),Z5297,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6881,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u88 Z2894 88),(R (R Z4034 u8 8) u56 56)⟩,⟨⟨(R u88 Z1027 88),(R Z5780 u36 36),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u108 Z2197 108),(R (R Z7039 u10 10) u74 74),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3178,Z4310⟩⟩,⟨⟨⟨Z188,Z4702,Z188,Z188⟩,⟨(R u91 Z1384 91),(R (R Z6194 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2420,(R (R Z7291 u10 10) u74 74),Z2420,Z2420⟩,Z3382⟩,⟨⟨(R Z640 u5 5),(R (R Z4898 u8 8) u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1547 u86 86),(R (R Z6731 u10 10) u74 74),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u37 Z2708 37),Z7836,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3743⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5442 u86 86),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1896 101),(R (R Z6907 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2945 121),Z4114⟩,⟨⟨(R u21 Z1105 21),(R Z5871 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2260 108),Z7089,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3204,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4518,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1234 88),Z6021,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u37 Z2287 37),Z7170,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3264⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4764 u8 8) u56 56),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),Z6249,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2462 108),Z7390,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3495⟩,⟨⟨(R u16 Z685 16),Z5116,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1603,Z6768,Z1603,Z1603⟩,Z2790,Z3824⟩,⟨⟨Z929,(R Z5508 u86 86),Z929,Z929⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6954,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3014 27) 57),Z4198⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4582 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6078,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,(R (R Z7212 u10 10) u74 74),Z2341,Z2341⟩,Z3300⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4803 u8 8) u36 36) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1502,Z6390,Z1502,Z1502⟩,⟨(R u52 Z2555 52),Z7552,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3603⟩,⟨⟨(R u16 Z728 16),(R Z5179 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6840 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2837,(R Z3974 u8 8)⟩,⟨⟨(R u91 Z982 91),Z5735,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7014 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3142 121),Z4262⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4650,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1354 u74 74),(R Z6138 u104 104),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2388,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2388,Z2388⟩,Z3341⟩,⟨⟨Z560,(R (R Z4862 u8 8) u36 36),Z560,Z560⟩,⟨Z1524,Z6713,Z1524,Z1524⟩,⟨(R u99 Z2632 99),Z7762,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3691⟩,⟨⟨(R Z775 u80 80),(R Z5320 u86 86),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6887,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u121 Z2930 121),Z4058⟩,⟨⟨(R u21 Z1046 21),(R Z5834 u56 56),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z7047 u10 10) u74 74),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3192,(R Z4346 u86 86)⟩⟩,⟨⟨⟨Z192,(R Z4718 u56 56),Z192,Z192⟩,⟨(R u91 Z1389 91),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2430,(R Z7312 u104 104),Z2430,Z2430⟩,Z3388⟩,⟨⟨Z645,(R Z5053 u56 56),Z645,Z645⟩,⟨(R Z1552 u86 86),Z6738,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u101 Z2729 101),Z7848,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3750⟩,⟨⟨(R u65 Z859 65),(R Z5453 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1903 101),(R (R Z6914 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2950 57),(R Z4130 u86 86)⟩,⟨⟨Z1115,(R Z5922 u104 104),Z1115,Z1115⟩,⟨(R u108 Z2264 108),Z7118,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3208,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4466,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1173 u24 24),(R (R Z5961 u10 10) u74 74),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2269 108),Z7132,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3233⟩,⟨⟨Z247,(R (R Z4741 u8 8) u36 36),Z247,Z247⟩,⟨Z1394,(R (R Z6214 u10 10) u74 74),Z1394,Z1394⟩,⟨Z2435,(R Z7354 u104 104),Z2435,Z2435⟩,Z3443⟩,⟨⟨Z666,(R Z5069 u56 56),Z666,Z666⟩,⟨(R u27 Z1570 27),Z6746,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2748 u85 85),Z3757⟩,⟨⟨Z896,(R Z5463 u86 86),Z896,Z896⟩,⟨(R u37 Z1962 37),Z6922,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2974 121),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4538 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1245 88),(R (R Z6034 u10 10) u74 74),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u101 Z2310 101),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3271⟩,⟨⟨Z335,(R Z4772 u8 8),Z335,Z335⟩,⟨(R u21 Z1461 21),Z6274,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u57 Z2490 57),Z7520,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3524⟩,⟨⟨Z706,Z5131,Z706,Z706⟩,⟨(R u16 Z1625 16),Z6776,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R (R Z2805 u86 86) u102 102),Z3841⟩,⟨⟨(R Z934 u86 86),Z5596,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u121 Z2093 121),Z6986,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6093,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2359,(R (R Z7243 u10 10) u74 74),Z2359,Z2359⟩,Z3313⟩,⟨⟨(R u65 Z450 65),(R (R Z4828 u8 8) u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,Z6550,Z1507,Z1507⟩,⟨Z2577,Z7559,Z2577,Z2577⟩,Z3635⟩,⟨⟨Z761,(R (R Z5218 u56 56) u86 86),Z761,Z761⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6860 u104 104),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2845,(R (R Z3990 u8 8) u86 86)⟩,⟨⟨Z1003,(R Z5749 u56 56),Z1003,Z1003⟩,⟨(R u108 Z2154 108),Z7026,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3155,Z4282⟩⟩,⟨⟨⟨Z141,Z4666,Z141,Z141⟩,⟨(R u27 Z1377 27),(R (R Z6170 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2407,(R (R Z7280 u10 10) u74 74),Z2407,Z2407⟩,Z3359⟩,⟨⟨(R u108 Z600 108),(R (R Z4867 u8 8) u36 36),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1532,Z6721,Z1532,Z1532⟩,⟨(R u52 Z2651 52),(R Z7809 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3708⟩,⟨⟨(R u16 Z783 16),(R Z5379 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 Z1879 37),Z6896,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2935 121),Z4086⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5848 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z2253 108),Z7057,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3197,(R Z4366 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4486,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1183 88),Z5985,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z2273 108),(R Z7147 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3252⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4755 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1421 91),(R (R Z6223 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,(R Z7371 u104 104),Z2443,Z2443⟩,Z3469⟩,⟨⟨Z671,(R Z5090 u86 86),Z671,Z671⟩,⟨(R u91 Z1586 91),(R (R Z6753 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2774 u38 38) u56 56),Z3811⟩,⟨⟨Z906,(R Z5492 u86 86),Z906,Z906⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6929,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u121 Z2978 121),Z4170⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4554 u36 36),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u88 (R Z1249 u86 86) 88),Z6047,(R u88 (R Z1249 u86 86) 88),(R u88 (R Z1249 u86 86) 88)⟩,⟨(R u101 Z2317 101),(R (R Z7186 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3280⟩,⟨⟨Z347,(R Z4787 u8 8),Z347,Z347⟩,⟨(R Z1494 u85 85),Z6289,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2529 121),Z7529,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3564⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5141,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u88 Z1647 88),Z6800,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R Z2827 u56 56),Z3866⟩,⟨⟨(R u27 Z954 27),(R Z5634 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),Z6996,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u108 Z3097 108),Z4234⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4622,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1329,Z6098,Z1329,Z1329⟩,⟨Z2374,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2374,Z2374⟩,Z3317⟩,⟨⟨(R u27 Z522 27),(R Z4842 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1512,(R Z6609 u104 104),Z1512,Z1512⟩,⟨Z2587,Z7691,Z2587,Z2587⟩,Z3661⟩,⟨⟨Z766,Z5261,Z766,Z766⟩,⟨(R (R Z1763 u97 97) u102 102),Z6873,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2856,(R Z4006 u8 8)⟩,⟨⟨Z1018,(R Z5774 u36 36),Z1018,Z1018⟩,⟨Z2170,Z7034,Z2170,Z2170⟩,Z3172,(R Z4298 u56 56)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4682,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1381 91),(R (R Z6180 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,(R (R Z7285 u10 10) u74 74),Z2414,Z2414⟩,Z3376⟩,⟨⟨Z628,(R Z4886 u8 8),Z628,Z628⟩,⟨Z1539,Z6728,Z1539,Z1539⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z7817 u104 104),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3722⟩,⟨⟨(R u16 Z790 16),(R Z5432 u86 86),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 Z1885 37),(R (R Z6901 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2941 121),Z4102⟩,⟨⟨(R u21 Z1102 21),Z5852,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2257 108),Z7084,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3201,(R Z4406 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4506,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1200 u85 85),Z6009,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2278 37),Z7162,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3260⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4760 u8 8),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u91 Z1425 91),(R (R Z6228 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2450 16),Z7383,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3488⟩,⟨⟨Z679,(R Z5101 u86 86),Z679,Z679⟩,⟨(R u91 Z1596 91),(R (R Z6759 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2780,Z3817⟩,⟨⟨Z918,(R (R Z5505 u56 56) u86 86),Z918,Z918⟩,⟨(R u101 Z1999 101),Z6949,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2982 121),Z4186⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4570 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1253 u86 86) 88),Z6064,(R u88 (R Z1253 u86 86) 88),(R u88 (R Z1253 u86 86) 88)⟩,⟨Z2329,(R (R (R Z7207 u10 10) u74 74) u104 104),Z2329,Z2329⟩,(R Z3289 u56 56)⟩,⟨⟨Z352,(R (R Z4800 u8 8) u86 86),Z352,Z352⟩,⟨(R Z1499 u85 85),(R Z6370 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2544 52),(R Z7543 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3575⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z5153 u36 36) u56 56),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6829,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2832,Z3881⟩,⟨⟨(R u91 Z977 91),(R Z5704 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2122,(R Z7010 u104 104),Z2122,Z2122⟩,(R u121 Z3136 121),Z4250⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4638,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1346,Z6114,Z1346,Z1346⟩,⟨(R Z2380 u102 102),(R (R Z7255 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3331⟩,⟨⟨(R u91 Z554 91),(R (R Z4849 u8 8) u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1517,Z6669,Z1517,Z1517⟩,⟨(R Z2591 u116 116),Z7757,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3670⟩,⟨⟨(R Z772 u80 80),(R Z5309 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6883,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u88 Z2900 88),(R Z4038 u8 8)⟩,⟨⟨(R u88 Z1032 88),(R (R Z5783 u36 36) u56 56),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R (R Z7042 u10 10) u74 74),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3183,(R Z4318 u86 86)⟩⟩,⟨⟨⟨Z189,Z4706,Z189,Z189⟩,⟨(R u91 Z1385 91),(R (R Z6196 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2424,(R (R Z7292 u10 10) u74 74),Z2424,Z2424⟩,Z3384⟩,⟨⟨(R Z642 u5 5),(R (R Z4899 u8 8) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1548 u86 86),Z6732,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7840,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3745⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5443 u86 86),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1897 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2946,Z4118⟩,⟨⟨Z1112,(R (R Z5886 u10 10) u74 74),Z1112,Z1112⟩,⟨(R u108 Z2261 108),Z7090,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3205,(R Z4430 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1235 88),Z6026,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u37 Z2290 37),Z7171,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3265⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4765 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1429 91),Z6254,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,Z7512,Z2464,Z2464⟩,Z3496⟩,⟨⟨(R u16 Z686 16),Z5120,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1606,Z6769,Z1606,Z1606⟩,(R Z2800 u102 102),Z3825⟩,⟨⟨(R Z930 u86 86),(R Z5568 u56 56),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6956,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3015 27) 57),Z4202⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4586 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6084,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2350 u38 38),(R (R Z7213 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3303⟩,⟨⟨(R u88 Z391 88),(R (R Z4806 u8 8) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1503,Z6393,Z1503,Z1503⟩,⟨(R u52 Z2557 52),Z7554,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3613⟩,⟨⟨(R u16 Z729 16),(R Z5187 u56 56),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6843,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2839,(R Z3978 u8 8)⟩,⟨⟨Z985,Z5736,Z985,Z985⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z7015 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z3143 121),Z4266⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,Z6146,Z1355,Z1355⟩,⟨Z2403,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2403,Z2403⟩,Z3351⟩,⟨⟨Z565,(R (R Z4863 u8 8) u36 36),Z565,Z565⟩,⟨Z1525,(R (R Z6714 u10 10) u74 74),Z1525,Z1525⟩,⟨(R u99 Z2636 99),(R Z7803 u104 104),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3692⟩,⟨⟨Z776,(R Z5375 u36 36),Z776,Z776⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6890,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u121 Z2931 121),(R Z4062 u86 86)⟩,⟨⟨(R u21 Z1051 21),(R Z5839 u56 56),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u99 Z2207 99),(R (R Z7048 u10 10) u74 74),(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3193,(R Z4350 u86 86)⟩⟩,⟨⟨⟨Z193,Z4722,Z193,Z193⟩,⟨(R u91 Z1390 91),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2431,Z7314,Z2431,Z2431⟩,Z3390⟩,⟨⟨Z647,(R Z5058 u86 86),Z647,Z647⟩,⟨(R u27 Z1554 27),(R Z6740 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2732 101),Z3752⟩,⟨⟨(R u65 Z866 65),(R Z5457 u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z6915 u10 10) u74 74),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u57 Z2952 57),Z4134⟩,⟨⟨Z1148,Z5954,Z1148,Z1148⟩,⟨(R u108 Z2265 108),Z7122,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3209,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4470,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1180 88),(R (R Z5962 u10 10) u74 74),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2270 108),Z7134,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3245⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4745 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1396 27),(R (R Z6216 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2437,Z7356,Z2437,Z2437⟩,Z3446⟩,⟨⟨Z668,Z5072,Z668,Z668⟩,⟨(R u27 Z1571 27),Z6747,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2753,Z3763⟩,⟨⟨Z898,(R Z5488 u86 86),Z898,Z898⟩,⟨(R u37 Z1972 37),(R Z6924 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2975 121),Z4154⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1246 88),(R (R Z6036 u10 10) u74 74),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u101 Z2311 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3274⟩,⟨⟨Z336,(R (R Z4774 u8 8) u36 36),Z336,Z336⟩,⟨Z1476,Z6276,Z1476,Z1476⟩,⟨(R u121 Z2516 121),(R Z7523 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3525⟩,⟨⟨Z707,(R Z5134 u56 56),Z707,Z707⟩,⟨(R u88 Z1634 88),Z6777,(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2806,Z3854⟩,⟨⟨(R Z935 u86 86),(R Z5604 u56 56),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u121 Z2096 121),Z6990,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052,Z4218⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4606 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6094,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,(R (R Z7245 u10 10) u74 74),Z2365,Z2365⟩,Z3314⟩,⟨⟨(R Z455 u74 74),(R Z4831 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1508,Z6566,Z1508,Z1508⟩,⟨Z2584,Z7560,Z2584,Z2584⟩,Z3637⟩,⟨⟨Z763,(R Z5221 u86 86),Z763,Z763⟩,⟨(R (R Z1760 u97 97) u102 102),Z6869,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,Z2850,(R (R Z3991 u8 8) u86 86)⟩,⟨⟨(R u52 Z1005 52),(R Z5768 u36 36),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z2155 108),Z7028,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3158,Z4286⟩⟩,⟨⟨⟨Z149,Z4670,Z149,Z149⟩,⟨(R u91 Z1378 91),(R (R Z6172 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2408,(R (R Z7281 u10 10) u74 74),Z2408,Z2408⟩,Z3372⟩,⟨⟨(R u108 Z611 108),(R Z4883 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1533,(R Z6723 u104 104),Z1533,Z1533⟩,⟨(R u52 Z2656 52),(R Z7810 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3710⟩,⟨⟨(R u16 Z784 16),(R Z5399 u56 56),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 Z1880 37),Z6898,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2936 121),Z4090⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5849 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2254 108),Z7058,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3198,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4494,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1184 88),Z5986,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z2274 108),Z7158,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3257⟩,⟨⟨(R Z295 u102 102),(R Z4756 u8 8),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u91 Z1422 91),(R (R Z6224 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2444 16),(R Z7372 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3470⟩,⟨⟨(R u16 Z673 16),(R Z5091 u86 86),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1590 91),(R (R Z6754 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2776 u38 38) u56 56),Z3813⟩,⟨⟨Z907,(R Z5493 u86 86),Z907,Z907⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6930,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 Z2979 121),(R Z4174 u56 56)⟩⟩,⟨⟨⟨Z35,(R Z4558 u36 36),Z35,Z35⟩,⟨(R u88 (R Z1250 u86 86) 88),Z6048,(R u88 (R Z1250 u86 86) 88),(R u88 (R Z1250 u86 86) 88)⟩,⟨(R u101 Z2320 101),(R (R Z7187 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3283⟩,⟨⟨Z348,(R (R Z4789 u8 8) u36 36),Z348,Z348⟩,⟨(R Z1495 u85 85),Z6357,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2532 121),Z7530,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3566⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5144 u56 56),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u88 Z1650 88),Z6801,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R Z2829 u56 56),Z3868⟩,⟨⟨(R u91 Z967 91),(R Z5649 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2109 121),Z6998,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3100 u116 116),(R Z4238 u56 56)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4626,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1330 u10 10),Z6100,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2376 u102 102),(R (R Z7251 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3321⟩,⟨⟨(R u91 Z541 91),(R Z4843 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1513,(R Z6621 u104 104),Z1513,Z1513⟩,⟨(R Z2588 u116 116),(R Z7742 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3663⟩,⟨⟨Z768,(R Z5264 u56 56),Z768,Z768⟩,⟨(R u99 Z1799 99),Z6875,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2887,(R (R Z4010 u8 8) u36 36)⟩,⟨⟨(R u88 Z1021 88),(R (R Z5775 u36 36) u56 56),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2193 u44 44),Z7035,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3173,Z4302⟩⟩,⟨⟨⟨Z183,Z4686,Z183,Z183⟩,⟨(R u91 Z1382 91),(R (R Z6189 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2416,(R (R Z7286 u10 10) u74 74),Z2416,Z2416⟩,Z3378⟩,⟨⟨Z634,(R Z4887 u8 8),Z634,Z634⟩,⟨Z1542,Z6729,Z1542,Z1542⟩,⟨Z2700,Z7834,Z2700,Z2700⟩,Z3724⟩,⟨⟨(R u16 Z793 16),(R (R Z5439 u56 56) u86 86),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6903 u10 10) u74 74),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2942 121),(R Z4106 u56 56)⟩,⟨⟨(R u21 Z1103 21),(R Z5869 u56 56),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z2258 108),Z7085,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3202,Z4410⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4510,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u88 Z1232 88),Z6010,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u37 Z2284 37),Z7164,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3262⟩,⟨⟨Z300,(R Z4761 u8 8),Z300,Z300⟩,⟨(R u91 Z1426 91),Z6237,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u16 Z2451 16),Z7385,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3489⟩,⟨⟨Z680,Z5103,Z680,Z680⟩,⟨(R u91 Z1597 91),(R (R Z6761 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2781,Z3820⟩,⟨⟨Z924,(R Z5506 u86 86),Z924,Z924⟩,⟨(R u101 Z2000 101),(R Z6951 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4190⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4574 u36 36) u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R Z6070 u104 104),Z1254,Z1254⟩,⟨Z2335,(R (R Z7209 u10 10) u74 74),Z2335,Z2335⟩,Z3294⟩,⟨⟨Z380,(R (R Z4801 u8 8) u86 86),Z380,Z380⟩,⟨Z1500,Z6377,Z1500,Z1500⟩,⟨(R u52 Z2553 52),(R Z7544 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3578⟩,⟨⟨Z724,(R Z5174 u56 56),Z724,Z724⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6833,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2833,Z3883⟩,⟨⟨(R u91 Z979 91),Z5732,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2134,(R Z7011 u104 104),Z2134,Z2134⟩,(R u121 Z3137 121),(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1348,Z6125,Z1348,Z1348⟩,⟨(R Z2381 u102 102),(R (R Z7256 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3333⟩,⟨⟨(R u91 Z555 91),(R Z4853 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1518,Z6678,Z1518,Z1518⟩,⟨(R Z2593 u116 116),Z7758,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3689⟩,⟨⟨(R Z773 u80 80),Z5312,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R (R Z6884 u10 10) u74 74),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R (R Z2906 u104 104) u116 116),(R Z4042 u8 8)⟩,⟨⟨(R Z1039 u116 116),(R (R Z5785 u36 36) u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R (R Z7043 u10 10) u74 74),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,Z3187,(R Z4326 u86 86)⟩⟩,⟨⟨⟨Z190,(R Z4710 u56 56),Z190,Z190⟩,⟨(R u91 Z1387 91),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,Z7309,Z2427,Z2427⟩,Z3385⟩,⟨⟨(R Z643 u5 5),(R (R Z4900 u8 8) u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1550 u86 86),Z6734,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7841,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3746⟩,⟨⟨Z830,(R (R Z5450 u56 56) u86 86),Z830,Z830⟩,⟨(R u101 Z1901 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2947 57),Z4122⟩,⟨⟨Z1113,Z5890,Z1113,Z1113⟩,⟨(R u108 Z2262 108),Z7093,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3206,Z4438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4526,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1236 88),Z6029,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u37 Z2291 37),(R (R Z7174 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4766 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1430 91),(R Z6261 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2467 108),(R Z7514 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3517⟩,⟨⟨(R u16 Z687 16),(R Z5123 u56 56),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u16 Z1616 16),(R Z6771 u104 104),(R u16 Z1616 16),(R u16 Z1616 16)⟩,(R (R Z2802 u86 86) u102 102),Z3833⟩,⟨⟨(R Z931 u86 86),(R Z5583 u56 56),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6957,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3029 91) 121),Z4206⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4590,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6089,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2351 u38 38),(R (R Z7238 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3308⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z4809 u8 8) u56 56) u86 86),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1504,Z6509,Z1504,Z1504⟩,⟨Z2560,Z7555,Z2560,Z2560⟩,Z3620⟩,⟨⟨(R u16 Z733 16),(R Z5188 u56 56),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6846,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2840,(R Z3982 u8 8)⟩,⟨⟨Z989,Z5737,Z989,Z989⟩,⟨(R u108 Z2144 108),Z7022,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3144 121),Z4270⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4658 u56 56),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1356 u74 74),Z6150,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2404,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2404,Z2404⟩,Z3352⟩,⟨⟨(R u16 Z570 16),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1527,Z6715,Z1527,Z1527⟩,⟨(R u99 Z2639 99),(R Z7805 u104 104),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3694⟩,⟨⟨(R u16 Z778 16),(R Z5376 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u99 Z1848 99),Z6891,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2932 121),Z4070⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5840,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z2250 108),(R (R Z7050 u10 10) u74 74),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3194,(R (R Z4354 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4726,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1391 91),(R (R Z6209 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2432,Z7315,Z2432,Z2432⟩,Z3432⟩,⟨⟨Z648,Z5060,Z648,Z648⟩,⟨(R u27 Z1564 27),Z6742,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2734 101),Z3754⟩,⟨⟨(R Z878 u85 85),(R (R Z5460 u56 56) u86 86),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1958,(R (R Z6916 u10 10) u74 74),Z1958,Z1958⟩,(R u57 Z2953 57),Z4138⟩,⟨⟨(R u21 Z1160 21),Z5956,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2266 108),Z7126,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3210,(R Z4454 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4474 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1181 88),(R (R Z5963 u10 10) u74 74),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2271 108),Z7135,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3246⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4751 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1397 27),(R (R Z6221 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2438,Z7357,Z2438,Z2438⟩,Z3447⟩,⟨⟨Z669,(R Z5084 u56 56),Z669,Z669⟩,⟨(R u91 Z1580 91),(R (R Z6748 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2762,Z3799⟩,⟨⟨Z901,(R (R Z5490 u56 56) u86 86),Z901,Z901⟩,⟨(R u37 Z1973 37),Z6926,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2976 121),Z4162⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1247 88),Z6045,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u101 Z2313 101),(R (R Z7183 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3276⟩,⟨⟨Z343,(R (R Z4784 u8 8) u86 86),Z343,Z343⟩,⟨Z1477,Z6282,Z1477,Z1477⟩,⟨(R u121 Z2519 121),Z7525,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3539⟩,⟨⟨Z717,Z5136,Z717,Z717⟩,⟨(R u88 Z1641 88),Z6778,(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2821,Z3858⟩,⟨⟨(R u27 Z941 27),Z5606,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2100 121),(R Z6993 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3075 u44 44),Z4222⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4614,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1307,Z6095,Z1307,Z1307⟩,⟨Z2367,(R (R Z7246 u10 10) u74 74),Z2367,Z2367⟩,Z3315⟩,⟨⟨Z512,(R (R Z4834 u8 8) u56 56),Z512,Z512⟩,⟨Z1509,(R Z6605 u104 104),Z1509,Z1509⟩,⟨Z2585,Z7564,Z2585,Z2585⟩,Z3639⟩,⟨⟨Z764,Z5235,Z764,Z764⟩,⟨(R (R Z1761 u97 97) u102 102),Z6871,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2853,(R Z3994 u8 8)⟩,⟨⟨(R u52 Z1009 52),(R (R Z5770 u36 36) u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u108 Z2157 108),Z7029,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3161,Z4290⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4671,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1379 91),(R (R Z6178 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2411,(R (R Z7282 u10 10) u74 74),Z2411,Z2411⟩,Z3373⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4884 u8 8),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1536,Z6725,Z1536,Z1536⟩,⟨(R u52 Z2662 52),(R Z7815 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3716⟩,⟨⟨(R u16 Z787 16),Z5402,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 Z1882 37),Z6899,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2938 121),Z4094⟩,⟨⟨(R u21 Z1100 21),Z5850,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 Z2255 108),(R Z7060 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3199,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4498 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1193,Z6005,Z1193,Z1193⟩,⟨(R u108 Z2275 108),Z7160,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3258⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4758 u8 8) u36 36),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u91 Z1423 91),(R (R Z6225 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2445 16),(R Z7374 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3472⟩,⟨⟨(R u16 Z674 16),(R Z5095 u86 86),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1591 91),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2777 u38 38) u56 56),Z3814⟩,⟨⟨Z908,(R (R Z5503 u56 56) u86 86),Z908,Z908⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6931,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 Z2980 121),Z4178⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4562 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R Z1251 u86 86) 88),Z6057,(R u88 (R Z1251 u86 86) 88),(R u88 (R Z1251 u86 86) 88)⟩,⟨(R u101 Z2322 101),(R (R Z7204 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3285 u56 56)⟩,⟨⟨Z349,(R Z4792 u8 8),Z349,Z349⟩,⟨Z1496,Z6364,Z1496,Z1496⟩,⟨(R Z2537 u97 97),(R Z7540 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3572⟩,⟨⟨(R Z721 u80 80),Z5147,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),Z6803,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2830 u56 56),Z3875⟩,⟨⟨(R u91 Z971 91),Z5661,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2112 u97 97),Z6999,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z3112 57),Z4242⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4630,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1331 u10 10),(R (R Z6101 u10 10) u74 74),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2377 u102 102),(R (R Z7252 u10 10) u74 74),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3322⟩,⟨⟨(R u91 Z544 91),(R (R Z4845 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1514,Z6653,Z1514,Z1514⟩,⟨(R Z2589 u116 116),(R Z7743 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3666⟩,⟨⟨Z770,(R Z5294 u56 56),Z770,Z770⟩,⟨(R u99 Z1801 99),Z6876,(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u88 Z2889 88),(R Z4022 u8 8)⟩,⟨⟨(R u88 Z1026 88),(R Z5776 u36 36),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R Z7037 u10 10) u74 74),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3174,Z4306⟩⟩,⟨⟨⟨Z184,Z4690,Z184,Z184⟩,⟨(R u91 Z1383 91),(R (R Z6190 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,(R (R Z7290 u10 10) u74 74),Z2418,Z2418⟩,Z3380⟩,⟨⟨(R Z639 u5 5),(R Z4888 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1545,Z6730,Z1545,Z1545⟩,⟨(R u37 Z2703 37),Z7835,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3742⟩,⟨⟨(R u16 Z796 16),(R Z5441 u86 86),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1895 101),(R (R Z6906 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2943 121),Z4110⟩,⟨⟨(R u21 Z1104 21),(R Z5870 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z2259 108),(R Z7087 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3203,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4514 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1233 88),Z6018,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u37 Z2285 37),Z7165,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3263⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4762 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),Z6238,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2455 16),Z7389,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3491⟩,⟨⟨Z681,Z5115,Z681,Z681⟩,⟨(R u91 Z1598 91),(R (R Z6762 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2784,Z3823⟩,⟨⟨Z925,(R Z5507 u86 86),Z925,Z925⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6953,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4578 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6072 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2336,(R (R Z7210 u10 10) u74 74),Z2336,Z2336⟩,Z3297⟩,⟨⟨(R u88 Z382 88),(R (R Z4802 u8 8) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1501,Z6380,Z1501,Z1501⟩,⟨(R u52 Z2554 52),(R Z7545 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3579⟩,⟨⟨(R u16 Z726 16),Z5176,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1712,Z6837,Z1712,Z1712⟩,Z2834,Z3891⟩,⟨⟨(R u91 Z980 91),(R Z5734 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2138 u44 44),(R Z7013 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z3138 121),Z4258⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4646,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1351,(R Z6137 u104 104),Z1351,Z1351⟩,⟨Z2382,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2382,Z2382⟩,Z3337⟩,⟨⟨(R u91 Z557 91),(R (R Z4861 u8 8) u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1520,Z6681,Z1520,Z1520⟩,⟨Z2594,Z7761,Z2594,Z2594⟩,Z3690⟩,⟨⟨(R Z774 u80 80),(R Z5316 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6885,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u57 Z2929 57),(R Z4046 u8 8)⟩,⟨⟨(R u21 Z1044 21),(R Z5813 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z2203 108),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3188,(R Z4342 u86 86)⟩⟩,⟨⟨⟨Z191,(R Z4714 u56 56),Z191,Z191⟩,⟨(R u91 Z1388 91),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2429,Z7310,Z2429,Z2429⟩,Z3386⟩,⟨⟨(R Z644 u5 5),(R Z5038 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1551 u86 86),Z6737,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7846,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3749⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5452 u86 86),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1902 101),(R (R Z6912 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2949 57),Z4126⟩,⟨⟨Z1114,Z5898,Z1114,Z1114⟩,⟨(R u108 Z2263 108),Z7094,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3207,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1237 88),Z6030,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u101 Z2304 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3268⟩,⟨⟨Z331,(R (R Z4769 u8 8) u86 86),Z331,Z331⟩,⟨Z1447,Z6269,Z1447,Z1447⟩,⟨(R u108 Z2473 108),Z7516,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3519⟩,⟨⟨Z691,Z5125,Z691,Z691⟩,⟨(R u16 Z1618 16),Z6773,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R (R Z2803 u86 86) u102 102),Z3835⟩,⟨⟨(R Z932 u86 86),Z5587,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6958,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 (R u91 Z3038 91) 121),Z4207⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6090,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2353 u38 38),(R (R (R Z7240 u10 10) u74 74) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3311⟩,⟨⟨Z406,(R Z4826 u8 8),Z406,Z406⟩,⟨Z1505,Z6516,Z1505,Z1505⟩,⟨Z2573,Z7556,Z2573,Z2573⟩,Z3632⟩,⟨⟨Z739,(R Z5189 u56 56),Z739,Z739⟩,⟨(R Z1737 u38 38),(R Z6857 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2841,(R Z3983 u8 8)⟩,⟨⟨Z992,(R Z5747 u56 56),Z992,Z992⟩,⟨(R u108 Z2145 108),Z7024,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3149 121),(R Z4274 u36 36)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4659 u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1357 u74 74),Z6162,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2405,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2405,Z2405⟩,Z3353⟩,⟨⟨(R u16 Z582 16),(R (R Z4865 u8 8) u36 36),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1529,Z6717,Z1529,Z1529⟩,⟨(R Z2642 u116 116),(R Z7806 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3696⟩,⟨⟨(R u16 Z780 16),(R Z5377 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6893 u104 104),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u121 Z2933 121),Z4078⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5842,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z2251 108),(R (R Z7051 u10 10) u74 74),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3195,(R Z4358 u86 86)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4730,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1392 91),(R (R Z6210 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2433,Z7343,Z2433,Z2433⟩,Z3433⟩,⟨⟨Z660,Z5061,Z660,Z660⟩,⟨(R u27 Z1565 27),Z6743,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2738 101),Z3755⟩,⟨⟨Z883,(R Z5461 u86 86),Z883,Z883⟩,⟨(R u37 Z1960 37),Z6918,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2956 57),Z4142⟩,⟨⟨(R u21 Z1164 21),Z5958,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2267 108),(R Z7129 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3211,Z4458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26755 ok26755)
