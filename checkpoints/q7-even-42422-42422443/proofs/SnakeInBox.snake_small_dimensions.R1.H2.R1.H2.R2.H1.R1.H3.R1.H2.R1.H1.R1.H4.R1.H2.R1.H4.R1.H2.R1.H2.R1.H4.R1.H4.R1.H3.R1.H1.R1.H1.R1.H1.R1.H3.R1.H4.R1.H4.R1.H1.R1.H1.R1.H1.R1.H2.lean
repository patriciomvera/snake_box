import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s25987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116979578335592478) (lf 57349) (lf 57349)) (node (lf 1342130966965354530) (lf 9150611973642008690728) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1549304248956256280) (lf 107761669537806) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 68726792364093)) (node (node (lf 1253513) (lf 107214866874426) (lf 1253513) (lf 1253513)) (node (lf 2023591) (lf 1144050653250650224) (lf 2023591) (lf 2023591)) (node (lf 15772475619) (lf 1071960072789655584) (lf 15772475619) (lf 15772475619)) (lf 141304358969537)) (node (node (lf 101165338640520) (lf 136352529055856) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472877) (lf 1062957276212330564) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835899561) (lf 130856782774366) (lf 136904835899561) (lf 136904835899561)) (lf 3375425)) (node (node (lf 53330676293657) (lf 9297933718055750565916) (lf 53330676293657) (lf 53330676293657)) (node (lf 1908933) (lf 8559982881516640485388) (lf 1908933) (lf 1908933)) (lf 2056439) (lf 3473785))) (node (node (node (lf 1597575) (lf 107213658914856) (lf 1597575) (lf 1597575)) (node (lf 103365704188044) (lf 1116987273641721900) (lf 103365704188044) (lf 103365704188044)) (node (lf 16846119067) (lf 846761396367786010) (lf 16846119067) (lf 16846119067)) (lf 141304224522429)) (node (node (lf 1216014783430770703) (lf 1135012668542779456) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622825) (lf 882803942651101196) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681093) (lf 120957285662756) (lf 130307497681093) (lf 130307497681093)) (lf 3293449)) (node (node (lf 33537051025421) (lf 711652310450946072) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575599) (lf 8117197971152999383048) (lf 12953575599) (lf 12953575599)) (node (lf 1126030764565946594) (lf 8707755023276515573828) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 1026906484464451612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7449731143) (lf 108861046964236) (lf 7449731143) (lf 7449731143)) (lf 8389566549) (lf 878300893584719896))) (node (node (node (lf 13221568645) (lf 1135014320024813612) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 963875879816708160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510666338460) (lf 7305793443383040573466) (lf 121510666338460) (lf 121510666338460)) (lf 141304358887615)) (node (node (lf 14295441555) (lf 1035945575126450262) (lf 14295441555) (lf 14295441555)) (node (lf 35738222026781) (lf 16577232932) (lf 35738222026781) (lf 35738222026781)) (node (lf 9003074085041038983332) (lf 8707755005684329529380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277083)) (node (node (lf 121508719730829) (lf 864774697781821464) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 990866690986475528) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307833233580) (lf 8707863122861712195676) (lf 130307833233580) (lf 130307833233580)) (lf 3162463)) (node (node (lf 6912598055) (lf 810734800788160542) (lf 6912598055) (lf 6912598055)) (node (lf 5704933445) (lf 8191246158425383026700) (lf 5704933445) (lf 5704933445)) (lf 974951) (lf 1134990678310223896))) (node (node (node (lf 13355786375) (lf 107214464090164) (lf 13355786375) (lf 13355786375)) (node (lf 134702859460773) (lf 1035953265466703968) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610177982622) (lf 882795691481792544) (lf 122610177982622) (lf 122610177982622)) (lf 70927023808577)) (node (node (lf 954862087519273092) (lf 139647305891936) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 68723570810909) (lf 14899634270) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500755045) (lf 129755526299716) (lf 66527500755045) (lf 66527500755045)) (lf 3162411)) (node (node (lf 122608365592719) (lf 6346391615862070296604) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940565910645915652) (lf 8560172030501967134728) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139654017663150) (lf 3342701)) (node (node (lf 10920940888539839889416) (lf 8412580081105698816040) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1108007568553951382) (lf 8117261024846317568014) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389615675) (lf 1144021518205829148)))) (node (node (node (node (lf 286727) (lf 1144021518340046878) (lf 286727) (lf 286727)) (node (lf 7315234853) (lf 6862999537914772619308) (lf 7315234853) (lf 7315234853)) (node (lf 6241869851) (lf 127552879132686) (lf 6241869851) (lf 6241869851)) (lf 114852675792886373586534460)) (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 8120639541) (lf 806229004821676040) (lf 8120639541) (lf 8120639541)) (node (lf 1876069) (lf 1062957271447273504) (lf 1876069) (lf 1876069)) (lf 141304291885248)) (node (node (lf 10404368998033204142098) (lf 1135043454868357240) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905971869) (lf 1112518863621029958) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925227) (lf 140753058660456) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 10625756967207516209176) (lf 810733701276532764) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 127556637982856) (lf 891789696731185164) (lf 127556637982856) (lf 127556637982856)) (lf 2056419) (lf 3391869))) (node (node (node (lf 1335443) (lf 878300894926897196) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 1116987273641852972) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53332555767837) (lf 8707601877799440515098) (lf 53332555767837) (lf 53332555767837)) (lf 139104127525053)) (node (node (lf 11745353871) (lf 963886881576763476) (lf 11745353871) (lf 11745353871)) (node (lf 8254890043) (lf 1112516660705427468) (lf 8254890043) (lf 8254890043)) (node (lf 130307766132933) (lf 130852890460196) (lf 130307766132933) (lf 130307766132933)) (lf 3244301)) (node (node (lf 51129505521677) (lf 7084306412609045069848) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325087) (lf 639585916024897544) (lf 12819325087) (lf 12819325087)) (node (lf 62129722662957) (lf 8707854102468317904964) (lf 62129722662957) (lf 62129722662957)) (lf 3260747)) (node (node (lf 99517413531813) (lf 1144000075715706908) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449731087) (lf 129751768203276) (lf 7449731087) (lf 7449731087)) (lf 16980582645) (lf 954870333587488792))) (node (node (node (lf 1351813) (lf 878307492130979886) (lf 1351813) (lf 1351813)) (node (lf 1482931) (lf 1144019866924875840) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 8781532969282489057306) (lf 1826911) (lf 1826911)) (lf 140203773386943)) (node (node (lf 10537345157) (lf 1135024763170685014) (lf 10537345157) (lf 10537345157)) (node (lf 68723570860085) (lf 12617932860) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777123) (lf 8781650068370359042084) (lf 131407277777123) (lf 131407277777123)) (lf 3178785)) (node (node (lf 52229017165851) (lf 963853889584152600) (lf 52229017165851) (lf 52229017165851)) (node (lf 1597507) (lf 8781388844198808289288) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 3318163)) (node (node (lf 15503532199) (lf 1134993975838244894) (lf 15503532199) (lf 15503532199)) (node (lf 121510330785989) (lf 8191345237617185357836) (lf 121510330785989) (lf 121510330785989)) (lf 2023639) (lf 878297595318222876))) (node (node (node (lf 13356032135) (lf 107214464221236) (lf 13356032135) (lf 13356032135)) (node (lf 1515699) (lf 1117019159478976608) (lf 1515699) (lf 1515699)) (node (lf 6510338141) (lf 1071946878649925664) (lf 6510338141) (lf 6510338141)) (lf 70926889590897)) (node (node (lf 10671562903) (lf 125357412712548) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187757) (lf 15839158380) (lf 106115557187757) (lf 106115557187757)) (node (lf 66527500754985) (lf 122059079008326) (lf 66527500754985) (lf 66527500754985)) (lf 3326251)) (node (node (lf 999903581552459918) (lf 7895918118056491204636) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 8191345235418162102280) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 70926084202601) (lf 3441009)) (node (node (lf 101716168319113) (lf 9150539916047970631720) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510272597) (lf 9529720846) (lf 6510272597) (lf 6510272597)) (lf 16980598971) (lf 878297595452440606)))) (node (node (node (node (lf 9518817198302440767492) (lf 878304193193394216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 33538124849165) (lf 7822257251347178405932) (lf 33538124849165) (lf 33538124849165)) (node (lf 14967087323) (lf 7231970431693979353102) (lf 14967087323) (lf 14967087323)) (lf 139105067180253)) (node (node (lf 147337511141389) (lf 107215269396544) (lf 147337511141389) (lf 147337511141389)) (node (lf 12953526453) (lf 16577003528) (lf 12953526453) (lf 12953526453)) (node (lf 59930430971941) (lf 1044956066809085984) (lf 59930430971941) (lf 59930430971941)) (lf 3252619)) (node (node (lf 6862900449933387776138) (lf 1144052856904466556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808193998979228) (lf 1071977669606621276) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8255299691) (lf 8117450201319434911804) (lf 8255299691) (lf 8255299691)) (lf 3260741)) (node (node (lf 15235063971) (lf 837755300114546716) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188972610) (lf 1062926485121400844) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1859763) (lf 3383707))) (node (node (node (lf 872488965) (lf 94567328907308) (lf 872488965) (lf 872488965)) (node (lf 7449468943) (lf 837768494254080052) (lf 7449468943) (lf 7449468943)) (node (lf 12839366271999406669852) (lf 120956614574106) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513899808129212)) (node (node (lf 1155209) (lf 116561319690324) (lf 1155209) (lf 1155209)) (node (lf 855787295844221082) (lf 9529876494) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134706081079461) (lf 8117414159328276348964) (lf 134706081079461) (lf 134706081079461)) (lf 3162383)) (node (node (lf 12684861595) (lf 8412471985918548705304) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 8781289765007005958152) (lf 17114325151) (lf 17114325151)) (node (lf 13429734148749317144620) (lf 8781713136357328388164) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227993)) (node (node (lf 125906229436549) (lf 6346436652957855711262) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698586323) (lf 8117414146134136815628) (lf 14698586323) (lf 14698586323)) (lf 16980549861) (lf 107212585041944))) (node (node (node (lf 1006706695) (lf 1035935128356700206) (lf 1006706695) (lf 1006706695)) (node (lf 1482805) (lf 9298276011418640646208) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 9445624763136495632410) (lf 69825364418591) (lf 69825364418591)) (lf 9408965512754617893054)) (node (node (lf 14295441541) (lf 125357412614240) (lf 14295441541) (lf 14295441541)) (node (lf 35738221977645) (lf 13154312260) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407143297191) (lf 122058407919676) (lf 131407143297191) (lf 131407143297191)) (lf 3178789)) (node (node (lf 52228882915343) (lf 1116976278525444120) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 120955406614536) (lf 1630403) (lf 1630403)) (lf 62129856700463) (lf 3539301)) (node (node (lf 8486285992611741450374) (lf 774711502401011752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832804037) (lf 8560289126291302236172) (lf 14832804037) (lf 14832804037)) (lf 141303956283625) (lf 85771235885084))) (node (node (node (lf 1188963496369373188) (lf 878307492936286266) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2023609) (lf 1135043453861691488) (lf 2023609) (lf 2023609)) (node (lf 8657838173) (lf 14764703776) (lf 8657838173) (lf 8657838173)) (lf 70926889525313)) (node (node (lf 10671546503) (lf 1135032463510175844) (lf 10671546503) (lf 10671546503)) (node (lf 103916399665309) (lf 17181892736) (lf 103916399665309) (lf 103916399665309)) (node (lf 66528037642281) (lf 140750776959046) (lf 66528037642281) (lf 66528037642281)) (lf 3424565)) (node (node (lf 35736342749213) (lf 8412471988117571960860) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736546106338197510) (lf 9445804897225986129928) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1657395039200706664) (lf 3391859)) (node (node (lf 1044936279962468516) (lf 963862686750916648) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510272537) (lf 1044913185855111182) (lf 6510272537) (lf 6510272537)) (lf 16846250171) (lf 954849991749959710)))) (node (node (node (node (lf 1335429) (lf 92368305651752) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 9297996777246626889772) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070931) (lf 8191237152325639897102) (lf 14967070931) (lf 14967070931)) (lf 141304224719069)) (node (node (lf 774704907278172292) (lf 105562445316160) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953526441) (lf 9395658764) (lf 12953526441) (lf 12953526441)) (node (lf 107598678076773038304280644) (lf 1071984262045827104) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178761)) (node (node (lf 1286173) (lf 702645111196188696) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 1153057309863182440) (lf 8523358271) (lf 8523358271)) (node (lf 15906726115) (lf 8191345264005464424508) (lf 15906726115) (lf 15906726115)) (lf 3211591)) (node (node (lf 55528357437477) (lf 9150449837458353291292) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794187) (lf 8707601870102859120652) (lf 1794187) (lf 1794187)) (lf 8389599349) (lf 756688309610414104))) (node (node (node (lf 4630618117) (lf 1035935128222482476) (lf 4630618117) (lf 4630618117)) (node (lf 104465350049934) (lf 864793389479493690) (lf 104465350049934) (lf 104465350049934)) (node (lf 139103053766869) (lf 130852219371546) (lf 139103053766869) (lf 139103053766869)) (lf 115457138711704186634747966)) (node (node (lf 1269907) (lf 1144030866671910996) (lf 1269907) (lf 1269907)) (node (lf 1126004372998078618) (lf 12013748250) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074085041039229092) (lf 8191237164420267802660) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326223)) (node (node (lf 121508719730843) (lf 6862963498122637312024) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 7305604282303086018568) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 130307900350637) (lf 8781641079862801956934) (lf 130307900350637) (lf 130307900350637)) (lf 3244381)) (node (node (lf 8412526037914533249156) (lf 8412471989217083588638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698569875) (lf 8560172032700990390284) (lf 14698569875) (lf 14698569875)) (lf 16443547829) (lf 83572212760600))) (node (node (node (lf 4764852231) (lf 1144021519413788718) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447589) (lf 9150548947436481200212) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612375) (lf 8781650062872800903194) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841377)) (node (node (lf 954848893111255172) (lf 136348770959456) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 68723839311917) (lf 13288529990) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266164902) (lf 108864805060676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375401)) (node (node (lf 105014032031887) (lf 9150611964845915668504) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042021381) (lf 130851011411976) (lf 55531042021381) (lf 55531042021381)) (lf 140203773485231) (lf 3178861)) (node (node (lf 31338833158153) (lf 8412526037910170271784) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761367) (lf 9445804899425009385484) (lf 1761367) (lf 1761367)) (lf 1153058410315284664) (lf 1035935127148740636))) (node (node (node (lf 1188972293469052932) (lf 107214866743354) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564839) (lf 9150621013826612281444) (lf 1564839) (lf 1564839)) (node (lf 6913040483) (lf 15972810784) (lf 6913040483) (lf 6913040483)) (lf 70926620958785)) (node (node (lf 2214797321) (lf 1117019164512288870) (lf 2214797321) (lf 2214797321)) (node (lf 106115557138605) (lf 1112497972765573188) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108608659625) (lf 130856648556636) (lf 128108608659625) (lf 128108608659625)) (lf 3424567)) (node (node (lf 53330676293663) (lf 6862963500321660567580) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630405) (lf 6936669403027247153164) (lf 1630405) (lf 1630405)) (lf 2056437) (lf 3252619)) (node (node (lf 3959808045) (lf 92366493712424) (lf 3959808045) (lf 3959808045)) (node (lf 8120868889) (lf 7231862345302922264590) (lf 8120868889) (lf 8120868889)) (lf 70926889492573) (lf 107212987695134))))) (node (node (node (node (node (lf 155653) (lf 1134993976845107230) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1035920280788975656) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 108861181181966) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419804)) (node (node (lf 1384585) (lf 1116999922454822970) (lf 1384585) (lf 1384585)) (node (lf 2023575) (lf 1144052852273938544) (lf 2023575) (lf 2023575)) (node (lf 15504007331) (lf 891820483057057824) (lf 15504007331) (lf 15504007331)) (lf 141304224751809)) (node (node (lf 32437673631771) (lf 138547794247792) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472861) (lf 1112518863486812228) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241449) (lf 140752387571806) (lf 15638241449) (lf 15638241449)) (lf 3408193)) (node (node (lf 10625756950164884652056) (lf 6862972507520915324956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613961) (lf 8781343810401557757964) (lf 1613961) (lf 1613961)) (lf 2023651) (lf 3539321))) (node (node (node (lf 1204363) (lf 1116999921246863400) (lf 1204363) (lf 1204363)) (node (lf 129754989961380) (lf 1135001672419639340) (lf 129754989961380) (lf 129754989961380)) (node (lf 9224371956933029675162) (lf 990876586591125530) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664527069)) (node (node (lf 9961593105864873598982) (lf 1135014321366990912) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622809) (lf 1112496869495832588) (lf 16711622809) (lf 16711622809)) (node (lf 130307497681061) (lf 122056797306916) (lf 130307497681061) (lf 130307497681061)) (lf 3326217)) (node (node (lf 51129237069837) (lf 9150296712871999160344) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575583) (lf 8190984947447971807240) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 8781541999571487998020) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 99517145063587) (lf 9150611967044938924060) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302181903) (lf 120955675049996) (lf 5302181903) (lf 5302181903)) (lf 8389566517) (lf 864774700667502616))) (node (node (node (lf 1155205) (lf 1144021519279570988) (lf 1155205) (lf 1155205)) (node (lf 1466419) (lf 105560633245760) (lf 1466419) (lf 1466419)) (node (lf 138553297944732) (lf 8191237158922709663770) (lf 138553297944732) (lf 138553297944732)) (lf 141304358756543)) (node (node (lf 12147990675) (lf 117660831318102) (lf 12147990675) (lf 12147990675)) (node (lf 68723839311931) (lf 846775147242684452) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 8191345250811324891172) (lf 1892455) (lf 1892455)) (lf 3293467)) (node (node (lf 990895282651873420) (lf 7896161310237346398232) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922748) (lf 90169080578056) (lf 140750441922748) (lf 140750441922748)) (node (lf 138554371817644) (lf 8781650099156684619868) (lf 138554371817644) (lf 138554371817644)) (lf 3211615)) (node (node (lf 11342766243) (lf 864777996316704798) (lf 11342766243) (lf 11342766243)) (node (lf 6241820741) (lf 8560181039900245147660) (lf 6241820741) (lf 6241820741)) (lf 2040055) (lf 1135014318682636312))) (node (node (node (lf 10134610055) (lf 1026919680415924276) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 125351842578528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139652943790238) (lf 990882084149297184) (lf 139652943790238) (lf 139652943790238)) (lf 70927023743073)) (node (node (lf 5838659603) (lf 139651063988320) (lf 5838659603) (lf 5838659603)) (node (lf 68723570745373) (lf 16577708126) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273498665) (lf 130855037943876) (lf 57731273498665) (lf 57731273498665)) (lf 3195179)) (node (node (lf 855771350710796430) (lf 6641539521041959993372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369674949) (lf 8781532959386884407304) (lf 15369674949) (lf 15369674949)) (lf 139654017630382) (lf 3285391)) (node (node (lf 10920940896786378424328) (lf 9150449844055423057960) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1108003719927611542) (lf 8191048001141289992206) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114833147) (lf 878294296917508126)))) (node (node (node (node (lf 548871) (lf 878296496611885096) (lf 548871) (lf 548871)) (node (lf 4094009357) (lf 7084360466799689891884) (lf 4094009357) (lf 4094009357)) (node (lf 8255168603) (lf 129751902421006) (lf 8255168603) (lf 8255168603)) (lf 141304224768237)) (node (node (lf 1155085) (lf 963875882702389312) (lf 1155085) (lf 1155085)) (node (lf 4362543145) (lf 9127223304) (lf 4362543145) (lf 4362543145)) (node (lf 59930162520133) (lf 1071964470836232224) (lf 59930162520133) (lf 59930162520133)) (lf 141304291852480)) (node (node (lf 10404369013426501156891) (lf 1135043458626453624) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905906333) (lf 1112516666074136668) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449976939) (lf 130857722298476) (lf 7449976939) (lf 7449976939)) (lf 3178821)) (node (node (lf 1335331) (lf 9297969746852769595420) (lf 1335331) (lf 1335331)) (node (lf 745551) (lf 990868890009731084) (lf 745551) (lf 745551)) (lf 2056403) (lf 3416479))) (node (node (node (lf 1597587) (lf 878304193461829676) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 1144008871808729132) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 68725987057693) (lf 103364428267546) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131228)) (node (node (lf 783713206178758790) (lf 116557561462868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105016045559963) (lf 1112518859728715788) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307766132901) (lf 140748495257636) (lf 130307766132901) (lf 130307766132901)) (lf 3260685)) (node (node (lf 51131384602653) (lf 7822176175558769311768) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325179) (lf 78074452492296) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930605) (lf 8781641078763290329156) (lf 68727060930605) (lf 68727060930605)) (lf 3293515)) (node (node (lf 125905692598437) (lf 9298275991627431346204) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839167571) (lf 130851279847436) (lf 5839167571) (lf 5839167571)) (lf 16712114405) (lf 963853892469833752))) (node (node (node (lf 1613957) (lf 963877534318641198) (lf 1613957) (lf 1613957)) (node (lf 1532083) (lf 1116998268758130752) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 8117459189826991996954) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106334)) (node (node (lf 12147990681) (lf 1135024766928781398) (lf 12147990681) (lf 12147990681)) (node (lf 33539064438813) (lf 16577429564) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407277777095) (lf 107764756545596) (lf 131407277777095) (lf 131407277777095)) (lf 3211553)) (node (node (lf 52229017165847) (lf 9150548914451132366872) (lf 52229017165847) (lf 52229017165847)) (node (lf 565315) (lf 103363220307976) (lf 565315) (lf 565315)) (lf 69826572574823) (lf 3342687)) (node (node (lf 15503515811) (lf 774711501327269928) (lf 15503515811) (lf 15503515811)) (node (lf 14832804051) (lf 8560280119092047478796) (lf 14832804051) (lf 14832804051)) (lf 2039929) (lf 878304192388087836))) (node (node (node (lf 7305658333200028598407) (lf 1116999922052169780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564857) (lf 136347495825504) (lf 1564857) (lf 1564857)) (node (lf 53332690051105) (lf 12616957984) (lf 53332690051105) (lf 53332690051105)) (lf 70926889590881)) (node (node (lf 10268893319) (lf 1117018061242564708) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187741) (lf 16577822828) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642341) (lf 127556637229126) (lf 66528037642341) (lf 66528037642341)) (lf 3440943)) (node (node (lf 999903581552427150) (lf 711654509474201628) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630279) (lf 8781641045777941495816) (lf 1630279) (lf 1630279)) (lf 70926084186217) (lf 3457393)) (node (node (lf 128105521160357) (lf 963862685677174824) (lf 128105521160357) (lf 128105521160357)) (node (lf 8120885333) (lf 846754799298019342) (lf 8120885333) (lf 8120885333)) (lf 17114816747) (lf 837756401438113822)))) (node (node (node (node (lf 1106053) (lf 878307491728326696) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 837764095133827116) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832853203) (lf 8117414147233648443406) (lf 14832853203) (lf 14832853203)) (lf 139105067180221)) (node (node (lf 1206988891270258692) (lf 1026926277485690944) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12416622761) (lf 891811141637423112) (lf 12416622761) (lf 12416622761)) (node (lf 57731139018789) (lf 1071977664975962144) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 5829873772398985314328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 1112519964609069148) (lf 4362592315) (lf 4362592315)) (node (lf 909419) (lf 8560172059089269456956) (lf 909419) (lf 909419)) (lf 3293509)) (node (node (lf 1017911383462019235) (lf 9297996768450533867548) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794243) (lf 90169349013516) (lf 1794243) (lf 1794243)) (lf 1728691) (lf 3473791))) (node (node (node (lf 2483101701) (lf 107213927219244) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 9297996781644673400884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839492374438441861148) (lf 122056126218266) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9335178535360133824700)) (node (node (lf 9530605704) (lf 1117009265149542484) (lf 9530605704) (lf 9530605704)) (node (lf 1126004373065261234) (lf 12013649934) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 130307497435301) (lf 8781496945983028166692) (lf 130307497435301) (lf 130307497435301)) (lf 3211535)) (node (node (lf 14832345243) (lf 8486258962213521129496) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 693629111553441800) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314407980) (lf 9445804930211334963268) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277145)) (node (node (lf 6641602578041397330052) (lf 6420223629252828135454) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916691) (lf 8781496932788888633356) (lf 14295916691) (lf 14295916691)) (lf 16980549845) (lf 1026904287253135384))) (node (node (node (lf 1543577607) (lf 107214061568046) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593337380) (lf 9372062987713613070400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105785658228184424664186958) (lf 8191345245313766752282) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2105473)) (node (node (lf 14295670937) (lf 126456924258400) (lf 14295670937) (lf 14295670937)) (node (lf 35738221977629) (lf 16577495108) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266394310) (lf 127555966140476) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195173)) (node (node (lf 52231030431771) (lf 1134990677303361560) (lf 52231030431771) (lf 52231030431771)) (node (lf 1728707) (lf 122054918258696) (lf 1728707) (lf 1728707)) (lf 69826438291503) (lf 3359079)) (node (node (lf 1384489) (lf 9150359772062875484200) (lf 1384489) (lf 1384489)) (node (lf 16443482325) (lf 8707863078881247084556) (lf 16443482325) (lf 16443482325)) (lf 141303956185273) (lf 107212853477404))) (node (node (node (lf 1188972292462395396) (lf 954870335869190202) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564851) (lf 1144050653250650208) (lf 1564851) (lf 1564851)) (node (lf 6510321697) (lf 14898937888) (lf 6510321697) (lf 6510321697)) (lf 70926889394241)) (node (node (lf 14429708439) (lf 1144039659006836836) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021045) (lf 882808893070671932) (lf 139100906021045) (lf 139100906021045)) (node (lf 13282160193960349040680) (lf 122060555403356) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522869)) (node (node (lf 53328528793629) (lf 756690506821730332) (lf 53328528793629) (lf 53328528793629)) (node (lf 15503909063) (lf 78074720927756) (lf 15503909063) (lf 15503909063)) (lf 958563) (lf 3424627)) (node (node (lf 1044928033423917192) (lf 9150548923247225389096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8120885273) (lf 1071934784021987342) (lf 8120885273) (lf 8120885273)) (lf 16846119099) (lf 963857191004717086)))) (node (node (node (node (lf 1597573) (lf 107213658783784) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 864785692898099244) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846151899) (lf 8191345238716696985614) (lf 16846151899) (lf 16846151899)) (lf 141304224719037)) (node (node (lf 1171471) (lf 107215269527616) (lf 1171471) (lf 1171471)) (node (lf 12953526425) (lf 12013633548) (lf 12953526425) (lf 12953526425)) (node (lf 107598678076773038304280612) (lf 103365099356196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211529)) (node (node (lf 18143888236557) (lf 6346391613663047041048) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341807) (lf 5682227753418909384712) (lf 4228341807) (lf 4228341807)) (node (lf 16846266603) (lf 8781641074365243818044) (lf 16846266603) (lf 16846266603)) (lf 3227975)) (node (node (lf 55528894308389) (lf 1026906483659112476) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925259) (lf 8781388846397831544844) (lf 1925259) (lf 1925259)) (lf 8121131093) (lf 878296495538143256))) (node (node (node (lf 4630814725) (lf 107213927350316) (lf 4630814725) (lf 4630814725)) (node (lf 130854635823270) (lf 9298023806540972556346) (lf 130854635823270) (lf 130854635823270)) (node (lf 139103053766813) (lf 140747824168986) (lf 139103053766813) (lf 139103053766813)) (lf 141304358985967)) (node (node (lf 1728659) (lf 117657073090646) (lf 1728659) (lf 1728659)) (node (lf 1548349) (lf 1466400) (lf 1548349) (lf 1548349)) (node (lf 8707908163813707907236) (lf 8707745998485074772004) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391763)) (node (node (lf 12684861581) (lf 7084324427007554584600) (lf 12684861581) (lf 12684861581)) (node (lf 141300197728441) (lf 8117261021547782684680) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127639725) (lf 8560289158177139441734) (lf 139104127639725) (lf 139104127639725)) (lf 3277149)) (node (node (lf 8412526040113556504708) (lf 7084324430306089467934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043744303020015894674) (lf 8707745985290935238668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443416757) (lf 107212585173016))) (node (node (node (lf 9597689991) (lf 878304193998700596) (lf 9597689991) (lf 9597689991)) (node (lf 12416622757) (lf 1117009263874277460) (lf 12416622757) (lf 12416622757)) (node (lf 140202699612319) (lf 9445732849527552720922) (lf 140202699612319) (lf 140202699612319)) (lf 70927023841345)) (node (node (lf 954862087519273106) (lf 136352529055840) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 68723839311901) (lf 16577511494) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870067985174806694) (lf 120959433146436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424553)) (node (node (lf 122606218076303) (lf 1035911484695953432) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459221260487139394) (lf 140746616209416) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 140203773452463) (lf 3195245)) (node (node (lf 57727112224777) (lf 8412553059507934543912) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376054855) (lf 84671925010446) (lf 6376054855) (lf 6376054855)) (lf 1121531563521933496) (lf 107212853608476))) (node (node (node (lf 1122439) (lf 1026922978950807610) (lf 1122439) (lf 1122439)) (node (lf 1564823) (lf 1117018059967430756) (lf 1564823) (lf 1564823)) (node (lf 15504023779) (lf 17180917792) (lf 15504023779) (lf 15504023779)) (lf 70926084087873)) (node (node (lf 3825475609) (lf 1135033563021803622) (lf 3825475609) (lf 3825475609)) (node (lf 106115557138589) (lf 999906881429028932) (lf 106115557138589) (lf 106115557138589)) (node (lf 16712016103) (lf 140752253354076) (lf 16712016103) (lf 16712016103)) (lf 3522871)) (node (node (lf 35736342732825) (lf 7084324429206577840156) (lf 35736342732825) (lf 35736342732825)) (node (lf 1908935) (lf 7305604284502109274124) (lf 1908935) (lf 1908935)) (lf 2007267) (lf 3408249)) (node (node (lf 1342104577880981538) (lf 1116985074618466344) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8120967193) (lf 7305649321597894688782) (lf 8120967193) (lf 8120967193)) (lf 70926889492541) (lf 1026907585788018718))))) (node (node (node (node (node (lf 286725) (lf 1135014319085289502) (lf 286725) (lf 286725)) (node (lf 4094009381) (lf 9150620980841263448104) (lf 4094009381) (lf 4094009381)) (node (lf 6376104027) (lf 120955809267726) (lf 6376104027) (lf 6376104027)) (lf 114852675792889672658419772)) (node (node (lf 1155211) (lf 1135014320964337722) (lf 1155211) (lf 1155211)) (node (lf 9076653869361316282518) (lf 9372081032898448162936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15772442787) (lf 999906875724562464) (lf 15772442787) (lf 15772442787)) (lf 141304291885304)) (node (node (lf 50031738707987) (lf 138551552344176) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996946589) (lf 1071964475467087940) (lf 103915996946589) (lf 103915996946589)) (node (lf 16712016041) (lf 129757942218856) (lf 16712016041) (lf 16712016041)) (lf 3440961)) (node (node (lf 10625756967207516225564) (lf 6862999529118679597084) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15637979273) (lf 9395503116) (lf 15637979273) (lf 15637979273)) (lf 2023635) (lf 3187075))) (node (node (node (lf 1335435) (lf 1135014319756378152) (lf 1335435) (lf 1335435)) (node (lf 129753983254668) (lf 1144008871808598060) (lf 129753983254668) (lf 129753983254668)) (node (lf 1810525) (lf 1044919782924877850) (lf 1810525) (lf 1810525)) (lf 139104664527037)) (node (node (lf 10671480967) (lf 1144019867797536832) (lf 10671480967) (lf 10671480967)) (node (lf 1531963) (lf 1112497969007476748) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 127554355527716) (lf 125909316706469) (lf 125909316706469)) (lf 3178765)) (node (node (lf 51131384569883) (lf 6641584554839210524696) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114341567) (lf 8781280757807751200776) (lf 17114341567) (lf 17114341567)) (node (lf 59930565189677) (lf 8191345268403510935620) (lf 59930565189677) (lf 59930565189677)) (lf 3195211)) (node (node (lf 99517413499043) (lf 1116978477548830748) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449862223) (lf 122055186694156) (lf 7449862223) (lf 7449862223)) (lf 7852564565) (lf 878307490654584856))) (node (node (node (lf 11074117765) (lf 878304193596047406) (lf 11074117765) (lf 11074117765)) (node (lf 434227) (lf 1116998268757999680) (lf 434227) (lf 434227)) (node (lf 1135028616763703452) (lf 8560172040397571784730) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 140204578824415)) (node (node (lf 14295474323) (lf 1117010364661170262) (lf 14295474323) (lf 14295474323)) (node (lf 33539064504365) (lf 882803944261713956) (lf 33539064504365) (lf 33539064504365)) (node (lf 61029942616135) (lf 8707854084876131860516) (lf 61029942616135) (lf 61029942616135)) (lf 3326235)) (node (node (lf 1302559) (lf 954846690329395224) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 8117306057544056471560) (lf 140750441922744) (lf 140750441922744)) (node (lf 1135037413930598572) (lf 8781695135152958406748) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3244383)) (node (node (lf 11745435815) (lf 1026907583170740254) (lf 11745435815) (lf 11745435815)) (node (lf 7852499029) (lf 8707754992490189996044) (lf 7852499029) (lf 7852499029)) (lf 2089207) (lf 711654512359882780))) (node (node (node (lf 11208351879) (lf 1026927929504596020) (lf 11208351879) (lf 11208351879)) (node (lf 466983) (lf 1117018059967332448) (lf 466983) (lf 466983)) (node (lf 139652943757470) (lf 1044925280483049504) (lf 139652943757470) (lf 139652943757470)) (lf 70927023743041)) (node (node (lf 5838725143) (lf 1035953271707844708) (lf 5838725143) (lf 5838725143)) (node (lf 95509714830349899919622172) (lf 15570722920) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66528037642343) (lf 140750642741316) (lf 66528037642343) (lf 66528037642343)) (lf 3260715)) (node (node (lf 999886538786652302) (lf 6862900449926877265948) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14295801989) (lf 8117459179931387346952) (lf 14295801989) (lf 14295801989)) (lf 62129856946281) (lf 3309935)) (node (node (lf 92919941079177) (lf 7896161319033439420456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553853078) (lf 8559982882616152113166) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599019) (lf 774706006654812190)))) (node (node (node (node (lf 286739) (lf 878297596123529256) (lf 286739) (lf 286739)) (node (lf 7315365933) (lf 9297969755648862617644) (lf 7315365933) (lf 7315365933)) (node (lf 6376087579) (lf 130851414065166) (lf 6376087579) (lf 6376087579)) (lf 141304224768221)) (node (node (lf 147336437276676) (lf 963877535526600768) (lf 147336437276676) (lf 147336437276676)) (node (lf 8120705081) (lf 12013600776) (lf 8120705081) (lf 8120705081)) (node (lf 59930162520101) (lf 1044943972181000224) (lf 59930162520101) (lf 59930162520101)) (lf 141304157634752)) (node (node (lf 10404369013426366930962) (lf 1144050654123114616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808194401697948) (lf 1062970465587003443) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 893035) (lf 140753327095916) (lf 893035) (lf 893035)) (lf 3195205)) (node (node (lf 303139) (lf 7084387479601361141788) (lf 303139) (lf 303139)) (node (lf 876623) (lf 999876089398689804) (lf 876623) (lf 876623)) (lf 2056371) (lf 3441021))) (node (node (node (lf 1597603) (lf 878307491996762156) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 107762474844186) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513900345131196)) (node (node (lf 1171597) (lf 116561319559252) (lf 1171597) (lf 1171597)) (node (lf 138001528627387) (lf 1071955127001006092) (lf 138001528627387) (lf 138001528627387)) (node (lf 134705812644005) (lf 7231970443788607258660) (lf 134705812644005) (lf 134705812644005)) (lf 3293453)) (node (node (lf 51131384569869) (lf 7895963151853741735960) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819226783) (lf 7305550239107557474312) (lf 12819226783) (lf 12819226783)) (node (lf 68726792429613) (lf 8707863109667572662340) (lf 68726792429613) (lf 68726792429613)) (lf 3342667)) (node (node (lf 125906229469349) (lf 9372062967922403770396) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107603027) (lf 140746884644876) (lf 6107603027) (lf 6107603027)) (lf 16712114389) (lf 963877532842246168))) (node (node (node (lf 13221798021) (lf 95666840535086) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 1135012667536048192) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 8191246166121964421146) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106302)) (node (node (lf 14295474329) (lf 1144031966183538774) (lf 14295474329) (lf 14295474329)) (node (lf 68723570860077) (lf 13153894451) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777063) (lf 108864268189756) (lf 131407277777063) (lf 131407277777063)) (lf 3244321)) (node (node (lf 52229017165839) (lf 1035911484024815640) (lf 52229017165839) (lf 52229017165839)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (lf 62129856897071) (lf 3391845)) (node (node (lf 15503581351) (lf 8412490009113151242280) (lf 15503581351) (lf 15503581351)) (node (lf 14295916741) (lf 8707854071681992327180) (lf 14295916741) (lf 14295916741)) (lf 8658034793) (lf 878307490923020316))) (node (node (node (lf 1122313) (lf 1135014320561684532) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 138546787516512) (lf 1515687) (lf 1515687)) (node (lf 6510338081) (lf 13153894432) (lf 6510338081) (lf 6510338081)) (lf 70926889590849)) (node (node (lf 14429659287) (lf 1117018065000661092) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472891) (lf 15973376110) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129454227497) (lf 129755660517446) (lf 62129454227497) (lf 62129454227497)) (lf 3375413)) (node (node (lf 8191210140077751713934) (lf 9150296715071022415900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504854511682) (lf 8781650052977196253192) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13577380161132323242088) (lf 3482023)) (node (node (lf 128104447385737) (lf 8412679160297501147176) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167513) (lf 882783596853854222) (lf 5839167513) (lf 5839167513)) (lf 17114816731) (lf 864777999202385950)))) (node (node (node (node (lf 1138821) (lf 954870334661230632) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 8412553061706957799468) (lf 59926403915789) (lf 59926403915789)) (node (lf 16846135515) (lf 8560136005003482988558) (lf 16846135515) (lf 16846135515)) (lf 139105067049149)) (node (node (lf 10537246853) (lf 1026927930309902400) (lf 10537246853) (lf 10537246853)) (node (lf 12416622745) (lf 999897532694511624) (lf 12416622745) (lf 12416622745)) (node (lf 64328745918533) (lf 1044957166320730144) (lf 64328745918533) (lf 64328745918533)) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 6346382606463792283672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592303) (lf 1062971565098647603) (lf 4362592303) (lf 4362592303)) (node (lf 876643) (lf 8781532987974186729532) (lf 876643) (lf 876643)) (lf 3342661)) (node (node (lf 1351717) (lf 7896071240443822080028) (lf 1351717) (lf 1351717)) (node (lf 1925315) (lf 6936714439023520940044) (lf 1925315) (lf 1925315)) (lf 9224480056518695862450) (lf 711652313336627224))) (node (node (node (lf 4630585349) (lf 1026915282369413164) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 9298023803242437673012) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492372788973043740) (lf 127553684439066) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872510601273245884)) (node (node (lf 10109185075051814371347) (lf 1117009268907638868) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 9224227824150620029082) (lf 9530433550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705543946405) (lf 7305793448880598712356) (lf 134705543946405) (lf 134705543946405)) (lf 3244303)) (node (node (lf 103914386186381) (lf 756688307798474776) (lf 103914386186381) (lf 103914386186381)) (node (lf 70922862567457) (lf 84671522357256) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429788191944845590572) (lf 8560280150977884684358) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178845)) (node (node (lf 8412526040113757855906) (lf 6862945487022662680606) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698602707) (lf 7305793435686459179020) (lf 14698602707) (lf 14698602707)) (lf 16980549813) (lf 1026927927625547800))) (node (node (node (lf 2617319431) (lf 1116999921649516590) (lf 2617319431) (lf 2617319431)) (node (lf 11363716799950966136882) (lf 9372081002112122585152) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 105784551419033653416149022) (lf 8560280126788628873242) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841401)) (node (node (lf 14295670941) (lf 9329049696) (lf 14295670941) (lf 14295670941)) (node (lf 68723839311925) (lf 13288128563) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076870068535266394278) (lf 129754989428796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227941)) (node (node (lf 86441664369572064459407374) (lf 8486529178191163850776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1859779) (lf 127552476479496) (lf 1859779) (lf 1859779)) (lf 110620845065368920025317422) (lf 3408231)) (node (node (lf 22542605918217) (lf 9297933724652820332584) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443416773) (lf 8781650055176219508748) (lf 16443416773) (lf 16443416773)) (lf 1153058410315284712) (lf 1026906486276390940))) (node (node (node (lf 9740061028098481635332) (lf 963877535123947578) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466535) (lf 1144052852273938528) (lf 1466535) (lf 1466535)) (node (lf 70925010313249) (lf 15570108448) (lf 70925010313249) (lf 70925010313249)) (lf 70926621089889)) (node (node (lf 7895918115861830975622) (lf 1144039662764933220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399599773) (lf 1112496872717058108) (lf 103916399599773) (lf 103916399599773)) (node (lf 13282196226605860028456) (lf 127558113624156) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359031)) (node (node (lf 35736342749209) (lf 9150341751067296202780) (lf 35736342749209) (lf 35736342749209)) (node (lf 15503777927) (lf 693631310576697356) (lf 15503777927) (lf 15503777927)) (lf 111830139851395718072385586) (lf 3473779)) (node (node (lf 1044936279962468488) (lf 1026913080728879144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8120967253) (lf 90169483231246) (lf 8120967253) (lf 8120967253)) (lf 9372081034554964132026) (lf 963877533244899358)))) (node (node (node (node (lf 1204359) (lf 1026927928699289640) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 9298023798844391161900) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967070875) (lf 8707863079980758712334) (lf 14967070875) (lf 14967070875)) (lf 141304224653533)) (node (node (lf 1216014782356905990) (lf 1116998270033264704) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16711688377) (lf 9396215820) (lf 16711688377) (lf 16711688377)) (node (lf 130307766132963) (lf 107763145932836) (lf 130307766132963) (lf 130307766132963)) (lf 3227913)) (node (node (lf 33537319477275) (lf 7084261376612771282968) (lf 33537319477275) (lf 33537319477275)) (node (lf 8523341883) (lf 76974940848136) (lf 8523341883) (lf 8523341883)) (node (lf 16040943843) (lf 8191246189211708604484) (lf 16040943843) (lf 16040943843)) (lf 3260743)) (node (node (lf 55528894341157) (lf 85769423945756) (lf 55528894341157) (lf 55528894341157)) (node (lf 128657491771530) (lf 103363488743436) (lf 128657491771530) (lf 128657491771530)) (lf 8121131061) (lf 783709907374686232))) (node (node (node (lf 1122437) (lf 1116987274916986924) (lf 1122437) (lf 1122437)) (node (lf 130853629116558) (lf 1135009369001164858) (lf 130853629116558) (lf 130853629116558)) (node (lf 139103053717661) (lf 7305757414586021543962) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985951)) (node (node (lf 10537345171) (lf 117660831187030) (lf 10537345171) (lf 10537345171)) (node (lf 35738222026805) (lf 2023456) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003056068993060733092) (lf 8781532974780047196196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162395)) (node (node (lf 14832345229) (lf 774702705234247704) (lf 14832345229) (lf 14832345229)) (node (lf 106115624304824) (lf 8781343808202534502408) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104127590573) (lf 8781650087062056714310) (lf 139104127590573) (lf 139104127590573)) (lf 3293533)) (node (node (lf 8412526040113757855876) (lf 774706003769131038) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1744981) (lf 8781532961585907662860) (lf 1744981) (lf 1744981)) (lf 991351) (lf 1116976279800709144))) (node (node (node (lf 10134560903) (lf 878307492533633076) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025317) (lf 117655261151318) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202699579551) (lf 9445804907121590779930) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808625)) (node (node (lf 954862087250788484) (lf 138547794247776) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 33538661785629) (lf 14765416540) (lf 33538661785629) (lf 33538661785629)) (node (lf 1908841) (lf 122058944790596) (lf 1908841) (lf 1908841)) (lf 3457321)) (node (node (lf 122608365592731) (lf 9150620972045170425880) (lf 122608365592731) (lf 122608365592731)) (node (lf 1459212463387459588) (lf 8117414143935113560072) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 139654017663206) (lf 3244397)) (node (node (lf 57728185999369) (lf 7822284270745919422504) (lf 57728185999369) (lf 57728185999369)) (node (lf 122609976631495) (lf 6936669404126758780942) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410315186360) (lf 1116999920441557020))) (node (node (node (lf 1122437) (lf 1026927929907249210) (lf 1122437) (lf 1122437)) (node (lf 2023615) (lf 1117019159479058534) (lf 2023615) (lf 2023615)) (node (lf 15772459235) (lf 990895278289027104) (lf 15772459235) (lf 15772459235)) (lf 141304359002361)) (node (node (lf 10268893321) (lf 1144040762276560998) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472885) (lf 1044942877702815812) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257833) (lf 127558247841886) (lf 15638257833) (lf 15638257833)) (lf 3309885)) (node (node (lf 53328528777241) (lf 774704904257503260) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630345) (lf 8117261023746805940236) (lf 1630345) (lf 1630345)) (lf 2007251) (lf 3424633)) (node (node (lf 1342130966160048162) (lf 8486529186987256873000) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1549291054145634328) (lf 8707601871202370748430) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70926889361469) (lf 1026927928028200990))))) (node (node (node (node (node (lf 155655) (lf 1144001176099864606) (lf 155655) (lf 155655)) (node (lf 3020201997) (lf 1116985074618597416) (lf 3020201997) (lf 3020201997)) (node (lf 8255152219) (lf 122055320911886) (lf 8255152219) (lf 8255152219)) (lf 114852675792889672658288700)) (node (node (lf 1171595) (lf 1144021520219095098) (lf 1171595) (lf 1171595)) (node (lf 4362543157) (lf 1466487) (lf 4362543157) (lf 4362543157)) (node (lf 8634112179769926238370) (lf 1044942872669356064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410560)) (node (node (lf 10404224882845128286226) (lf 139651063988336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100905971885) (lf 1112519962998456388) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117020816129425576) (lf 130857453863016) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522881)) (node (node (lf 10625756967207516225560) (lf 7084360458003596869660) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1908873) (lf 846753699786391564) (lf 1908873) (lf 1908873)) (lf 2023603) (lf 3219847))) (node (node (node (lf 1597579) (lf 1144021519011135528) (lf 1597579) (lf 1597579)) (node (lf 129754989961356) (lf 8486529189186280128556) (lf 129754989961356) (lf 129754989961356)) (node (lf 68725987057749) (lf 90170288537626) (lf 68725987057749) (lf 68725987057749)) (lf 139104664395965)) (node (node (lf 11745222791) (lf 1144021520621748288) (lf 11745222791) (lf 11745222791)) (node (lf 4094124059) (lf 1112511163147206668) (lf 4094124059) (lf 4094124059)) (node (lf 134706081112293) (lf 129753378816036) (lf 134706081112293) (lf 134706081112293)) (lf 3195149)) (node (node (lf 33537319477261) (lf 6862945483724127797272) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325103) (lf 5682236760618164142088) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930661) (lf 8560280149878373056580) (lf 68727060930661) (lf 68727060930661)) (lf 3244363)) (node (node (lf 125906229436579) (lf 1134992876326748188) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989263) (lf 127552744914956) (lf 6375989263) (lf 6375989263)) (lf 7852564533) (lf 954846693215076376))) (node (node (node (lf 13221601413) (lf 864786795295408174) (lf 13221601413) (lf 13221601413)) (node (lf 483379) (lf 1135012667535917120) (lf 483379) (lf 483379)) (node (lf 138553297895580) (lf 8707745992987516633114) (lf 138553297895580) (lf 138553297895580)) (lf 140204578824383)) (node (node (lf 14295670931) (lf 1117010368419266646) (lf 14295670931) (lf 14295670931)) (node (lf 33539064504349) (lf 1112496871106445348) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798886) (lf 8781641061171104284708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440927)) (node (node (lf 18144022454287) (lf 9150539907251877609496) (lf 18144022454287) (lf 18144022454287)) (node (lf 140750441906360) (lf 8707601867903835865096) (lf 140750441906360) (lf 140750441906360)) (node (lf 138554371768492) (lf 9445804944504986124382) (lf 138554371768492) (lf 138554371768492)) (lf 3277151)) (node (node (lf 11342766215) (lf 86868935573534) (lf 11342766215) (lf 11342766215)) (node (lf 7852433477) (lf 8781541968785162420236) (lf 7852433477) (lf 7852433477)) (lf 2023655) (lf 783712106397941788))) (node (node (node (lf 13355835527) (lf 1035935128759353396) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123072213014) (lf 126451354222688) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144036915530088606) (lf 1062939679260966944) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023611969)) (node (node (lf 10268893331) (lf 125353654616164) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187765) (lf 16577790056) (lf 106115557187765) (lf 106115557187765)) (node (lf 62129454243881) (lf 120959567364166) (lf 62129454243881) (lf 62129454243881)) (lf 3309867)) (node (node (lf 999903581552459926) (lf 7084261378811794538524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369543813) (lf 8781541966586139164680) (lf 15369543813) (lf 15369543813)) (lf 70926084202605) (lf 3408241)) (node (node (lf 128104447402149) (lf 954855486422417448) (lf 128104447402149) (lf 128104447402149)) (node (lf 9076798001593970114710) (lf 738668406630514702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599003) (lf 783713205909569566)))) (node (node (node (node (lf 548883) (lf 878300894658461736) (lf 548883) (lf 548883)) (node (lf 7315234829) (lf 7084387488397454164012) (lf 7315234829) (lf 7315234829)) (node (lf 8255135771) (lf 140747018862606) (lf 8255135771) (lf 8255135771)) (lf 141304224768189)) (node (node (lf 147337511018500) (lf 105562445185088) (lf 147337511018500) (lf 147337511018500)) (node (lf 8120639529) (lf 9127780360) (lf 8120639529) (lf 8120639529)) (node (lf 59930430971973) (lf 1153030364848504864) (lf 59930430971973) (lf 59930430971973)) (lf 3162371)) (node (node (lf 120409073885339) (lf 1144050657881211000) (lf 120409073885339) (lf 120409073885339)) (node (lf 9298010295745849426076) (lf 1062970470351863900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7449960547) (lf 140753461313646) (lf 7449960547) (lf 7449960547)) (lf 3227973)) (node (node (lf 11208532131) (lf 837755299040804892) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 1044912086343483404) (lf 876635) (lf 876635)) (lf 1859795) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 954857688331354156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 7084387492795500675124) (lf 7449600047) (lf 7449600047)) (node (lf 12839492374438441861204) (lf 108861986488346) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513900345000124)) (node (node (lf 1171593) (lf 1026937276360065108) (lf 1171593) (lf 1171593)) (node (lf 138001394393243) (lf 1112519959240359948) (lf 138001394393243) (lf 138001394393243)) (node (lf 134706081079493) (lf 7305757420083579682852) (lf 134706081079493) (lf 134706081079493)) (lf 3326221)) (node (node (lf 10537361549) (lf 756688306724732952) (lf 10537361549) (lf 10537361549)) (node (lf 17114325167) (lf 8117206978352254140424) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314408036) (lf 8781650085962545086532) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211609)) (node (node (lf 125906229502117) (lf 9372080982320913285148) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430150867) (lf 7305757406889440149516) (lf 14430150867) (lf 14430150867)) (lf 16712114357) (lf 83572212629528))) (node (node (node (lf 1105927) (lf 107214061436974) (lf 1105927) (lf 1105927)) (node (lf 1466515) (lf 1144019866925006912) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 8781541976481743814682) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099733975230)) (node (node (lf 12147957893) (lf 125353654517856) (lf 12147957893) (lf 12147957893)) (node (lf 68723570860061) (lf 13154803780) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407143526599) (lf 120958896275516) (lf 131407143526599) (lf 131407143526599)) (lf 3277089)) (node (node (lf 52228882915351) (lf 83570400690200) (lf 52228882915351) (lf 52228882915351)) (node (lf 1614019) (lf 108860778528776) (lf 1614019) (lf 1614019)) (lf 69826572574767) (lf 3424613)) (node (node (lf 15503515783) (lf 8486276985408123666472) (lf 15503515783) (lf 15503515783)) (node (lf 134705007206597) (lf 8781641047976964751372) (lf 134705007206597) (lf 134705007206597)) (lf 113643749955258445950943288) (lf 954870333855924252))) (node (node (node (lf 9740061028098481635332) (lf 1144021519816441908) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1515671) (lf 139646433362016) (lf 1515671) (lf 1515671)) (node (lf 70925010329633) (lf 13288128544) (lf 70925010329633) (lf 70925010329633)) (lf 70926889525345)) (node (node (lf 14429642899) (lf 1135032459752079460) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665325) (lf 17181335680) (lf 103916399665325) (lf 103916399665325)) (node (lf 66527500738601) (lf 130855172161606) (lf 66527500738601) (lf 66527500738601)) (lf 3391797)) (node (node (lf 18144022470681) (lf 756690505747988508) (lf 18144022470681) (lf 18144022470681)) (node (lf 12027664488512300269574) (lf 8781695088973470040072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1657395039200723048) (lf 3539313)) (node (node (lf 828755251310133384) (lf 8486466136592473571368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120967255) (lf 990869989521358862) (lf 8120967255) (lf 8120967255)) (lf 17114816699) (lf 878307491057238046)))) (node (node (node (node (lf 1204357) (lf 963877533915988008) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 9150422824656682041388) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832853147) (lf 8781496933888400261134) (lf 14832853147) (lf 14832853147)) (lf 141304224719085)) (node (node (lf 11611119757) (lf 1035935129564659776) (lf 11611119757) (lf 11611119757)) (node (lf 16711622837) (lf 1112519958971924488) (lf 16711622837) (lf 16711622837)) (node (lf 59930162274341) (lf 1062977062656868384) (lf 59930162274341) (lf 59930162274341)) (lf 3383707)) (node (node (lf 8043618172539877081226) (lf 7084252369413516525592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 1062971569863491678) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 9445615774628938547260) (lf 16040960235) (lf 16040960235)) (lf 3162439)) (node (node (lf 29140078370853) (lf 864776896805077020) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925339) (lf 7231862344203410636812) (lf 1925339) (lf 1925339)) (lf 2007157) (lf 878288798956634136))) (node (node (node (lf 2483134469) (lf 1026927928967725100) (lf 2483134469) (lf 2483134469)) (node (lf 131404458745999) (lf 1135006070466281524) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839492374438441811996) (lf 129752707727386) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2089087)) (node (node (lf 1237139) (lf 1135023667417153620) (lf 1237139) (lf 1237139)) (node (lf 1126003273486450842) (lf 16577052686) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9003074085041039229124) (lf 8117450188125295378468) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260687)) (node (node (lf 121506572230797) (lf 9150341748868272947224) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 7231817306008113594376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104127639781) (lf 8707854103567829532742) (lf 139104127639781) (lf 139104127639781)) (lf 3195229)) (node (node (lf 8412490009117514285188) (lf 756691605259616286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430134419) (lf 8191237151226128269324) (lf 14430134419) (lf 14430134419)) (lf 16443547861) (lf 1035935126880305176))) (node (node (node (lf 4764803079) (lf 1135014320159031342) (lf 4764803079) (lf 4764803079)) (node (lf 11363716797751741530148) (lf 963886874932985940) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 105785658228184424664186910) (lf 8707854079378573721626) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70927023841393)) (node (node (lf 810733705035399300) (lf 13087146080) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 35738221912093) (lf 13289021510) (lf 35738221912093) (lf 35738221912093)) (node (lf 9076843046387410583718) (lf 140750105870396) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309861)) (node (node (lf 87421577519247) (lf 1026904285441196056) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 129751499767816) (lf 1613893) (lf 1613893)) (lf 131407411994799) (lf 3309929)) (node (node (lf 57727112241161) (lf 8412499016312405999656) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269653364932) (lf 8781695091172493295628) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445854497302812360888) (lf 1026927927893983260))) (node (node (node (lf 1188972293469052934) (lf 102263910301754) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466519) (lf 1035953266137808996) (lf 1466519) (lf 1466519)) (node (lf 8657838113) (lf 15838576672) (lf 8657838113) (lf 8657838113)) (lf 70926621089857)) (node (node (lf 1253401) (lf 126456924340326) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 891820490371940420) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257893) (lf 129757136912476) (lf 15638257893) (lf 15638257893)) (lf 3408183)) (node (node (lf 53328528793625) (lf 6641602571436743295004) (lf 53328528793625) (lf 53328528793625)) (node (lf 1035945575395639430) (lf 84671790792716) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023669) (lf 3539315)) (node (node (lf 1044936279962452104) (lf 1035920280117837864) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510256153) (lf 6936714440123032567822) (lf 6510256153) (lf 6510256153)) (lf 2072701) (lf 86870747512862)))) (node (node (node (node (lf 1335431) (lf 1035935127954047016) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 94565516967980) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569883) (lf 10335027226) (lf 14698569883) (lf 14698569883)) (lf 141304224653501)) (node (node (lf 1216014783430647814) (lf 1116999922857476160) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416524441) (lf 16577036300) (lf 12416524441) (lf 12416524441)) (node (lf 128108474425509) (lf 108862657576996) (lf 128108474425509) (lf 128108474425509)) (lf 3260681)) (node (node (lf 51129505521691) (lf 7895918115857467949080) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575611) (lf 7305541231908302716936) (lf 12953575611) (lf 12953575611)) (node (lf 16846282987) (lf 8560181070686570725444) (lf 16846282987) (lf 16846282987)) (lf 3293511)) (node (node (lf 88255274378863047984037892) (lf 1134992876326617116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989319) (lf 107761535320076) (lf 6375989319) (lf 6375989319)) (lf 8389566565) (lf 878297595049787416))) (node (node (node (lf 11074084997) (lf 1116999921515298860) (lf 11074084997) (lf 11074084997)) (node (lf 130854635823246) (lf 954868680561950784) (lf 130854635823246) (lf 130854635823246)) (node (lf 138553297944788) (lf 8117414153830718210074) (lf 138553297944788) (lf 138553297944788)) (lf 141304358887647)) (node (node (lf 12147957907) (lf 1026938375871692886) (lf 12147957907) (lf 12147957907)) (node (lf 35738222026797) (lf 12013830180) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074083391570215076) (lf 8117459195324550135844) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195163)) (node (node (lf 14832607389) (lf 783709904489005080) (lf 14832607389) (lf 14832607389)) (node (lf 1153027620231151800) (lf 9127067656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 138554371817700) (lf 8560289170271767347292) (lf 138554371817700) (lf 138554371817700)) (lf 3342685)) (node (node (lf 6912548903) (lf 783713203023888414) (lf 6912548903) (lf 6912548903)) (node (lf 6241820755) (lf 8117459182130410602508) (lf 6241820755) (lf 6241820755)) (lf 1040503) (lf 1116999920173121560))) (node (node (node (lf 11208302727) (lf 963877534721294388) (lf 11208302727) (lf 11208302727)) (node (lf 12685058213) (lf 1117010363385905238) (lf 12685058213) (lf 12685058213)) (node (lf 139652943790294) (lf 11006148640) (lf 139652943790294) (lf 139652943790294)) (lf 70927023808609)) (node (node (lf 954862087519223940) (lf 138551552344160) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 68723570810925) (lf 16577691740) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243941) (lf 127556503011396) (lf 62129454243941) (lf 62129454243941)) (lf 3522857)) (node (node (lf 122606218043535) (lf 1116976278525575192) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459221259480481796) (lf 8781496930589865377800) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 131407344877742) (lf 3309933)) (node (node (lf 10920940896786378440740) (lf 864783493874843688) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1108007568553951430) (lf 7231817309306648477710) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056315) (lf 1135014318951071772))) (node (node (node (lf 11342651529) (lf 1035935129162006586) (lf 11342651529) (lf 11342651529)) (node (lf 1368215) (lf 1135043453861691504) (lf 1368215) (lf 1368215)) (node (lf 15369789603) (lf 999902477677985824) (lf 15369789603) (lf 15369789603)) (lf 141304359002305)) (node (node (lf 12416393353) (lf 136348770959472) (lf 12416393353) (lf 12416393353)) (node (lf 106115557073053) (lf 1112516664463523908) (lf 106115557073053) (lf 106115557073053)) (node (lf 16712016101) (lf 129757271130206) (lf 16712016101) (lf 16712016101)) (lf 3350935)) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 53330676293661) (lf 53330676293661)) (node (lf 15637995657) (lf 8191048000041778364428) (lf 15637995657) (lf 15637995657)) (lf 2007219) (lf 3449251)) (node (node (lf 1342130966965370924) (lf 1026913081534218280) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1549304248956272664) (lf 103363622961166) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 68727329366077) (lf 107212987826206))))))
set_option maxRecDepth 524288 in
private def p25987 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213617f8dfe9033021c11e884d0d02235446c838701062064708c4f11812383e1188d069117021c6f18e0f111622ec3d78e0b0b8a02140598d9d87e60fb446c8d9d1155222e0438de31c1e382c2e2808511161eac05983ef07d21ef43d38d9d870e3672462c3ef0f79222e6f1818108ee0fec1f887c7118a1a044454e0f873211847074de3873202240438de308be0594707ce050fe61fdc1f887949bc7378c70785f70732021404385c91bca118c0598685070e37f61be829d0bb615f41ef480187f620026f2c089010e0c8c07981629bc717dc1cc8089010e37440b28e0b08be03cc34485c90f8e22946fe85dd0afa0dec1f14dd19ba2223c6f187ae9ba337446f287a29ba306046e84e0f87321f1c6fc84631c0a1fdc32c88069c0f381c5bb8e0d825230c2705c089010e3826137826b02c537e604480871bf1381e08d811f1745381604480871c0a30cc0a38c069c0b02240438149029a2f6a701c40d02a20422700c27b068937fe42681f9106137f62ec88a49bf7102409186a70d7e023400181088fd71acc3f3c7870e191f9638b87588f8f1f1c0438c0f011230ec0428bad18f6051c08d87f70f8a02cc3f287ed030202043ca47e586860bfc17587e50fd607e43f38dd5864237526fcc323068a09bc0b14df79aa61a926fac34b1bd700e46f5808c9b1b14146c64df3875e0f8a6f6c34b011e37ae1ae8de98d5e1bfc38a47c7811230ec0428bad0f8e046c63d47c79bd205140448085010e02cc3e38d0f1bd60cb411c827f02c537ae0438c0f0736157c261837d19e20d341d1805906e2027466bc71b108f1de435a47c7810a021c0598c7b181e2eb401280150a920ea4118823d014221343e386b30f0e1a9c6f58203040e082c6558cd706060c2442381b3030201fc3ce4de99bd237b26f8cd57014137a60448c3b010a2eb41cc81191bd137b60438c0f010a37b41d18cf11bdf0df40594ded828a37bc3c286a51bd937be0438c0f0d62027402c805119e20df45ad4ded810a2eb41cd8deb0406083c2a18d0c9bd702140488bac9bd3110c0918cfa9bcf0e8c02c80911aae0272383c7070e121e3a378c77f0de137960bc87949bc705d40c087f69bc323740c087c09bbf02241798da49667048c5994ddd8b6a037a6edc1c909ad376624e85949b9f05a412a4dc18b8614042eb4db78b863702486c32306892386197855e9133238446a88ff0cf22262470cdb711c219d444748e18cee19e446a48a5921a373c45246f38656238234ac6950de5095612282549baf17142f1864a9b7f02140594903811202146df476d8eda19b433488988edb240c33b88a08dbb1db436e4dd5810e0d14136823891c3022412585ef05712296452867911c11df63bf877c9ba716c43174dd182ee1fb26e7c65f0cc2223a6e2c089049637126e6c5e30c5905a6377877a82cb059413d81689b97060c35387870d9537262c4862a82db0cc40b64dc78b6a18ba648c6950e0d315662a8bcb023632426e2c31f056105b6044808701e605b26e1c5c30b5e0a5c2eb479188f6135a381c7030ddf1e2c37746f58bde193a34bc6970dea099a36dc7050efe1b6a3a9c7910ea537062d485d68ed71db43b54dbf8606050a6dec58d050936ee2f185949b730bec06e4db7913a19ec46c416d88ba05b26dac24b0b8a17bc2ca4db38492098a6d8c085004a00540dc81b7060e089a6d7c25f037136b667085f919b536a60428da91b57081c1048ba89b5302146d3cca7041e2e4a11fc5e30c9908f611e8279047d07460c781d08c6b105c08946318c6a15e43184da5849617a415b4da38b9203b41d783e09b3f092c15849e38b86367a4efc5b30c6527764f189dd07ea277a6aec33913d3099c6ae87008983170c4f444bb8b8e072c24184d4868f12ec2bd84c086870d1c13583429b431874346843f1b3f0a846cec5ad0bb5366e5248a6f0cee29ca6ccca4b14fe196c5404d9787a211026cac5b7096d1d5e14f81f48d271a4c3ab4d939afa35fc3aec75d0e1f1de43874d91853a1772375c70d0f0e1cba119c23304ce1bac3bf86f89b1f170c6c6c2a10bb9243648688d90cce22726c5c5790b160f5a6c4c0ed0201252e31f8561072e117a0fbc1c909b107ce0f9826d03ed251e15085da928b25144a3894b07d225424f9c2a30bb927a615185da929325244f989fb07d227a24a4c94913d60fac4f3494987de0fd44f24945928625241f5894492870fbc1fa89429b0f073423d84d49b0b16ac2ea4d838f0a1b826c0c34b0d4a1c2c1ae83bd012604642224d7f8696123c01a835e8d23023c35486910e1e0d7a6bec48f0a6135ee3558d798ec61cea6bbc34b092e00ec1af4d758066076c03946e78d261b9a6b9c517073935c601d834b06be06846b7c7130daf1d2436b4d6d883216526b5c5170a811b8e3c386e29ad3027c6a8cd510dc5359e20e839c819300dc064808e9acb015c0394d638b5217626b0c29b06891c5e3c287169abf1b4c3c3869a9abb1e4437a4d5b8dc21e143524d5980b2027a6abc6a51aab1e143584d538f0a1af26a8c7870d651b563af87490d5903260cf86a90ef21b5205ec0bd019200ba53ec29b0201281e2e2855b039a136a502ca0714fa13b45024a0789be138c5034d4f812e08aa530cd4f14c213945314d4f89d613845334d4d81da0f826a5c287057a0cda6a4c479098d) (q (ReplayFast.packedGroup 6 0x1de4398471b8ef21c6a35dc7850d7500463c280108e531e143a045758eee15d2393c7730ae91c963ba857487231ca41c847238e4e0e4237cc72507211bde39583908d771c8c1c842678df2099a347c6f704cd02d635d80b480231a3c0084d5987463562400c5c3100137062e38dda8c9f0edc327423f8b8a08fa6c8c2a11b811e462e3879093e7170c4f94d858b8636126c3c5c31b21251e2e189469a9b171c6c341f78b8e07da088c089022104560448114822f022408b437786a20dda055c0870155192e2e2864a8573092c15c42b784960ada328c5c50ca119362e2864c8227022408943bb86a60eea04cc0850131176e2e185da8baf170c2eb45d58b86175226bc5c709ad136e2e384da89a7171c26944d58b8e135226cc5c709b1121e1aa848686d30d3c1b44193849a064a484c5c91a990f7e2e483de87cf17241f343e18b920f821f2c5c907c90f3e1a783ce8b0f161c4844e6d877a11023a3c7630e8d39ae3f3869a879f01341e784b506d1384e20a8e128ecb1d243b24e69809206da348c039042a125c348405f80ba017a733c20f011d017e02f82849ccb1d7429846a38dfe1a8a731c6010865235602b88d49cc303e423981889cbf015c5be41bd83d60a120dac1bd003206d272ec2911cb70a6c06b4e598762108a71dc1570509384e209859498fb00340864c3f8dce1b0a37dc2670e121bea5d8c6891c261a2a5c3c10b0d7f1e1c35f46cf9c761b3a511c2990679267e4cf809714452de66108b8716f2047c5d84c219842046c0948c3e984331f40918c209caf1a6c353c7870d4d39560d581f29a2f0d4c1ce4d119a2217e468b4e539c9202326cec0891b391cee39d87630e21394620884409c9f17b413145338c0214ca46ec03111b9393632082370ac1392e70884429c931a9c3c38c238d362df607c807096eb2dd4093811d02562df25bacc23025a04945ba4c23971604846114e479bf61192722c47508650ad612582b49c87165471083550739390612d81b280df03e403747718ee215d271ece3d021938fe021812f0172037a4cac3f3132938f600682009c771d8c34f4e398072123c3484e3788e610c271ac0f900ed38ce0a48e3188da01e607c818280ef01e400080769c5f0f0c6fa4e2d84f60cf21e4c3cf07923882713c34f1c4d38ae0748a7c9c531aac6fe81889c4f012c1b443e388be172407983e29c4b071411d42b384960aca35ec6bd0f0a1b224b2c2a712c937ce2e48df29c47367c2fa4e218a3e14742ca4e1f85220cf270ec1b91c37096c1424dcd8822378c6e684629c3300ac1ce4e178c92118a70ac63f0ac1384e2d486329c2317a41594e0b86aa1652403c46d01f20622370c8070dc1381614d833c8d5f1bfc3574dff824202426fec7630d9d1cde3c387369bf717241f14df99af210ca6f1c4111bc318fc2314dd58822118a6dcc12b086518d604480b90c69367605c841d02253636018808e9ac717242e284669a9317242e2845e921309d42c884d491bb023435286a70f0a1e1c35e869b0212001c03948d5806201ca360cdb901b1186e3b186c08c1f183c30d85949193065411248c58c02085c09685330daa024239ec5330ebe1cf245dc24f049a00ba452c6d50a6522860118017013122760df8d488ebf1d243af47f7853e040237ac39708c1193e07783e08563171419586f484c7171432741a584960bbc13182b10092069405c802e8f831f040b680850fee200a3b6c76d113a242433888fe91170634064484d813a211e03886b18d62201e3c2869890072e140918c708fef04641cc84428fe701443f8c08f0d4e1e1c34d80708e5b1cb41c847c1811205b460f45d98b8617623ccc5c31b191e5635480730d3b1de434e45dd8b861772386c16d157a021c5f48089183e1c3440c816518e6054440187f7100e196422587c70fe620640428087016622846fe86848e1b021404380b302da2fa40448c1f170a0e64450837d070631bc636834d0746016401c8795013a1acc3c3870d1bf60d7463883bd087d1e560b6808717d231bc02c83a3069a022460f8399028a0544639846107b21f0463c836f04621c6c4238d5882db0224043816d0f3221340b28e050fee1f443ca817d0f8a240c21e83f70fe121360428087016622841be88190b8a0c9433f87c1047d20661cc84631bca117a3e0c39b07321714192863f068a37e46ea826f04da11842af83e30b1e135a3ccc79911ba05b43e887c102ee0fc44018de5119105b63cc816d0fa2222a3adc7870eb505b60b6884d1c1620643e3868b02da213470583990112021c0b2845f0b9216a42ed88a1810a021c43bc3870165206632988a50f57170c6b147038e0609520b6c7d11ba221dc3e885c50f3202140438e0b02da02cc445867d0f562064447c88f07f622723d5c7af118a1eaa40cc1811031222e6f088a090ef171404280870f8e2134705889901660e1c2ee484d8fa2374240ccd9d117520061518d628f331e643e8c085010e020405947b985361e7604081008f3302140438de3111605b46e887d110321a04426823d01660e1c041880102ee1e743de87b91c221e62426cde3111605b46e888190d021f4431f8e05100320043ca48198fa211dc3e347d19bc6222c0b68dd10de61ebc43b87f71c0a05bc3e888190c7e0d0c6ea884c9033021404380b30de621dc11e88190686) (ReplayFast.packedGroup 6 0xdba7e3c03901191b6e282894686731b6c19c45e58bca179c1ce4fc5815205aa7e1c68b0d1216a44a34f99806e12447cc4fc18a2e150a7dfc5e304c53ef6208839c8e3f00dc10a808e89e713cc349871e9f771bd422f83310c993ee628b853e9eb73d6c7084fb78c7e1a2a7dac41108c13ece1cb85409f630e5c2204faf808604f404c4e7987aa39e27d6c41d1f5704bc7084fa980623e9e094808c9d2b3a5434c4fa5872235e42174fa38b86141a774c5470a8217947744fa1895235aa7a7ce8d080a3d3a7cfc1451bc53e760a3809c816b02d4347488b840e222a064c1db040e03227cdc61d087d067e0c6819e9f3314c436a808e9f2f102437c4f958e1635547b74f93883a05aa7c8c1af01b53e3e01a8e7c9f1b1f9c1ae4f8b8a2e15827c4c6b90e59308e01a8c229b3b056c6ce4f678b723d9a7c0c1db1f013e1e05b82849f0b0d7c38987150dae1a8c0cf800900e53cae1168f2a9f070acc2f8839c9f0300cc2488f011abf357c0cf4f7f80663a1a6b7cd6f033d3df601780c303753dee01a8f7987863dde71b873b06b93b561d08ed49eeb106c20c8f509ee700ec24b83609ee3102471b4f6f80b20e8c04e4f6d8e361c8a7b5ce370e6a1ce46a9870f0212000c1ae4f698d723c3a7b3c1af1b653c5607c8f149ecb14340fe4f63822a3c0c0894f618bf211d421b4f5f851216f26acc2311ab13d7613f823a8bdf110c22085b30bca1652195c5ef065619327adc32902293d666b48e809eaf1d043024f558e621c724f4c9e9066d3c4e0a6846b1e253d4e210841f1ea3128425785949e9f35e41c84f4d9d5a3c3c35c873e9e97051c3c44f1580a23c5271bc3c31c6d3d2624480c88dd70d7437583fc9e8f16c425c4f45881a3d0e1d286ba9e83046c206814908aa1d0c3a286bf0e360424003836e9ddb3bb40494deb825237aa79fc3cb1dd53cf61f681829e77057c0b08284876f0edc6fd4ead88d63ab279cc1331e6f02e408a4f2f9e5e397a743ce5f00ae0e7c1ed8e869e6b0e7408a8f338be20aca798c411087d3cbe34d86a71c053cb610786af011d3cae0a280aa87bb02ec1ee83ba834f069c0174f2984d6059a793c149081a0422792c51303f93c8e031806505093c860268421083e39d41b44e6f874239ba71dc1591c753c7e775839c88cf1ddc23346bd8812051c08486bd03053c760288e489d2710240a38e93021137ae1a68dea9e37143410782011ab602426a8ce571cbd02866a880a09e330d446b94f17828a027278ac14d08da3c4e78786b7830637f435b4f118d323554787c3a7029a0272786c0590746051c08d8d57813a355c0464f0b84620282784c62307a61112783c5171acf02246b34f05888a0454781c3290e113c060ed8d649dff03e471c4efd8072123c77dceed01193be610786909def010c04c4ef5843a011404c4ef38c3a1eaa769c5af1da537ae1e18dea8347022405c80d7034600ba778c0d70b760362777c08f1ddb37a41af4eeb8a363ba628c85949dcf035c06c85bb1b653b962a1839d0bee100c21a4ee384a608b4261855e9dc31b8c7404edf87b60dba76ec2071d03144c0c68e809db7384c2ca851b07393b662548dda9daf0d3c1ce4ed58a261be23c5c5170f153b1e1d38ec69da70a5c2ec4ec981760eea66bcec911a903861298cd71ab1036e070801701b50ad620a841705693b46103808e9d9f128425783631c2611143aac53707391cce20f859489371d54399849a9d9b14fc68bc6230c22384c68b85949d970c9c3844ec99cae3632763c15101391e1e6aa87869d8b12cc6ed4ec38c3a14fa3b8c6ad0d4a1b9c6aa87709d831acc35380909d7f19443444ebd8bee14fa75dc6a501253ae602684b306d13ade346868b0bc619426ecc4a71bb13ad633e862e8f0f0ea43c34eb380c60a12758c3af07c13abe735835c9ce339c439a4ead880a10c2746c4051d193aae38a8ea98d5e0232753c35d0e2e1c2a752c49306bd3a8e22a8ea18e8e1c7274fc6a701193a762d9862e9d371c5c34c4e998086037a74bc63f08bd3a566aa809c9d27186c35b809c9d2311041de835c8147028c6a881fc9d1f06340fe4e8d88d210c2745c061005d3a26359809e9d0f1a6438b836e9d0b1c2c1ae4e83872e157224fc191093d3a0611881fc9cff00e473ec3c306b939ee0c7802e9cf30f342ca4e77871e10ca73ac4a5096a1652738cd53081239c40844e739aa610240868e71801e1aea737c4c504a5392e2aa87658eca1c7a71cc05100e1384605c81129c0700c40464ddb80960f441b44d4b80720d724a1c3db0ee5227628686ba8f17132c2af478980a2027224fc49f0992121a3c3c0510f0b08c404f46078e0e181a3bfc06701551de623187778bde0cac159477582a2380c003809c8ee701641b74771813e00240fe47638496392a3a7c0e902011a461a58e388c730d2c34845cf8b8222722dfc3fb1285131e2e084c686bb0d2c1ae436186960d821adc34b06b50d7e1a5835e8b7b16f42e743718b7e18e21b6c34d06d9094e1a68370848b09141294257848a095a1b7c34d06dd1d361898d4a8e13092c70846df8e121b7a393c77f0e4d099e3bf82668dff1dfc3a746e98dfe1ba2362c6ff0d891ae637f86b88df31e1c37c46d38f0e1b4a3a4c78b0ee102d63c580b48e831e2c3c447338f161d3237ec7490df91cc63b187328e57))) (q (q (ReplayFast.packedGroup 6 0x3eaa5bcc5ad0ba92dd61a68405073e1aea479c6370ab923be02b82f491d7015c352871705e9239e6b7835e919f02e408b489380623bfa43dc3af07bd20d62028f429033142c2b285308f830bdc7654169a11205a43c747b3817204422acc35100d239ea17ac39f1dbd0bc62ac839c848b167c2f085270c0907b65ba8b78804b0a3c2de402384be06ea00ac023073615040118085004a0054043907f036e020c0594023804623ac17a8893048a0bc2011c245002a008c76987b303da200418580d683db0914769839b010a009400a80870a7e08940dc907b03da02ca3d9ced3073602140128015044e08840dc82a10f5614fa386c2ff01bd0bd617a83010e190bd6122834285e3239c33b87c6848b1ecc122887b05e241e4042822705ea1f02178c24510f61ecc0448085106a0bc46e28da5112623bc16c8b9d0e0b083c66a42f1848a21ec3d98025002a20646ef82f10f8109161228893119e1c1417e870c8e0b1ecc1228893119e23cc41a8085004a00543828fdc91e7021483b48cf848a224c3d98085004a00540118087119e089c11282ff037202cc03f80d6919f1ecc0128015103306ec83f47d58b5a1b6a122c245106a1ecc6d48245002a0094382c1b70106021404380b2848b1ecc04282270f6623cc3ea88190e0a1bc412248638b3213c42de4245810a091411247d585860af416088ef10c61f5433e80cb119e423447548198ca6021411388190f820c143a688629033021440c8224848b065412283070cfa218c4758287211109160ca88ef0f820c1443182870b46091240cc085010e206405948f386661ecc0428087016608943448819810636c23fdc5a304a91ece044839b0a7e187c6d2887b0c3a1ecc4498089010a050c3ea82c116f11ece044839b0a7e187c30e80850cfe233c4798143103237943ea87fb0fa22dd422787b302ee31fa846c3fb0f65422e3838604a11316741225087852242162da8db2a1071a0c14e87aaa10316a42ea4327864e0ae283fc0851b52089441a507d864e15823e0c7c10fa941ee01280151b1f3b4c6c781b8a0f3022417b8da498fb13ec2ae41ff9b06354c0ff81fb071e31f2050c3a901423a026f2c089010e05941cc8de50cfe117a83bc2f9044d41d62448efaa0e713b477d50718b5e41c219cc28b0672077a838c2970bb541be14b85af1b653b8e1d18ee2a0db0c1c222506b8236051c3e250698c52150a391c70f0e45419e1a883532011419633e87aaa0c716b4260474b8d721d2a830c2ff0685417e0948090a0bb0504829505b8c4e165234bc0530d2d4166033802ea0af110c220839d0c4e18541e58e0a84b309640f581b2a0ab06341004ffd874e3ff2829c0450432026214fc29f03dd414634e8e34a09f01647374e73854e144c739504d872a00ba825c7210d723562780c0331e0141261d0902c9c970e84725902ca08f016473787210d720ea404f50459d3601d23c2c6991aaa1e126b2c0571aca3a6c73750438dce0802086c2a7024a0432820c25f036540fe0988d9ca07b07940c781b2a07735ec04850398962128c2ca5037829a282270cc08908420abc70c477387461dca81ac4ab043a35aa771c0591aaa1c5c771809e8723143410682a707221bdc30d86e7021a00347e54f69928601647b48720a067015c1ed8ea306dd40c6204811f021140be095846b080a398a7edc12701251dce38b8d5500b21dcc04e83d91fb540b602b8252a05712842578e13087d40a65be869b0d4e1f9c046835d1cdb0464736502780623cbe0948f2e8e770d7439d842ea04b04a47bd50238956151a810c129203f10cc754cea90e7d3f667ec80929bef37dc0464f9b88223e6a80ec12920373f64048498f82b6045a4c4c98f132e0af44c44a41808e0da251fca45147e0fac520469780aa1a5a80cc3a106dd405e014801901b9405601a8efea027025c1135011832e32ea1a0c3250681403e1598114a01b0d441ce500b82363f1a1a0c29b068140260768dfaa00f09ec1358100983b0e8c60e4e199c3204523f8c05100621fc2802c04901ba400e01481b8a0030e8c3b94fff8c4618646864ffd82a21e227fdc13f01b5034613c834481830344060802e9d2b39d4507c04d06d10b5e16b82dd059628ba169c2d3141625dc15e897a94170b4c16082c7141528260288e9500e50b4e4bc8a0905a6283a7eecfdd1ff3083c1068b9c9fbb3fb45d44a1d9fba2e82506cff9143a283415e8a189ff33fe450782c914153fe616182d5141103ae0ed894881cf03ac073802e9fef00d40384ff58072023a423c051108e027a74cc249049e3a627f9c621088d1dd66a98d55074e1dd27f8c49d1c251fae3f58d7e9df700e477d4fef899e0dda7f6ccd50422329a7f5c2690bb53d7e1cb853e8f1f16747af46098b460b8412a86090d2a1e3a6f6c0391bd93fa61cb8fe78b8e17142ae4fe580b201445a74fe380a201ca7f0c04901ad297e1c9839904ee01ac45d4a5b872e1a042ae4a5989f6176a4a2c9450b7e295e52b83f107da296a52bca5907ee297a2dfc3f90b7e0fcc52b4fdf89ee1e427c3c04901b603641248f86899313247094fdd87b62e9260ec39f18393f6e0a284609fb335ec2184fd780b2094a7eac0391f4d3f4e6bc8436914b229404944358e7610d27e8c39f07b63d027e7c3c31f9b0d7439d84309f9714341004fc980ae) (ReplayFast.packedGroup 6 0xe542a190a70a8145f62a185470a3212f28bdc0e91dcd371630886230a7637128bcc2a714290db61ed836c984304a46105017897a16e42db9016a0b718a48954dbd8c4244aa30ac61520b516062c08dbc9fdb083c7f65177879602ec06c50ff84be43fa599cb330252046c59d50ff809243fa8bac5b707ae163c25e410b820e042c006838f040145ce19a8477030945c67c98114a2df0c1406e4e6da27e1a943858e6ca2db0e8c426516b8752213287fc35f06ba12241de90fea2d3001c17a50758a8e346483a8442a2cf19f422f438d854e0e328b2d00d07110e361c5838d1c79458e1cb8444a267144c89951619e3a02328afc3a7109941d608c90749cd739ac7c742f385e6037a8aec7150d462df28adc6290a892d062c283d696672ccc5a05159829a3dba8abc3250ac145560988e10a26700e48995153849209340d95151828a3dba8a7c147229538760ed819e803f012487b801f00c63872781c6351e723c0c266514d831a3f2a0e8c06503a1452e1538fcb001a041a8a4c50b091e15947324e4b8aca392a75dcebb1f1d451e24b875ca28b0e9c35d4d7d8ad635f2426c0511099444612f9110a28700a400c80dea28344bc3594b4587862d12888d111208144fe2088772a27b1c6447750e78ace439a777c4891ddd44ee2e185c50d1544e689691378bee1d7289ac20f1b19364e28585651b2544ce1d4913184621dc63b8808ea22f1ad438d89429f1b0ef47c64ebba22e1c2a0ffc2a7024207fc75d512f8d4e1f9c7364e458bf23912896c039087e110c1de8119219544ae20b81390885437e12f90de899b04cc266512988da43b279ec3e91e7937962358de4a19f10748674ff3827e3fca893c50b0aca35f2861c39f218537de08d8df7224914461aa8191005d102e288840b0d75268627789a0a24b046c79351238b6212fa88fc3c3223d44861e18409024a180488fc4351f1d447605d83d6a237156c283425b84b6036a2e4c5c90b8a119288cc32104751d761af875d0a69445e38b88ee92130ebc48480d6a22b1afc79351138b6e0f5a888c0291fc1443e28583a10d75443608f900588123dea039c07100e603dc0e990049c37012470d4fd39fa61c42885c5f1056d13462688376a17f047415390bea21304f422051078e2a1a8c71a4d898c9e037c06c82951b1144160c884868a2b080c7d742a9854e04744c641fb83f607f415485150e91440e05485628997132c1bb5101837200a406f50ff81be00a40dd4f37825e3cda24dc4790936131a1c8c40d072143ae202907881ff03fc87550fd9af23dc2818c0031aa640c27bbc3c30812047c7bb50fb87ae03727aec27b1eb9319624b848f18c943e63718f64a1ef092412681b8a1eb093c12480dc83d30924126857f0b2212dc0dc40b7807a03f405b80d883cb07a40f28284a1e718d45bb50f187a61652877c131022943b61ed8454a1d7096c7f040f581fa02dc07a50e9827e1102873c50b1cc93dae1e18409023e3daa720c03f03d23902871c25f1ff541b611b877e9c37021c09986350172037c0ab81591c3538fe20490e298ff38fc09784171f5e41b463f50e58432097c09d830ea1c7047c21850e1843241020dec1e70379133620b844483a313340e8502f8ebe14d222ac149081a115239ed02f0c021cf286fc0b902623f82467c41d119d43762f7839ca1b70c8c19e47b3825e1eca79cc4171e71436623a81b1866a061202dc05b00ce0e220d3c1b1034d435e124824d0375435612d81b4a1a7233c0a150d18812048c21950cf82b602ac00e81169a330e5c2a14c938b8e17240338376984304640938c211b3a3462640cc81025a324a866c3af07ad432e0498de906b932ce103820b19653c960c68f24a19304a475650c78a7e0e5c21f50c587423f22861c40d0d753d0e20285131e85430602b8e6ea17f10340a4810aa17b0924125830ea177093c1258114a1730f0c6f650b7877a406a85ac0b90262012412f80de8e67108439950b382b618d2858c5cd0801392e2628e4aa15f006c01681b29b6716e46d950ad8af2162425e50ab8c3e3efa7d1c5c71f4542a617e81b4a14f16c425e503782523bea473c03b11cd39ce0928e729d27047c74941a38092068a35ec11f0d793d061cf8f40814308c40505033873e40ca7b4c3a31ed1282e1d3903685af0b5c5054f99842a3e62852c03516f905a61448168821b102408648638cd2218a4a1c3a312853f6e0188fda9bff085c6ff45bf81ee16fa52fc27514bd3f161968fc49d4b00ec75250a380663a92847c485211d40f601f903c9faf0e8c7eb4a598b5a29622e7c4e30b9d3996732835ea143058419780aaa10f0bf4843509f81da37ca24fc51d093d193e2e4864e9b2316ac6c8509d84be06d284dc5130401426631485469ab7356c100509781d205aa84ac61d0885424e314907ea123101422a508f8be21482846c5b9096d2386470855ca08301248204e6d9a9639b47e35089808e026231ac1330c693fde02b8ff6a0ff105c09c8444a0f7124c77d507988da0f6c1cf8454a0ef0f642304fdd85461762788c3c31d193c161078dec817f02fc0174edf877a37b270dc5591c353b2e1ec83fe9cf701447874e0b809e2df26f2c4050865377e0948e2e8193063424980c89b8b0e746d8c3531c1536a682886a89adf01447888b7c98ff04f405c84171e0a)) (q (ReplayFast.packedGroup 6 0x1dd4352900a856b264c678837919ca0e941a88aef0f8e2bc41be837b16b6342401a80f908da3a945d6872f187618d40a2884d056a303a397c1491fc50ad631a8f39082e04cc8778159225e0e7422183bd07960ad43978615080211f42408a609fc7046c6e5900a9d4b264c678837d16b603e41bc8ce5006a0dec6848985015a30ec607814922d528ce73d86b50e3623ba4c9ca33175a264c7b48c7a946731ec6e78b5b1ed228ca6e7c0311d0d35761048e8094eb44bc34d4a33815e303a11bc2370155262e7f1869b0fce428a4c2c98b1956076c4c2498b806a04bc77a8d0d015a35fc38a86a3181e3bfc63d4985806a26144c587150d463f8c4c9c0ad181d262e7528cab025e3bd24c2c0351a1a02b46bf8c0f23361c52383c67105860cdc383824485270a4c84242e38b820a2c0df8d5c850b0924149828485bb199453a42cb85960b1416f82dd13250b2e165898505c628ca165c2cd0596262a517c2df059a28ba6d5c59d1b9e1e3a6d3cdab1b4d366615f82d905a228ca541cfc51b322a0c52750a784da09fc0804fed9fda2e7282bc49719491c1610587049f8b18dc8e44f5b809a46a20f3c34f214d07460f381d094af0d3486145bf8b7e295a76ac34d1da90f7625191b884bb02e47ad41eb83d6097207ac41907b9017602e80f490c70a3c43143b781d23f12077c0ef076d1d8e09f9056856b0ad43b151e788221d8a79ac0891e693b3e1a78ece9b4344ec6d04f7d80923df22f7c3970bdd40c62f5839c8d271a4c350501b88e6406a7e6c14708e60f0c2048e371f9a40c439a4eaf9d5e3bfa8f2c0b91eb6063a737c0331cdd3c7678e8fa8a3c718ec2ae51e1817204bc20e81450225038602c863f0ac2157411684c301c1477e1d38d550d76002c787510f869a443a4bfc5cd12fd477610e8faea373064426791b89abf00cc6af8fe2a3b7163c25c51d9843a15028ebc8e1047147562ae88e11c9d3b7635686e71db9474e6c28b791c4d1fce018820f0fe544c61079130a097412c82751d184d608e23b2cce119be15ac6724555a09e1d942b284c50a160e842aa51cf865e19326e4c5b11b9212fa8e6c5931bf5472e5418d99150b2a0c54251c9a396366454191c8a3971974332865714a12a163388a84950719dc3308a82a393197432a8a4c950719b454151c7842a3272755c0391d560d8263fc3d118fd4716354870f1cfd43be20b81330881155e2ab81cd09a93d3686481291e9a1cfc000907f8d5e3e9a83cc42121dd3a8617a8ea120f10bce179907e9483122452051c3866a062277bc21f1ded39de0428faf027a39da1ddc595079a0eea8e0c5ad0bb546fe0ad8462a36b3e3c8aec03500a245721e4c3c9236946f610f861f1f8146ee208912ea01f10443148ea3827e110a22dc45b0ac139de6e28442968300c40494135826a414a241c1cb0906135a4c6c1471edd261e04886ad0d561d7c6bc85359cee14d2179c13f01720bcc79c4211874e0f6c751900083cb332c1088c9c831f02e407f8089130e0b5c6c5803f00be263406980fd050a07940c781b9005e16dc6d8498d8172362c77890df07ae0ec480749878aee2d0216bc5930afe0f5a169c2d305ae26344c282bf130d263616882c5131929ce8dd91bd148a199453951bd8cc619ec52951bb8cee19d432e8a488047012401151b98a32121a87cd0f90d6546de1079132a36b0d3c7de51b3809a06da8d5c123011938f602881471d26000c42646e98b5a1762362c6c50dd238f204ac27504d246ac04a84ab03e946c62bf85930492093c1eb80de812b0934124821d1dea02540dd51af849a092402481b8a35b076c54651ab849a0924022821d03654166043824d049e0d4482c47018a2e3ef234bc6970e0146a613a826903ea093412484b30371469e30f8220a34b081c55f51a3809a06e28d0c6510d094676026821b2339465609d8098932f09a413b8249049e46524a0c94102ee05bc4cb4941928205cc48b4a3185aa0b0c5184e9987a23a6285ec085069e011c45d50bb827e42f27c9c27304ee092c12781111f2642ea8cfc20b226546761268249096606ea8cdc6a31fc542f631490bc9ca737dc08d80071ca53a2e126824f06a23a2a74cc13d1d311d366ef8ace8e070a1c15e87030e99466620e8116a2d304e48b4407d80f601f445d5197827e0c328cac10101ad45a620b90ba9e4f036414a80de801f046c0074e738d4a3f52364c6c90305003e6a98f45001e3c9a1c6cd53041a0e3473950ef81720abc8774f2d825645a23b0cf2d0ec13b2e26184e91d960dda26ac48109a9464e2dc8594927f24fc2a6894c84bb097425681b49fe3129c7f85191869e04fc7678ddaa31f354473351898062082c8c4518d883a056c230518b8c3a431a8c4cd511fb5461e6a88092a30b0a9408b50458e3a1d1c22940e3840a411205ac0e30169460e20e815b022546060ad88ce9acb00cc6b25049817243ba822c2a7213535960ed8d649edb0d342028f6d11dd13ce262856503b6124427990489cdf015c0ed90451cdd1f9673787e50a6145fe14781dea2d3180421b515b9dd6456a020c34f008222ea534c9f314d12e5e104820f172d452e414819b106d03b607683e4a137063484d47458412067a22ac4051f9d04261ed814908aa103408e87430e8a1afc38d9169021130fe106914a820f30fc08350a786aa) (ReplayFast.packedGroup 6 0x10748244e7f869e150c25f4d11a2c641a24d6c6571359334e1908344999f081c6504ccd864a098a63dc09901653156192868106892c2e2e38fa3085a2c2a612c39b20992e0662a8c7b170204a46124c7b98aa047c0918b8e94f72c743ebcba703b62e4a00ac7d7002a00ba268c1910b2907fe10581fe82cf0c8c0b3406980d213424d4c9a70cd219544d44a79823e2f72502c3a90a1644c24d7c5c30b8a1a124d5c9ab1a2233524d5c5fd0bf634a24d3c9a7135619744d74a03891228145014a77a2e20442502c4ef09d62082501c823120213b4476442d9406281453d8a7714f110ae216842b115931ae09582130c0231ea4c3c2170c02261a615c31f05651dd61b98dfa8937153424d40cf834e36ca05fc0cf017d071e0e38ea48d93051c3ba86c897ff00c478e4b9d829a11ac20282109697147c1ce473fa0fe1cfa565cb4b1e822b2c6678b9d1cfe332a5cec383169730ac6658f6d16962ffc5ce80311596333c7978c6a993711c42fc90d0985731ac5ff8b9d1596377c6674bff810a2d2c5658ccf1e3e332c1a780ad17fe01441c0837918d6334c6668ee901f20e8c6688e3d185610743b986991aea057464d4f3387aa3a5278fcb4b1596333c0568c6b236a2ffa6cbc49303b6239a565cacb173a02c40568c6b16962ffc78f8d9719953c7e6358fe319a23d5c7b64acb95960e0c78f4acb9596332c5a58c6b1e663e0c6684f6d86f23332799cc6b16963ccc6e78ccc9e672b2c1bc8cca95972d2c5658c6a9e3f332c0578bff1e3e39b41be8ccc9dd33ba4666837919962b2c8da8f6d17393ba6202846b1b9e40cc5ce814d1ed937de01a8e869b8b05348af4d9795962e741ab8ffd19a200d40568d6f17fd2b2e6cb8ccd15960dec6694acb9b2e33340b6803515962b246ef8ccf1e661aa434e870f16fa3bfc6a5835f1afe428c0038bff077a122466a8c9b1c3630ac6fb8cd11e62104407a86231b8a3ba2799cd97199a377c667816d1f8e402c08c8c2b082e3ce4806825d1e65365e01a8dcf1cbe334434d8d970d4e3ea46674fff8746400407083d9072e3a5a7fecccb1b2e333401a816d082240342848acb159239dc09e8faf19aa110c10185f706f61d742478cd29fc702c45a58f8386f233346cbcf83199610446cb8b9d1faf0f448844d979f06332c20880311cbe1a6c353808d0232365a7c1c057082200d47c18057015a2ffc8528faba27e1a627c1d02917393db60568bfe9eaf2d2c47787210d723dbc7fe81450c6a30aa736c4111cd93c7e1be8f1e9cff00e473f87150d5e3e9c6354f1f99a2333478f8719128602bc5ff4f1f8fce3c7c7a0c0b117393c7e6668cd107b60e0c6658e7f1a96333c1de8c6b08da3d047818c2a9def17546c285a90a7d38a67d481291c513abe0d482929d4b070c0174ea18bd6192a70ec50d208537e6208861d1f36110c1de90c29ae70d2c7a14d099cea3a542ca85bb0375340e0438d7299f7317c63b8ef5170916762ce878f19e33d5c3bd4ce5994233d40ed8b509957125c2488d2682130e7c0844555846215523a1c46d081a05241cf90ed1d421d0c00391148f271e4c643419388fe064a3adc58f0b12108a29ac7370eb614d264bc0331c3931961ab8c650f26325a63dcd7718c21c441c78df898c300ec8a34c3b873e3db2607c5790b1212fa5d6c58f0af60f5a53bc4e71401280e5d68a7713fe13845014a7789de13a453b4bad89e2139427589fc8f271e4c633849319111e4e247849118c10dc62a583710ade1dac3c94b5b80da0402578c13b1ded261613c826b03dd1f1e1a78f751e3d0ad64c282b501622d6a367c6c50e7d0ad65d68ce5130a31ec07c8af119f611cc1a782b51a061f1c0568c0f19e232ac0ae8c3b0d7b047c35e81470006060c3678efe82bb10747d58f3702ba04d47c14cf1930a02b4607806d175a339463d819500663bfc34c8717070234248e981f303b626140568c0f18f62bc467d8bad19ca11cc1bc8cf113f627e42728fd69a1b08742598eb9079a0f547744bad95e233ec4c28c7b016202b45ad91b5181d2bc64c28c7b056a340c3e3813d082214dc05680b119ca11046078b5b077a00d47574aef9eea3eca4c2d025130a02bc5ad4985930a33945778fe319f60ad46818411175a00e4897869b19e2397c63d4aef9fc633ec15a8d03204a42cc61d8411175a261467287c706a20e7463d811b201637d435483bd0e1e3cc407a8aef1afe3a92577caef15e234347ff8eeaa04b3f8c67d82b51a0610445d6898519ca00e46078c7b204a2d6c0289028a18704646fa5025975a0ad46818fe319f610444c28ce506fa39b46784fe3975a261467291c51fc51de620e88cf22aa1de27f1cbad1fc626147e38ce49fc704a463d4985930a31ea4c9c5171dad26161c18bad132633ec5ad80311f521aa434e8e5f1309343e2b0855d039a135a4c9c2b51a061f1c29bc4111bb60f441a790e91e623b5c2d885e50a6e18b215ac2b519f6101463d899319ca0f0c6878b5b01f200d48128f8f175a1c5405686a31c72303a687c0af0162303c7a68bac9327264c4c2c37919e10ad663d899319e20ad468789851d4b0dec6844985932633c41bc8ce50f8e3a945ad8fe31876105c4c28f19175a3be46864fe3932633c41bc8ce51d4a2d6c01a814901f211b43978bad015a457c6074ea593260df46784a618236)))) (q (q (ReplayFast.packedGroup 6 0x1d3605d8049027e097c1e580de8e5b10641ce46d1872e3c2479f46bb8c023e3c1e18fd28bb3122476145938a1a0834299458d83b6262a2c3c50b0aca1f921d6c5651f310e167c787870e1503d6025836901ea1f1a127c5110b29093619785e31f7e08fc31787010c59090e12f8049220108ee734906e845f16b47ee41f99d42375c2a141e9800a024a082c3bd148102d62fb901e812b144c1d0872c80e708340c684970a1a35dc6308d710e260b2470e4061840e44ca022c24b049e10744c7403f8c7e2ec2008c045151a004455f803f157605b47458ad700c22b3c13982770496093c05880af15362acc01c8f0d00b22ae405a8a770d66046474f4045957601b40088abf008a2ba404a8a9b00c22b3c125807315ba3ce455c811b20161aa434e810515ae235477d81d31e8104160368011157e0114574809515360184567807315ba092c79c8ab920161aa434e804902da00d41a88e0b117501ce0368011157e01145748095153601843a6404580222afc0248abb00222afc030806d0a4607a41bd8ad700ae011454d8acf006a01cc6e78b7d15ba2b848dd869a80e7015c01a8011157e09247ea81290d523bec6fa869d09120ef403940458a4601b40308011157e01140f4837b00222afc0368045020a09d41268277049e02b40358c2503f107a613a826903ea07a20fcc011157e01845678ad7008a00d413a8273049a092455982390746157c261902d0e321c843f386b906be12247d181ba820b004455f8045010a01b413a827304d209dc08280ad04823db403588bb1576040407c879e820b2bb42858011157e01140428061159e148c1a585910b1a0d4482c88bb15663db402783a90a42403420186f91d1101860088abf07020e0c7ad826904ea07d48128203151a01341a78061010e22ec0278105153600c40478e4915750416056806180222afc1c083831eb609a413a81f5204a09cc13b824b1566010410c809715922aec7c98ab902c6051c08e896480830e0c059401180820df400886b300c22b5c02080af15da35645594011808200440578ab280231b8c0308aed0022080c74040b58746092c1278f0f013a2634082406180c202d2082cab9028a466457040618a2e01040ca85910afe09d413483871e3e0df457281f109ae018429f40b5816a232400840b581620102037cfc523962952020c04115ca2a340198011040615fc134859304ee0dec1c08ad7159e37ec02b80b509fe176408282f515c201bc0ea8add1f1e1c543518b7d1575075620891671e6104162bf82690bb200cc00882030e321c5c3f38f8f1aee2b745748ef31d860e5c28b8d8120fe2a6a05ac2770b260104572837b1bf60e0456b8a8d006600445468057159e080c05a8ae111de0e7c38c87210fce1a8c35c8105077a352c54d80ad1f4504162df8070816b09a413b806f02022512037cacf0afe09cc2c9827704960ef41eb8f39082211846f68a9b015a058a020c275032a09a40f785910afe164c13b84dd235a010425e837906c6176c6fd8948808309d40ca826903de01042498acf09ba16442bf827504d20de42ed84d70859018626e857f04d210b42ae867d0bad01060208ae9235a09d40ca826903de27fc26e8a8d0022080c64b86d11b060184110806f0a7e142428b84d51d1e2bb42a689fc80df27fc2bf82690c3e0c042eb82b513c219dc50040618492276412589db0022087c56482a7058e2ae40978970808346b40ca8a8d0066004429182250e8a1b5c55d86a10e2635fc56790bd009e01ba008c1950b2215fc13a826900222b940f8804115d212e42488061235a08244e640618022164413a806106fa135a030c57f04d200440ca827503e2164402084b915ca176c2164041832a004457285910afe02d454d91a5020a01041be8383097a2b3c2a084930a2e3e0c51340418b2215fc13a858709ae145c0308541097a2aec0b68040820b065405a8a9b234a06341348275002207c457291ad1e92274413a8541139a145c26a84df139d02d6134819504ea00440f88ae5016246b405a8ab904ea09cc13b824b015a2aec559823902c6051c4d989b103f226d205ac0b100222b948d680b5159e04bc84440b5831a09a40ca827503e216442bf827304960d5c24984bd13b6239c2a081f90a2e08ec4eb4011832a410c00891a5040a2a6c5788aca80231e2c54d803720860044057838515663d5c576808f0a2e0dfc3528ee315ad00463c58a9b006e410c5468fa100220dec56b401195da144c01b818d150e090c1a6805707420e045678ded19ae023c0ea81d90d5a1a9437387170d760044792909b06de0eb4082822f01693e867d08d6b1dde2b3a3c5d04304ea09cc0588a8d015a41fc11c85171ad61e2c7ef855ea0ff2bb40568ab31eda01441d48f58a0872ba40ca85910afe410c54d8381097e02b41048acf092e20dc13a80b1010a09dc1bd806b008622ea826c08b0165410e57483810c722b3a814c0b1012940962c8857f049a09240d981b5009a12da550c20f15413ff601c91489fc711ac8484fa3956609cc13b824b049e025c55d8a771e962ae27c1caed098a2b5a7b6caed04622aca7abcab3159e44cc54d4f41891246ba6d5c2891b553cbe2088ea2907b013487b47c7895e1f1a418c20f173d20be417883107ea20f278fc387070612f278ec5f51b613ba68be83469d4b) (q (ReplayFast.packedGroup 6 0xad43e488128383028c15a81c110261c243e4c8250ce22082384c2b50146070440987090b860d3c2d488210cca209c56790008e13204c4118677104119b605581e485273d5444d41c18382028c15a834f05261c2433685c31f311c261a785c51f3119b67aa8f5b11350cfe198823e8527028c2eb82b505260cfc336890b0cf2237a336c66d05690cfe15a88a3113e19ac44841c18146175c15a81c1058f3d24149c3950a0214fa0f2cce3046230020e0c2b50bae028c0e081e505261c2405889848527070414982b50bae028c0f2834f058e332c1a782bf09f221c2163c2b5069e0cfc27c82c6867f0d3c66542a185421eaa0f2c34f044207947ee9025105a20fc149866110861ddc41582bf199507062eb80a303e20ad419f83950956150475781950a460d3c27e81c10ea313e466541c19136217442488950382225a27cc33518d90cfe2558103872a14fa051c5d7072a0e4c1a9875105323e8c051833f04fa09cc192831f0bea3c3a051cfa3204a0d3c10d8c9d0056175c3a88fa3204a0ba41c982ff022a080c14c834f00420d4466c8c2d031a3a7c27c8ce30146300448680aa81470e8428980590462028c42281030f9113e61ca855f09f214fa812c3950a853e8e3a882991f460cfc1819024a05b2b4c4d950258c520d3c00d9025236226ca812c34f15a53f761ca85010a813e8e13e82731e113c960ce8c9c8ea33c944138751056a208432e908310453c967928751069e1714192833f1f332b3c4d94f258ea209c41348f0993660d0a3a8c2b5104a208433486571046209c14e8c548cdb19b433988da8d2b12643a8869504a9175e0f882cf869e337a0f8c4dd072a3bdc1a782b50bae2b3c26e8f0903e20d541a882cf1e923d544d98f991e4637045018f2511293c8e47c84eb11c90b3e26e834f056a175c2b48ce30c9207c41aa8351068a09b414c84d7059e23e2324c39506aa0d4432445d789ba07c41aa835111ee370426b826d04f2175c5018f25068a226a0f8d043205a409415a84dd1e12410c81684e909860e541a78fa309ca2b3c7ee889f11da23842af8299067e071479181ab03e13e8e15a9043205a17344804f09872a3f9c7d144e99e1213a4480502d89ba175c816829d1136139c409504389ba0e5477b9042a0af137c2718820a0873c94812c4e109be2402792c333056a4094792502d8542175a792c4dd069e0d4c4808f4911da3d5429e8acf15a63c92812c5cd0569407e2e290018bc636c2213c4270fa507960f28b9e95f30d3c1a88af9098a2c1a7eec34f06a2338c2628cd89fa716ac25e4fa386a20d54269834f15f22bfc58384c50ad223da7d0c90111ee13a627488208baf0e546db85d70b5614fa7ccc39506aa009c68b85e31ba53e4e15a8dc720de3e162f18f549f0720840cd88689eaf081427f839506a615047ab85e31bb13d267a48905120219b444d4f759eea236c46f866911ad1f7633487dc9eeb3dd4482867512153dd6337866b12013db62f18f5b9eaa241c33089009eaf210c41d865d107d3d567aa86650cee243a7aac8a70cba227a7a4cf49114619a444f4f498cee19c44854f418cee236a792c1e70bc640e26abc14d1aad3c8e1ca89b30a85119e80083d908cd30fe35f86e3187d3c7e153810a9d3f0a646694e6b9cd6397a3f7ce9f0ff206043f74f0f9bb214fa423c031108d3c2627284e710450b3e278881e858f025c43887cd059e0b1c757885c9de7217416488709ddf23a440e84f111d90afe15f882d058a217215fc2bf057a20a274fc17702ea2242747ce8f105221b4166885a9d1f3a3c41582df11093a3e16282c910813a2e451886d057a2212732c50b1536399245ac8ad116a3a261a9835107f60fbc3d49009115139a62d884b69c930f6c23488bc859f1f3443882cf11452d2e043841b169538061378e009c873da45df4e419eaa0ff270ec46d021128b621f80d5088528ae06d911d01ad28a62558ba6944b07343c8855c9443106c81c4a1f943e28a4512865d144128a633186751459287e5148a2b0cbe287a324c27909ae2382240c4d709b21204324856093b703744ed906e887b0c2c21e4e0b80fe1fda303c28b0c0e35626ebc5e30b5219f4316443d887a3a7207fc3211c0900a6720802901fd360620e91be89370ec41eb41c18b4e070424d4d598ce20cda688c43d13bd32ae1838eae95db13c4574c19702d12b9614882f906792b86208844295bb3c8c05547fb820605cc60f46f18de21fea56bc29105f20cfa564ce0921b507362ae81cd0ac12afe24184d706aa00ba55dc5170ab92ae61e583d31c852ace6948cab196d2a6e2479056833f00ec0cf4a8d841a2b2a4bbc2c912ed2a1e28b8fe71b62384c681473b87861cea53bc21b0a8d134631484d094ab086c8ad46d18da2458a520cddb0e9a39d2309c4150bca1112268d0690da23442011c6130c4a3ae425983cd09a2008a513c3d50c5528065358a6d0cda290a4fece1321b92786137826b02d5276e8b780d885e7012c1e882f293b33dd44c949d785220a640dc40238436008a4e7c13b20a512b61ca835506a612b427b91e30b2926d630586171b6126ce30986251b6126c601a8f84931f09e413581f4931700e431490690a7e080c777419f8926067a464c5171ded1f9620291448f8f14348a2478b883a044a1d6c50b07591e1e14c81c503dd) (ReplayFast.packedGroup 6 0x6642fd40a383c6028c0a08119003600ac06f822f01ad0a8e01581190726045444288df0ff62012143c287120a19ec46f42878ce219cc46b41e39da6028e15a82a3050e159c051814103c60ad412485b5203e3d5444d8119069e19843a882490b6a407c1a7801b060e097c04c84db1085159e0a0811903c60ad400d802b06a2037c06b909f0f9222341f788908a0316cc1a7835307ad0a1e0f182b5050e227a27cc5b31bb90a1e14388da84af0d541a7908c8333066433d866511c505060a082570cda0ad41a7813f0ea112de1438f4111ad0a1e33d867912010666483866711ad05060f180a3056a0d541a784b7028212fc1a385b109f105060f18895096e095c33681e301460ad41a7889b0282228c7a4852719761e64409819b03322174143882c82830d541a783531122198c33a88a7113e17146eb861502820c2c5808aa1105912de336802d003612dc2b3850106120c2c0dd45678ace14060f184b7056a3d2432a8ed30a011956016801b1b1d159e0f180a3056a224444d86630cea229c6eb889e896f078c05182b50ace12dc2d8862d1122178c2fdc8a70cc6226a25bc1e301460ad427c88a3069e33842fd83551a2612dc2d585cd113d159e33685670616078c05182b5069e226c27c87648acf19b412b81e3014620b40a0865484af19b40f180a3056a00b400d82570ace228c318830906161a540d981bb0b6236443158f8511351a560f185671146028c318830b105a0c2442e834f1b921a5444a456783c6028c15a834f0dda159c1a38895156617e46704567869e0ad405186ed0ace26ac0f187090f562254282881303360664416830510b91bb63768709856a17dc15146ed8bee3b4c0f1889b01460d3c3b28501856a00b400d84f90a0a06e212bc50104ad159e65d85f9196d140615a80a3069e36b212bc66d03c6028c15a802d0036095c280863106120c2c2b381bb0b623db43154567814618c418582b5069e1bb426d85668ddb028c09d86308b9f0d3c64e4567907e19dc41d450184ae0ad4151c1e31e9109962dc84be84af19b413285010e12095c143c30520dd095e384886d050e1e6443680a30f5623c42d382b5069e20940cd8cbb0f9a0a8c2ee825709f61bb448288fb0ea6159c2e747cd869e0d4c3e685ad07ad1f3600d802b13b51eae1aa834f0f551c260518355069e1c242d587c189fe12da384c02d00363b4c3cc81b88a030994051834f1082140438488f1120a14a46704709805a006c6c88ed30365140613288410cda028c1aa834f0e1214043d5c5ab097d1c261a787ab20dd140613288f110821a5443642658cda028c15a834f005a006c31885a906120c2c28081bb04ca1c2441b87ab8276136a384c665061221a43328309061600b400d85a90a0206ec41d8695869e3c92132c66d014618c4184830b005a006c2d48501037618ac2f1834f108621bc34a88f50a520992280c355069e12dc25f8501215d1a562d480a30c56178c483466d83c61f3415a87d30cf61f6a324c65f1201136e5cb864886470c848ab4109869e0d446918c8b1a5e34540848c4884cb067465d42598a4e20da0f1c2b5003600ac1a1825920c20be418081e3072a0d3c0108321064a0c8c2b080ab03ca214c42c865710ad09661ca8355069e00841a88259068a09e419083250646158405581e509b6214c42c88510a96338a12cc34304ca028c15a802d00360a7414d829104b219b48ca8da7108220fc334883a8cdb006c015830301ad19561a781f08c932eec1038cba84cb09941a1452d973e338410b8cca84cb028c1a78021059e099417f83030eca14b414c86488a5b028c15a82610a5a0d3c670452d8ad620ec150c8e90a5a2412149ca031ddd09861aa834f005a006c1a384b704c206ca132c265059e028c1a780210eca0a4c1508649868a334c19186490cda214a150c35506a209b414c84d71f410a4e6e1829d1b6e0c3c18f834484cb028c1a7876500560c0417c801b120a035c15a89f31ac224041928655120d07c64188ce083c7396c1a241e1869e0084336884881470e540f880a30a7d040e0f1826503c1028e0f8834f15a62b3c08180a303a60ad41ca8355005a006c0138d1713660a8444a889b0d2a32740dc8dc70bc63b4c1494695832a066c7c9885c8baf452c0cb819910c90a861a78acf15a63c220f8c34f15a62b3c0f88cdf056a12ac64e82a1136614f47ab8cca85430ad40f8834f19be13e41a78acf03e2337c56983531bb2129c15a839507260d5401584ff0a860a8448089050caa241c1928db515ae220443482c91996087c17f8b9f0fb60454616811b18d90a8615a8395069e0d0c8308c6d043e38645cf8c2d02361f743ef410383e20ad41a783330542337c27c82a1020513e627f8f4887d70e541aa834f0a8614fc10d8fd2858f006c01580dc85430a841a78acf20590a861a78ccb056a0d3c27c41c187d622f2051c2c7014616a42e1839506aa0d3c00d8353004e00ac3d58ed3100209a468b90fa81470a8416381c10bae07c429182b5072a0d541a887090146281c2a085070f8232ac34a87c98cf219dc46b469591da23e4441886b08f20a1c15e85a70d29028e15a82a101463d6a384c2a101460ad47ad82c70bae0d3c1a985c50bc62b3c6ec42a181460b1c409889b056a1c24150889e8e1319d444842c78146175c15a82c70146))) (q (q (ReplayFast.packedGroup 6 0x10a446f43038856109c3e742e7803600ac06e82e71c3d0a7e1378e2c850f1eac40e422f850e05041178685053e26ac3d442e7803600ac360429f8b8608bc1ca8393069e006c015835101021ee41c482770ba236c42fa82e705d6037a143c2870102401c7024287828208bc342829d003600ac87a80dd0b5e0a1c19e419986aa0d444ed8dc1052505060a081990b6607020cec7a10f3606743da41c186a60d440e088b50f5a236c1f49009118d06660a081991b92113a0ccc19902820e541c9834f004e19fc4d5829f22ca02041f9429f82820e1c0cc867f13560fcc3dc90070c9238120ccc141056a11446e4829f02820ad40cc84510b66189c1a0429f82820ad422885c50bc60a7c0cc8841003600ac31885010606037a11dc355069e39a20a0d0830b5236b411d8141056908ee11d85c306aa0d4c160c0110c1d08ee3e086531082375c42e8bb10bbe08ec56583930056092c08a85a9072a227c26084dd09f6157418283490db60b042a5831c896f12dc44842c1914e0b0444346db91360b044404349912e0b0443f431d99f2049461c43058fc21f2c3ed831d0fb108ee2d486db10ba0e4c4208dd71356117c2f4824b005a0d24182823a869321042fb8349005a006c1a881b91036159c15f8cd5195e3344658850d073e0f0c20284691f4921762d488410f8217a412585c300361834415829f04d2176c28290f710ba206c2b382bf158521762d488410f8217a4306882b003609a42ed850521ee0e1c13b802b02023b9a1b8c02d003606e41138567057e2e5218ec31d06e11f064208dd70f81210642085e310b63644415485b90b60ad442085c503320044784485b9082171442e48419082182c42d80111055216e420861f10b6217600889b490b719742274855810607d2420c2b508a21f0642082b48bd30d541a787c08497092c2f4882a9083420c0a0482b8b8616a46d842bf857e21c4415885a86830d043d6482986aa0d3c891481b8616404a404cf8311d10c5618b83150fd10b661c9863d08bd0b4640d8817089a1f8a128c2d11146094442e42d185b221b4168884085b30b644144257868e095c85747f984e60a1a3faccf1121519261aa835304ee0a0c307455384fa0d12228c649121e154c483444f83321a2c15a444b8896238c44288088897113c3fc844b0fe9113e227845111791e7e427885507f61e7a744c8231b56203a72ec3931356117a517ca2f10391ff646887fd0ff621f26c7c34503c50a7e1aa83531b1d01fe03f829e9cb70d3c1a9911299e32404295883e84a3094416f8828851b16641468cf10b790c1618290129c3316c480f4ddd8b623726008901e9b6f14ac2b84dada03e3646134906491530d541a888a89b1f09242da85949ac3048460f482b85a220aa6acc5e30b523ad244fc9ab0a021ea225bc88d07d222220ccc4b71122227c33a889a828305040cc889083831eb445a906707ea0702331c01b0056397232ec27104fa0cf2324c6490cc6197446d46498c92235a1a0c67f068120de43481971075154e32e867511c5153e2a78837120d153e2a7855311ed344e65982051735334e14082751369332e46983ef1181201683383ef0ea222fc069819b10bd0f9e224844f089620141f388ca996f124c24b8d0498ab0d3c1a985bb07ad2eee45b8527116106be0d78264972f00543ef4b0b872a14fc7b3854295af06fc8bf426185fe0982567c0391dd909861ca854304c10b56482886905aa226a3e4c7c910492ace274881f11ee13c447c4aa190023a2a542ca2f033621a4293886c945f20942938820940f0e5400d8027004200ac1a888fd839a2afc2ae48ad89b6194c1aa835111fa149c476886502d213746e088ac91fb0d541a88869120205a426e8dc111f90056016801b004200ac00a85270fb509961aa834f04c920b61aa83530492464a414c82d05aa20a2400c8011de5280e2e185c50d0d276e456890111fb22b447b84e111d122b679184df09ca23b2454c1c909fa135a3dfc26f04fe07d23d6c8b50f5a0fe41fb88da8f5b1ec43a887be8f5322a43d688fd0f5122a645488fd07e222b2454c8bd07ee22a24d9c9ab07e726cc1f988bd07f6231a4d9c7b10f7e0fbc3d649ab87260d4c1a883df01e737ec079846287cf0d4c1a880f307cd26160368388921b168c2cc886a87e70fcc1f888da91fb0fb41f487b090c3236c6d5886083c7078c26d88a2845f136c117891084b30a84420825910750a86150852b0a5223c2466c3130e0d221622688cc906f153447e480b8a962142400c2d50586216a3eec28b06260b0c6ac47cd86260b0c19b47c9901e0b5440947ab91d2139c472479986aa0d3c7e9438d824a0e323b2c3971f750a1e19282868ea30fd4744472d86a61cb204ac34d01291c262e18b0a8ddb0b6451745fb866617ea332c66515091a561cf91288cdb1044874465980720d7a0e8c23503a1136e2fb84da81c30e8c0704655841a453a068c26d01a10e366c1838c803f019400f45fb9f8a472a23fc11f1f99102e23f9016874b0e9420545d78256436226dc2b509b63dd22b3c5d7103a203c0ce880a89b7159c14e82b5045e315426d456783c6159c15a415182a2307a2b3c8910cde226a26dc9070cde238a0d5c1ab068d0a1e1ca839304fa0c7c78e422f856a08bc32b865911ad08be482866311bd078e14382b48283) (ReplayFast.packedGroup 6 0x91e0948d56848b153c429854f10162162117c54b1a61078e3068db0833b0c743e1414f9a420f6c69641418a962c1a072c8fb0a9a215a00ac0e5028200540f1868d0faa141416340e5833a050400a81e306aa0d4c1a8837107d6174407286891b6a053c8048319096e0a2c11788c3119622fc4668874845f050400a81e306e20fac2e88a03054603940a780111b62177c1a8835320120c6425b83550d1236d426e8653045e15c43b3876f0e82324412283e907860f1c30188de848b22dc3ee8872845f0c4c458414f802a05040f1868906e20fac2e88a0306a60d440088db10c7a0f7c3d48355028200540f1837107d617441a986891b6a0a8c1ca819d0a7e280c1c9834f004e0f5c5168763045e3352072c141104a067440e859f01ca1f8c00a881310420a8c1b881e307d617441ca853f0ca60e4c1aa834f06a61a2427d8db50852207c40888170b8211e412385e105863354122878d0e4e0eac40a8ea307ad03961518371028200540f183eb0ba20e540ce853f14060e4c1aa834f06a6009c1a88145029e1a246da833907be0b8c072882510220b4440a82c3162e0f5c3b18cd485c70d640a780151112224418c83f10f490396145835901ca0ce41aa8141002a078c1b883eb0ba20d4c3448db509f60a8c5018653002236c42ef842b048e114416182e30f9a167c84542e3862e06740a0801503c6194c46882e311c9114618b8141002a078c32988fb11be0b8e0bc82e288570c5c0728395033a050429f801503c6194c43c887f02f2113458a82e286b30dc40a0801503c60fac1a9835106720f7c1aa85d10d1236d40ce88c3111a232c40b88bf10ea0c5c1458706867300540a081e30d1205141b883eb0ba2280c1c9835306a211840a9c63d1bf609dc6d8414f86720ef40a282a306e2050400a81e307d617441ca819d0a7e280c329839306aa0d4c01583510d1210fc27d8db5022e0f0c5878b0d18ae36c431e83df1a82223440b88c1029e05240a982e286730f0c1de814507b20a8c0a08395033a14fc1c98351087e118469b83db1a810c4e1f488d68547050400a81e306e20fac2e983130f3a0c4c18c835106a64024151819d115e22fc1f488d086330dc40a0801503c60fac2e882db87260d3c1a983d7019a110a151c339092e050400a81e306e20fac2e88a0304ee36c418980e906a20d4c804819d07260d54016801b17760d6434482d9087e36d416d82a30856032c0dc83c306a2330c65f8e8718c50a8e0158393022e05042f182a285b70d540a0801503c60dc41f585d106a61a246da8393087e0c4c0ce802d00362d140dc825f019610ac18182a316ba0b6c18c433981020c4e0a08371002a078c1f585d114060d4c1a8831307be37ec13b8db10c7a1a22189c56d07d60dc40ce84db06320c4c0df83390a4e13ec472433987d60dc427d88f68633067400a889b0a4e2252189c4db0ada050400a81e306e20fac2e8819d06aa0d4c19c83190626114429388f51b6a21f22b6c19d028228ba19cc19d09b60c740ce8339117e0fc4468433986e213740a0801503c6194c24b85270672060446b44db82821f0c46583f111bd11461aa835306320c4c4838db5110110ae0ce8141172d0a1e143905711ee13b440f4371872a06740a0853f002a078c1c98355069e00b400d8353004e45941f580b120e21a240dc82c7077a16b46da83d7045e110c09f8fed1bda0dc2163c3eb20e2009c1ca8393069e459404082c6833b067427f83eb828200541f3c68d03c50b564108ad711ed08be00a8141154106760a0801503c606743cc868c833b06740a0801503c60e541c9834f06a6009c1a891650d1a02042d585db04de37ec3d4419d86a616dc1a783d706aa36541de8141002a078c1ca839306a2150c2218a2d0d1a1a241f58da10406025c2ed8db51bda28a413687911596200416a87c909ce23ea03fc01b0056109c06b401582820f9c26d842b0d0a0c9411783bd07260d3c00d802b06a2109c22885790b6e067406b8663213e02048538e2b07121184089865100fe080c6f68e0505d215b400a87fd0bc7149c46b88810ff61ffa2b6c2bb09ba0e4c01581130036035c07b8443072a14fc26d86850ca615b40f790e517222f345e9846b10c115b62a484dd121a136c329802d003600841a881b922363a2405585e3101215b43b487670efa1d0443186050bc2220a2f1cc67198233145a38c2917fa307471e407f805a006c01081bb00fe31ec88d80aa833b0e540a0822f08a216dc29f842707ce136c2158685064a0ef408c8df50a02096400d802d0a0206ec2f1833b02762e646d38567107e20cc04181ef07f6429c0ce45e386a2381414f85af9be60fca280c2ff202511460a0822f07ce136c21586850b8a0e4c1a7835306a20f5c22180cd002236c431e83df07e510ae1f384db045e05041ca8393069e0d4c2e185ad0d021fe41eb8443027e04cc0088e231b610f9e1178141072a0e4c016801b11be10ac48585ad053a24143748a590faa1a042ed842711f620944d5891108be157427f886d03720f9c2a588f103363322215c14111be0d4c1a8845111964024215445182820fbc46f442b87f61f0a214c35306a211741ef442787260d2606a844318a90d0600d802b15ca1c3218ec7bb0a4e1ed2117c1c1045e0504340829d064a363a12bc34f04ad0c0e18188b70fbe)) (q (ReplayFast.packedGroup 6 0x20e40f3852b11f6386441481b3047606640d5832101fe0b9c5698168835701fc0cb8025028213dc41c88f703ce14ac11188fa83330e542ae8015069e091418c419780fe065c12c81e6832f01fc00d802d036e065c84381aa832f01fc00d802d036e159c00a85ce828301fc12882570332065a03fc355069e01fc1c38081028236543d6414180fe0e1c0418015069e0a4c66f407f86a201fc1a7838880ff06b445485c7002a028c1a7802d003613dc6708011028207040dc8169193a1a34542850111da2074468880500fd06b601288f911a60d4c1a88ccb07f640243db41ab84920054051828d0d1905061248393038205a41a44025804a06b421381c081cb130c2a680e5108a0b0c4244025835a0924261801501460d3c01281ab0c3e26d41388aff210a12ac0a08cab0a0d06b6012885b035906be1a781ee835b06b40d78025035600541a78cdf072a14fc2558097002a028c34682ff044106fe0188795168106be8128025802a0d3c0128ce0835b00940ca41ab837e13740d684e90353020c72a4195802a028c1c9834f003600ac06f80d7010206545808b0302d2110c3468d291c5632240898473188e047c3e94195802a028c1c9834f06a6045484a83d6822b0e542d985b70a7d009608a8523004a005405186530352240441d81af10d206ac2748195105236ac482886905760b846a787da832b130c291811503522404012883b035e06ac2748869002a028c329878f0f021b740ca82d483570d3c28181aa835304541a783510352140c0418388835304542618015072a0d3c0d4828f1bba1574150824503be2c140f142a1889e26ac18083211c0a0fca147c1150a4606a4012883f045e3864421854b03be20cc0b48750844708bc70c844e835304542918355069e06a425f85b7038106a608a8025035220fc8578833084e1d420d4c01501460e4c342868d064a06a417f84431cb60d020d4c01501461a14346832506a2381414f85af05cd045626181bf022a09940d48507032d06a612c8523044609640d482590a460054051801b00561a1434683250a02381406b428d8b6a407c2274265802a0d3c569801103c509461ca8393069e009c16341e3838205a600a80a3069e0d4c2d981e307ad04560b4811483df0b5c0e041df802a0e541a78fe7160d05a600a80a306aa0d3c1a98ad30581045626181bf02d2065400a80a307260d3c015825903be07bc34682ff022a110c6438c451a4e047c5cb41ef802a028c174868c83bf096428380830a4600541ca834f07ce0a643c381ef0abe09fc11280ad1c1607943cf4169857606fc2618015014609640ef8ca50a0e05a417c868c82d30054051865302d1077e12c82bb037e009426180150146194c0ef8507035205a6456890b02d221b20efc259043200541a783511a3e2ee40ef81d30106335c5b041df805a006c6d74025840600940a081df0542079e1a7801519c1077e0128203028200541a78ce103ce083410481de83cf080c016801b21ae06ec11d8a8c83bf00540518355069e0d4c5628cad158e183a0dfc4c313b5065e00a82ce82830e542a0402584060e540128543004a05040e98203002a028c1a7801b06a6182c0cb84e922a612ac57f9038832f0b8c00a80a30c3e182c1018395069e0d4c0f383131bb238641388fe7160e2b1c8428197106e152c43740258282074c101802d004a077c82081be8477080c00a80a306aa0d3c00d83530c1e0c245818099041e2a8a0efc1df040605040e98025045e130c00a80a3072a0d541a78353120208ec70c855d121e152c583860f1a2908ee0e9802d0fea410466a41df840600541a782bb037e077c3fa8ce083bf080c15d81bf120205040e9822f098600541ca834f1c321574487854b041a34c20dfc2030282074c01290af032a08bc16881bf002a028c329828f03be1b6436f87530f0616f42b9859b0b32131c11d8e1904a222c42a588b884a3034c4d9423b840600541a788b718aa3ebc296402584060b440a08355069e20a460784bf04ca165c01282bb04a230ac7474025851a009411d428d840600541a787f5202221aa012c0150146194c576802510da1e043b58db684770054051865312022ba4434422f86aa0d3c00d857f22a612fa0a0c203002a0e541aa834f00360afc0a0823b045e15fc57e8e7f0a06454a117c2bf002a0d3c117850319bd08be0a082bf002a028c3298823045e0a341328e88851b208411d88250a5608bc66a8015069e2c0c10180a30ca6006c857882d0bbe0a3440982fb013207c2117c015069e208411d88250a562c0c101825701460d541a982df059a203c40885b904ca36d4256822f104d08ee10184c3002a028c1ca8355069e006c1a9823b1052140c8a988211c321574413854b160e34c43078319841a34520a0c2bf040600540518395069e150c0a0850315fa2bfc4da4141872a080c2a182e3003605048a9831282832084261801501460e541a78e19136a15740a08826862700541a7820515890b8e00a80a30c3e0d3c5798af513690afe10182d1035b137400a80a3072a0d541a7835309d2150c0f385b10c3e06b41718fe7140e26d433f8db5057e2bca171c0150146334c26e8af9136a09a442a42d189ba080c1ca8393069e009c12b82c781064592151c35306a210a480487ef0f2e1ec40bc87a485170e4c15f809721a5) (ReplayFast.packedGroup 6 0xad419a8aca856314ec36842a384261804095853485433eb4651429781721e2c67f4293869a10147c49158851f18046dc428d825e02e412e822285173fa46a442899fce35b40f04287825629e2139c0d3037109961178422802b00545a54261802a1d5212cc0150c25095e00a89fc849b0054126415d802a05720e3c015038d039e00a80e6817f005405f40cf802a033a12ac0151a05094600a8f0684970054380407d802a01f20d3c015034d091600a8eda8483005417840c1802a030211dc015117508be00a85e4845300547de4223802a3cd20f7c0151ef9079e00a8ee483c700546b341a3802a068a0f0c015073902f600a80bc805f005401741df8246307a011c21b004615120e7c3c306b5072e1028e80838301fc26b41b3854a3a920d7c739086d06b62f982b68357144c20482a70d8a02520d4c203192d06963518f00833b3cec56e419b88223a5a0cccfaf07a204f47c88dda832f04f47678dda832b04b47314175836e06d40c885bb0b2905a63bb868a82a7146476b8bac829f25040bc817502e224620a0c13d1f5e021420b80f0822f047432a4115a2da33a2078c0150172010c79b811304ba05ac4f080e901e23bc40d280d6800701641d18e9300063c32084c0150266105c05c825d1e6903fe4f0917b02d503968498f028197005419587010561028e180822680ff00540e581cf005d00b633e823e80570054727903104c5009e1ed839f08a5009608d8ec113190086010811b1c1900864018c1e803733f40ed8ca2802b032c00d8597004a008429185e907260d3c1a9802707ae0054516802a802b006c2cb80250042148c2f4802704b200b42e18015072a0e4c1a7859f0b4617fc47488f510ca092414b8db114b217d42ae88e505de152c68a402d8036165c01280210a4617a400a80a307260d3c1a9867d004e0f5c516802b0b3e168c43240278036009c47885a5116d009e00d85a1004d00ae00d88f10b4e21b2010c01500420d3c66e801b0b2e01fa013c59f115d0086012801501460e5401380210cfa31f45034021804e0e54010801b0b2e00942e1801501460e541a884ff144a18ec7f58db0804f032c0138395004314fc1a78351002a3484224801b06a60f7c1ed80211195009e224801b0b2e009400a839507260d3c1a9802706a213fc1ef91650bb602bc4f0823d03ca1fa4427844d109500862cf88be8037045c0658025002a028c1ca834f004213fc2e8853f005601fc00d802d01ca34b40a780cb01fe0fc41f4819d01a62eec0a040e5872a009401080cb09fe14fc00a834f06a203941ed8d2101fe11b464140e5802a028c01280210ba2170c27f802b00fe006c6d885df09f6137406586531186232c45e88bf118211a429384790c06126437f878c8037045c00a834f00360d441248af721ee2bec56283db02d101fe01580250b86005405182d9002236c2015c0250b860054051835306a20f7c0a989aa8043045c012801501460d541a7835306a200841ef89ab1bf618fc340826f09a60a8c2ed8c870b560a1a010c34f06a2009c1ca839322ca02bc0129071022a045c2e1801500360d4c010802b0f5203942d683d70bb6035c099826904da04fc7048db1157e118403f8d2f191611b40844117804a0d3c1a880830a0a0e22072c0110a92032c01285c3002a028c329839507260d541a78353004e0d44016811522ca134c3d480af0b5a0f5c6d885db084a177c16c826d04d60a744f082410d1236d40f081e5062a21444298857101a0394303402d819600942e1801501460e541a7802d00360d4427f85d10a7e06e46d882d9022e32ec65a8cb907b6053e46188cb0a4e22fa08bc015014600942e185d11b620b64016801b09fe06e41ca80cb0a7e0e4c1a78353004e00ac2b38169029e0f5c08b80d7027a1d8c114416990be22fc0cd8816829f0e54065853f002a0d3c1a88141150a053a0a0c8d107d222ba08bc2db0197009400a80a3072a0d3c33e8e5d1356050427d855d019609cc13a8b0515f6091422580a90481032e012814109f6137400a80a30cfa26ac72e824b0d06170c329839306aa0d3c1a9802b1056183c0b485df0c1a1ea40ca8245076e112c08b8d2518863344092830501960a2a0cac015014600941ca867d028213ec2ae89ab1cba0d3c1a88d2b1a4639246974141802a028c012867d135616a42e181150bb61ea41348168822b0e541c9834f004e02048b240ff91ae237c29388d080ff0054051839523c5009613283e7002a028c012807f0c3e187432e81af1369009603f839501fe150c29f8141032e009408a81a91565045607f839500fe0054051853f0282065c19285c50a460d5400d8027004200ac1a888a909a62afc31d82751b6204540cc8194804b03fc1ca807f002a028c29f8141032e0c942e2839306aa0d3c1a88afd004a22a4269863b1b62045421f8d27060606661308e0505cd009603f80ff02820c94012835506a623ec433819905760b24702887f1b6a04541734199804a23e400a80a30ca601fc0a088670f1e1dec377828911f6166412a419780fe148c01280150146194c1aa835309ba129c27b8db511f223ec433887f0bc20b242ce414185220e542a182f9161503fe00a8685014501fe012807f028203fc28188a911ee20e4472852903cd03fe0a0807f004a00541a7802d0036065c27b822f11ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc5c2813d0aaa148c6378b3f1aca33ea2aac55518dd1bce0588b848d27412c5d044f59aea3b8434d40758b9a076c24880750d2613d22aacc7518ee15545f446ef9bbe33e2376cc9315490a5e61b812f052d054604481508dbf050461941cf839e2e9a36dc28f159513a609884e8865704fc195466588c6119420c841b0cc90e4e10c90e10276097c0c8839303691b1615386c48db310740f046d18ae200ba1b9c63f1c2a158c1cb83731d2d1b3e00e804f1e2e1e2a100c11b1669042e6f490fe820f0a9c0a3810b0d663e740048007020e0802158c13d05623eba360c63f0ab90a3e286828e8d73076c88346b180920f5a350c3430a0102860a380a0813f43e404f4683835a442c8064681823a051c7ce8c3f0d6519fe0a386b71e9519ee08e8f148cef046c701467591de0f6c720467189de298a337c0331add199e1de8eb88ccb37cc74a428f823e1024106828e8cc716c4713466181f231da32fc12b024a307a2f9c98f1c49168e0258e271e4e168c06f45f18be217ca2d2c2b30be216920a9c0d91e4e1d3a07ac2d501ea054c73c465780aa014c18b89e8832b085c0ca428f8cae0a3a146c41d0519196e20291de8caf0a9c3674655806e3b7476845f38be607820c7c25f043642d409884e9031e2eb439982ab0c4a0c3a274c25f09d110d630084971ee610d4389838f205d10d621a8f728c9f083c325c8c5071e0652324c6b922a1126e778849b01b11566034864f0ab118f68cf8aca8c4f41c43464613891e2b3a307c3c30a0918362f491a08c0f00d46b74605913a1c2a2f2c20f0bc9054605c8511067102760a8809c8c07384412e80b702d505a6615816888a709dc13a806b04750b5e16b84528bff0f0c7a645fd9d4e250a2fac2a50f6517a634683250d09091e01882468bcb23ac6c645e38c9e242406f4195825a40ec0ca45e18afa476a2efc0f90fe1175e20284268ba700c481045d1825242da12bc3d30796095a2e7c6d70d4201da2e0c63313be12d41b445bd98d2331c0948b9a8b4712cc6d945278b4632cc5d942dd8a4e0b7452345bb84163c7a2dbcd731ce516d6750864b0bda07822d7c20309a1140653985010b5e19e43338a808b5f14045398a4f0cbe292a2d6c397082a104c81c853e8b4b134c6cf808903c114ae885852a867345a419c4021811600822d1c2bb1a25167e08d86c889a342ec268435386a63202293c6710a4d140e2e2850280474674011459d85322152065c6f30195166e0268d0889a304fc26845999926386a240c2790901165e2e589a882bb02240ae458d98ca1e4a2b9c57b0b1218ba140c271050207d22b8c0c706390a2628b8085051115b618e8fe08acf2b2c1058ba08a9f153c60c8c85028e310a2a7c15117da05245ef454d883228822a0c66f0a81152e5378a6d0cb6290a11cc23904d6176a2a2c917132a26622a0c6750cf62942296c32d20d914ae3bb907d1b3d14a6500852914e219dc52345298ce219bc3348a448a4f195c3378a488a0f22ac46c83f90f5d141601c90ca846f056411b42bd946228dc15e8a3c865b0cc419685608a0716cc6dd42cb859626044bb89788a0329cc6cd8a6b0cc2290a1dbc3b70a0213c44d04501934a13b44d142c58a0228343768a35058a28ea037cfc500de2a0c332866914a514061998d99141913a605c804923ca037a0cbce99032d136e358809e89a717cc15944c78eee41f415944c3808604bc04c43e184fe0f84034433586623efa172c5fd0bae0cd40a2918505c906c60a68127036112fe6d48fa68247048c20488dc848f014412344b780763dda256c6ab1af237f43528729025205341d390c91e7a3f8a255c5ab0bb512661108546890f42b41ce8263144911e62498ace888b21ec1ef8413088911be75e90d088a310240918fd8889f105c12a41b188de06c20a8c14d02a110ae02c842a889b095420a82c1094612c4543444b9c9a007a144c2cf051110ae88b8ec6885346ac7d38c1e86db0e7c1b644278252406a1f5d0ad07d50fce5788e9c87d71d6c211857d097902ee05d80b908450f9e040894487af022405c802e8793135c1e3d1d70abd0e5610e839484b702247a981e08187076c65340bf83220124043801f0a2206e405f80c3018e096a1dbc97312e213ac4ba43ab84d209d40fa9152873b09e43c888e0872b12cc6b543939b2a450a1b8d11115950d6e1018ede86b3064482042e983220ba21aad0791cf242d2011ceb907aa0f3477584b300450d4e09481271a350d460a290f2869f18a453b434981de25121a0c3d31e7d0ce63a690b520f243c2179c3d105e63c0a195c3d104b22902188c629027e086c12f830f06220c7c15c431d802e400a16ac51b05a90c660dd87bf05090c561e283bf0e910c4e03f8abe86130ed41ef430589121962181c41503c10bfe1e18c0485f73a6c86242f18a2e3852177c137082e416c221853b11423d8a174c51d090d0b9e2088d4907910b8e01a858c85c338840f0403f859e00fa16fc08103310b6e0ed82d9831a357a14bc297186d096e12d8f86839f123c0e742d7898623ca16ac41b03c106ae09281aa85a3086c84e42cf8836147c0f042cd820a3cb2164c01f0a2109f6141827d02c6358a0cbc085032d0b1e31f91031bc5042e35f86e302150b0e2088d49010a08a428f813d15723ec2160c5171d850a861508c26857f) (q (ReplayFast.packedGroup 6 0x46414b810501622d4c5a88405078604ac3868acb20a62d0a0c7c29701160d2c08283a90136063c21280a10282273c56580b116a60e4459a418f852e04140c784db87860d220c7c3a9052e142c1a5810501622d4c7a78b50800b026c26d86f3052e151c208914102da136c2a3841103c200140c7803d075214cc61b81471e15151e002818f19fe0df47b48cec800b026c00286f28a670ea42a48f39026602e484786cf005d136e04d84db0de513d604d86f289b70a5c2e084d39bbe0a5a0c7c297020a063c58e43fd96a63da45a7428d95e20a321e7c14d21d50e168ee80a0869302c45a84297820a152404d8297169a07941c38cdf208e0a8e1be8cd8852f0e041c1829685430df47b48ce6852f04145aa83790af9072e32a8ca283331a9c15141058332041404d878701160e1416d41998ea604160828c6d0f0e04140088abd0332072c6868c5e83970e0463a83790cc10666082838101360de42aa41058f0e041426d809b0332336c050813d1dea41747d7820302120f3a0ccc787020a03e402883a91c7a066461684c30396087464e41cb8752152404d84c3040607947ac4199820a33840cc80f9075211cc33f8c2d026a2b2c0958f150efa478466e4199820a01443918c9c820b041414b838103963bd42598eb9043a06641bc8119077a151c7d985f7054218ac67a42a19e2a03e41d484730efa10dc0a287350e721c5c395834920ee0ff20e5c011020a0a5c1c0808509b601b41d48567039633d46508adf19ca35940198a091416339c0a38cf301ea107461841cb81f20ea471e8473070201445788acb02563c543be81450542072c27a429789b60e045d383790d2504163c38105052e0e040cc8cf506f218aa14bc0f9075238f4239838100da273c565812b1e2a1df40a284f5052e273c2b2894f200e044c8258379185d044e09780b90226134c3d944f5986a3eb467e41058f0e136c2b38381020a01442994105808e03e4028806d0752026c71e8105159604ec63d82030e4e329c27a8d048e4f1c9c652904b06f2327a082c47301f20ea40958f150efa05141508105052d1e1e0368785813602ca3c1c67f1869159e04d8425014114ce67b872319410d261bc834889b714cc636808b09b60e043c183790ace31d23c1c00518ed14ce07c83a90a651e0607c84731c511b5604881378daa206204fc1271b9604da002c3a90462281410780050002027a370c73320190a8e01b8fa68397072c3708d74820b1804095847300663bfc34d87370546041421b43d7850609c4080406b811201ac1eb477d8d6e1e2233fc11f0cfd1dee08f81471ce238fa3b8cf970d663e723b5cea91d1917068db8cf6831f46dc5ab40238046063a21ac04d0b8103c609780f0813b0e9c04e4213842610d22ddc1210b7515fe1cb91d48aef15fc2bb476395e20422172c12b05c903c604480f082eb43dc0ba40bf8b0602fa2b3c0310752412c56d80230462144c2b387708c57412c673457da0962d3a2bcc22f0c5515de2bb857d0af23cca3aacb791b0a283a035c0e700d514ce1188846842f142c2b282170a651c361a583a90a161c3226dcb850caa317a1a4ccfd209e33a206cc4db069203623a7c4af07aa389a393c0510e470ea43a7470d8e463dca36fcc7518be19866b28c6e8b9333f4675842b1286105c8978718885733f4675842b1869145664f8c270856328a26dcdc316f2036a16fcb4f16a610ac59a4137842e024a050c2db0de6067c1c080a1026e105c7d781411e6e097457082f723cd028605883a905be028401980f90ec60ea43938c2c814302c416f8faf0406028459a42df968603e464e8c27006a17220cfc19f05be302416f819901622cac60084db23ba302a26dc0350a2a452216fc19901620b7c26d45c9828e45aa16fc0b10332417408491dd20ba3ebc10183cf15960b7c59a8d93186d0b7e0a382df16ae198401a916a85bf0ea416f43cf87522b2c6708c2d05bf142c083419985be15241e7905d010a04f40cc83d1200e130472882591c0a194475b850105690bbe23686c8833f0bbc6048bf50b9202c45958c0101f2076c7d7820300ee1a6c369819e8b9330241c1837917ea2cac60180f91cdd0bbe3bd80b105de136e1d4854916aa337c70784da85df1dec386876b07520044177803b0eaa076c3038a09028a051c36f84110b9239da3aacaf107522b2c7d7810904061d5459a42ef875202145a680f9006637144268cdd028e08a41778c2c8ed70ea45a1872719391c36386834703e60ea43be85150ed61c9c5ab477d969a33840ed8565092227fa386cca716861c3464e477b81620de43bd8ca516aa33ac07c80331efe38e47d58cfc8ef71dec09e83d1209639445a7866f19d11dee09e83d11ca21dbe64f8f6919451dae2b2803b1cc91d8e0a3884c8eab144c08344db80a2136c852475387521c9e02887268ea3390c5e4474f846235a46ae474988ee42c23a0c14d0e811bce37980b28e83051c5bf47278f0a4292083c11d020d1c368ae8d7e80eb00cc03a46f3870e2dcc379870786fa2e82379d04b174d0b6e63882db06f62e145f4870701620e04379470782821c0660f86ff98de10ac63946f3827a104472883bd18de2cfc6368773006a3a122fec5fd17410b6e6388c750dfe1bcc5c28faf027a0de45f48203167e31b401a914919f6124c16d46ff98ea) (ReplayFast.packedGroup 6 0x5b415789cf159604741c4868312c90abe1ab81f3068e2a6c4dc89c508da0e4210ccb570c0e33fa108c0b1004b026c0598025008e084410c8383173d08660028bab070e2e9c208816d045214741678a9f175200441ab848f031e2ae45bb8f310cda39a46d28acb044e3fe48bc4211808e00940028bab0022026c5d2846d029a08645bb840d04221c1a12ecf69178d088e01a916c82d704fc3a6861515c1044e20b8133017218d479c825d044605ac1578283022508660448417026602e431a8f390c060974111816b055e0a0c55c41cf88ee14a20d9c3db0209063e04482e4822f1d3430a406b8922082464b4047808e0094035818f069233dc02890a50c0e1a6c67986bf0dc61f9c6bb8ca1139e057456581171861063e012804700d602c402391b5004a01ac5ab8043236a11cc1ab809b08fe2cd40978099031e2d0c10c815d00b9063e021812f0132080c6bb8c6b0e261c2c56586e70a1a063432d8fcb03662d4a035c35706962e8c5d48473236a0f0c58e847f16ee063c0e7870b0e2235e47968acb00d613a4201841d0f8e2e92035cba308fe2ddc8da8b1d078611cc5c9806b007610745d2837d0bf9063e5d191b5070e2c72035cba9172635dc635871315961b9c82482a51b4e4532023c025008e2e8c058804719b62d440358cf31cf61ad438d88ef020f0de4673406b808e00945d18cdb000a33e41bc838116a2014467b8ce7074601ac0ae89cf18621a04565406b99ce0e8c5a88adf0022026c6508ce500d600cc50481471861011e1c280b1070a11cc04d804719c22d3407c8043020e33741d38f151cf619fc08c812b0d6630b404c8acb0dc602e410180f1026a126c64e9007031a425c2fa8fca820f2d346708473031e32740838cdf068e07cc0ed849113e9063e0ae89cf0db630b2083c033020e054e1bd8cd8820f03e423983a3031e19fc616404788e60b645ab804719fe0534202903306f233b2023cb5701f200146858aeb008e11cc0b68011059e1af461b80b90db204bc7d6810702a50b6616c816d07020c3c4e783cf139e2b2c2398426861f0de41d48051080e0c3c3b740758ad601d2203ccfd194a3dfc67542d9808e11cc002840716b203e41c08d070d7a30e40ae812f195202640ed849104060b62203c16d08e6101c4e78acb091b0f3c213446781f21af2213c601025608344cf4407880e03e41bc809b00220e045488fe5169e01ac1a683a3166a14343b84407870211cc1bc842700a2026c1c08473080e1af41878011184e2b0403544279522004404d806b169e2cd40a3811f0671101e5738011013633ac03583a30f050f3e117843487532d4c5ce8b4e8723006c5a940e18c7e03821c2c025173e0e0c3c2437f8a3e147473c836886731adc7b740e181c23ffc1cb87210c92118a18aca7f11fe15e2187c0331aea076c248869b0da61d12156c473000a2f54592814d080a40cc151c379178d063e20e83a301f2397c4268699028a1c5c8aa8467119d009601282a319ee0ab4670818f19da3da47368cfe831f0df40c742e5859e044a151c0250546377c67042a3870600945ff8b568227105c0448ab921dd0096012818f02260a8c1be8ef919d63da47368cfc85470e1c0c74113870e377c77c8cf4805330cc3038b34804b022c1568029022620c401282a282270ab40898c2c80530ab4089802904622d32014c029166d0ab61c1818e852f00142368f69189e2d9c07c859e8527316469e8b6d00623c32118c11b03c700c48b04195800a224c59e4193800a2ffc5b641138112063c0c981e307062b4c0898383017211cc1188acb041e065482f8403080a1ab435286ab19ba1bf46aa8dfd05ca0ad431f8463028a3dbc1514231884a022c85a84e903e20ef4201842683c7063c0448383238e327438f86ad0dce078c66d8f39082e0784152850920a9078e64e91c708e604a40f1834719be12444c38acb0262266a0f1c12908e61c7c3558d791bfa1a943948d550d5a1bf45668ad10172001426e837f19b20f3c7b78cdd028a10748aa8acb032a193c4c382e51e5a101c2b7848d062a1d9a0e5c3a3000a04a41498de71a5e05143bc4193831e00141c18ce28227044c66d418f81161e12089c41702120ce428e81e080d7022403581e3059e041e28e8e7880d7389c02580b903c6147425c85b901ba429c0c9806a820b0dbc38e873107fd00a607c87f2800b04140028b3f04620df46378029208e31d2014c005020a0e1c59f4005800a041401481070692022c04d8384820f00a4082810708e60a5c1e180b10752063c59a4107800a00a414b83570143026c030c4c30ec62bc4058828d00bb02e4097804301e2126c8039097022500a6002829701361e1401e80a10de60e4403084d30c5204fc5708165020e086c12f8311005240f42f1830f055a01742c04107820e29840e544d3875230c411881471be2402a030c01120b62b7c011806119410e4604d86f30c7a0a5a0c7c5130ef5041e0308c268143134c27a4005820a001405080b116ad02862858005011604141d4809b031e0e4421280a11f5e41741018acb02ba02c40838b348723001414b810509b600140588005031e010c14b850b02da0d5c08283a90a922d44239877b166a04bc7d680b9083a054c0f08d8b175a14820c7c08b020a026c0c78391084a02840a089cf159604740588b348723))) (q (q (ReplayFast.packedGroup 6 0x1ee01285170046187c2a1853f04360fac0b681e080070e1c012802f0136008c0b2803d0a2e0df400188c9010203646c58bad10f6343c6668181029e08640be82ac8007026c0118165004a145c30f85430a7e080c10d848907d6000c0f0834720d61d42017c0250a2e008c04d802f048e08a41c388c90fa2403c1c882bf111e1e8a017c387004a0e0c04d802302ca00bc09f837d0232145c03d814701f602841a182bf0fda078207dc025004600bc09f809b02ca0df428b8ec3073a03ec19e826d1fbe0f1a07dc0810a2e18742a1813f1fce37440f0807d018f16b4110407b8a2e0b341468efb1f8e122435286ab05823b8c6fe82e5189a06c461e402f870e00f4011802501360594017837d05b201ec0a380c712d625a41f880811225031e08e811b070a334203dc023004a0e0c04d8165005e0df428b82cd051a01ec05088c906860b9444c81e080f7145c30e854306b6111a017c383084a00f428b8fe70a4618a4268837d0a7e111410d82a1028e110c223838700f602041cc841501420e7411d840b04ae00bc32982b908f6031c1868a5b05460ab407d817d139218244e042ad923e24841f78922854725ac4b683ef12d10a861c1837d0a2e0b344c5828d98863da46204289858218741b1844684f3145c8de863f0d820ea427d868a84cb16c423d84bc842302c428b91bd0c7e0ea41c4855d04221a2c26786170bb609a4144426388b225120c0c14f122606044b3424790ee18fc108861f0c2e145c059863f06fa343c1d4858f0d16176c1378e091c8d084628b855d0a7e1a2434284f7053a12aa0d2c26503c1066630585170eb6108c1da837d1a1e35641f3400380460d2410890370005064e512839d1f7d04be7f381e108a613242bf40a188260f7c20a85171192010429f843907cd010651282630afe09e43c84023804a010401180a118fe0a341bc800519f234045ce8cee814302840114105800a0a8469540f5800a2db47b48b6680b300146e28d00804701040448025000a026c011812f0326107415180b90e9e012c36c838105aa146407a837908a6041407c8a9716ce2dac1dd8e79074601641ec8eb906de2d240cc8718820b00940208023025e064c15180890db214641bc841d01720e0407a81a5025211cc025809b0112114c28c841d05aa1d3c05c800517fe2a5c5b78b67077639e41d1805906720f647138145020a09848aa88cf0b9617343bb8c2b0d0e2dc20d2c023011204bc01280410546064c36c851906f2107405c8381048e03d616a874f000a2abc5568b2517ae03d41dd8e79178e0f6475c83a31f922e6c0d28720848f00145b58d390062397c3b9869883270014020812f00460a8c156837903263da41d38b67048e34e20c9c00503250ab600282ad179d0a8e179802283c700145928bd51cf61ad438d88ef054504be1c1802380820014011812f03c634ac5de8bff16c5078e00284270072126c80a85df0d36078c10182070fce04641a990ff0b79126e6ef8b6a884f00145e791b516490a863038d42839700145b386071a79039620b808903c20d04072403b800a109a011c12f00820224012800505421b642848023007634ac5de820b039500ee01d8ddf008210ae0028cf8807700140208baa8047022436c8509083a001401d80231a5634542748cbd040e072e0e5837d1a45008e04486d90a12377c5888b131a36008c7528cc7054a081c0c68d5b1fe900ee20e8005155e2ab45e78bbd1766008c8aa8b9b028a00ec1be8bc71f2a39f2150c12f00820014150842b1a560df4203442b80820014215812919f110ae0208039000a0df467c83c31bd61dac69e44279a863da469c42a186fa0972097c02520b6042207fc517011207842108251017204bc26380fe814302840124041804a145c04481e10842094404d80b900822bc40308043025e131c1ca80ff8f660cb407f4041813601043c282a1004a09442138ba51bbe3372213c2a1173a0df466c85ff17410a863c280250a2e02240f0841704a233cc01285170112078420b82a0880f00146978b9d1a45064e0c98d4287fb11b42398d4284bb001412e8bd4830303dc0c0821887c731746a38a611a6505360a3814d18b10ea61a1829f159218fc2328463076a1dd4741439186862b246f143859ed22eba0c7cf6916710176084812f00ba31ea001c129031e000c68e4349859a1d047b58bb7173a2ed21a3cc531ed2312a187c25f01ad0b966288f6918b50b661ef80ed22ed0b365bf8f6916f5063e04d854f1bce3102089c41722d2044c6a4818e81fb1cdc30082cd0a6902de01e80fd016e3bc486642c381be3c9c84242199242270c0bd896a842312b482f40eb88220f8c6ea404782363bf2012c005008e009407580b116b204f41088ce307a20de47288cef1ed23402108c0050c0e00d480a8d010d363e3472840eb808e0094075811580220b0a075c211022a03ac1c0837b169a33745198cd881d70094023809b02823ebc09e8043022a08440b6801104322b2c15783d11bb60de46c4825908823ec42238e5505be10ac2098fe9144a39d46eb80ea855f2d3466e867b1859086604d8141027a010c82e81f304320f446ed83791b123fcc6c282df085603ae075851484332d3466e866f193904560128211008e026c10c813d028205940148147055e0dec1fe80f90c0e00d408a42af86ae) (ReplayFast.packedGroup 6 0xfe01480d9016e0d2c04280250006026c59f8c771f1e123c28687130e161f943af8c7300fa0ad41718c5f139e05741d4803e81b302c4014c00318da036404d80290166145c00180b70786352c385837d01eb3b8c63740d98052000c0128c71078600e40018d4b0e2a1abc7338c76816f00940018c70813b07642fc856f0de21da203ec5f90ad614ba03dc20d08121b12012c005000631e4012811500fa0094001809b0282307c1bc86fe807b010c01e807b071101f601280030136050460f807d06f61bfa03ec00318ea0094001809b09ba01f40368141013a00f41c4409d80a231b46398c770fd6027203ec025000601660588b3e804b00140018c7901360094059403b81ee0ef41fb8506804b0e0c012402f8112105c0f04025870e00bc0128003013600a401d824706fa2324636824b0a2e026c4c58e6d07222264647403b86fa00ea017c387005d00ee0018700805f000c014802f18da1044001803918ee31d4247850d041e44e2017c00318da00a4012834b0006307c63b8c7518e6123c1d3840d0c0a1962014c0031709009604d802382260422001c0050046000c0178025187210ac2398467000a2d62012c029004a376c1e8803b027a3ebc29e8446807700a40128ed91d8a0f446ed8003000a00ec2088f310cda3e6c29e82612102149c417403b8052008c001802f06f200ec0028297052500ee014802f0006078a017c3830053000c002802f00522d6467191b5085500a601780290046009404d84110076010c09e899704fa39da01dc0230052000c0178025201e001401d8c49177a08c45b1403b800a104401d814700b244bc1188df902361b2c5af917316e101660a38005164a2ecc07c8035202a2134153811d0d360e2c5c3403b800a2e0c53a8194805f02c40118003000a00ec67180050dde00ba01dc005000600a46718003000a2eac1be8e6d19dd00be0028b8308fe2f3a014c003005202c401d8005005e2d6201dc00519c500be07c803500b100a6082809b016600940118003016e00141cc837d01f60974017803b01b212241cb807d13163bdc01485b50d4102de0118003000a053405b812f01620dec07a80fb01f2088c0e5412f816e04161c3878481f700140a68c491a4634bc7b7874b0d290366002814d00720d7c77d870b023635547b78c4e816f009401180030136059405b80b101b200141fe814d013608f45ac8105137e46d40f240d9810a04f47d784430a76459205bc09b0166001400180250046026c0b280b7029a0df412e802f007601f40148477138a271c1be809b047a020c4df89b703ca13b42e4407d9d8618748c5839b135e01f41a040b7804a000c06c80b1016e0e2206cc09b016612240128023000600141be825d005e00ec06c853d0c3a18a40fc8d850d4200a206cc005087e110c1de81191d56338a05bc005008602148068b590a72014407c8faf0132041408c8f13236a34ba017cddf080d00a61f18bd88007008c012809b0a2e3f9c0018029005e1d3c025838106f2036420884190836297c7a8853f01662bc431783a905e218fc0e682390d1500be01280290006145c011809b016e35ac29f80d90822106420d802f15e2476404b8da5075203ec1bd8279057e0fcc6e3862f01b616a480482b508ee28fa07dc3a903e6084415f83f31b8e23244ee8ce5159611cc095898881b3009428b8003013636fc0f040b7804a00a400185171fce008c04d802f010a010c57881e1059e1cb41d480b706f6297c6ec40b7810a0b3c28b81e104962bc41c480b71ba623240e782b4816f145c7f3863f0aba1a241cc826506ea012411d854c814301bc15a405f8326050a014c003004a145c7f38023013600bc042804315e2078401483950702065c0f9875b06f2114c68785ed084602ec73c83b50b46046404b8fc11ab225242df80a100360b7a014c0250a2e00bc04281e115e2010c0018023013600a41c4903500f602dc02f8d6a816f026c0128003005e010c014838900f6145c04281e1004613dc27f855d0bda108c1d883b5128a429c1e340a188da3c54364818e80f70214229851703c23f9c7f8853f1d86188c0974029804a145c017808503c22bc402180030046026c01e80291ad6476402fc53f012e179c21180bb07620b0a014c09b004a000c017803d06f6145c04281e115e2010c01183eb1dea08742ac81191f820f1c2f38375084602ec0d383b101ba03dc56582af005211fc1778cf2807b145c04281e100863f9c09e8413132e0f841e384cf1a2e095c223402f813602cc001c0b107060e1c04d80250046000c123802f007a232402f81ed02860df404083a9057e03642a28df301de02da02fc0250136008c0018247119200bc28b837d00f6064c512839d0102017c0508dd11206033e8308fc08143020432285171fce1cb40f0807d207245d4131405f88ba017c5d6894480f70094011802f0006026c123837d007a145c041808101b201ec8ba8d6b0a7e18941838a2a80f7086c888405f82c609fc1e4400387060094017809b0046059400181ed028601ec1c3805e80f702041a1818080bf145c1be803d23623f9c05081470f8a07843ad8d0f0c76190421180bb07623c9c06f819900be033c29f400387060e1c0128003032600bc1be807b01f5064e28b8d6b061614fa07dc5170326121c10d8fc081430b341a38ddf0519)) (q (ReplayFast.packedGroup 6 0x165429f8573004a3eda03dc0050a2e0214396825105aa01ec0f482a1096e09ca03dc5171fce40a404e4043800a010c12381e900f62bc428b808503c23f9c2248197070202c43ad83791a1e17b405d8e590b46046404b82970e8609e204bc379072a09cc7bf81e2808711241ab8043000a025c0f680b10079025e021800506ae025c0588449007a099204bcaf106ae11240368099012e038c036807b06ae0474078409780da1124578809701c700f413e4097812e2bc403d852b00da11240b280e301e300f417040e382922592002c0050445010e00280e315e20ab410a812b008602c417140e381c611a403d80b104b600d457881f90cbe1152071c0e3008602c416140e395e201ec1434043880a3dea019c085010e08c2002c011055e00cc13980051a1a07a2002c005059a00cc13982471dea046402180b10586130c80282a0800b0224021800501333ebc1664005806609cc02190230bee0e040f480b105862bc42618acb000a0a82019caf11596081404c81e30086130c7d7803281332b2c021809909860a8204cc2470086047407186e51f5e35e4166840906f238dc0f44089884a022c09b404381620264021806186f6078a021c043048e025c10f8061059a02242c485191d860afc1a1876315960a8415b82a880c302641c0821f1596080c0d58061054102261578011010a0ac415780111d99010e04c838103d2087c56582af0022091c0218097010a14e4253849d0112078c07882cd1fe20782078c2af0022080c04281ab05421b6439980f081131274253834b0a262b2c15780110a9208f48068089080606b4150811d054e038c4c889830dce154437b40998586010c13f8d6503c602641bc81e8813306341018d96808708741394033859a06ac150400381620b0c09a800303d20e041bc827f09e6078a001c043026a02c41618033048e03ec212849704260aec09d8099040606346c9800308e603e47c7871121ce35c43988dab0801084e2128acb0256000c10942db86f2078a0aec38104fd04d609a80b10586057412380fb03d24434150413581620b0c0ae824701f609cc09a81e91596067e09584730d7505760ae89cf04e505761398acb070209fc2b2824701f6142c10685930e7a1d640f3838d02ba0a8207dc0b10586022c16d82cd033e0e040f4837b03c600d472f80fb0d36100c3f3813d1d2106ce1cf81b286172de48408f30860f1cfc864412f843604bc84c874d0962091217fc08704510bc6025831285df051437a42e59f3e16ea001c00305fd0a1e00182868467000c11942e380062cc2170c00317c10b7e0018ab482ab000c0aa42cf8006302a166c00318090b0e0018b2a855f000c55b42ad8006305a155c00317b90a8e0018bde8543000c5ed429780062c9a149c00317c90a360018be284ff000c604427d8006304a13cc003165909ce0018bf484cb000c597426380062fe212ec00317ed096e0018b28848f000c5f4423980062fb2118c00316e5088e0018c0c842b000c5f9421180063052104c003182107e60018bea83db000c5f741e9800630020f3c003180d07960018c1a83c7000c60141df80062fc20ecc00317cd073e0018bfa839b000c55841cb83fe3cac2dd41b1896a0b820d4c28304fe09ec1378f5d0339069e30e902a83434644195822480f33ea43558dfd00f1066600e801301ad06560ad8778831f1b0c30d86e70d5607a47e541638c423cba0a6c00316a202bc602414787b6411417a4125824a078209bc19f05b504be2c7857b09462952092c7650226117a079c58b0836044c079845e8227106c2f581e0821b163c290872c80bb04d40ae805c820b18ec687408981121b8207fc56516a900de01b8215092204dc04940b5880602d468c407988e601e207dce5f0d46025207ac5171fce096a076c0891e32107c21080b90a2e3f9c02483dd20721ccc27c853e80bb010c058805c81c3083c3258aca80fb39141c7807c81b304a40ef40b785560cb4088409da072476204dcba91afe2e9a03dcaf10086130c10e80fe80e718a421c8eb90441016628b84a900a328941ce802a804b0094464403b8a0e00ec45983fb0f4d00ee01d83f50f7900fe0768ec880531d5c13940258c2e145c33e85db1f1607348e8400da21606b40f040058812049488f40038006001463c8003001a0164012800d0052014428b800306f200fc6ba80f50d3100fe0068025007e000c1ca8c5e804b000c0068059000631dc014800300e631bc0128c5f031a08247c04025800600940398029007e31c40068c6f09ba02142868c3b18e603843aa82b50b9a17e42b589cf079e29fa014c00300522cfa039c379001901661c08c74807f1e14014c383001b000c636800d007e02dc0148f8f0e16145c0018c7506f603d2014c00300b200a201fc0b700520034058803f000631dc0018005167e3e3c389875f0dae00d42868c5f092e0634039820918c2239c298809d034100fe01f800318ed00fe05b80290162000c01f8b3f1f1e1c542868003139e05745658c1f0cbe01ea01fc50d0696000c59f8f8f0e161f94639400d8052009400180d9007e31c41e180850a2e0784201808b167e3e3c38587111aa635e404d8c7304a2307c5788acb0cbe04340f3800d040608746cb8c5e81373e3c3888d790e261b5c1e1852308d23c4421781190bee33ec7e084930351) (ReplayFast.packedGroup 6 0x2d3410387611af904065aa810302be3fcc15a8a9102022cfc09f80e101fe021c11b82f323a60684100897e8203040c124827704d204047fd415f967e040c78180e101fe080459a80910d4a354c0008b53217e2b2a09dc405027504e62368fd1169d040e1de80e102720f4459f80ff020500de07f803716a104e607080ff077a04e2081c001020505364ef8a230d1904163ad81051cb1040e5a985d716a103fe003820f16ad038611b8b1c800308dc58e8253041e0002049c619082235241bd81d11b9a066c16380a902c2057c11391cd09fa43540ce4001967e0b0c00081191b3a0802000cb3f00020e045a6803716a21044896816d06f603cc00382070126141435583bd1bfa394409f80e1056a18b415f834308ee16a452283f90311038659f800107022d3401b8b510a0a0ef4728813f15960b0c8598b35040e024c3528d530d5a1b9c1728b3f00020e045a6803716a2104489682c30a0a42cc59a82ff0a12094c2fb8c611686001c10380930d4a0f041de875d091612540b6837b01e62d3c5458011151e2a4426e8b590352443c20787250dba040c04e846103aa05840de8948813b04346fd40378252183a000cb3f006e417c3558d791bfa11cc161800104a6377c5a68379013a2d548e982b50ad608f204ecb3f025218fc0718b3521a217dc344868506660a740c285db028a15ec04e8462806f2d4411b80b304a600dc1bc8b4d0d222d5201bc001010e00dc29b8388806f08dc6f180b301520dcc10f838880032d545ac82531ffa2d3407f850b05862cfc01b90b31bb60f441bc820109123cc45a785f70b0e00044524037967e2d6412980ff029a11cc0708b5904a62d5459f814d025200dc5a184731ffa2d340b6801115220b0c003903f166a10242e885771c4e0de425280f3021a1652129c00716ad093e23b823d8b9a29aa10fc0870336378c16380ef014a0bc20d3c51b00b104e66f68b4c812b187409a4059810e0782003c237163a2cfc0038b4d00b22cd4100900b0d5635e409c8007169a0b0c59f8237163a016459a900b0d4a021c04a81e10a1209545ac800f16a60044548900f06822b2c0068f9b054e0ad415f8343043d02560038b4d167e08dc58e8059166a402c3558d79040202545a9841102733dc45a84095800e2d3459f8237163a016459a900b0d4a354c10090bf159602545a88415062204e45a1846d1fa211e45a7837b16a902560038b4d167e08dc58e8059166a402c3558d7904023dc202cc007169a2cfc11b8b1d047a2d440948fd50d5635e402c84031c6d01661618b3f046e2c740038b4d047a2d4412a8b590b6e06545a94007800e01640ca82c280b30de459a82c3010e001c59f8011152208dc58e8b4f00b22d44204804b07022d5423981a716b20e8476a8095098a1c643578253000210a20d3c99313b22bbc1b482030ba1016602c8b3e800f2cfc1bc800716a2093c02cc2c3010e0044548919100b20f440d38dda849f001c11e8b50800f0b0c1bc8b4f069a001c5ac8b53167e08dc58e81291e861a9439a80911d5a199c09c423d80222a4407240598586021c29b8058846f02b4161421f88ee28e20aac4dd00da0e247d486ab1af21aa434e803100b604a42248ad1159a11cc03c878116fa38d40a2831700aa014c0ee877f04ce1b1c10f81550aae3534237421f86ee0f647d486a90e561a7423980f91c6a0ffc76584f114cd08766368e2f170908560ed8c5e8427076c64f420b9bbe091a0e0c63f1c2a252c2b1839b0a3a03bc0e04207807200c45a641e5882207940924205882204941bd81e581e604340f241ed8822352472883af0bdd07966fd80eb04f619320d6c2fb11a906ae281868c832f0ebc04380ef1be609dc031824e8327277c3318632828f0c640db4143863e0bac2d2413b88d23f3a08fc4d70ac501ce04291a71ad501665a98b35169e3874565400786f204ec28b8fe704aa2cfc00384150826009c76182891ea204645448a930e862a52013c2550a2e021c01280591ad601cc29f400782762cfc012800716362c8458f8b23023e1d0a003c087027609541c0875b0a2e343c2f68e5908460ee400380251ad63f0402c861f0286168a003c20302762ccc12a875b0806145c59f8b530702343c31b81470002001c04986a51aa61ca48928b3908da009a0a3cd0f0c6e064c0a38b650e862cea0a3c46b20be1a9435587291bfa010c59c81491e7a115a09dc2550806145c59f8025089e051c009804f00ce019405383811f16157c31b87911ad60da410183bd032e064c5b484730275064e2eb819316c9065e58f8b23032711b40214147810e051c28b8fe7002f005c1b480870476145c29f8d6b046e095421080251cf202e42888192802f145c29f8d6b046e009400b804d032708840b2cd6b03260bdc855811101523e2a0a3c0f506ce08ea09dd01d16d104e61038b42826f09842164135a0ea080c7fa912d0d520e5c38783050a7d03ee00280b281e304e42d240e3883a056c6f0409d872e343a04cc6530bf215ac2e685d50629025e82f8d7b1bc902167af825480f7083410582cf000a08c2021c39f028d00f619382b9065202aa012c0ad000b02c40128005010a145c01e8229059900f601280050a2e3f9c02181e5032e00f2012c04303ce091c0028251010a109403d838115e21d3c1d480110a2e1cb416a8fe713b2)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c1838106ca017c1e683bd002a00040608012818b272c4ea866b13a5030614581751b4d00a6002838107aa2de401482031ad615e40b6402980be0e0c1c0837906ca0ef406282b5170a0e0c000847701f22e9c5bc83830b9a27ec532895114f6138c853802909060302062c001056a004e018801300422d0435486ab0e5635e40628cf518e203e43a440c5800a004c06284751ec240742288403132630da062c1a1183d017e002838300260e041b283d5079a2de40af80c500be071c2bc81f5053205b609c82b482bf000c1c183810f7e1fdc140898f03e60de400a899706fe165402c910503920a140cc815f0152156c332415f8006116c055412f800a04ba0aec4772385049600284110249055e2cb89a7135a269208fc51d023d050e52b8f45178d05061378f28827b001432885eb060504e62948541027219cc3358a4a82731504526867914fd04de0188306822b0b742a5410d8c76147c2b040fd800609bc13d815715b903ee72b913481e3000c71d8adc81c703c4071893309da2552078c95b126a138c4ab40e389be139c49840c194d2253205ec057036502c60018421034d02be26f84eb12b9024610a8c7481130fa44964063a31a000a022c21d18e100763828a8d1751004e0098005000610741208d808027000c0ad80ab003a460c0318013219e1dfc02280af01c609440a180870b4a1ddc318918d200e37cc06e8ed30141021e81f8002810731dc040c20f170901160028003083a01140ad8dd50452463470b82410a3a433c07881ec80f742cc001402d805a00ec03583bd170a3c1463b406b8cda2b2a02ec0050b160432016c005183e011c15d800d005a00ce0198002805b00b41068c76805b000c15382bb00ba17dc016812100a101760018411225a0142016c005000601b417f84111a920d5c016803b044e25e450c822f0a42164423e8485035228542c6804903de06ec0db8065131e0a12016c003005a02b4113402d800a284c4bc8a1906f608141178d11021a284407583f50c8600b450b4047800631c4639804700a302b45c24047800a000c60f8411008e008c0008d49002a00e4045824b002231dc3828227159637fc09081ff054e1ab4354822d031e3c6c373870f0b7606346bf8ab9028a317c63a8f311bc6385c56e81eb0c59011e002824b18ee083c6f683bd0cd900ee0568002806702bc0004023815e000a002c0870007000c1c380468007008c0288003000a08c410582cc804709fc0288003000a08c404a8135210218a4019836b06ae0e24041808100d6145c011805d1bea3bec1de8489076e10ec01d81e080d70144001800504620254019836b06ae0e2409a8629068642043088083056a226428085b5239e08fc2088481026d017600180050462057c6b081f880a301440f44055873e0f6c38b872905ae0db2028c383008f03ec00140378d72428a019c003000a37bc0f14003800601541798037048e00cc00180550706000401883d11b9e397c34d86a7011a046408d8e51051900de16d8002806700dc16682310066000c025837907060e046ed83d118fe04f47d784530002017404482d91f62111c72a82231fae09647f38051144a104c310867d1d2a252400d8acb048e078c70e82a08007011c02a81e900d608c4058827f059e091c0008003006a088c08a837b03ce3a1c0f1406b808e41341c3827e80c302f4060844080ab00dc1664047848e00dc0f4805504620b3416780470542008c1078ffd044501560f4805509ba00dc16682cf03ce050405882a1000203e46bf87110e2a37f43518e3300ee04740e981db15960e4c139405589ba00dc02a8061046201741664061859e2b2c10781270c25017604481150445015601b8055046202c416681150121015601b8039059a05b41678411027e07842478ae1033a142489b403780c207a4167803700ba000402a8231048e35fc38986d7033e2b2c4e7806b04e5018602a82310162091c01b8001059e015411880f900c2273c139806b03b6173a030c00101f211cc01b82cf00aa08c401984251596018434d807703b612341394061825601ec07e4037806e0b3a02ec055027100de123815d006e015411881e904fe0f0c0588f7300021c5407c86a31fee018201bc055046200cc212803703be329423989cf04220a3c149848d00b900de1c08037016200040c0823903b2273c02e81f92242307a0c0c0b1000211cc07c8181037a273c13183c31f1e00d4375871507b21a8c01a90a51cbe013c26581ce837b082412e8f8f00ba1c4414390fd05550606239819f051e098c02e82a280ab091c0ce905f0d521a7435686e71bbe0b3c0f482df039a14341c183810002024413f854900a9053e0c0814f043205f40bf891c834311c4228419d841e0b3a0cdc1451e790156107803116fa38d4004805500a607747e581fd063608ca0c4c95509ca25620c2c06f0eda00aa0afc11b024e0aaa09cc0b1046104060188100820715a41274101a1823a6c72f40ff8d2e0cda070c12900f102ce8138000812302cc01bc0050446000c16740018586000400380e101fe04040818b3f025202443528b5316ae14345ba8b4f06f200dc5a6410396a204060808381169a057c000837b04a6143459f810301c203fc5a98139166a133485a85f718c22d0a080c2530a1a040c0af8ff301c203fc15a8b550202) (ReplayFast.packedGroup 6 0x430402b87190e421a9c351808d011e01c408c812d040603dc1b8404380060de47138381015a004c1c18001009a07dc3df89e31c16017c05780f9170a000c1c180010702389c02689e306f2004c0fb87bf1c16017c05780f90502263c0f983bd1bb600c463880630086046406c81a3017201940774063870600040098ddb00960de402f83811c4e01344f181f70f7e382c05780f918e237cc0f980850502018c0138c1f220a0bbc091405f87060e040268ddb000231d407c80770d361a9c02f80311f4e33d202fc0030706000407c83810f7e382c1bc801303ee376c0568bcb17ae11cc4a785f3127d0136001804b06f2389c1de8ddb070202b40098383000201348539063213e033426c805f085a01cc5e580b708e6018c5c0896e80e7000c02583830002013407b80770d361a9c1c08e2720c60de400990a709b210b40668997015a376c02f909f200e00c47d380730e1234fc69a8063004e015c5c080bf199e06fa026c00300960de47138ddb070202b400983830002013402f80f9125e24c449a893708e60fbc2758bcb1a6a06b46a2405f800a31d421684d900fe15c4044404d800a000c1bc8e271bb60e040568013070600042e1907116f24704329826f04d209b4135829d1be6136402680f3004e018c05f82b900be03e4044c6df18f1017e49889251252249c2d38702809b022449780e3125a013402f408981f202241f889f113da27bc26f8c8d193206b45c7408993d627d44fc89f709be017e64683db192901661f689ea809b11b42398cf2808731c43b58c72804f00140798e788037030c6824017802e24ba00cc3f707e2279200bc0891255004e01d838100260e0c1bc805f002e006c00c8043004e389c0008ddb077a016411289cd13a613ac4e84027800a000c021801900be009c1bc803b0702004c1c18001009a283c6ed83bd0ae2016421685c7062601fc26b851d0895016605b809700ae34ec64681371a69010e00b805f004e0de41c08013070607cc3df898f05021fdc0268a0f00860ba402c80850a3e39e2042c2750181016600181f305d201642af855d076208d42ce80c10355010e0018dc102da162428e868d00b210e408290df02990066013837907020e0c101801903e6263c140804d0086120c0e48146808700140f9804d0756283c140898f0086051c0e281c7021a157c1d9851d0b35010e0e181910b3a3f0c31d8e7880330e0402f83790076005c0218483085a00641b483bd00260e0c04280008037005c02f837900760e0400983830002074c00d80430032120c1b4842d077a02166ed80b7006233ac0418e87204e34fa021c2032366369a00dc05f06f200ec1c080130706000400d8ddb00ae2e840218d351a76323471383bd026d010e0028057009e074c2168213090601343688a0e8037074c00b805f004e0de401d838100260e0c000801b14f60134507883d077a376c2b88043014626bc2f48085016f2f2c5c78bd1178611cc07c8674814700141178435060242a2021c00503a629ec41e8a0f009a1a3489d868b045e19041e68003000a16cc2b882c90b29006e00d89af0d1a17a46ed833303a60004021804d141e20f42b88097010b10b424189d70109025e0188d8d0d4a1aa438b869d16fa32544778c8c810b0014001807f1d660c4a021c00101221e04672401b83a600042fb8ddb0086028c04282fd036a006c0488ce5080a11a42e94085800a08bc0c94043800a376c117913b0d161904021804b1c4e0f340c98131034a00441bf40438bee000401881d3008602440268a0f086a15c404786a90d3a01c407b830e8087001400180010062074c0218ce5009a283c2b88cf300e610b403f80bf09ad01ce7438d34808704a41db809719f9005e013803b002e01ca00fcba3159604ac5c24017800a000c0138085045e17dc28b8e4d04aa3fa46b582030c3e0b0402f837900760e0400983830002283c1de810502d202ec00b804f014e029400f8f8b0222074c31b8119037e2e9400182550806145c05b815f008641440d78bbe816f11b42348b8a80bf000c013837900760e04838805f010a185c33e8947157601cc24191a280bf000c009802706f20e0483885c30076376c0258e2707aa278c83191c104d209b4135829d06fe016408280b90e66108406b80bf0262043c1158d11058a2b2a013c38123a6000c009805f06f2031401380050006145c12a8d6b045e389c05d843d1cb23a7405b8164818b001402f822f1bb6289c713405f86f2001415a8fb900760e0400983830272017c068811f005603146d38225143d0316068811f068a09a4062804d141e275c0c88e78823f0c84192811f064505b60e4859c82bf2e2c5c68b89086e015439a407380e6000a077c1f30eae0a147f040af815e256c4af84e112ad02be0578188818b162428f8d0e80bf09c4140855300bd030613481f521ed017e2e385c5085a01bc58c402999ea409c67540139c4e0014001837907020d9400a801305ce104413b91cd0476029423040158006001431f81c1014e02a42318465072e03bc47e4013800602b4002800307060e041b283d5079a2de400a805f00520d0c7008a7d02da15e400980c1056a057c062909d14f5030610180c0802700a41a1816d00260ad20b6cd6b0a2e0c0429f4013870600a47008a7d0686017c009815fa0c20be42b682248027)) (q (ReplayFast.packedGroup 6 0x8c000800b0122375401d822d0112023c080864d173e00c40048cdb02c62b2c03d8c2d03fe2e7a005cc6d0012336c011800101f205140328c2d0016354c6c1803b173e00c408d808d0d5637f40c18477056a058c2dd8aca8017008c000800b00762e7a005c6a500ca30b433b8c6c8013005401d8023173e31b40008fa90d5a1aac3af8d7900160024285801719be0eb410b8c9d1596009c66e90c9001e0ef485a8c2c804f00240118001002e337c01d8b9f18da3ea4356875f0016085c3558dfd0d521a74018812915a22b3473080e11c6a009c18b8b7d03ba194c07f402798da00ec5cf8129004600047d486ab1bfa39840058d79056a0afc64d808718590026004801782a600ec5cf8c6d004602ca004ccdf0016148c01d8b9f18da008c0008fa90d5637f4354869d006204a400a8d8315a22b3473080e11c6a0c5c5be81d703ba0024029823303e23d92005c03b173e31b401180011f521aac6bc8dfd0d521a740188129002a360c5688acd19c23984239902701c233640a28317012208b40058ce3015e0dec20180b519be10cc21882031c6a16841df8b7d03b6075c0ee800900a63274347821b03f62b2a005cc6d00762e7c094802300023ea43558dfd1cc2038418b902719b235e4354869d006200545688acd002e3374864814b078a0efc1bd8cdf1c6a2df40eb81dd00161bec41a83a50a1e15d200bcc6d00762e7c0118001204e33641bd854918da00ec5cf8023000233840878cde802b00ec5cf86a518da3ea40194013807600541bc8011002e0e0401480230002004c5d38a9f17422e9402b8a1d01f211b417a871d0e8e1a545bb8027175639bc5c984b31752142c2b28e4b045a03f41f28a5c804f005c00a8ba506f22e8401480230002015c1c08ba705ea1c743a3869516ee1c84351846d01f219d41de80bd153e00440098f0100ee2e4c2788f21129e00fc07a40158046000400b837900762e841c08ba7002a2eac54f80110052004c07c8e6f172612cc02540158076004c0088017153e03041c0837906ce00540138013002e00a4011800101f22ea41c08ba706f22e8402b82b500ea2e4c25a80991745012e079805d1ce9005e0098363002e00a4011800100620e04009848906f2017c6758ad915aa077410984b319da012c6738061025211cc3c08079130e1ab435486ab062e1d7c34e8d7900fa03fc5be404b80be0de4009848900460004014804b002e0e046758213094a12cc676808b19d2009c728820f002a046436a8cee811703e456d8011006211b40458ce701c62b2c04f8149028a18d4617408b88da2b6c008812900f2261c0a48acb06aa30ba02fc0170052008c00080310702004c02f808b09663544030408b8002409c672405f86f2004400b80290046000401883810116025c02f918f0035022e01480230002373c2c285c501d62b8a02fc0130966008c0008011005200c404580e31596049c00e9186802f00a40118001006212fc011801301f6005c06180290002041c56f801100be373c0608cf281f7005c0148023000236a4030c00100623e9c7338cf6802f00a40118001002638d434d86a7002e12cc07d401787a20e04011801303e6018400b40fb87a2004400080fb01c60f5c87140fb95961c147ed40c38052008c00083810186341407d8e3481870e0400984890966222c6524097802612cc03083d1094212bc7098ec9012d018600983790186019c23e806107a20e042f08f471e620f7a061c411061101861e88013018610fa002c00500c1027600285f0807b001404e4003807a000a088c2ff0005024e0498002821f0554001410d800a0792082c195000503ce00280f28203001408940f78352000a07ac005036103be0e58002801b001400640e78dda000a071c0050655035e00285b481ab001412b40d38a5a000a068c44d0005033622780028057001401540c5800a345a061c00504c1030600289d8817f001455c40bb800a093205bc00501cd02be12a8002815b001480640ab800a092a054d1810005029e6498002814b1664001405b80b6000a051cc210005025e002824481231dfc001408fa142000a044c00504810216002822e80ff3674001407382b2000a038c0ab0005019e00281e080cb056c001406382c2000a02cc0a500050156054800280a3019c001404d826e409c67440438ad62e9a014c0030046000401480508033197419e82691c41005e4a485ab0982005c00c805913cd00a60098489070231d4014804318ee0de463c8c6f00ae083c2c34043802612cc1bc80888053000c0028abd002200c4009802918ee095428b84a1095e276407a84031c2631cc60f8c71235611a4352805506f231ba014c02918e60de42f28c6e805300141c08c7500260de41b380151b0a0ad42e6856b14d611c429b8c70804f001429b4013800a000c1c080ad00260e0c0008ddb0096389c1ea83bd06f2010c0e9804d01f200a45d08a7b0ae202140318bcb016e2f5c554847301e6009c0cb81910a2246340dc8065014e2e0406980d509b224fc4ce406381f22e8c5d5847321821c74398840109e219c2014c003000a0e0c0008013015a0e046ed8e27077a012c1bc8043009a03e40e980310052004402f8ce704262b6c7d381370ae21aa4674869d004e01c4027851080bf409c0808cf8809b02445c28c750062074c6388c7918de) (ReplayFast.packedGroup 6 0x3c05380110052307c0908acb003631dc0978c5f042a124c2d789b08037000c00b80090076006a014c0170006002401d800f014e00440728c77003702043484017802e002c00181271596002401b811b01f2137400780a700a2004401483bd1fe60ad42e680450ad6006c01680e5194d006e613801b186d00a600b800b0006049c5658009006e046c07c8119001e029c0088ded1a96080c38887150e621a8c3a48e35056a074c6de8ff3184e0d6406a40178016000c0938acb001200dc094811909ba00ec00780510022381c00a8ca1216a1ac486f83bd1b4637b41bb820f097603b467b40038016002401d800f014e014401a8011170a03e40018e07002e2e8c83c808708e60f0c7c78ba50dd61c4420283d90e621cec1bb8749080217dc15a85cb0c1a17a4342868d00d2156c19d80f0800700ec5c280f90016002426e806d00061b2c36687e70d3a026c03b8a7b003700ec00780a700220394097803d1595000e01d8b8500362e9423680f909ba003c053801100060ad42e68045008615a45d48bab119202bc28b80cd01a615fc5bb802b099e052406285fb030d000e01d8b8500362e9423680f90016046426e800f014e014400880291b7a3fcc3108b7701aa05242c481870666000c313830c805300ec56581090079006e01d8b8500160464570801b0c422b2c03d803c8037002c08c8ae1010a3944208803b170a137400780a700220ad41858103017e2eaa005c00909ba00ec01f800b00522ea404d87111bfa011c5d1804b174a006c18582b508ee17340218a6a803700ec0058047174600fc00480291752137404d87111bfa012c5d287130ebe003c00d804d17560dcc02a8de2809b2a34893404b807638cc1a88e30803700ec6de81630035011e01f80f9001200ec00584dd0052026c38a86a300ee077485287111af237f4389875f1752123c54c8a9d08e61aec03e8e610cae060a014c00b007e002401d803500522e8c7bc813b08122e940828b768053002c01f80f909ba00ec00780a70022011c15a85cd008a15a45d588c9015e145c055857f01a6133c01580c502ae033c0144047801e029c008861d008e16b40568341087d011e30e800b007e03e400484dd007600d40368b9314f6124c03b869b0d3e1f9c6fe8361077a3e6c266801b974a38cc5bb400b807e03e400484dd006e377c77e8fc71df61aa434e8e3509de41cc02280471942002c00d404789ba002401f80f91df63f1c354869d1c6a13bc83980450d4a354c35686e71bea0ef477e8ddf001e014401a8011008e33dc0528ff3004e30da023c4dd001200fc07c8efb1f8e1aa434e8e3509de41cc02281d30d4a354c35686e7091237d41de8ddf001e014401a800b00920b4456580ef186202c405c804701ba41c44af4047801200fc6ef8fc70d5a1b9c01a800f00a21a946a98acb01de30c4354869d1c6a41cc77d84ef0d5637f426e806d200e0acc0548cf308da201c5359071098216a415e4045856a11dc53589f3129d00fe01d800f014e0144004803506ae00445c280451dfa3f1c83d8c770d5a1a9462f86e71aa603940978027183d00f608e812716ed00b6024815080531a1c050401f953632dc6534017803e2b2c096812718e1005608c807f0041003e007803b001200d400a8ba3174239ac5c24015802a1124004800f0076005c6ef80f919ce3fdc34d86a720163f1c61880870145005e004835718e2011408c807f01b100560078009002a005c6388ebb18e5005e00480351bbe3a1c6794015801e00246738c6f07860132007c03b0012003c00a8adb174203e400b8ced0c72327c024802919d211b43978c2f0c6a3ce402c8073013a05441594029802a00ec5d08009001e00d4208807b225e30bc34d811b201642946fa86ad0d4a013c1de86e71aa619b4013c0ef1595005e07c800915b60044072800b185e0ad408d900b08ee37d4355872f077a37f4674815d00d50056007800900ae308c3f386a70012003c01a8015002e402c7e38ff50cb20464093820309122b2c84c90ff186e18e46134017801e00543f38057001200ec01a8011153e2ddc00b8ba502222df407c869f1bfa009c80783411f362b2c15a811d02b9009e0048057006a003c01d8b7d0d3e37f434c871701f203cc0088ba9013635dc1ae835f17260ef4244866d1ca23cc4565811902ba0ad404980f7175600f480c819b1f69005e6fb8008802b002401d803500f600547438ba4802b1f9c353803b00123f1c7fa8d4b0cb2049c10183bd09122b2c84c90b51b4d003e01d801118de2e1455e8057001e31cc00a8c1f01ca179463b401580ae003c639839f081a44f4004803b170a0d2c35387e70df23f1c7fa86590242080c24485251596426463b400f80762e1421280090892104403d912f008e00b438c8c79001640641ec812480170254004c0130046002401d8b9f040e0004636800b19b2397c34d86a703e23632004c009159631b40058cd90076008c5cf9189000100266368025173e002466d800f201e3372007c00b19b2373c019400b8012336c569801100163374011803b00022e7c0188c6d001e039400a400f98da00ec5cf8023000200c40058cdd001e00567298c2c801f33840048cdb00762e7c01180010062014479c802f01720a940f88e670d5a1b9c7e5818b031a30940248c9c801701440048cdb0822))) (q (q (ReplayFast.packedGroup 5 0x7401d803312fa11dc236802102c60ad2006c033001a003a00ac011000e2aac5e984110cda012c07980be8027042c7fa400d808600ec019800306f630d408d8ba6800300cc000801300160034003801d0066005400f8019007e0cf40318024802b00cc0bd817f02e224f400a89bc803f0034003801d0066006401f829f02ce009200cca1b02e605f44dd80151275004e0198007003a000400580f9122a00fc00a897b12c205e44be4001800e007400980011ca20ef46f68008802709ac136827104de0034003801d0022004c0198141003e008c1a18291053a194c0cc80db00e20f4c1e58eb101aa446400c802900ce261421c84dd0016009448a82cb008e25f2012c0251272246c3fd893c804b05bc0be89bc8047007c0a0814f0085007e135800d1c0a0a541698aca8037007c004401581d22d6a003c033002a006c01280330026001c0018bb8800f001c00d803300560d3c0018022805700ac01980250036002c07c87d700ee1a6c3f38033006a001c31489af00223fcc1de83410bb20d82015c2b5000e18a43298033001611dc0168ed3005604540659196805700b4329802b1b0d00b60038033001611dc07c86530c5200b4700803712a6253c3348950805b001c31481388057001c31484ff053a1ba4863401b800e18a409a8008800f00b40088041003600e41a18007005a177401582b4803709c4003803b002200b4019801b018e346200dc26d04de004c0578067087e1354758801a807300ec008802d00721a142f4813d1f8203441104039805a001c01d80130072014a00dc01b130900e64d7801101a216b4033804f0a3600e2029c499044216ac774404f935e16b48e0843e809b02dc7054041822210447988d49068100ae015806f06620cbc06b86470122145c05780411f7100e6135829d1d7d00b6311861d00260d0c0168039000e140402d80bb00e20cfc0558334807300cc30e8015210100b630e82b4800f0dec00780068043000c5e8401d807600041078001002607c400e8cf70066377c005401d8066004c0f88001007200746d38203010604fc87f87150d5e1a8c80590a51cbe013c010802d186d012e0b1810c808f05dc4b18dab12d9011600780328087002c019403f853e00da01ec93d127605fc48a403785362d6a015c6530309008e01d8a28800f008c003402980a23fba010c0a71611006e02883768003008c000803b001e000c1bd8ba6802f377c5d3401586f6003a005c00f00060dec63a4003807600240018017003631c485c8083002e000c005801b001231c400a8c731f1e1c2c0108119001e0d2c00880c91e86317c0768c788037005c00480030016) (ReplayFast.packedGroup 3 0x34010801500260dec0258b7b1d0e2dfa006c03b0066160c073800d1d0e2a9a00ac0330076006400480350696002c07c800700020894113802100260dec0258015003e1434385871502861a8c7fb8bc0802b00ec019800b000e00547438bc4804300cc001803b00322e9a00fc033006a012412f835d06be0ef424490e3228601341214019800e00ec0008227044a007400c800880370a0c1388b5a8033012412f8ded1fea0ef435490e32286037c387804d0cb2122418e4013893e004408b801101aa111a006c011082235240b54001800e00740008043001a01141bd8019001200cc0188007159e004c00d4019800e)) (q (ReplayFast.packedGroup 2 0xcc004800f0006002c1bd801719e900060198009006a000408c803b001e000c028837b174e3f1c35686a50dce354c099813f004e30d2000c001000e0074019800b01f2042479c912b05ee0bb401e90ef0c6a01640178417002200cc00d8005090a0352000c03b0066001c0008225044e00640058009006a) (ReplayFast.packedGroup 0 0x10076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25987 : (runProg 6 (evenMask 217) (s25987,get4 s25987 0) p25987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h80 h85 h88 h100 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u112 := (R u104 (R u100 (R u72 Z2055 72) 100) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4242,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5405,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7108 u24 24) u88 88),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3178⟩,⟨⟨(R u100 (R u72 Z185 72) 100),(R Z4500 u120 120),(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R u91 Z1391 91),(R Z5870 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2525 121),(R Z7442 u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3297⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4712 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1541,Z6558,Z1541,Z1541⟩,⟨Z2688,(R (R Z7680 u24 24) u88 88),Z2688,Z2688⟩,Z3614⟩,⟨⟨Z796,Z5100,Z796,Z796⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6928,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u121 Z2935 121),Z3862⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4300 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5491 u112 112),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),(R Z7296 u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3200⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4546,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1429 91),Z6062,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2573,(R (R Z7506 u24 24) u88 88),Z2573,Z2573⟩,Z3357⟩,⟨⟨Z679,(R Z4930 u112 112),Z679,Z679⟩,⟨(R u91 Z1584 91),Z6725,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2748 u85 85),Z7738,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3651⟩,⟨⟨Z908,(R Z5179 u120 120),Z908,Z908⟩,⟨(R u37 Z1970 37),(R (R Z6973 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2952 57),Z4072⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),(R Z5725 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2377 u102 102) u112 112),Z7353,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3246⟩,⟨⟨(R u74 Z489 74),Z4632,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1503,(R (R Z6356 u24 24) u88 88),Z1503,Z1503⟩,⟨Z2593,Z7536,Z2593,Z2593⟩,Z3446⟩,⟨⟨Z717,(R Z5005 u112 112),Z717,Z717⟩,⟨(R Z1655 u80 80),(R Z6787 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7834,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3750⟩,⟨⟨(R u27 Z954 27),(R Z5240 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z2119 44),Z7004,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4114⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4444 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1351,(R Z5838 u112 112),Z1351,Z1351⟩,⟨(R (R Z2430 u103 103) u112 112),(R Z7401 u80 80),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3271⟩,⟨⟨(R u74 Z511 74),(R Z4670 u112 112),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1519,(R (R Z6474 u24 24) u88 88),Z1519,Z1519⟩,⟨Z2649,(R (R Z7649 u24 24) u88 88),Z2649,Z2649⟩,Z3517⟩,⟨⟨Z770,Z5058,Z770,Z770⟩,⟨(R Z1737 u38 38),Z6844,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2856 u103 103) u120 120),Z3817⟩,⟨⟨(R Z1012 u24 24),Z5367,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R Z2219 u108 108),Z7062,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z3112 57),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4252,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1102 21),Z5431,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z2285 37),(R (R Z7114 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3184⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4520,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1398 27),Z5966,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2541,(R Z7450 u80 80),Z2541,Z2541⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R Z640 u5 5),Z4722,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1545,Z6592,Z1545,Z1545⟩,⟨Z2700,(R (R Z7684 u24 24) u88 88),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R Z803 u8 8),(R Z5120 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6937 u80 80),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u121 Z2939 121),Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1146 u85 85),(R Z5503 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2342,Z7317,Z2342,Z2342⟩,Z3204⟩,⟨⟨(R u72 Z334 72),Z4592,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u21 Z1456 21),Z6088,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2579,(R (R Z7510 u24 24) u88 88),Z2579,Z2579⟩,Z3375⟩,⟨⟨Z686,Z4941,Z686,Z686⟩,⟨(R u91 Z1591 91),(R Z6733 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2766,Z7756,Z2766,Z2766⟩,Z3666⟩,⟨⟨Z920,(R Z5189 u120 120),Z920,Z920⟩,⟨(R u37 Z1974 37),(R (R Z6979 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2973 121),Z4088⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4380,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5737 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2382,Z7360,Z2382,Z2382⟩,Z3257⟩,⟨⟨(R u74 Z496 74),Z4642,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1507,(R (R Z6450 u24 24) u88 88),Z1507,Z1507⟩,⟨Z2621,Z7559,Z2621,Z2621⟩,Z3469⟩,⟨⟨Z728,(R Z5029 u112 112),Z728,Z728⟩,⟨Z1659,Z6804,Z1659,Z1659⟩,Z2806,Z3756⟩,⟨⟨(R u91 Z971 91),(R Z5296 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2148,Z7022,Z2148,Z2148⟩,(R u121 (R u91 Z3041 91) 121),Z4136⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4456 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1378 91),(R Z5844 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2436 44),(R Z7409 u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3275⟩,⟨⟨(R u91 Z544 91),(R Z4680 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1528,(R (R Z6482 u24 24) u88 88),Z1528,Z1528⟩,⟨Z2656,(R (R Z7655 u24 24) u88 88),Z2656,Z2656⟩,Z3525⟩,⟨⟨(R Z774 u80 80),Z5065,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1763 u102 102),Z6869,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2864,Z3828⟩,⟨⟨Z1029,Z5387,Z1029,Z1029⟩,⟨(R u44 Z2224 44),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3138 121),Z4200⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4268,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1112,Z5445,Z1112,Z1112⟩,⟨(R u101 Z2304 101),Z7118,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3192⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4528 u112 112),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1421 91),(R (R Z5984 u24 24) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2554,(R Z7475 u80 80),Z2554,Z2554⟩,Z3322⟩,⟨⟨Z665,Z4732,Z665,Z665⟩,⟨Z1552,Z6666,Z1552,Z1552⟩,⟨(R u37 Z2714 37),Z7691,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3637⟩,⟨⟨(R u65 Z866 65),(R Z5134 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6943 u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2943 121),Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4342 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1164 21),(R Z5594 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2351 u38 38),(R (R Z7337 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3208⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4608 u120 120),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z1494 u85 85),(R (R Z6121 u24 24) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2585,Z7516,Z2585,Z2585⟩,Z3382⟩,⟨⟨(R u74 Z703 74),Z4946,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1598 91),Z6746,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2776 u38 38),Z7766,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3727⟩,⟨⟨Z929,Z5193,Z929,Z929⟩,⟨(R u121 Z2096 121),Z6986,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2977 121),(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4404,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1307,Z5750,Z1307,Z1307⟩,⟨Z2401,Z7369,Z2401,Z2401⟩,Z3263⟩,⟨⟨(R u74 Z500 74),(R Z4652 u112 112),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1511,(R (R Z6455 u24 24) u88 88),Z1511,Z1511⟩,⟨Z2639,(R (R Z7638 u24 24) u88 88),Z2639,Z2639⟩,Z3488⟩,⟨⟨Z739,(R Z5039 u112 112),Z739,Z739⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6823 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2816,Z3783⟩,⟨⟨Z985,(R Z5323 u120 120),Z985,Z985⟩,⟨(R u74 Z2161 74),Z7027,(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3089,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4472,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1382 91),(R Z5850 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2447 44),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3279⟩,⟨⟨(R u91 Z555 91),Z4688,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1532,(R (R Z6492 u24 24) u88 88),Z1532,Z1532⟩,⟨Z2665,(R (R Z7659 u24 24) u88 88),Z2665,Z2665⟩,Z3566⟩,⟨⟨Z780,Z5082,Z780,Z780⟩,⟨(R Z1788 u36 36),Z6883,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2885 u24 24) u40 40),Z3835⟩,⟨⟨(R Z1037 u88 88),(R Z5393 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2230 44),(R Z7078 u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3149 121),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4286 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,Z5452,Z1138,Z1138⟩,⟨(R u101 Z2313 101),Z7132,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3196⟩,⟨⟨(R Z298 u102 102),(R Z4538 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1425 91),(R (R Z6053 u24 24) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2562,(R Z7484 u80 80),Z2562,Z2562⟩,Z3351⟩,⟨⟨Z671,(R Z4914 u112 112),Z671,Z671⟩,⟨(R u27 Z1560 27),Z6700,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2732 101),Z7718,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3644⟩,⟨⟨Z896,Z5145,Z896,Z896⟩,⟨(R u101 Z1902 101),Z6956,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2947 57),Z4058⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5656 u112 112),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2361,(R (R Z7341 u24 24) u88 88),Z2361,Z2361⟩,Z3233⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4620,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1499 u85 85),(R (R Z6246 u24 24) u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2589,Z7526,Z2589,Z2589⟩,Z3390⟩,⟨⟨Z707,Z4954,Z707,Z707⟩,⟨(R Z1631 u24 24),Z6770,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2786,Z7785,Z2786,Z2786⟩,Z3745⟩,⟨⟨Z933,Z5202,Z933,Z933⟩,⟨(R u121 Z2109 121),Z6997,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2981 121),(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4420,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1344,Z5793,Z1344,Z1344⟩,⟨Z2420,Z7390,Z2420,Z2420⟩,Z3267⟩,⟨⟨(R u74 Z507 74),(R Z4662 u112 112),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1515,(R (R Z6459 u24 24) u88 88),Z1515,Z1515⟩,⟨Z2645,(R (R Z7643 u24 24) u88 88),Z2645,Z2645⟩,Z3508⟩,⟨⟨Z764,Z5044,Z764,Z764⟩,⟨Z1732,(R (R Z6827 u24 24) u88 88),Z1732,Z1732⟩,Z2847,Z3810⟩,⟨⟨Z1003,Z5346,Z1003,Z1003⟩,⟨Z2170,Z7036,Z2170,Z2170⟩,(R Z3101 u108 108),Z4172⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4488 u112 112),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),Z5854,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2490 57),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3283⟩,⟨⟨(R u44 Z583 44),Z4700,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1537,Z6536,Z1537,Z1537⟩,⟨Z2677,(R (R Z7676 u24 24) u88 88),Z2677,Z2677⟩,Z3575⟩,⟨⟨Z787,Z5090,Z787,Z787⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6921,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u121 Z2931 121),Z3854⟩,⟨⟨(R u21 Z1044 21),(R (R Z5399 u112 112) u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2239 44),Z7085,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3172,(R Z4228 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4246,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R Z5408 u120 120),Z1095,Z1095⟩,⟨Z2276,(R (R Z7109 u24 24) u88 88),Z2276,Z2276⟩,Z3179⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z4504,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R u91 Z1392 91),(R Z5871 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2529 121),(R Z7444 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3303⟩,⟨⟨Z621,(R Z4714 u120 120),Z621,Z621⟩,⟨Z1542,Z6560,Z1542,Z1542⟩,⟨(R u100 Z2689 100),(R (R Z7681 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3615⟩,⟨⟨(R Z799 u8 8),Z5103,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6930,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u121 Z2936 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4304,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5492 u112 112),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2325,(R Z7301 u80 80),Z2325,Z2325⟩,Z3201⟩,⟨⟨(R Z326 u5 5),Z4548,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1430 91),Z6064,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2574,(R (R Z7507 u24 24) u88 88),Z2574,Z2574⟩,Z3359⟩,⟨⟨Z680,Z4934,Z680,Z680⟩,⟨(R u91 Z1585 91),Z6726,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,Z7739,Z2753,Z2753⟩,Z3661⟩,⟨⟨Z911,Z5180,Z911,Z911⟩,⟨(R u37 Z1971 37),(R (R Z6976 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2953 57),Z4078⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4368,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1254,(R (R Z5734 u112 112) u120 120),Z1254,Z1254⟩,⟨(R (R Z2379 u102 102) u112 112),Z7357,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3247⟩,⟨⟨(R u74 Z491 74),(R Z4636 u120 120),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1504,Z6358,Z1504,Z1504⟩,⟨Z2594,Z7552,Z2594,Z2594⟩,Z3447⟩,⟨⟨(R Z721 u80 80),Z5021,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6794 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7835,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3752⟩,⟨⟨(R u91 Z964 91),(R Z5261 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z2128 44),Z7005,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4446,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R (R Z5839 u112 112) u120 120),Z1355,Z1355⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z7405 u80 80),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3272⟩,⟨⟨(R u27 Z528 27),(R Z4672 u112 112),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1520,(R (R Z6476 u24 24) u88 88),Z1520,Z1520⟩,⟨Z2651,(R (R Z7650 u24 24) u88 88),Z2651,Z2651⟩,Z3519⟩,⟨⟨(R Z771 u80 80),Z5060,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1752 100),Z6846,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2857 u103 103) u120 120),Z3823⟩,⟨⟨(R Z1015 u24 24),Z5370,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z2220 u108 108),Z7063,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3132 121),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4256,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1103 21),Z5432,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z2290 37),(R (R Z7115 u24 24) u88 88),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3186⟩,⟨⟨Z247,Z4522,Z247,Z247⟩,⟨(R u27 Z1399 27),(R (R Z5981 u24 24) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2547,(R Z7451 u80 80),Z2547,Z2547⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R Z642 u5 5),Z4724,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1546,Z6660,Z1546,Z1546⟩,⟨(R u37 Z2703 37),(R (R Z7685 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3632⟩,⟨⟨Z830,Z5125,Z830,Z830⟩,⟨(R u37 Z1879 37),(R Z6940 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2940 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R Z5505 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2345,(R (R Z7332 u24 24) u88 88),Z2345,Z2345⟩,Z3205⟩,⟨⟨(R Z352 u103 103),(R Z4594 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1476,Z6092,Z1476,Z1476⟩,⟨Z2580,(R (R Z7511 u24 24) u88 88),Z2580,Z2580⟩,Z3376⟩,⟨⟨Z687,Z4943,Z687,Z687⟩,⟨(R u91 Z1592 91),(R (R Z6736 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2768,Z7757,Z2768,Z2768⟩,Z3668⟩,⟨⟨Z922,Z5190,Z922,Z922⟩,⟨(R u57 Z2067 57),(R (R Z6980 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2974 121),Z4090⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4392,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5747 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,Z7364,Z2388,Z2388⟩,Z3258⟩,⟨⟨(R u74 Z497 74),Z4644,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1508,(R (R Z6452 u24 24) u88 88),Z1508,Z1508⟩,⟨Z2626,(R (R Z7633 u24 24) u88 88),Z2626,Z2626⟩,Z3470⟩,⟨⟨Z731,Z5033,Z731,Z731⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6818 u24 24) u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2811,Z3757⟩,⟨⟨(R u91 Z977 91),(R Z5320 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u74 Z2150 74),Z7023,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3052,Z4144⟩⟩,⟨⟨⟨Z139,Z4460,Z139,Z139⟩,⟨(R u91 Z1379 91),(R (R Z5847 u112 112) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2439,(R (R (R Z7423 u24 24) u80 80) u88 88),Z2439,Z2439⟩,Z3276⟩,⟨⟨(R u91 Z546 91),Z4682,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1529,(R (R Z6484 u24 24) u88 88),Z1529,Z1529⟩,⟨Z2658,(R (R Z7656 u24 24) u88 88),Z2658,Z2658⟩,Z3539⟩,⟨⟨(R Z775 u80 80),(R Z5066 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1765,Z6872,Z1765,Z1765⟩,Z2870,Z3829⟩,⟨⟨Z1030,(R Z5390 u112 112),Z1030,Z1030⟩,⟨(R u44 Z2226 44),(R Z7071 u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3142 121),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4272,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,(R Z5447 u112 112),Z1113,Z1113⟩,⟨(R u101 Z2307 101),Z7122,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3193⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4530,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1422 91),Z5994,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2557,(R Z7477 u80 80),Z2557,Z2557⟩,Z3326⟩,⟨⟨Z666,Z4904,Z666,Z666⟩,⟨(R u27 Z1554 27),Z6668,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7693,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3639⟩,⟨⟨(R Z878 u85 85),Z5136,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z6947 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2944 121),Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4344 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1173 u24 24),Z5596,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2353 u38 38),(R (R Z7338 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3209⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4610,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1495 u85 85),(R (R Z6122 u24 24) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2586,Z7520,Z2586,Z2586⟩,Z3384⟩,⟨⟨(R u74 Z704 74),Z4947,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1606,(R Z6764 u80 80),Z1606,Z1606⟩,⟨(R Z2777 u38 38),Z7768,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3729⟩,⟨⟨Z930,Z5194,Z930,Z930⟩,⟨(R u121 Z2100 121),Z6990,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2978 121),Z4098⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4408 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1329,Z5751,Z1329,Z1329⟩,⟨Z2403,Z7383,Z2403,Z2403⟩,Z3264⟩,⟨⟨(R u74 Z501 74),(R Z4656 u112 112),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1512,(R (R Z6456 u24 24) u88 88),Z1512,Z1512⟩,⟨Z2641,(R (R Z7639 u24 24) u88 88),Z2641,Z2641⟩,Z3489⟩,⟨⟨Z740,(R Z5040 u112 112),Z740,Z740⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6824 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2824,Z3784⟩,⟨⟨Z989,Z5324,Z989,Z989⟩,⟨(R u74 Z2162 74),Z7028,(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3096,(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4480,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1383 91),(R Z5851 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2448 44),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3280⟩,⟨⟨(R u91 Z557 91),Z4690,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1533,Z6494,Z1533,Z1533⟩,⟨(R Z2670 u36 36),(R (R Z7673 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3570⟩,⟨⟨Z781,(R Z5084 u120 120),Z781,Z781⟩,⟨(R u100 Z1799 100),(R (R Z6889 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z2916 57),Z3837⟩,⟨⟨(R Z1038 u88 88),Z5394,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z2233 44),(R Z7080 u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3150 121),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4288 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,(R Z5457 u112 112),Z1139,Z1139⟩,⟨(R u101 Z2316 101),Z7158,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3197⟩,⟨⟨Z300,(R Z4540 u120 120),Z300,Z300⟩,⟨(R u91 Z1426 91),(R (R Z6054 u24 24) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2563,(R (R Z7501 u24 24) u88 88),Z2563,Z2563⟩,Z3352⟩,⟨⟨Z673,Z4922,Z673,Z673⟩,⟨(R u27 Z1564 27),Z6715,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2734 101),Z7721,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3645⟩,⟨⟨Z898,(R Z5172 u112 112),Z898,Z898⟩,⟨(R u101 Z1903 101),Z6957,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2949 57),Z4064⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4356 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5661,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2365,(R (R Z7342 u24 24) u88 88),Z2365,Z2365⟩,Z3239⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4622 u112 112),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1500,(R (R (R Z6302 u24 24) u80 80) u88 88),Z1500,Z1500⟩,⟨Z2590,Z7528,Z2590,Z2590⟩,Z3403⟩,⟨⟨(R u74 Z714 74),Z4955,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1645,Z6773,Z1645,Z1645⟩,⟨Z2788,Z7787,Z2788,Z2788⟩,Z3746⟩,⟨⟨Z934,Z5211,Z934,Z934⟩,⟨Z2112,Z6998,Z2112,Z2112⟩,(R u121 Z2982 121),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4424,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u74 Z1347 74),(R Z5799 u112 112),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2424,Z7391,Z2424,Z2424⟩,Z3268⟩,⟨⟨(R u74 Z508 74),(R Z4664 u112 112),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1516,(R (R Z6460 u24 24) u88 88),Z1516,Z1516⟩,⟨Z2646,(R (R Z7646 u24 24) u88 88),Z2646,Z2646⟩,Z3510⟩,⟨⟨Z765,(R Z5047 u120 120),Z765,Z765⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6828 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2850,Z3811⟩,⟨⟨Z1005,Z5357,Z1005,Z1005⟩,⟨(R u44 Z2175 44),(R (R Z7056 u24 24) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z3102 u108 108),(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z4490,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨(R u91 Z1388 91),(R Z5857 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2516 121),(R (R (R Z7433 u24 24) u80 80) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3284⟩,⟨⟨(R u44 Z584 44),Z4704,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1538,Z6550,Z1538,Z1538⟩,⟨(R u100 Z2681 100),(R (R Z7677 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3579⟩,⟨⟨Z789,Z5091,Z789,Z789⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6923,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u121 Z2932 121),Z3859⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5400 u112 112),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2242 44),Z7086,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3173,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4248,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1100 21),Z5409,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z2278 37),(R (R Z7112 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3180⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4508,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1393 91),Z5872,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2532 121),(R Z7448 u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z637,(R Z4716 u120 120),Z637,Z637⟩,⟨Z1543,Z6562,Z1543,Z1543⟩,⟨(R u100 Z2693 100),(R (R Z7682 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3616⟩,⟨⟨(R Z801 u8 8),Z5115,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u100 Z1860 100),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u121 Z2937 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5493 u112 112),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2329,(R Z7303 u80 80),Z2329,Z2329⟩,Z3202⟩,⟨⟨(R u72 Z331 72),Z4550,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1447,Z6068,Z1447,Z1447⟩,⟨Z2577,(R (R Z7508 u24 24) u88 88),Z2577,Z2577⟩,Z3372⟩,⟨⟨Z681,Z4939,Z681,Z681⟩,⟨(R u91 Z1586 91),Z6729,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2760,Z7754,Z2760,Z2760⟩,Z3663⟩,⟨⟨Z914,(R Z5187 u120 120),Z914,Z914⟩,⟨(R u37 Z1972 37),(R (R Z6977 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2954 57),Z4080⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4376,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5735 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2380 u102 102),Z7358,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3251⟩,⟨⟨(R u74 Z492 74),Z4638,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1505,Z6362,Z1505,Z1505⟩,⟨Z2600,Z7554,Z2600,Z2600⟩,Z3449⟩,⟨⟨Z724,(R Z5022 u112 112),Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),Z6800,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2804 u102 102),Z7838,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3753⟩,⟨⟨(R u91 Z967 91),(R Z5292 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z2129 44),Z7006,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4122⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4448,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1364 27),(R Z5840 u112 112),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z7407 u80 80),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3273⟩,⟨⟨(R u27 Z531 27),Z4676,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1524,(R (R Z6478 u24 24) u88 88),Z1524,Z1524⟩,⟨Z2652,(R (R Z7651 u24 24) u88 88),Z2652,Z2652⟩,Z3522⟩,⟨⟨(R Z772 u80 80),Z5061,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1753 100),Z6850,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2860,Z3824⟩,⟨⟨Z1018,Z5382,Z1018,Z1018⟩,⟨(R Z2221 u108 108),Z7064,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3136 121),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4260,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1104 21),Z5441,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z2291 37),(R (R Z7116 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3187⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4524,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1401 27),(R (R Z5982 u24 24) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2548,(R Z7457 u80 80),Z2548,Z2548⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R Z643 u5 5),Z4726,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1549,Z6661,Z1549,Z1549⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7686 u24 24) u88 88),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3633⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5127,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1880 37),(R Z6941 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2941 121),Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,Z5507,Z1148,Z1148⟩,⟨Z2348,(R (R Z7333 u24 24) u88 88),Z2348,Z2348⟩,Z3206⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4596 u112 112),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1477,Z6094,Z1477,Z1477⟩,⟨Z2582,Z7512,Z2582,Z2582⟩,Z3378⟩,⟨⟨Z691,Z4944,Z691,Z691⟩,⟨(R u91 Z1596 91),Z6739,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2771,Z7760,Z2771,Z2771⟩,Z3670⟩,⟨⟨Z924,Z5191,Z924,Z924⟩,⟨(R u57 Z2070 57),(R (R Z6981 u24 24) u88 88),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2975 121),Z4092⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4394 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5748 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2389,Z7365,Z2389,Z2389⟩,Z3259⟩,⟨⟨(R u74 Z498 74),Z4648,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1509,(R (R Z6453 u24 24) u88 88),Z1509,Z1509⟩,⟨Z2627,(R (R Z7634 u24 24) u88 88),Z2627,Z2627⟩,Z3471⟩,⟨⟨Z733,(R Z5037 u112 112),Z733,Z733⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6819 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2813,Z3776⟩,⟨⟨(R u91 Z980 91),Z5321,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2152 74),Z7024,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u44 Z3069 44),Z4148⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨(R u91 Z1380 91),(R (R Z5848 u112 112) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2442 44),(R (R (R Z7424 u24 24) u80 80) u88 88),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3277⟩,⟨⟨(R u91 Z548 91),Z4684,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1530,(R (R Z6486 u24 24) u88 88),Z1530,Z1530⟩,⟨Z2660,(R (R Z7657 u24 24) u88 88),Z2660,Z2660⟩,Z3563⟩,⟨⟨Z776,Z5070,Z776,Z776⟩,⟨(R Z1786 u36 36),Z6876,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2880 u40 40),Z3830⟩,⟨⟨Z1031,Z5391,Z1031,Z1031⟩,⟨(R u44 Z2227 44),(R Z7072 u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3143 121),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4280,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5448,Z1114,Z1114⟩,⟨(R u101 Z2310 101),Z7124,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3194⟩,⟨⟨(R u72 Z284 72),Z4532,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1423 91),Z6010,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2558,(R Z7479 u80 80),Z2558,Z2558⟩,Z3339⟩,⟨⟨Z669,Z4906,Z669,Z669⟩,⟨(R u27 Z1558 27),Z6677,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7695,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3641⟩,⟨⟨Z883,Z5140,Z883,Z883⟩,⟨(R u101 Z1899 101),Z6948,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2945 121),Z4054⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4346,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z5606,Z1193,Z1193⟩,⟨(R Z2354 u38 38),(R (R Z7339 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3210⟩,⟨⟨(R Z429 u10 10),Z4612,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1496,(R (R Z6123 u24 24) u88 88),Z1496,Z1496⟩,⟨Z2587,Z7522,Z2587,Z2587⟩,Z3385⟩,⟨⟨Z705,(R Z4948 u120 120),Z705,Z705⟩,⟨Z1622,(R (R Z6767 u24 24) u88 88),Z1622,Z1622⟩,⟨(R Z2778 u38 38),Z7783,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3742⟩,⟨⟨Z931,Z5196,Z931,Z931⟩,⟨(R u121 Z2102 121),Z6992,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2979 121),Z4100⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4412,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1330 u10 10),Z5752,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2404,Z7384,Z2404,Z2404⟩,Z3265⟩,⟨⟨(R u74 Z504 74),(R (R Z4658 u112 112) u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1513,(R (R Z6457 u24 24) u88 88),Z1513,Z1513⟩,⟨Z2642,(R (R Z7640 u24 24) u88 88),Z2642,Z2642⟩,Z3491⟩,⟨⟨Z750,Z5042,Z750,Z750⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6825 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2829,Z3786⟩,⟨⟨Z992,Z5325,Z992,Z992⟩,⟨(R u74 Z2163 74),Z7029,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R Z3099 u108 108),Z4166⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4484,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1384 91),(R Z5852 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2451,(R (R (R Z7430 u24 24) u80 80) u88 88),Z2451,Z2451⟩,Z3281⟩,⟨⟨Z560,Z4692,Z560,Z560⟩,⟨Z1534,Z6496,Z1534,Z1534⟩,⟨(R Z2673 u36 36),(R (R Z7674 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3572⟩,⟨⟨Z783,Z5085,Z783,Z783⟩,⟨(R u100 Z1801 100),(R Z6917 u80 80),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u57 Z2929 57),Z3839⟩,⟨⟨(R Z1040 u88 88),(R Z5397 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z2235 44),(R (R Z7083 u24 24) u88 88),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3155,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z5462,Z1140,Z1140⟩,⟨(R u101 Z2317 101),Z7164,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3198⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4542,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),(R (R Z6055 u24 24) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2568,(R (R Z7502 u24 24) u88 88),Z2568,Z2568⟩,Z3353⟩,⟨⟨Z674,Z4926,Z674,Z674⟩,⟨(R u27 Z1566 27),(R (R Z6719 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2738 101),Z7736,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3647⟩,⟨⟨Z901,(R (R Z5174 u112 112) u120 120),Z901,Z901⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6971 u24 24) u88 88),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u57 Z2950 57),Z4066⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4358,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5703 u120 120),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2374,Z7344,Z2374,Z2374⟩,Z3240⟩,⟨⟨(R u74 Z486 74),(R Z4624 u112 112),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1501,(R (R (R Z6304 u24 24) u80 80) u88 88),Z1501,Z1501⟩,⟨Z2591,Z7529,Z2591,Z2591⟩,Z3441⟩,⟨⟨(R u74 Z715 74),(R Z4959 u112 112),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6777,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2797,Z7789,Z2797,Z2797⟩,Z3747⟩,⟨⟨Z935,(R Z5215 u112 112),Z935,Z935⟩,⟨Z2117,Z6999,Z2117,Z2117⟩,(R u57 (R u27 Z3003 27) 57),Z4110⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4428,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1348,(R (R Z5819 u112 112) u120 120),Z1348,Z1348⟩,⟨Z2427,Z7397,Z2427,Z2427⟩,Z3269⟩,⟨⟨(R u74 Z509 74),(R Z4666 u112 112),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1517,(R (R Z6470 u24 24) u88 88),Z1517,Z1517⟩,⟨Z2647,(R (R Z7647 u24 24) u88 88),Z2647,Z2647⟩,Z3512⟩,⟨⟨Z766,Z5048,Z766,Z766⟩,⟨(R (R Z1734 u36 36) u38 38),Z6833,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R (R Z2853 u103 103) u120 120),Z3813⟩,⟨⟨Z1009,Z5364,Z1009,Z1009⟩,⟨Z2207,Z7057,Z2207,Z2207⟩,(R Z3103 u108 108),Z4180⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),Z4492,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨(R u91 Z1389 91),(R Z5863 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2519 121),(R Z7438 u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3291⟩,⟨⟨(R u74 Z593 74),Z4708,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1539,Z6554,Z1539,Z1539⟩,⟨(R u100 Z2683 100),(R (R Z7678 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3603⟩,⟨⟨Z790,(R Z5095 u112 112),Z790,Z790⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6926,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u121 Z2933 121),Z3860⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5403,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7092,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3174,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4250,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1101 21),(R Z5412 u120 120),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z2284 37),(R (R Z7113 u24 24) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3181⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4512,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1395 27),(R (R Z5907 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2537,(R Z7449 u80 80),Z2537,Z2537⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z639 u5 5),(R Z4720 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1544,Z6564,Z1544,Z1544⟩,⟨(R Z2695 u120 120),(R (R Z7683 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3619⟩,⟨⟨(R Z802 u8 8),Z5116,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6935 u80 80),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u121 Z2938 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4312,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5494,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2341,(R (R Z7308 u24 24) u88 88),Z2341,Z2341⟩,Z3203⟩,⟨⟨(R u72 Z332 72),Z4552,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u21 Z1455 21),Z6084,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2578,(R (R Z7509 u24 24) u88 88),Z2578,Z2578⟩,Z3373⟩,⟨⟨Z685,Z4940,Z685,Z685⟩,⟨(R u91 Z1590 91),Z6732,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2764,Z7755,Z2764,Z2764⟩,Z3665⟩,⟨⟨Z918,(R Z5188 u120 120),Z918,Z918⟩,⟨(R u37 Z1973 37),(R (R Z6978 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2955 57),Z4086⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4378,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5736 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2381 u102 102) u112 112),Z7359,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3252⟩,⟨⟨(R u74 Z495 74),Z4640,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1506,Z6364,Z1506,Z1506⟩,⟨Z2616,Z7555,Z2616,Z2616⟩,Z3463⟩,⟨⟨Z726,Z5026,Z726,Z726⟩,⟨(R (R Z1658 u80 80) u88 88),Z6803,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7848,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3754⟩,⟨⟨(R u91 Z970 91),(R (R Z5294 u112 112) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z2131 44),Z7007,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4134⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4452,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1377 27),(R (R Z5843 u112 112) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2434 u103 103),(R Z7408 u80 80),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3274⟩,⟨⟨(R u91 Z541 91),(R Z4678 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1527,(R (R Z6480 u24 24) u88 88),Z1527,Z1527⟩,⟨Z2654,(R (R Z7654 u24 24) u88 88),Z2654,Z2654⟩,Z3524⟩,⟨⟨(R Z773 u80 80),Z5062,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1754 100),Z6854,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2861,Z3827⟩,⟨⟨Z1019,(R Z5383 u112 112),Z1019,Z1019⟩,⟨Z2222,(R Z7068 u80 80),Z2222,Z2222⟩,(R u121 Z3137 121),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4264,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1105 21),Z5443,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z2296 37),(R (R Z7117 u24 24) u88 88),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3188⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4526 u112 112),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1403 27),(R (R Z5983 u24 24) u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2553,(R Z7460 u80 80),Z2553,Z2553⟩,Z3317⟩,⟨⟨Z654,Z4728,Z654,Z654⟩,⟨Z1551,Z6662,Z1551,Z1551⟩,⟨(R u37 Z2712 37),(R (R Z7687 u24 24) u88 88),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3635⟩,⟨⟨(R u65 Z859 65),(R Z5131 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),(R Z6942 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2942 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4334,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1163 21),Z5587,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2350 u38 38),(R (R Z7334 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3207⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4600,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1483,Z6096,Z1483,Z1483⟩,⟨Z2584,Z7513,Z2584,Z2584⟩,Z3380⟩,⟨⟨(R u74 Z702 74),(R Z4945 u112 112),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1597 91),Z6742,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2774 u38 38),Z7761,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3726⟩,⟨⟨Z927,Z5192,Z927,Z927⟩,⟨(R u121 Z2093 121),Z6983,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2976 121),(R Z4094 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4396 u112 112),Z88,Z88⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5749 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,Z7368,Z2392,Z2392⟩,Z3260⟩,⟨⟨(R u74 Z499 74),(R Z4650 u112 112),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1510,(R (R Z6454 u24 24) u88 88),Z1510,Z1510⟩,⟨Z2632,(R (R Z7637 u24 24) u88 88),Z2632,Z2632⟩,Z3472⟩,⟨⟨Z737,(R (R Z5038 u112 112) u120 120),Z737,Z737⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6820 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2815,Z3778⟩,⟨⟨(R u91 Z982 91),Z5322,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2160,Z7025,Z2160,Z2160⟩,Z3074,Z4156⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4468,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z5849 u112 112) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2445,(R (R (R Z7425 u24 24) u80 80) u88 88),Z2445,Z2445⟩,Z3278⟩,⟨⟨(R u91 Z554 91),Z4686,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1531,(R (R Z6490 u24 24) u88 88),Z1531,Z1531⟩,⟨Z2662,(R (R Z7658 u24 24) u88 88),Z2662,Z2662⟩,Z3564⟩,⟨⟨Z778,(R Z5081 u112 112),Z778,Z778⟩,⟨(R Z1787 u36 36),Z6879,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2884 u24 24) u40 40),Z3832⟩,⟨⟨(R Z1036 u88 88),Z5392,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2229 44),(R Z7076 u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3144 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4284,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z5451,Z1115,Z1115⟩,⟨(R u101 Z2311 101),Z7126,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3195⟩,⟨⟨(R u72 Z287 72),Z4536,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1424 91),Z6024,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2560,(R Z7483 u80 80),Z2560,Z2560⟩,Z3341⟩,⟨⟨Z670,Z4910,Z670,Z670⟩,⟨(R u27 Z1559 27),Z6678,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2729 101),Z7696,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3642⟩,⟨⟨Z894,(R Z5141 u112 112),Z894,Z894⟩,⟨(R u101 Z1901 101),Z6949,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2946,Z4056⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4348,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1194,(R Z5648 u120 120),Z1194,Z1194⟩,⟨(R Z2355 u38 38),(R (R Z7340 u24 24) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3211⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4616,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1498 u85 85),(R (R Z6124 u24 24) u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2588,Z7525,Z2588,Z2588⟩,Z3386⟩,⟨⟨Z706,Z4949,Z706,Z706⟩,⟨(R Z1628 u24 24),Z6769,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2784,Z7784,Z2784,Z2784⟩,Z3743⟩,⟨⟨Z932,(R Z5201 u112 112),Z932,Z932⟩,⟨(R u121 Z2106 121),Z6996,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2980 121),Z4104⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4416,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1331 u10 10),(R Z5789 u112 112),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2405,Z7385,Z2405,Z2405⟩,Z3266⟩,⟨⟨(R u74 Z506 74),(R (R Z4660 u112 112) u120 120),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1514,(R (R Z6458 u24 24) u88 88),Z1514,Z1514⟩,⟨Z2644,(R (R Z7642 u24 24) u88 88),Z2644,Z2644⟩,Z3495⟩,⟨⟨Z761,(R Z5043 u120 120),Z761,Z761⟩,⟨Z1712,(R (R Z6826 u24 24) u88 88),Z1712,Z1712⟩,Z2845,Z3799⟩,⟨⟨Z999,Z5334,Z999,Z999⟩,⟨(R Z2164 u108 108),Z7032,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3100,Z4168⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4486 u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),(R Z5853 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2454 44),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3282⟩,⟨⟨Z565,(R Z4696 u120 120),Z565,Z565⟩,⟨Z1535,Z6534,Z1535,Z1535⟩,⟨(R u100 Z2676 100),(R (R Z7675 u24 24) u88 88),(R u100 Z2676 100),(R u100 Z2676 100)⟩,Z3574⟩,⟨⟨Z784,Z5089,Z784,Z784⟩,⟨(R Z1817 u103 103),(R (R Z6920 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2930 121),Z3841⟩,⟨⟨(R Z1041 u88 88),(R Z5398 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z2236 44),Z7084,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3158,(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R (R Z5490 u112 112) u120 120),Z1141,Z1141⟩,⟨(R u101 Z2320 101),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3199⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4544,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),(R (R Z6056 u24 24) u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2571,(R (R Z7503 u24 24) u88 88),Z2571,Z2571⟩,Z3355⟩,⟨⟨Z675,Z4929,Z675,Z675⟩,⟨(R u91 Z1580 91),Z6722,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2740 101),Z7737,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3649⟩,⟨⟨Z906,(R Z5176 u112 112),Z906,Z906⟩,⟨(R u37 Z1969 37),(R (R Z6972 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2951 57),Z4068⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4360,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5718 u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2376 u102 102) u112 112),Z7347,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3245⟩,⟨⟨(R u74 Z488 74),Z4628,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1502,(R (R Z6354 u24 24) u88 88),Z1502,Z1502⟩,⟨Z2592,Z7533,Z2592,Z2592⟩,Z3443⟩,⟨⟨(R u74 Z716 74),(R Z4972 u112 112),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1654 u88 88),(R (R (R Z6781 u24 24) u80 80) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7833,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3749⟩,⟨⟨(R u27 Z945 27),(R Z5228 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2118 44),Z7003,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4112⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4440,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u74 Z1350 74),(R Z5820 u112 112),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R (R Z7399 u24 24) u80 80) u88 88),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3270⟩,⟨⟨(R u74 Z510 74),(R Z4668 u112 112),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1518,(R (R Z6472 u24 24) u88 88),Z1518,Z1518⟩,⟨Z2648,(R (R Z7648 u24 24) u88 88),Z2648,Z2648⟩,Z3515⟩,⟨⟨Z768,(R Z5051 u120 120),Z768,Z768⟩,⟨(R (R Z1735 u36 36) u38 38),Z6837,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R (R Z2855 u103 103) u120 120),Z3816⟩,⟨⟨(R Z1011 u24 24),(R Z5366 u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z2217 u108 108),Z7058,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3105,Z4184⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4496,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1390 91),(R Z5869 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2523 121),(R Z7439 u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3294⟩,⟨⟨(R u74 Z605 74),(R Z4710 u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1540,Z6556,Z1540,Z1540⟩,⟨(R u100 Z2687 100),(R (R Z7679 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3613⟩,⟨⟨Z793,Z5099,Z793,Z793⟩,⟨(R u100 Z1854 100),Z6927,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u121 Z2934 121),Z3861⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5404 u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7107 u24 24) u88 88),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3176,(R Z4240 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25987 ok25987)
