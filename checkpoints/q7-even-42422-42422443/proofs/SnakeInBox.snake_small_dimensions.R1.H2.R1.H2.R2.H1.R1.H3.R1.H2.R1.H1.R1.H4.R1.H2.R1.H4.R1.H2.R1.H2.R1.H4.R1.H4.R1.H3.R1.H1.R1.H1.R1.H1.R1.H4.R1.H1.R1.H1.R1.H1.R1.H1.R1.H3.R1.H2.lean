import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s12194 : Store4 := (node (node (node (node (node (lf 57349) (lf 1466519) (lf 1040503) (lf 9150593950447406153752)) (node (lf 9961448981879698046982) (lf 106115624304800) (lf 3211529) (lf 5903624713299868942348)) (node (lf 51129237069837) (lf 5839167513) (lf 878300893853155356) (lf 13288128538)) (node (lf 125905692598437) (lf 123709958095008) (lf 105563317338136) (lf 1071978771869581404))) (node (node (lf 872488965) (lf 16711688377) (lf 17114816699) (lf 1144030865128407124)) (node (lf 46732801155093) (lf 647179) (lf 3211553) (lf 108861046964236)) (node (lf 121506572181645) (lf 14967087323) (lf 107214464712756) (lf 103364830920736)) (node (lf 10994520702000933650442) (lf 9076843046387410583718) (lf 117658348077086) (lf 10994520702000933650442))) (node (node (lf 13355786375) (lf 35738221977629) (lf 14093884496544902398014) (lf 2023450)) (node (lf 1253401) (lf 15906480269) (lf 3342685) (lf 122055320911886)) (node (lf 122608365592719) (lf 8265136760400524181660) (lf 1144021519816441908) (lf 1900586)) (node (lf 104465350049934) (lf 1135037413930401964) (lf 102266661453876) (lf 104465350049934))) (node (node (lf 106507) (lf 12953575599) (lf 1024121) (lf 2023662)) (node (lf 828750302635262088) (lf 121510330785941) (lf 13087604776) (lf 13959856148)) (node (lf 123705863938201) (lf 1144037465621446814) (lf 1026938375871692886) (lf 15973531718)) (node (lf 93091568025198314593337380) (lf 2056419) (lf 136354475212896) (lf 93091568025198314593337380)))) (node (node (node (lf 77978150488493595035746308) (lf 1368215) (lf 2023639) (lf 6420223629252828135454)) (node (lf 86871016292486) (lf 1630403) (lf 3293453) (lf 720652908340920332)) (node (lf 33537319477261) (lf 8120885273) (lf 1116999920441557020) (lf 1900570)) (node (lf 11745435815) (lf 195720855199842) (lf 92369446043676) (lf 11745435815))) (node (node (lf 2483200005) (lf 33539064422427) (lf 139105067180221) (lf 9150548947436481200212)) (node (lf 7822122132367603810436) (lf 1925325) (lf 3162411) (lf 15838838796)) (node (lf 990895282853224596) (lf 1126021967399051474) (lf 138551552737404) (lf 120957017227296)) (node (lf 103915460010125) (lf 136904835899561) (lf 139648580960286) (lf 103915460010125))) (node (node (lf 13355901063) (lf 139100906021045) (lf 1148555360443547838) (lf 12617932860)) (node (lf 2214797321) (lf 15034097868) (lf 3375461) (lf 999913476015767566)) (node (lf 999903581619609742) (lf 69825498701911) (lf 1144021520219095098) (lf 122059750096938)) (node (lf 1071961176664227982) (lf 139654017663206) (lf 136351925076026) (lf 1071961176664227982))) (node (node (lf 1155211) (lf 12819325087) (lf 1024065) (lf 936830095480487944)) (node (lf 85232590957989897477251082) (lf 1098999269653364884) (lf 16644595832) (lf 15838904340)) (node (lf 1008894837821505688) (lf 53332690051105) (lf 1135030264486920288) (lf 1933520)) (node (lf 103915996881045) (lf 1728691) (lf 139654620758136) (lf 103915996881045)))) (node (node (node (lf 1597573) (lf 4362543157) (lf 136905708339384) (lf 7084333437505344225310)) (node (lf 1812111379) (lf 98531217821735768159698950) (lf 3244303) (lf 130851279159308)) (node (lf 51129237020685) (lf 696345) (lf 878297596123529256) (lf 122059750096922)) (node (lf 15503581351) (lf 130307766132963) (lf 123155772080156) (lf 15503581351))) (node (node (lf 10000375941) (lf 137451571470514) (lf 139104664395965) (lf 16577003528)) (node (lf 7822230220957885309060) (lf 1925339) (lf 3375413) (lf 1071978766500872204)) (node (lf 18144022454287) (lf 68725718556701) (lf 1026927929101942830) (lf 15973220384)) (node (lf 103365704188044) (lf 8255266859) (lf 138549740404776) (lf 103365704188044))) (node (node (lf 9740061028098481635332) (lf 139101174472861) (lf 8523849825) (lf 1704055)) (node (lf 88520954912905) (lf 1835217) (lf 3482023) (lf 990873288056193044)) (node (lf 10625756967207516225564) (lf 105785658228184424664186958) (lf 1116999922857476160) (lf 120958896275516)) (node (lf 167130062766120) (lf 958563) (lf 138551351017536) (lf 167130062766120))) (node (node (lf 147335430619140) (lf 17114325151) (lf 8120967233) (lf 13959757832)) (node (lf 18143888236565) (lf 6376054855) (lf 878294296514854936) (lf 10737680410)) (node (lf 2885984291) (lf 6510321697) (lf 1144039662764933220) (lf 15839510622)) (node (lf 9002839869819446395028) (lf 16980582645) (lf 954857689203769368) (lf 9002839869819446395028)))) (node (node (node (lf 1335443) (lf 12416622745) (lf 16980599003) (lf 864793394579767354)) (node (lf 1220629) (lf 1035945575395639430) (lf 3195163) (lf 8117288045344570212364)) (node (lf 103914654638229) (lf 1794139) (lf 954870334661230632) (lf 15973842970)) (node (lf 101716168319113) (lf 1892455) (lf 11544018974) (lf 101716168319113))) (node (node (lf 1006706695) (lf 35738222026781) (lf 1139548161054572732) (lf 16577036300)) (node (lf 14429642899) (lf 15906513101) (lf 3350935) (lf 87970459942926)) (node (lf 88521357582479) (lf 139103322218709) (lf 878307492533633076) (lf 103365099356196)) (node (lf 1433647) (lf 16846282987) (lf 16912842876) (lf 1433647))) (node (node (lf 92368171745412) (lf 9298023808194401697964) (lf 8523817025) (lf 16577708126)) (node (lf 720660063086346376) (lf 14698569875) (lf 3219847) (lf 1071944682176774164)) (node (lf 106113677910169) (lf 140202833862871) (lf 1026937276360065108) (lf 15973449788)) (node (lf 1532083) (lf 2007251) (lf 138552693194836) (lf 1532083))) (node (node (lf 918828891447050372) (lf 106115691421857) (lf 3318163) (lf 999913475613114376)) (node (lf 15944730714125) (lf 1108007568553853078) (lf 1116999920173121560) (lf 13958987802)) (node (lf 10773132748219717271556) (lf 123710025212065) (lf 1144052856904466556) (lf 1949932)) (node (lf 1515687) (lf 16980549861) (lf 8265096191712208519192) (lf 1515687))))) (node (node (node (node (lf 155653) (lf 1564839) (lf 2040055) (lf 9150593952646429409308)) (node (lf 9961593097067773902854) (lf 106115624272032) (lf 3178765) (lf 81373255860236)) (node (lf 51131384569883) (lf 8120967255) (lf 878307490923020316) (lf 1703962)) (node (lf 8412526040113757855906) (lf 6913040483) (lf 116558433779736) (lf 8412526040113757855906))) (node (node (lf 1409359877) (lf 12416524441) (lf 9372081034554964132026) (lf 1144050656337707128)) (node (lf 46732801187861) (lf 876635) (lf 3277089) (lf 13959790604)) (node (lf 121508719730837) (lf 14832853203) (lf 107215270019136) (lf 8117414157129253093408)) (node (lf 10994736874783047434250) (lf 9076870067985174806694) (lf 123155906297886) (lf 10994736874783047434250))) (node (node (lf 10134610055) (lf 68723839311925) (lf 140203773386943) (lf 135804584968218)) (node (lf 18143619751945) (lf 6375989319) (lf 3162463) (lf 15570419726)) (node (lf 855771900802154638) (lf 9298167940976811278492) (lf 878307492936286266) (lf 1933354)) (node (lf 130854635823270) (lf 9298226494919463764140) (lf 116560312827956) (lf 130854635823270))) (node (node (lf 122891) (lf 12953575583) (lf 8389599329) (lf 76974940848136)) (node (lf 32437673631771) (lf 134705007206549) (lf 1597612) (lf 120956211920916)) (node (lf 123708011454621) (lf 1843297) (lf 1135024766928781398) (lf 14765654108)) (node (lf 93091568025198314593337364) (lf 2056403) (lf 138553498501216) (lf 93091568025198314593337364)))) (node (node (node (lf 1106053) (lf 2023575) (lf 1121531563521933496) (lf 7084306415907579953182)) (node (lf 95667109314694) (lf 1728707) (lf 3326221) (lf 846753699786342412)) (node (lf 51129505521677) (lf 8120967253) (lf 1135014318951071772) (lf 1933338)) (node (lf 15503532199) (lf 1603345245797105700) (lf 98966515908636) (lf 15503532199))) (node (node (lf 9463472261) (lf 94905178124558541550665770) (lf 139105067049149) (lf 9150593983432754987092)) (node (lf 7822230220957885309074) (lf 1679499) (lf 3195179) (lf 15973056524)) (node (lf 990895282853224588) (lf 68725987057749) (lf 139651064365182) (lf 122056528871456)) (node (lf 130304812884133) (lf 136355080093924) (lf 11544100904) (lf 130304812884133))) (node (node (lf 13356032135) (lf 106115557138605) (lf 1148553160883421374) (lf 13289021510)) (node (lf 88520954929301) (lf 15034097868) (lf 3457381) (lf 720657306387431444)) (node (lf 1318945) (lf 53332690001951) (lf 954870336271843392) (lf 130856648409130)) (node (lf 385065) (lf 131407344877742) (lf 138550948364346) (lf 385065))) (node (node (lf 1171595) (lf 17114325179) (lf 8389402689) (lf 1071938084301602824)) (node (lf 85232590957988797898440714) (lf 134154714497172) (lf 16913031292) (lf 15973122068)) (node (lf 1008911880453079196) (lf 6510338081) (lf 1144037463741677664) (lf 1949904)) (node (lf 134702322458773) (lf 9224480056518695862450) (lf 139654889193596) (lf 134702322458773)))) (node (node (node (lf 1204359) (lf 3825639449) (lf 8523833403) (lf 837768498280611892)) (node (lf 10134659219) (lf 126458200121538) (lf 3260687) (lf 6051252709085342334988)) (node (lf 51131384569877) (lf 8120868889) (lf 878300894658461736) (lf 15973613594)) (node (lf 1384489) (lf 134706081112293) (lf 136349911810076) (lf 1384489))) (node (node (lf 11074117765) (lf 137451705688242) (lf 139104127525053) (lf 114361222889480)) (node (lf 10671562903) (lf 1794187) (lf 3473717) (lf 130857722544140)) (node (lf 52229017165851) (lf 12839366271999406669852) (lf 1116999921649516590) (lf 990906277968969760)) (node (lf 129753983254668) (lf 16040960235) (lf 139649252048936) (lf 129753983254668))) (node (node (lf 92919001325701) (lf 139100905971885) (lf 8523849793) (lf 14765416540)) (node (lf 101715631349909) (lf 14430150867) (lf 3359091) (lf 130851816030228)) (node (lf 10625756967207516209176) (lf 105784551419033653416149022) (lf 1135014321366990912) (lf 122058407919676)) (node (lf 434227) (lf 111830139851395718072385586) (lf 139650862661696) (lf 434227))) (node (node (lf 147336437276682) (lf 4362575905) (lf 794689) (lf 120955406614536)) (node (lf 18143888236557) (lf 1108007568553951430) (lf 878297595049787416) (lf 114359946969114)) (node (lf 1017911383462019235) (lf 6510321697) (lf 1135033563021803622) (lf 15973728350)) (node (lf 9002857884217955877012) (lf 16712114405) (lf 9150449835259330035736) (lf 9002857884217955877012)))) (node (node (node (lf 1597587) (lf 16711622837) (lf 16980598971) (lf 1135009372222488634)) (node (lf 29138736029715) (lf 581641) (lf 3244315) (lf 130851279290380)) (node (lf 103914654638221) (lf 6376104027) (lf 1008913530189774888) (lf 90170691190816)) (node (lf 128104447385737) (lf 131407277777123) (lf 95668115193886) (lf 128104447385737))) (node (node (lf 4764803079) (lf 68723839311931) (lf 1139548160517701820) (lf 114361222922252)) (node (lf 10671546503) (lf 14027432077) (lf 3547567) (lf 936836692953006094)) (node (lf 105014166282383) (lf 123709890928797) (lf 1008913530995081268) (lf 13959987236)) (node (lf 3154468879) (lf 139104127590573) (lf 17047060606) (lf 3154468879))) (node (node (lf 756688309476966532) (lf 9298023808194401697948) (lf 1040481) (lf 1900723)) (node (lf 828750302635278484) (lf 6241820755) (lf 3539327) (lf 90169885884436)) (node (lf 123705863954585) (lf 140202833862815) (lf 1117009268907638868) (lf 13960265798)) (node (lf 1466531) (lf 2007219) (lf 123159664394326) (lf 1466531))) (node (node (lf 918828892453707914) (lf 106115557171361) (lf 3547567) (lf 1071977666720792584)) (node (lf 33537051025429) (lf 6510272597) (lf 1135014318682636312) (lf 15972253722)) (node (lf 10773348927598900822020) (lf 123710025113761) (lf 85772107743256) (lf 1071977670881542214)) (node (lf 1515671) (lf 16980549845) (lf 9150539907251877609496) (lf 1515671))))) (node (node (node (node (lf 155655) (lf 1564823) (lf 2089207) (lf 9371954881531346681884)) (node (lf 9961593105863866925062) (lf 106115490054304) (lf 3195149) (lf 8117234002149041668108)) (node (lf 18143888187405) (lf 6510272537) (lf 954870333855924252) (lf 14764703770)) (node (lf 8412526037914533249156) (lf 15772442787) (lf 117657945423896) (lf 8412526037914533249156))) (node (node (lf 1409392645) (lf 16711622825) (lf 8389369917) (lf 9298276011418640646208)) (node (lf 83418980732527781374738436) (lf 1679555) (lf 3227941) (lf 120955675049996)) (node (lf 121508719730829) (lf 16846135515) (lf 125357413204068) (lf 108862389141536)) (node (lf 10994736881380318601226) (lf 128108608659625) (lf 136350046027806) (lf 10994736881380318601226))) (node (node (lf 11208351879) (lf 68723570810909) (lf 1148555360443678942) (lf 12013797408)) (node (lf 2214797333) (lf 5302181903) (lf 3277151) (lf 15838855182)) (node (lf 999887088878010510) (lf 9298154428528259072156) (lf 1008913531397734458) (lf 1949738)) (node (lf 130853629116558) (lf 140203773485231) (lf 105565599039546) (lf 130853629116558))) (node (node (lf 221195) (lf 17114341567) (lf 8389599297) (lf 936825697433911304)) (node (lf 85231410240267290920763402) (lf 134155184283858) (lf 13087653934) (lf 122055723565076)) (node (lf 123708011454617) (lf 6510338141) (lf 1026943873429831776) (lf 14899871838)) (node (lf 93091568007182266614972436) (lf 2056371) (lf 139653010145376) (lf 93091568007182266614972436)))) (node (node (node (lf 1204357) (lf 9076653869361316282518) (lf 136905708437688) (lf 864785697058848798)) (node (lf 95668115988618) (lf 1859779) (lf 3162383) (lf 9395453964)) (node (lf 51131384602653) (lf 6510256153) (lf 1116999920575774750) (lf 1949722)) (node (lf 11745419427) (lf 195719848542244) (lf 105563585773596) (lf 11745419427))) (node (node (lf 10000343173) (lf 104466222637234) (lf 139104664527069) (lf 9150593984532266614870)) (node (lf 7822230218758660702340) (lf 1794243) (lf 3309867) (lf 127557308612620)) (node (lf 990895282651824268) (lf 53332555767837) (lf 878300895061114926) (lf 15570567200)) (node (lf 130303739076749) (lf 1117020816129425576) (lf 105564391079976) (lf 130303739076749))) (node (node (lf 1122313) (lf 106115557073053) (lf 8523849849) (lf 1703987)) (node (lf 84122774184073) (lf 1712332) (lf 3539301) (lf 846758097832853524)) (node (lf 10625612834976808796184) (lf 69825498701855) (lf 963877535526600768) (lf 130856782643242)) (node (lf 532527) (lf 139654017663150) (lf 123158187999296) (lf 532527))) (node (node (lf 1155085) (lf 12819226783) (lf 991329) (lf 9127018504)) (node (lf 85232590957989897410068490) (lf 134155184283796) (lf 17047249022) (lf 130855843561492)) (node (lf 1008911880453079192) (lf 6510338081) (lf 1117018065000661092) (lf 15839494236)) (node (lf 9002857885867424759972) (lf 8389566517) (lf 7822122132363240767512) (lf 9002857885867424759972)))) (node (node (node (lf 1597575) (lf 12953526453) (lf 17114833147) (lf 864790096044884020)) (node (lf 14161191059) (lf 117661100425350) (lf 3178773) (lf 6936696424625011425292)) (node (lf 51131384569869) (lf 8120967193) (lf 878304193193394216) (lf 130856648409114)) (node (lf 2751766537) (lf 130307766132901) (lf 138548935098396) (lf 2751766537))) (node (node (lf 11074183301) (lf 1548349) (lf 1139548161054703836) (lf 135803645788168)) (node (lf 10268893319) (lf 1053962173263921290) (lf 3522869) (lf 9529671694)) (node (lf 52229017165839) (lf 12839492374438441861148) (lf 1135014320159031342) (lf 999913477223727136)) (node (lf 129754989961356) (lf 16846266603) (lf 12886310976) (lf 129754989961356))) (node (node (lf 756688309476966532) (lf 139100905971869) (lf 1040505) (lf 16577691740)) (node (lf 101715094446217) (lf 14698586323) (lf 3252619) (lf 87970862596116)) (node (lf 106113677910173) (lf 140202833862875) (lf 1144021520621748288) (lf 15570796604)) (node (lf 483379) (lf 2023669) (lf 117661971955796) (lf 483379))) (node (node (lf 1206980094170578948) (lf 532541) (lf 3195139) (lf 15838806024)) (node (lf 33537319477275) (lf 1108007568553951382) (lf 878307490654584856) (lf 990879885126008858)) (node (lf 1351717) (lf 794657) (lf 1135043458626453624) (lf 1933544)) (node (lf 1515699) (lf 16712114389) (lf 9371810764144247308312) (lf 1515699)))) (node (node (node (lf 1597603) (lf 12953526441) (lf 17114816747) (lf 1116998272247857216)) (node (lf 29139004497941) (lf 745551) (lf 3277083) (lf 103363488743436)) (node (lf 121506840682637) (lf 6241869851) (lf 1116999921246863400) (lf 10737762336)) (node (lf 128105521160329) (lf 131407277777095) (lf 105563719991326) (lf 128105521160329))) (node (node (lf 4764852231) (lf 33539064504349) (lf 1139544861982818492) (lf 12013699092)) (node (lf 14429708439) (lf 15906611405) (lf 3260743) (lf 114358739091470)) (node (lf 122606352326799) (lf 139103322218653) (lf 1116999922052169780) (lf 120957285662756)) (node (lf 131403384938639) (lf 1135037413930598604) (lf 105564793733166) (lf 131403384938639))) (node (node (lf 92369178402950) (lf 1564735) (lf 1040449) (lf 2023656)) (node (lf 828746454143238280) (lf 7852499029) (lf 10470121500) (lf 103364025614356)) (node (lf 123708011454623) (lf 1144037465621479638) (lf 1135023667417153620) (lf 15570878534)) (node (lf 1466515) (lf 2056439) (lf 136353804124246) (lf 1466515))) (node (node (lf 7527046286980775231620) (lf 869299194305118368) (lf 3383707) (lf 936826797213990924)) (node (lf 51129237069845) (lf 712789) (lf 1144021517937393688) (lf 12616957978)) (node (lf 95119098552483) (lf 123709890896033) (lf 86871619387416) (lf 130856649359452)) (node (lf 2023609) (lf 16980549813) (lf 8265105198911463276568) (lf 2023609))))) (node (node (node (node (lf 286739) (lf 2023615) (lf 2023655) (lf 9372062967922403770396)) (node (lf 9961593105864873598986) (lf 581699) (lf 3260685) (lf 1071938084570038284)) (node (lf 51129505521685) (lf 712729) (lf 1008913529384468508) (lf 14898937882)) (node (lf 8412526040113757855876) (lf 1876069) (lf 86871887822876) (lf 8412526040113757855876))) (node (node (lf 2483134469) (lf 16711622809) (lf 139105067180253) (lf 8265105231896812109908)) (node (lf 6641530511650192507012) (lf 1794253) (lf 3309861) (lf 15570403340)) (node (lf 990879889489035404) (lf 16846151899) (lf 136352529481848) (lf 13959954464)) (node (lf 10994736881380117200906) (lf 136904835915945) (lf 138549069316126) (lf 10994736881380117200906))) (node (node (lf 13355835527) (lf 106115557187757) (lf 1148555360443678910) (lf 12013830180)) (node (lf 1677893641) (lf 6375989263) (lf 3318163) (lf 15973072910)) (node (lf 999903581619609750) (lf 1826911) (lf 1116999922454822970) (lf 130855171833898)) (node (lf 130854635823246) (lf 140203773452463) (lf 123157785346106) (lf 130854635823246))) (node (node (lf 352267) (lf 12819325103) (lf 1024097) (lf 936826796945555464)) (node (lf 85232590831888008332066826) (lf 120960574963860) (lf 13087801408) (lf 15570468884)) (node (lf 864779649745649816) (lf 6510338141) (lf 1117015865977405536) (lf 1900752)) (node (lf 103916265447573) (lf 1859795) (lf 138555109113976) (lf 103916265447573)))) (node (node (node (lf 1335429) (lf 1515577) (lf 1121531563521933496) (lf 1144008873956327454)) (node (lf 783713206178758790) (lf 1630279) (lf 3211535) (lf 990868890009681932)) (node (lf 33537050976269) (lf 991317) (lf 1144021518340046878) (lf 120960238452762)) (node (lf 11745419399) (lf 195720855199780) (lf 116558702215196) (lf 11745419399))) (node (node (lf 11074084997) (lf 1126004373065261234) (lf 139104664527037) (lf 12013600776)) (node (lf 7822230220957683957892) (lf 1925315) (lf 3309873) (lf 1071977666989228044)) (node (lf 1302559) (lf 68725987057693) (lf 954870335063883822) (lf 15839002656)) (node (lf 130304812884109) (lf 7181459499) (lf 136350717116456) (lf 130304812884109))) (node (node (lf 2751668233) (lf 139101174472877) (lf 1040509) (lf 1704115)) (node (lf 88520954929289) (lf 15034097868) (lf 3285391) (lf 9932324884)) (node (lf 10625756950164884652056) (lf 69825364418591) (lf 1008913531800387648) (lf 13960183868)) (node (lf 532521) (lf 1144045712696983726) (lf 136352327729216) (lf 532521))) (node (node (lf 1206980094170578948) (lf 17114325167) (lf 991297) (lf 114358336438280)) (node (lf 1286173) (lf 1761367) (lf 878287699444989976) (lf 846764694902669338)) (node (lf 1008911880453062808) (lf 794717) (lf 1135032463510175844) (lf 15973711964)) (node (lf 9002857885867424759956) (lf 7852564533) (lf 6420178589958019465240) (lf 9002857885867424759956)))) (node (node (node (lf 1597579) (lf 12416622761) (lf 16980599019) (lf 1135006073687605300)) (node (lf 945853788350218387) (lf 126457193447558) (lf 3162395) (lf 87970325725196)) (node (lf 88521223348365) (lf 991257) (lf 878307491728326696) (lf 130856782643226)) (node (lf 128104447402121) (lf 1099008066820260004) (lf 139648446742556) (lf 128104447402121))) (node (node (lf 1105927) (lf 35738222026805) (lf 1139548161054703804) (lf 12013633548)) (node (lf 14429659287) (lf 14832771277) (lf 3522875) (lf 114358738960398)) (node (lf 52228882915343) (lf 139103053766869) (lf 1144021519413788718) (lf 114360215486500)) (node (lf 1062952877763625100) (lf 16040943843) (lf 16644407416) (lf 1062952877763625100))) (node (node (lf 83572078723204) (lf 139100905906333) (lf 8523817057) (lf 14899634270)) (node (lf 101715631349897) (lf 14430134419) (lf 3187075) (lf 8117288049742616723476)) (node (lf 123705863954589) (lf 123710025195679) (lf 1008922877850550356) (lf 15839232060)) (node (lf 1482931) (lf 2056437) (lf 123159530176596) (lf 1482931))) (node (node (lf 918820095354028164) (lf 532513) (lf 3227907) (lf 15973023752)) (node (lf 51129505521691) (lf 1108003719927611542) (lf 1008913529116033048) (lf 114360215437338)) (node (lf 55528894308389) (lf 123710025212113) (lf 1144050657881211000) (lf 1949928)) (node (lf 1564857) (lf 16712114357) (lf 7896161310237346398232) (lf 1564857)))) (node (node (node (lf 7158066364012550996100) (lf 12953526425) (lf 17114816731) (lf 1135012670757371968)) (node (lf 46731190542357) (lf 876623) (lf 3178785) (lf 8117414146134136815628)) (node (lf 103914386137229) (lf 6376087579) (lf 1135014319756378152) (lf 114359947051040)) (node (lf 1044936279962468516) (lf 131407143297191) (lf 116558836432926) (lf 1044936279962468516))) (node (node (lf 9597689991) (lf 68723570860085) (lf 2089087) (lf 16577101844)) (node (lf 14429642887) (lf 14832738445) (lf 3277149) (lf 13959806990)) (node (lf 122606218043535) (lf 139103053717661) (lf 1135014320561684532) (lf 1703978)) (node (lf 131404458745999) (lf 1067481769849749676) (lf 116559910174766) (lf 131404458745999))) (node (node (lf 92369178402948) (lf 12953575611) (lf 8523620417) (lf 1933491)) (node (lf 828750302635278472) (lf 6241820693) (lf 13087506460) (lf 8117414150532183326740)) (node (lf 106113677893785) (lf 1008928926708973726) (lf 1144030866671910996) (lf 15839313990)) (node (lf 33538661720085) (lf 2023635) (lf 139652339056726) (lf 33538661720085))) (node (node (lf 1171471) (lf 106115624304824) (lf 3178761) (lf 666609712409772044)) (node (lf 33537051025421) (lf 8120885333) (lf 107213927710748) (lf 990895278289027098)) (node (lf 95119098552453) (lf 1013431976714698912) (lf 11543969816) (lf 15973843152)) (node (lf 1564851) (lf 16443547861) (lf 9150548914451132366872) (lf 1564851))))))
set_option maxRecDepth 524288 in
private def p12194 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4f4044400982e200223fdc3b3079904fe09f80888ff300f416280728fef03243fb47e58f9209b43e642ef86a60bbc0ed403980721f923dfc7bf00ad1fde01c87ee8d3f083406a87d2817b02f417c4197832e1a7a0f7c21903dd1fd60de81bf04191fce18e8131010e125c0a747f1863a04c424e80868fdf04d41b587bd0fdb053c3f5c4a309251ef616387bc8fd303642bd47e582620a8403947bd826a01ca3c4c03d058a04c4079878900e50a7e0dd8171053d05e60158076813705c40bc809b08ed02c61fb80b08f6f0b1c09b80628f6304f43e547a5811610843e543b58dde0fac1da82b488830ecc22040b184361032055c0b1001a02aa216c2bd077a109e21684270dde1f941f5479f890612342674791899e1e2e247848500c11e263c580748e670e4c3d244cf8376133a391c08900860832387c2d305e91bfe1d983be8de7035c3c444d186361342245c48b00e917e6241807489b70fec21c44d98082015a26bc09101fa021a24ec49d092601ca0d1c171034513561ce829289a30d9419944cb8016022225bc03f030d078618e80e683ab07840ea84b709b50096088802500e912ee04880e888830e741e540d3863e0c2a065c0cb01a60832176c13705da00140394401808e131a18ac04701110c2e01286f285db01943db422b81f208aa148c40505d9079618a830a8343019c0d041a780ce069a0d2c06703490786200844081db0a1c14840eb80ca03b2072c06501c903a603280ea81cf0194074408780ca039a031c063010d074e0e981e08107074c0f2408180c60202039c06301050186030807280eb018403a44b7897612da004c4d90011130e26884ca88ef135423b447589ae130a004c475001111de23b8008899f0b14031879085af100c3de418b880e062a05cc2d70171071e20281c6889710143cf4445880617e2149c2890525023e035808e8467101422241d983b208ca223c405088d01ee034807a80fb01a403e440b8806102a1d1c4050895025e0ee809683df075c0f743a1880e0e8214cc40707450a56144829883b70a2414a417383b605ca044c06b011101e6034807880ef01a403b417f881205fa179c40905e50bd620482f485f3102417c422d875208b2262c4cf09891bce03080f901221ec403a46ef864a1bba25cc041030f03440c1c02d00ad017e03482bf023a12e202ec05d0016017a007c187001e060a045c06b008a06f404546ef86460faa34fc19d0419126626c84988d2b1a54081810d0de51a5639980f50e1d1a2e37786950d1603dc34f46ef8dde03cc08586fe8ddf1c8c08086ee890b136424247e786f60b2a3f2c28b056908be0ec822e8fc70c841a047e1883e11223efc37b05a11f4e01f87d2824301a4090468984fa07ec0a341098d12042407a810d0d1d1a263ef811502061a223efc69901fe1bd21dbc3eb076e0a3415a416982d605a410f827e8cf30a6c33c47dd85760b323dfc0b30f7d1f6e064814e8fb30ddc15b82ca8faf06240e14497892e135c24f42f788120bda1dbc3b9076e0faa046c06b01191f5613981508fa700b402d47d1805e035c0cc805e86fb0adc1be82ca8f670a341f544b9805601da1b3c36706690a86150829d0f65122e25c848a8f9f09dc0a847cd807e1e6a251c4cf09451f2603487c88f9701ac3e4c03f01111f1e0cc805a893b133c24e47c580820a5a3e1c2a505561f060ee81db003d131e1ce8296895f131c25747838f060a5a037c061004a041403747bf80b2015c11180da884304e409d820c817302e417a426b880a09ac2104449880a1122206c40308191e5e20187968f5f01ac3d747bd844e1e5a3ddc26505051ee60fd81f702851ede18f813701cd1ed610282828f67024407347b181ce1e1c24142f785a60bda3d7c26d03821eb610481428f5709b40e047a982021b3a0c5c18b07411e9e36a868301e61b3a369c0f30da51e961c883ea8f470284373443d880610f225ac26f0795044e089868e88f711ec25a41e383a6078a3d0c21504fd07ce0eb81f28293105421b4145828a08140a446df81fa1a22366c14f0d97121426c84a089a71b3408086de88fb0ff421c43d388fa134c1e944218842112221ec3f1081510ee08586ca8457040407986d683db075c0f641f183ae07c20eac1d50455071e20a8446838b071410181c6881f0b4c1754285887a0f5c21d423183b2106c118422d88060fcc20740e183b208b206cc0e103f60362140c28503ee0a023cfc26508911e7608b860180d200c403b45ff80d206b4160803300f117de101827e82430afc018812100ed0a5e14482968823100c112841085db17dc102844a85cf0b9c1ec82ec8bfb0f5c1f182e48bf702dc06f45f7880a0bd41f18444881f089420742fb8bee17ec2ff82fb0c0117e611384108bef0c2c2fe82ff0bf10c2e181830b0bed1e6e035808a8f0b01a43c241a380ce068a254c4d7095112fe24384ad899e12fa23cc47909591e661d982b4894f131c25344ab89b212aa038c06100e11e5e1f8840c810b018c042479580b2015c111819e8f27087c1414791807a02123c7c19b00b11e3615c82cc853f019c042829f03451e2e241848d89ae12323c4c0cf04191e1e26b84968f0b0aec03c44a589aa12923c1c40703160832117c26b084208ba1c5c405078e06441d1438387060e2a0bfc0b705e905f60be817f003d) (ReplayFast.packedGroup 6 0xf9c1f083850fe5037e02680de823f047c16081af08fd070e20e82b482ff022c0df872282fb0e441da416d896a07020b5c3630595012614980490e1d033e3e5803f099502fe05f82b90ee902fe168837b06c6033c15c82b705761aa43b68771102602fc374413b82a6070a096c6a505be1a0a069c78f08aa11742278624819f01040ed82a50556034c3c2802f0fa2015c02c87c3019e1e0c130826f05a20dec20880b902fa085c2dd40d381a60aec15c81b281a704ec069820503ee0984136826702c201040ed84b905720adc15d816d06f60bd409683d907c607c440f415782ae0b42069c13b01a60adc25c82e70082076c3e2816105a2058c1bd817f082205ac11d83c7052105fe0c8839d039105ae0ec830f062e17c20b3c20107d20bd20b0c16105a104ee06987c50322101c02081db097204ec097816b02ce1f7c3fb4167808201740b3821d0392131c0cf416b856e0b9c0fb826104de05ac0b3837b02fe0f642068217047718841878622842f11540ecc45d0c3904ee06987c5032207140e087ab078e0984306845d0c1d034e3e28191080e01040ed84b905720adc15d87b10f96054c09c82f5025e04ec1ec83e307d20834379805d043a085c1688435056206cc0ec823b04b61a7437e86dd01a61d4a30fc36b0c3d204e18d8812848706bc121481186ee2042411c11f0c01177614085b48b0b04c43fc43df87aa0f7a05ac3e907b60b92059c0b3016a02220a9c79b04da022208bc11702f101d6080807481a30dcc0a940bf8ee21d7c17880bf053619d4068805d0b0a067418883170baa17740c3c3f5081902fe3af82f9017e061c410c29b0ce9207e21a8258903b04bc3e5481b87b60fa40eb81dd05ca02ba03dc11b00f520661d982bd100901560cf8054902f09dc2de47bf81e61e4224ac1af09291b46048879c876b0e4c1da469f893e053a334c2290e7d0c261c983088ccb03cc3824525853619a225ec29b0cc90d4625e84c506a1148614d8670814b044401280a5090d134e29081770a49029625680a483cb08840f2442b81e61c52104c4d301fe045436841a78f7e1a7a04dc42b0135039e10f80da81cb039407380070546069a0c7c20903f2036a0c6c18d031e083240ac3f108710d9e21283668fc70ddc3f143c388660af41e143df87be0b92406c26507991ff63cb840d07ea0d12365c6cb00e91fce19482b48bf3056c16844d1873a135402483c9096a0bd41f1844881d308a407f80e90bf102ee016803f0f9a02ec3e5413b807e1f1c01787b105121ff421d813a86a70dac1a9442181e6053a0a9c27702a50d861fc8396808f011c14b880d0322134204ac09505c90a56204840506c104ee0358289101a0c5409d8421031a064405c82948f8f00bc06b87c68deb098413f42d385a605fc053449781ea1fcc24b86f48fe708a43f945fb817202bc05482190bf500660c28019015d11d6001847486a70bc41a946f582661bd2408c12306811bd607a87d486670c7407b833286a704cc18f835289a30c54268880c84fb098c13e443b80d600fc01787c0845708ac21d810502221bd221dc22b08761b4209fc043027d0cd618e810106691ff62038409008e0a523fbc17f07d21bca3e9c0d10fa50ed615e83b48fe70c7c09980e68e47108439147f1880e1ff23dfc0cd0fa51ece05980da801f07a4007479d81ee1fc201cc0f70fe5008e01180388ddf0b0437742f7816e0bda05cc40901711e3e2f485d308ca17aa3c2c02f0f1d12d625a83c88ddf06bc03c468b86d60bc416183528c5b089c206462b85161eca177c2c705dd11fe018807c853f11fc246848109560a7a314c1050fed0b261bb82c88997056c02b4495858201f21f6c4cb09290f161e282b48213042434541e387da078a313c2210f2d12a60598142874709bc1d141a584b6099c0ec400581ee0012074c4a90f0e06940d082a3000e03a2218c26f101107b610d83f703d902ee136805700b202ec3df80d503120832208c445082201721f5c24d0501026e21883ea806700cc04d43cf85761e720d4c2af079d026e0d4807c80cf019c04d461f818a053a30dc0c102a50c2e0858060853b00ac3c24087863a0c2a002c13102a2128424f8499091a018c040829d000a021a086c10d0fa902160dd80848563055c18a42a7854e0ac20d6c395058206b437f407b858206bc03d44c1807e1efc3e54475863a03dc04342ef863611d424683690f7a04d401b82ee89170cd424584c085d30fec1744619821620440304617857605e230ac20503ee037a309c0190309162e2bd858b0142163a186c33907f610d215fc2710745090e15f812500f908fe17a81e4847708ec30f8617046e186a11dc23b0c3208fc30a423b8476090c30942ed8f0e123416382ec86130e443774305880e10141e4404980920a5a17dc035014d079617d81e506120c14180862a861318a4186862c83cb0c4c0f283090c4d204e16f8111004a204625f833289af01040ed44d184da070a24ac2bb00ed02ee05d80b300ad106618e84d6814b0b7c2684039818603c404880a5092a12343c38038831b007c3e0818d0419105e20b8419056906fe0df813b0119203e02084c6901b011c3cd480b87660f02404c4150891201e15c82c886cf0c6c1b3480586420ad2401c02700e10ac615883be900300843ffc10b00e91ff620183ac827b)) (q (ReplayFast.packedGroup 6 0x13520c0c2af04c2203207ec2a5002201da00ac01100360a0407e83eb0496093c00a82830442087c28180a700f20fda00ac2af002a09841328263079a023c1f38537089e14d207ec017055e03f4141826104ca0f343bc40fd850207f40fa8221043e08540c082a50022094403e80fc830314a4230852681fb0a34008828b0036094404d84ff014e0a52041c2b301f9005e00b878d0ecd005e0cf82af054a005c1de839307a210bc00bc4e3033e189c0cf824f0b1206040c983bb0fe20abc152828d003a004400b8289075a062414c87fb04c21bd41db81f5041e0e4421382ff010615c422a856c81070a2c0bb83ef071a1cf4266847b0106026416f82e905550bfe29e84550a810aae2ad84550abd06260c0819307761fc40cf824f055e0a9414680170512099420a838b076e09fc0c481f5043e109c26d81cb0022006c05685310a5a13cc29781770a6509e63a786690e05067e0cf84e68353038c37e419f839e06020c8c19f0aea11c42b44189803a00441ca8184830306a40c083f1080609e415782a5051a0044145801700361e5c05882d703ea0894278834f084e144c15582e50a2a1464056823701421b720c0c19103020a3414482ff03120e2c1d54189831212ca17fc189096606a40c0827903220a94145840504de105440487330c9e09dc3f3864484f3062428b81a904f2097c2594279831206a428b819104de202413c825f0aa109e6145846d0a9e0d642a682ff0a960fec19541a9831206040d4827908fd06a60c481a88557100c15782a5051a005c20d84271029071e13881c684f30abc15283a90779097e1128796832306240c8420384ea09dc390419189ce0734272418983020abc15682a50516138410e8191031209fc10381ff04ca097c13c4189870a060427081910406091c10e82af055a0a941458189050607fc132827988461ccc1de4189855e0a9400a827907420ef41d483a509aa0f2c0ae818905550e8613c82af054a1f5c1d083e7077a0ea42844385880e1014171866084070abc15283c08323138410e8181032209fc1278203054a130c1a782cd0c9d080e15782a507520efa0c8c2650c4e062e274845509d906060c0818b0406088410e81910a3d080e23f85530353145c234851e831706040c5865b0cba0abc152828d0022005c00d8427069e1d5413a87770792105423e84db0406145c29c854b044606a427a42038022006c10e821f0a26146427881a9815a1e8a0cfc46508d6159a0c0c18b0302196c32e834f0eaa09d4152828d055e005c213843d03521544259846d0eee10542a7819f0892136c1ac854b05fe15320d4c2af0dea0f2c3bb418183160abc152840b07820ef426a847f070a080c0c081a8870b196c32e82890eba004400a801b050609fc1db816302ba05941c280a701121a9c3a086e70e121b0c07c8790874300543cd41a9802a098413282630a2206a404783e68323118428e418b851a0a240c583a10322144400a83e90f361b0a2c4c1f90bed10461ac82f2833f0abc1468289082106060c0819e8aa70894205453b880a1054315453381421b6a284c53308c214d2205c2af054a10f420583f30779130e20284c289ab13542b384610ad1140e28584610a111356233846d0ae9132e29d845f0a81130e29584550a4d12ce259845d08de15da25cc45d08d215e2259c55508aa154223fc47f0aa611842a8447f88de11a42ba444d88de159a217c4e9048b118427540e584520392118c503048a08c42a94079854a004403c824d00ed10a60fd87b480e70b0c01e813500e61fac3ea40958156025405342b385661ea437143e787ce1b1a208c203074212d2204c41507e210da1c1c21d0f750b5616a82e4865b098c130808c83a7074c196838284270c841a141e38426078a1fbc7a7076a1a5c078868c87a3088420643b7842a092c13f438f880e0644106427d8f7209f2171c3b307910b8617082e3076d0e361c683d1071d0fa60dd874087cf06ec3a243e182fa076a1e3c4c709aa002c2fd43b58566041407c86f106fa1c0a191c29b0e010ace07c81110e0905f619182b302f90e4610a821d03090e1615782a5035e0d3c1e0437b87f60b921a7c429085e18aa1a6c153028d0a5e025839f052d01261ce8048869716240e7858c869308840c3401983d200d400c433187ea18b2197c3f7043607c2196c4c309650cae19c82e48073024401c431781e604c42c343158956068a089c40502250be6101828285eb11342d9429584560a54347868501e21a6207ec68d0d4a03f43414295852a1b7c3404295820e03dc33f4113852a044a158c5e30bc211342f241138806102408982b10c850a4635286650e51099e133829085630ac417a82f901c61644231859485f3172c23185c685eb168c23185a68563164c2e480e30b49082615882090c050bb62ca8597089a164a158c46308a2181a149c2c10779099e077829304cd044e08982b10b520d242d042b186960d342ef42ab81120702104c44d0c09040e08187510d3a044436e41138bca176c1a785a2821f1d5c212876c8207043c089867f02061a12089c0fb0225043e087820885270cc419785d6808b0114044429184ce1644195858e84cf16542ec832d0bc5096e09882ed0d3d08ee25a8808842f107411941db80d61e62021c3150112010c17c41d984421ff20b9c01d02e6) (ReplayFast.packedGroup 6 0xa8c07d411b82361252004c029001101de01582c10dde04a403b40fb81f602440328171045211dc24d84ba831b1e940ce87d2801f06ac007418b837202320c2c3270772052207ec2bd0766004418280fd061206120c3c187099d06260cb81a6830f06ec18a848e830b10cc1de40118022076a0c0c011087505f600883c482ef00443e041758022105a0b2c0111009052600882b4803f004400f413782021bc207ec011057a076c0be80fc81d706ec003c229063e04dc3db848f093212ac07580070341051e13687ad0391047624e81e080ab00443f2803f00561f2404580690bfe20640a381fb041602cc02a80f980220ecc16081db00d2206407c817d07360a4c11d82e28207031c36a40fd83620a9a07cc011076601ac15e83e10859038e071860b03961842071c1cf039a1822001c03d058a1e740018788819f0044137818c817700443f081c3089102c6079878b0b0902a6410875e814707f4103827e81431a543a7409f8f721eca04dc1650f2501f626080cf05a1019e161835280370c8400d4033856e1f8a00ec4a500cd006e15b8810802f12dc05d4015826e1bc2008c01500220074077801700660282008c01b002a005c201801d01de0ab4152828d00220a2c3fe807703ea026c03e83b50d3a03ec346407d8dba1b3c07f86828037047400bc017002a00740778011003602bc19880a680670ab4152828b068a0fd4175401781620056217801d013e028c0eb83fd0a7602a400a84590206005c0418033067213f4189855e802f03bc07e401583ae0ff429d801d01de005400b82a50022155422b854f01c601f4129828503de0ce427a83130a95038e00a81d707fa14ec2aa84570a9e0074145828901060fdc019833906f213d42a582f306021532054c01702ea007400a80a9050a094c07184590a4502a627381d707fa14ec00d80ef002211640818549067202a407180f902ee143a071c1d707fa14ec129852a8147007407780150022006c14480a3015e029c17b80e3067211bc2a683030a9d038e00e80ef0022006c05783fb05160b92051c01508de14e405182e7030d028e00b8015003a197c07781490aaa115c2a783390a96028c07186dd047a08c42a14149882a1014146828b013618ac1fd854b01461b7411e822f0a850476050801c81f308e40d440e3851a0a2c31f819e813f00740778015051a0044145801b0aa2052408e83390ab6027c29e80af0482028c31f863d01f1027e00e80150aa2052419c855b002e0a3414581d702ea151c11c80e3006613e404f863f01f3026c36e403387fa075c07782a5051a0a2c10c81ef03e2026c01986410c7e03e431c40e381de004400d80e3015105d61fe841b049210da071c1490a8e08e40ba86fd01c614340bbc15b04050476145837b002e0a1400e811d02eb094c293411d81de004400d80af014303bc152801100ee020a00ec4df02ea061400e80a1067a04740a4c4730acd047626f8175030a0074050833d067e11c418785568143064419d818909d1007608e818502ea137c00b801d067a1024239845d0ad50076050801d030904760c2817701420076234801c814305d426f80a1023a07b4091832e823b02840c2817509be005c274846509d60cf412a83fd0292040a050c18502ea137c00b80a10302149c08e81250365060612280a1030a05d426f833d08e6113208ec1b7023a080a081c1030ad611642b3410388e2117c2bb40a18206028426f8175067a061412f84730a3505de2018175051a0a2c04d81f50f2d028608183f109be05d419e80a1070e061400b817707ca191c21b825709a505de1f88403051a0a2c04d862b0812106c26581770e7208dc2a2845f0a91040e0c5818502ea137c0e9833b0aba12e40c0810283a711cc2b4418b88d20612050c18502ea137c00b818b051a0cf405083610aca11c42b640a1814211cc2b2418b830a05d426f818b0ade11ac22985650ae20cec0c0855905fa15820c5c017014213a400b8185051a0e5c1ff818988ca0c3c2ae4187861e152a0bac175030b0054273417588d205d20c0c28b051210420bac4df09d6005c142825709c5040e17e856281430a34050401d803a08b40e7851e803b0074008856f016214fc0c28225030e1574081831109f5040e1f7821102ea11141d3827503a615ca050c3f3072d01e61f884150869005615682a5002a06040b1810304ca028403c837903b220242814079814200540c0816300f2005c142810f0a15028603c80150302058c00d810304ca0a94008807702ca005c13f8215014e028404183791011040e00a818102c60a9403c8017055a040c14281d90315040e00a818102c6006c152801100ee059403c80170312043c28585790206115405483490ae906260b182a5055a09420c0c181054a0b3c00b820f0efd060600a818102be01e400b84d5050a0cfc0c4856709ee0c4c2ab418988da13a20c0c017054a0b3c3bf818100f21e8400b82a5059e1dfc0c480110036029c10f8079030209fa0c4c079002e0ab4152828b03120a141a083fb05d5083e03c8181044209fa0c4c2a5002201dc1074079802a005c271824b049a093c0c4807901430ab4152820f02ca0284128c345069210ba050c0830a06140427783490a0a0284374420f855a0a941a180830a16119c283419f8c7a026a0c4c0110036029c05781650662))) (q (q (ReplayFast.packedGroup 6 0x30e0a2808f0af901be00e801500fe01bc3ec814502461aac18b870c80df09dc03740b98082031434880eb0d6101be00a86eb002a031402080b900de121c251814d02621c3205cc041018a1a44098814d0942127c24c848d054202e2047c131026a1c5a020c10501e21a42019c377006500763b58015802a0a040208015003a09dc0908285011d010600a8040811f043c2e84049825604242c64041836a09dc2ee4015802a00743b4801f8576208a00ac0150d52042c385801b8262030c250801e802b1da402080150d4a19cc38280d106c60b4200ac769003a048c00d87d900fe051400a858701ea03cc191866c803700743b4807f0246012415b808f0e1204c408d80f30c5e18c426e8587028a0c8400d818505c101263ec8048811f048c3ec80490d4d01063b68769003a0104354875f0e1603cc0c54041805a1f1426b8041101e0e7c3ca812303d21f640474039849a166200ec6e9003a1db41b880c500721c2a00ec7690fba1da415b82c90ee20074354413984ee1672099c2b70599012602483c6823b1fb43fc411b82d6034607980c900421b2c068400386e2000c08d8761018201040c140618d9a0182063c0c7018a19aa08dc1310186128406840fd831e072410281f701b50076082806f026a007424340e980da03a2038c0fd00e1004607e8010822f201c003410d8f1a001a07fc7df00ed03f615c800681f308d40a581310b3609f42de40eb86d6096a019c03304260fec20780ea81eb03d433140eb81d60d7a07ac29b0d4103ae0e3835c81d3042c14840e58ec200f436340d182621082063c0c9018e1b62067c405019d030e242849908ea1ffa05ec0c90fd102e603180a183761a6a03bc0770ed102660dd874a81230294374408f81720b4c0574085855205b203dc2170466107c0a44077800e1daa039c803097e065a038c395033d005600a86c10e5604c43834015802a1ae409986b480d30f8c2fe823e80cf019c234846f0bcd019e2e784610ba10196236845b0bd100de01b846f08ba17a202fc5b105ea16ba02ac271017501461048594806f173c22a85d2805309c44044007800e00a43b383b3073a12d42208297038100a62008766801f0d34044400986e2031401c40078eb6001c00781ad0ecd001e29080070012003c1608117023e01a401687670ec60ecc0508029060a00dc35f803f0fca022c09f8177031100de3938703007a0b140988279023900a60038009001e0b0408b811f01421d3c3b1837f006e1d943a7805104e60da401487c90fca1a242e6402980521ada028c28f0d760d9417887c9017a176a014c1730d79003e00786a2800f00a4007800700a206a414d86350c6603e43b340518cfa18ec07e86ac8053001c15e800f07661a8c034805f00560594121874f00521aec35b86c900ca1af2014c02b00be01a401f817700a90076251861e800f0ecc15e800f000e12f403481650cf2003c15e8007097a00743a78433035e202a00ec70301d60072003c00f0d46017c01582430e9e019c00a87f9092613140288029030e06ec15180070d161bc2033c00f0d4600ac121874f07660af4034816500be1c4439a8179026203d42478749093212ac07240518e3e019c37c403b85021672014c6f701d61cda00ac1350029003e01d80290a42003c3b383b3072a0674028874e807700a401d873a80a31afc381873f01fe1e42014c0290a42003c15e803f037e00443e587b10f360c9409c805103021f1c1c7844905c500a601487270d7e1c0c3df873e8053148400782bd076601ac0b2805100521d3c39387650e061cfc032c36d092d0146290800f00da1d9c32780fc80530af41d9843303560f02012c79f00e1003e3b38763001200a402886bf0e7e1e4408a80250e761d3c0cd800e80a300a401dc73f1006120c24684cf0d7d00a639f8767001200b4035803f02ee0ecc182818d0ec600a401287270e76042c185819b0912121c00784af09461d3c1b88193021900a6016806b007e05dc1d98305031a0264393870302160dc432686511006121c25684a3066a0ccc16e82db005206e4047812f0f9d00a60858803090e128c2448479094e05c401381a301d20ebc1d883d3096213241c4817b03c60342004c0090ec5007614d866e8013007400486e102221e4439f401d803a1482012c3950e75007600486e1004a120c3c386bf0e06207420c40098ec6002401d84bd0ece14940d6873b0e7e00a401e82c5050e021414f84910ce2065400e8050807700243b386a3035a00ac370803b02361d3c381873b03221cfa01dc03d058a1c0c3688726806f1c9c0398764803f09dc1b981508013069c00f80770a4a06a416082870e7600a433887030076019404881950012120402880c30e4e01ec3a780370e7d0026004873e80ef12f400fc1a70d460b0435f801100ee01ec00f41a98536199a0d3c767035a1a8a0bcc03d0f7a1614388407386d201ca0b6c16d079505ce1b48496803f01ac01f87cd0f9200ac0bc81bd02521ec409c8173003e0b6404b41a185ce04b42c7419f83561bfa09dc13b0f35062e3c88742821b0434139812f031607420cec1ab0785003600686128327064c0e7861b00b5065e08a8366827b0b9c07dc2df0b1d03860dd86fa806f077c0148229002206fc18c80e101f6170401b81f3027a0f641eb8328832300a4143803d030e) (ReplayFast.packedGroup 6 0x11c325401d803a013405a81f5007e01fc036802b005a012c0b385d500621ecc1838582806300fc036815700990076057801d007e00b403f401d815e013405a81f50402075c0ee801d006a02b40b080de803b02bc05a81f50402075c0ee808101be02b4005803100da04bc3298637003a1912040c0af009a027c08c865301fe18dc32b864700e61922026c0b503ae0204026881b0156002c2fc806c809b02d40fa820103ae02bc2c780a9009a027431e40af8ca60b7c31e40a9807e01fc0158082810307d410081dd03ae02d404080db015218f404e806b020e194a04ec5c3013a160a054c1f5040207740eb80b50102036c2c5863c810302ac05780df005901663eb805880f7020403d805a814300bc050803a80c3100c20280d280af00fc030404d809a037201dc0570075016602c803a80b7016c01d405d80ba00ea050c0d70075020606a803a80f7066401d402b805600ea016c02d007500be017803a807f00fc01d4023804601ea023c081008d001e07f8006800b0cdc0024057807e015a02cc03f00b1007e00f8076813f0f3c03b405b807e016a049c21d0505021e0098093001d008e011803280c70d541ad808700dd00f615f83a300dd005e00b803a802300440314001807a0002019c0330001018e09d8000804b018c0004023804a008a03dc02500f502660bf8000801f003c0004097804a033a048c32d0001004600880008087010c0004045808a0002047c0b3000102360a98000811704fc0004017802e0002044c7f50001011e0238000810f00940be408587da0002040c401000101fe012817680fb00940ba4075837e0002038c08b000100fe01f800080df0234000406d81120002030c79b000101562c0804f0b59014e0fc82f880730094000805500720232010c1150042122a025c0ff024d00563ee80ff024e0a540d0800100a603fc378801500761f2c0978729010e1b5200ac0ff00a6040c07f80530e5203fc029801501fe08ac0368127009a0364025405380da03fc029812700c201bc01d406181fe01b40938053021604f400087cb025e042c1b886cf063a1864188806080df042c07f804d0179014e00086e3018a03fc0368127045601bc03e813f0af6014c073834a80df1b8c06280ff00da049c11587e880d70054394402580d6000600082cd0572009200ec10b0039018e0bf81bf011600f2025c2e70bd901061f88434807b09ec08c80cb03ce05bc05580270bfa1e6c18681a4807719d408686768067111c0a08032807309bc05d403384de0232006c3d9001a07ac04b400180021afa00ec801090e128c00e40278026002c053402580021b12011c327083a052200ec3710fb5006e036829101d204da000c0010f1a006a000c0010ef1006e000876a800b0fec16a4001821a0002001c7dd0ed1000603b80010fbe000c054877100ee000416682a9017e0f3421f83cb07320b441b1837d00060b1c3af876d007a0bc418d8004800701dc001877480131dc4048876c800b0d440764003859a0aa4268400180021cc4000800900060014000807f0d2e1ca4396801b0e3a1c9439780250f22009c08a871b00e21c8200dc39d098e0b340258084802b0b7c36a40098fba1c9a002c13300071c9c000c0150006000403f80090e1a006c08f876f0eb20dc413983e70009006e00a800900721c34355801b0edd002600a8001001201043b54009802a023c03f8145038a0f9c2cd4007800e0ae41d9835706b605243d787fa8007005400e80030e1a1bac0758009004619ea00ec03b003a00540008003025206bc14e8032800700543b587d9002a007401d812500fe051404780028077005401d801d024e1dac3ec806e8077000400e8127002a1dac01d804186ee201a01dc0150dd6005400e808f00fe051407780c500c6135c0e28041016e039c06d822301c500ce376877d00121c4a00ec01500761dac30b80d90066007407886ea803b00743754033802a000401d876b0c2e031c06c807f0066030a020c3e70bdd00ee00080150ed600ec01982e7052a03d43754033857200ca01dc01500fe0514047803b0b0e0104369406f8d561dcc33b86290dd5018e03f80c50ee603943f74015821a000600080150eb209cc03f81c50e1a0f9c07c403b81721a1a00ec0c50211000e13b803a8003007404f801f002a01bc000876f06e21acc38c80d10ced000600a806f0002027c01684d900c61acc001870c80c71abc38a80b10ef500e601c80f702161a4201cc42b0d5d0006037801500fe000430a84a9007201d2000c001013e0054066808100c600e63868131007204e2031c09f00020334031408180de005403180758e3204c418b858701ee1aba031c235002a01fc0a3814304ba09c41318269068e205c0dd82770b8a174c20981d48003005403780f3011e030405080ef023a053c24f800103761d1c04c82ef0e99000624f848d094212140318081058e000438b878100ea1ac2050c01500de023c03f81450b0e01fc0e2859b0142042c04c409f802a1bac00a806f018a0414037801500fe027c07e82e701d6167c2df813101c103c608380f10e29042617380eb0bd9041617380eb0b0503d6075858e81e70dac1b8878081d70b7c3b7406f803a01bc07582b7024a1802075c01d00de049415b801501d600ce190803281d7007403781250c2e036400a80c700fe)) (q (ReplayFast.packedGroup 5 0x3fc02580090d51001e03b803105760ae400080050046001c01f806d0016056c017803a801700042e684670ba1001e03b80ff001e001c2e680150ba2101401e84630132005c2e74007801a056c036806f0026002c03b808f001e019c0038227012d003603b80ff001e019c02a80070806089404c803c800f1744001c469089e174a000c077000a008c007800708060fc43cb822500061e3402581f703f20a14000825701060d2a001c04b00060aec03e8438800f001407f801d006d001600287dd00ed001600680050096080c0244005801a008c00d8039000e0014008801904ee1cba00cc067011601dc00785d1089e119c2e985cd06b601b403780130016025c00bc227044a0152008c78d00ed0016025801b04ae094c00b82d70f2e02ac01381f90bfa00140088040802f01dc00d8039006e012c12982570116003c2028075082a00cc21a807108860fec1fc820d036602ac1118018800f01dc0078007080a005a003c077005600fc03680570116003c01480d3003e001c08b401f805a007c0d9807b011100a601680288057003c2018016805300fc046805900ad007e02583d507ba10d200dc04b024e012c14a801a803b10c4014806e8037012c173858d0b1e09dc0354015802a174c2e884510b99005600a85eb08d6179200ac45308be178a006c02300ee0fac0488281005600741db824f0442087c026800d003600540258381008e017c158819506ea1c6a00dc015010e0bea001c1af0005005602582e707020144158826706ea01ac04e86d6801b012c03b80150096008c1f58077003a0a04127802b0442087c02682ed01220edc0298429003e009c055804700be065401a8095014e0ffc006804f0562006c02d403580460fac03b8281049e00ac110821f009a007c04883b7004e014c01a804f00ca0ac202dc04b0d260dcc352404f80da0d5c00881b2809b012c015821f01220edc1f5804d002a009c036835b05a10136025802b043e0884214838100d2112a01cc04b00ee0e041684023804601342dd402380ee013c0118038809f012c03b82b9009e16d423784690b6e01e42dc404f80b60e0c015821f0afe16ac027805c8047008c03182ce80eb0ae40118063022d016e0258077001e03fc02685bb080a09ac01e803900ea026415c88090b72043c13d82590b6a086c23285b6809b113c22a845d0b7216dc31385b4809704cc03b402f805e06ca023c02d00b500c6166807680570244141401d8122024a007c01d056e0b3c00e837d04020ddc015803f001d00ae00e837d03fe0ddc1f2844903ea080406f81ff05060f6c2068645019209dc2fa84550be5007600e829b0cb6) (q (ReplayFast.packedGroup 3 0x2e0258077001e02643b740098096000c173800501fe0024372811101f500261b78077000a03fc00180070002003c052800904f6026437540098636000c0008091000a09fc36e8425004201cc05086da800f012c32c86550c72029431f40038002008c0028091076e000c004824d0146001a004c07701220edc001800f0012056410f808f008a05a4106824f048e044a004c04b01560f7c003c04b013e01dc00782cf05721de401281b4800702440b1815d0136009c0364001809601dc00280ff001e000401882b90576001c13a80090eae0184354876d0e16009408c8101007a000c2ca400980ee00c400282bb0572) (ReplayFast.packedGroup 2 0x258023000a03fc000809100060b9c003824d02aa057c0b1827f00860792003c001000a001c03b82bb010a057416540078096000c1738007025a163c0258082800f012c00280ff0006001c17380010046002437182b301220edc005821f0b15)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12194 : (runProg 6 (evenMask 217) (s12194,get4 s12194 0) p12194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h22 h24 h34 h36 h38 h44 h56 h64 h72 h77 h85 h88 h98 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u55 := (R u64 (R u56 (R u24 Z2868 24) 56) 64)
  have u54 := (R u64 (R u56 (R u24 Z2874 24) 56) 64)
  have u52 := (R u64 (R u56 (R u24 Z2877 24) 56) 64)
  have u40 := (R u64 (R u56 (R u24 Z2879 24) 56) 64)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s12194 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1385 91),(R u57 (R u27 Z3012 27) 57),Z5039⟩,⟨(R Z321 u8 8),(R (R Z1656 u88 88) u128 128),Z3352,Z6902⟩,⟨Z680,(R u44 Z2227 44),Z4140,(R (R (R Z7353 u34 34) u77 77) u98 98)⟩,⟨Z922,(R (R Z2484 u108 108) u128 128),(R (R Z4740 u8 8) u72 72),(R Z7835 u55 55)⟩⟩,⟨⟨(R u1 Z36 1),(R u91 Z1427 91),(R u121 Z3144 121),(R Z5480 u22 22)⟩,⟨Z475,(R u37 Z1881 37),Z3470,(R (R Z6992 u34 34) u98 98)⟩,⟨Z715,(R u101 Z2304 101),(R Z4320 u22 22),(R (R Z7434 u34 34) u98 98)⟩,⟨(R Z1063 u22 22),Z2644,(R (R Z4776 u8 8) u72 72),(R Z1063 u22 22)⟩⟩,⟨⟨(R u65 Z118 65),Z1512,(R Z3237 u55 55),(R (R (R Z6256 u34 34) u77 77) u98 98)⟩,⟨Z565,(R u101 Z1941 101),Z3749,(R (R Z7132 u34 34) u98 98)⟩,⟨Z770,Z2377,Z4468,(R (R (R (R Z7593 u34 34) u52 52) u85 85) u98 98)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z2803 u120 120),(R (R Z4826 u8 8) u72 72),(R (R Z1195 u85 85) u88 88)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u91 Z1584 91),(R u64 (R u56 Z3275 56) 64),(R (R (R Z6564 u34 34) u55 55) u98 98)⟩,⟨(R Z617 u108 108),Z2150,(R (R Z3988 u8 8) u72 72),(R (R (R Z7249 u34 34) u40 40) u98 98)⟩,⟨Z816,(R Z2433 u103 103),Z4628,(R (R (R Z7739 u34 34) u55 55) u98 98)⟩,⟨Z1329,(R u121 Z2939 121),(R (R Z4886 u8 8) u72 72),Z1329⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u91 Z1390 91),(R u121 (R u91 Z3041 91) 121),Z5194⟩,⟨(R (R Z348 u72 72) u103 103),(R u101 (R u65 Z1698 65) 101),Z3378,(R Z6917 u77 77)⟩,⟨Z685,(R u44 Z2233 44),Z4180,(R (R (R (R Z7358 u34 34) u52 52) u77 77) u98 98)⟩,⟨(R u91 Z967 91),(R (R (R Z2562 u34 34) u52 52) u54 54),(R (R Z4752 u8 8) u72 72),(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z43 1),Z1455,Z3193,Z5793⟩,⟨Z507,(R u101 Z1892 101),Z3517,(R (R (R Z6998 u34 34) u54 54) u98 98)⟩,⟨(R Z720 u77 77),(R Z2325 u77 77),(R Z4364 u22 22),(R (R Z7447 u34 34) u98 98)⟩,⟨Z1138,Z2688,(R (R Z4783 u8 8) u72 72),Z1138⟩⟩,⟨⟨(R u65 Z129 65),Z1533,(R Z3260 u128 128),(R (R Z6494 u34 34) u98 98)⟩,⟨(R u44 Z583 44),(R (R (R Z2058 u100 100) u103 103) u120 120),Z3775,(R Z7147 u40 40)⟩,⟨(R Z774 u77 77),Z2388,Z4512,(R (R Z7607 u40 40) u85 85)⟩,⟨(R Z1199 u88 88),(R (R Z2853 u103 103) u120 120),(R (R Z4846 u8 8) u72 72),(R Z1199 u88 88)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u91 Z1591 91),(R u64 (R u56 Z3279 56) 64),(R Z6756 u40 40)⟩,⟨Z642,(R Z2166 u108 108),(R (R Z4040 u8 8) u72 72),(R (R (R Z7254 u34 34) u54 54) u98 98)⟩,⟨(R Z825 u72 72),Z2439,Z4668,(R (R (R (R Z7745 u34 34) u40 40) u54 54) u98 98)⟩,⟨Z1350,(R u121 Z2944 121),(R (R Z4902 u8 8) u72 72),Z1350⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1395 27),(R (R Z3103 u108 108) u128 128),Z5224⟩,⟨(R u1 Z411 1),Z1791,Z3385,(R (R Z6930 u55 55) u77 77)⟩,⟨Z689,(R u44 (R u36 Z2238 36) 44),Z4260,(R (R Z7372 u40 40) u77 77)⟩,⟨(R u91 Z980 91),Z2568,(R (R Z4761 u8 8) u72 72),(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1498 u77 77) u85 85),Z3203,(R (R Z5992 u34 34) u98 98)⟩,⟨Z511,(R u101 Z1901 101),Z3563,(R Z7029 u55 55)⟩,⟨Z726,Z2348,Z4400,(R (R (R Z7451 u34 34) u55 55) u98 98)⟩,⟨(R (R Z1142 u85 85) u88 88),(R u37 Z2720 37),(R (R Z4797 u8 8) u72 72),(R (R Z1142 u85 85) u88 88)⟩⟩,⟨⟨(R Z162 u8 8),Z1542,(R u64 Z3267 64),(R (R (R Z6539 u34 34) u40 40) u98 98)⟩,⟨Z602,(R (R (R (R Z2062 u72 72) u100 100) u103 103) u120 120),Z3830,(R Z7182 u77 77)⟩,⟨(R Z801 u8 8),Z2403,Z4544,(R (R Z7691 u34 34) u98 98)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u57 Z2916 57),(R (R Z4857 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R u91 Z1598 91),(R u64 Z3283 64),(R (R (R Z6840 u34 34) u40 40) u98 98)⟩,⟨Z672,(R u44 Z2175 44),Z4060,(R (R (R Z7297 u34 34) u77 77) u98 98)⟩,⟨(R u1 Z836 1),(R u44 Z2448 44),Z4692,(R (R (R Z7760 u34 34) u54 54) u98 98)⟩,⟨Z1357,(R u121 Z2973 121),(R Z4957 u22 22),Z1357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1423 91),(R u121 Z3137 121),(R Z5443 u22 22)⟩,⟨Z459,(R Z1815 u100 100),Z3443,Z6940⟩,⟨Z709,Z2276,Z4280,(R (R (R Z7395 u54 54) u55 55) u77 77)⟩,⟨Z1029,Z2594,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1029⟩⟩,⟨⟨(R u1 Z89 1),Z1503,(R Z3207 u128 128),(R (R Z6064 u34 34) u98 98)⟩,⟨(R u91 Z554 91),(R u101 Z1934 101),Z3613,(R (R Z7072 u34 34) u98 98)⟩,⟨Z755,Z2367,Z4428,(R (R Z7512 u34 34) u98 98)⟩,⟨Z1148,(R u101 Z2740 101),(R (R (R Z4811 u8 8) u22 22) u72 72),Z1148⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z1548,(R u64 Z3271 64),(R (R Z6552 u34 34) u98 98)⟩,⟨(R Z613 u108 108),(R u121 Z2109 121),Z3868,(R Z7200 u55 55)⟩,⟨Z809,Z2414,Z4600,(R (R (R Z7695 u34 34) u55 55) u98 98)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z2933 121),(R (R Z4874 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R Z296 u72 72),Z1635,Z3326,(R Z6858 u40 40)⟩,⟨Z676,(R Z2221 u108 108),Z4112,(R (R (R Z7324 u40 40) u77 77) u85 85)⟩,⟨(R Z904 u22 22),Z2465,Z4732,(R (R (R (R Z7766 u34 34) u54 54) u55 55) u98 98)⟩,⟨(R u91 Z1380 91),(R u121 Z2977 121),Z5022,(R u91 Z1380 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1387 91),(R u121 (R u91 Z3029 91) 121),Z5175⟩,⟨(R Z322 u8 8),(R (R Z1657 u88 88) u128 128),Z3372,(R (R Z6907 u34 34) u98 98)⟩,⟨Z681,(R u44 Z2229 44),Z4148,(R (R (R (R Z7354 u34 34) u40 40) u77 77) u98 98)⟩,⟨Z931,(R u57 Z2490 57),(R (R Z4742 u8 8) u72 72),Z931⟩⟩,⟨⟨(R u1 Z37 1),(R u91 Z1428 91),Z3155,(R Z5507 u22 22)⟩,⟨Z478,(R u37 Z1885 37),Z3472,(R (R (R Z6993 u34 34) u40 40) u98 98)⟩,⟨Z716,(R u101 Z2307 101),(R Z4328 u22 22),Z7438⟩,⟨(R Z1065 u22 22),Z2646,(R (R Z4777 u8 8) u72 72),(R Z1065 u22 22)⟩⟩,⟨⟨(R u65 Z125 65),Z1513,Z3257,(R Z6276 u77 77)⟩,⟨Z576,(R u37 Z1969 37),Z3750,(R (R (R Z7133 u34 34) u52 52) u98 98)⟩,⟨(R Z771 u77 77),Z2379,Z4472,(R (R (R (R Z7594 u34 34) u54 54) u85 85) u98 98)⟩,⟨(R (R Z1196 u85 85) u88 88),Z2804,(R (R Z4829 u8 8) u72 72),(R (R Z1196 u85 85) u88 88)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u91 Z1585 91),(R u64 Z3276 64),(R (R Z6721 u34 34) u98 98)⟩,⟨Z621,Z2162,(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z7251 u34 34) u98 98)⟩,⟨Z819,Z2435,Z4644,(R (R (R Z7742 u34 34) u40 40) u98 98)⟩,⟨Z1330,(R u121 Z2940 121),(R (R Z4887 u8 8) u72 72),Z1330⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1392 91),(R Z3100 u128 128),Z5197⟩,⟨(R (R Z349 u72 72) u103 103),(R u101 (R u65 Z1703 65) 101),Z3380,(R Z6921 u77 77)⟩,⟨Z686,(R u44 Z2235 44),Z4184,(R (R (R (R Z7359 u34 34) u54 54) u77 77) u98 98)⟩,⟨(R u91 Z971 91),(R (R Z2563 u52 52) u54 54),(R (R Z4755 u8 8) u72 72),(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z62 65),Z1469,Z3194,Z5799⟩,⟨Z508,(R u101 Z1893 101),Z3519,(R (R (R Z6999 u34 34) u55 55) u98 98)⟩,⟨(R Z721 u77 77),Z2341,(R Z4368 u22 22),(R (R Z7448 u34 34) u98 98)⟩,⟨Z1139,(R (R Z2694 u100 100) u120 120),(R (R (R Z4784 u8 8) u22 22) u72 72),Z1139⟩⟩,⟨⟨(R u65 Z130 65),Z1537,(R Z3262 u128 128),(R (R Z6534 u34 34) u98 98)⟩,⟨Z592,(R (R (R Z2059 u72 72) u100 100) u103 103),Z3780,(R Z7173 u77 77)⟩,⟨Z777,Z2389,Z4520,(R (R Z7621 u55 55) u85 85)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z2855 u103 103) u120 120),(R (R Z4847 u8 8) u72 72),(R u56 (R u24 Z1208 24) 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u91 Z1592 91),(R u64 Z3280 64),(R Z6762 u55 55)⟩,⟨Z643,(R (R Z2167 u98 98) u108 108),(R (R Z4044 u8 8) u72 72),(R (R (R Z7255 u34 34) u55 55) u98 98)⟩,⟨(R Z827 u72 72),(R u44 Z2442 44),Z4672,(R (R (R (R Z7746 u34 34) u40 40) u55 55) u98 98)⟩,⟨Z1353,(R u121 Z2945 121),(R (R Z4903 u8 8) u72 72),Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1397 27),(R u57 Z3118 57),(R Z5431 u22 22)⟩,⟨(R u65 Z434 65),(R (R Z1812 u100 100) u103 103),Z3386,Z6932⟩,⟨Z690,(R u44 Z2239 44),Z4264,(R (R (R Z7375 u40 40) u55 55) u77 77)⟩,⟨Z989,Z2578,(R (R Z4765 u8 8) u72 72),Z989⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1499 u77 77) u85 85),Z3204,(R Z5998 u40 40)⟩,⟨(R u91 Z544 91),(R u101 Z1902 101),Z3568,(R (R Z7034 u54 54) u55 55)⟩,⟨Z728,(R Z2351 u38 38),Z4412,(R Z7462 u40 40)⟩,⟨(R (R Z1144 u85 85) u88 88),(R u101 Z2729 101),(R (R Z4798 u8 8) u72 72),(R (R Z1144 u85 85) u88 88)⟩⟩,⟨⟨Z181,Z1544,(R u64 Z3268 64),(R (R Z6546 u34 34) u98 98)⟩,⟨Z603,(R u121 Z2093 121),Z3833,(R (R Z7186 u55 55) u77 77)⟩,⟨(R Z803 u8 8),Z2404,Z4548,(R (R Z7692 u34 34) u98 98)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u57 Z2929 57),(R (R Z4858 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R u24 Z1620 24),(R u64 (R u56 Z3284 56) 64),(R (R Z6842 u34 34) u98 98)⟩,⟨Z673,(R Z2217 u108 108),Z4068,(R (R Z7299 u40 40) u77 77)⟩,⟨(R Z878 u85 85),(R u64 Z2451 64),Z4704,(R (R (R Z7761 u34 34) u55 55) u98 98)⟩,⟨Z1358,(R u121 Z2974 121),Z5009,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1424 91),(R u121 Z3138 121),(R Z5452 u22 22)⟩,⟨Z462,(R u44 (R u36 Z1827 36) 44),Z3445,(R (R Z6969 u55 55) u85 85)⟩,⟨Z711,(R u37 Z2278 37),Z4288,(R (R Z7401 u34 34) u98 98)⟩,⟨Z1031,Z2621,(R (R Z4770 u8 8) u72 72),Z1031⟩⟩,⟨⟨(R u1 Z92 1),Z1504,(R Z3208 u128 128),(R Z6070 u40 40)⟩,⟨(R u91 Z555 91),(R u101 Z1935 101),Z3620,(R Z7074 u40 40)⟩,⟨Z758,Z2368,Z4444,(R (R (R Z7523 u34 34) u40 40) u98 98)⟩,⟨(R u24 Z1151 24),Z2797,(R (R (R Z4812 u8 8) u22 22) u72 72),(R u24 Z1151 24)⟩⟩,⟨⟨(R Z191 u100 100),Z1549,(R u64 (R u56 Z3272 56) 64),(R (R (R Z6554 u34 34) u52 52) u98 98)⟩,⟨(R Z614 u108 108),(R u44 Z2118 44),Z3886,(R (R Z7205 u34 34) u98 98)⟩,⟨Z810,Z2418,Z4612,(R (R (R Z7733 u34 34) u40 40) u98 98)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z2934 121),(R (R Z4876 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R Z297 u72 72),Z1644,Z3339,(R Z6872 u55 55)⟩,⟨Z677,(R u44 Z2224 44),Z4116,(R (R (R Z7330 u55 55) u77 77) u85 85)⟩,⟨(R Z908 u22 22),Z2470,(R (R Z4733 u8 8) u72 72),(R Z7785 u55 55)⟩,⟨(R u91 Z1381 91),(R u121 Z2978 121),Z5026,(R u91 Z1381 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1388 91),(R u121 (R u91 Z3038 91) 121),Z5177⟩,⟨(R Z323 u8 8),(R (R Z1658 u88 88) u128 128),Z3373,Z6911⟩,⟨Z682,(R u44 Z2230 44),Z4156,(R (R (R Z7356 u34 34) u77 77) u98 98)⟩,⟨Z933,(R u121 Z2532 121),(R (R Z4743 u8 8) u72 72),Z933⟩⟩,⟨⟨(R u1 Z40 1),(R u91 Z1429 91),(R u64 Z3174 64),Z5750⟩,⟨Z481,(R u101 Z1890 101),Z3491,(R (R Z6995 u34 34) u98 98)⟩,⟨Z717,(R u101 Z2310 101),(R Z4348 u22 22),(R (R Z7444 u34 34) u98 98)⟩,⟨(R Z1066 u22 22),Z2677,(R (R Z4781 u8 8) u72 72),(R Z1066 u22 22)⟩⟩,⟨⟨(R u65 Z126 65),Z1519,(R Z3258 u128 128),(R (R Z6310 u34 34) u98 98)⟩,⟨(R u44 Z578 44),(R u37 Z1971 37),Z3754,(R (R (R Z7134 u34 34) u54 54) u98 98)⟩,⟨(R Z772 u77 77),Z2380,Z4488,(R (R (R (R Z7595 u34 34) u55 55) u85 85) u98 98)⟩,⟨(R (R Z1197 u85 85) u88 88),Z2847,(R (R Z4838 u8 8) u72 72),(R (R Z1197 u85 85) u88 88)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1586 91),(R u64 Z3277 64),(R Z6723 u40 40)⟩,⟨Z639,(R (R Z2164 u98 98) u108 108),(R (R Z3996 u8 8) u72 72),(R (R Z7252 u34 34) u98 98)⟩,⟨Z822,(R u44 Z2436 44),Z4652,(R (R (R Z7743 u34 34) u40 40) u98 98)⟩,⟨Z1331,(R u121 Z2941 121),(R (R Z4888 u8 8) u72 72),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1393 91),(R (R Z3101 u108 108) u128 128),(R Z5211 u22 22)⟩,⟨(R (R Z350 u72 72) u103 103),(R u101 (R u65 Z1704 65) 101),Z3382,(R (R (R Z6922 u34 34) u77 77) u98 98)⟩,⟨Z687,(R u44 Z2236 44),Z4244,(R (R (R (R Z7360 u34 34) u55 55) u77 77) u98 98)⟩,⟨(R u91 Z973 91),(R (R (R Z2564 u34 34) u52 52) u54 54),(R (R Z4757 u8 8) u72 72),(R u91 Z973 91)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1494 u77 77) u85 85),Z3201,Z5820⟩,⟨Z509,(R u101 Z1898 101),Z3524,(R (R Z7012 u40 40) u52 52)⟩,⟨(R Z722 u77 77),Z2342,Z4372,(R (R (R Z7449 u34 34) u52 52) u98 98)⟩,⟨Z1140,(R Z2695 u120 120),(R (R Z4788 u8 8) u72 72),Z1140⟩⟩,⟨⟨Z141,Z1540,(R u64 Z3265 64),(R (R (R Z6537 u34 34) u40 40) u98 98)⟩,⟨Z593,(R (R (R (R Z2060 u72 72) u100 100) u103 103) u120 120),Z3783,(R Z7177 u77 77)⟩,⟨(R Z798 u8 8),Z2392,Z4524,(R (R Z7625 u55 55) u85 85)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z2856 u103 103) u120 120),(R (R Z4852 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56)⟩⟩,⟨⟨Z247,(R u91 Z1596 91),(R u64 (R u56 Z3281 56) 64),(R (R (R Z6769 u34 34) u77 77) u98 98)⟩,⟨Z644,(R (R Z2169 u98 98) u108 108),(R (R Z4048 u8 8) u72 72),(R (R Z7270 u40 40) u55 55)⟩,⟨(R Z828 u72 72),(R u64 Z2445 64),Z4684,(R (R (R Z7756 u34 34) u54 54) u98 98)⟩,⟨Z1355,(R u57 Z2953 57),Z4912,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1421 91),(R u121 Z3132 121),(R Z5432 u22 22)⟩,⟨(R u65 Z441 65),(R (R Z1813 u100 100) u103 103),Z3412,Z6935⟩,⟨Z691,(R u44 Z2242 44),Z4268,(R (R Z7386 u55 55) u77 77)⟩,⟨(R u24 Z1001 24),Z2580,(R (R Z4766 u8 8) u72 72),(R u24 Z1001 24)⟩⟩,⟨⟨(R u65 Z69 65),Z1500,(R Z3205 u128 128),(R Z6000 u40 40)⟩,⟨(R u91 Z546 91),(R (R u101 Z1904 101) u103 103),Z3570,(R (R (R Z7058 u34 34) u77 77) u98 98)⟩,⟨Z733,(R Z2353 u38 38),Z4416,(R Z7463 u40 40)⟩,⟨(R (R Z1145 u85 85) u88 88),(R u101 Z2734 101),(R (R (R Z4802 u8 8) u22 22) u72 72),(R (R Z1145 u85 85) u88 88)⟩⟩,⟨⟨(R Z188 u72 72),Z1545,(R u64 (R u56 Z3269 56) 64),(R (R Z6548 u34 34) u98 98)⟩,⟨Z605,(R u121 Z2096 121),Z3854,(R (R Z7192 u34 34) u98 98)⟩,⟨Z806,Z2411,Z4552,(R (R (R Z7693 u34 34) u52 52) u98 98)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u121 Z2930 121),(R (R Z4868 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R u64 (R u24 Z1621 24) 64),Z3319,(R (R (R Z6845 u34 34) u54 54) u98 98)⟩,⟨Z674,(R Z2219 u108 108),Z4080,(R Z7301 u77 77)⟩,⟨Z883,(R u64 (R u44 Z2454 44) 64),Z4724,(R (R (R (R Z7763 u34 34) u52 52) u54 54) u98 98)⟩,⟨(R u91 Z1378 91),(R u121 Z2975 121),Z5011,(R u91 Z1378 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u91 Z1425 91),(R u121 Z3142 121),(R Z5461 u22 22)⟩,⟨Z471,(R u37 Z1879 37),Z3446,(R (R Z6982 u34 34) u98 98)⟩,⟨Z712,(R u37 Z2285 37),Z4304,(R (R (R Z7413 u34 34) u85 85) u98 98)⟩,⟨Z1035,Z2626,(R (R Z4773 u8 8) u72 72),Z1035⟩⟩,⟨⟨(R u1 Z101 1),Z1506,(R Z3210 u128 128),(R (R Z6194 u34 34) u98 98)⟩,⟨(R u91 Z557 91),(R u101 Z1939 101),Z3647,(R (R Z7099 u40 40) u85 85)⟩,⟨Z759,Z2371,Z4460,(R (R Z7525 u34 34) u98 98)⟩,⟨Z1193,(R Z2800 u120 120),(R (R Z4815 u8 8) u72 72),Z1193⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z1553,(R u64 (R u56 Z3273 56) 64),(R (R (R Z6556 u34 34) u52 52) u98 98)⟩,⟨(R Z615 u108 108),(R u44 Z2129 44),(R (R Z3978 u8 8) u72 72),(R (R Z7238 u34 34) u98 98)⟩,⟨Z813,(R Z2429 u103 103),Z4616,(R (R (R Z7737 u34 34) u52 52) u98 98)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 Z2935 121),(R (R Z4880 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨Z298,(R Z1653 u88 88),Z3341,(R Z6893 u40 40)⟩,⟨Z678,(R u44 (R u36 Z2225 36) 44),Z4120,(R (R (R Z7343 u34 34) u77 77) u98 98)⟩,⟨Z910,Z2476,(R (R Z4734 u8 8) u72 72),(R (R Z7806 u40 40) u55 55)⟩,⟨(R u91 Z1382 91),(R u121 Z2979 121),Z5029,(R u91 Z1382 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u91 Z1389 91),(R u121 (R u91 Z3040 91) 121),Z5191⟩,⟨(R Z324 u8 8),(R u37 (R u1 Z1672 1) 37),Z3376,(R Z6915 u55 55)⟩,⟨Z684,(R u44 (R u36 Z2232 36) 44),Z4164,(R (R (R Z7357 u34 34) u77 77) u98 98)⟩,⟨Z935,Z2541,(R (R Z4751 u8 8) u72 72),Z935⟩⟩,⟨⟨(R u1 Z41 1),(R u91 Z1430 91),Z3192,Z5789⟩,⟨Z506,(R u101 Z1891 101),Z3495,(R (R (R Z6997 u34 34) u52 52) u98 98)⟩,⟨(R Z719 u77 77),(R u101 Z2316 101),(R Z4360 u22 22),(R (R (R Z7445 u34 34) u40 40) u98 98)⟩,⟨(R Z1067 u22 22),Z2682,(R (R Z4782 u8 8) u72 72),(R Z1067 u22 22)⟩⟩,⟨⟨(R u65 Z127 65),Z1528,(R Z3259 u128 128),(R (R Z6362 u34 34) u98 98)⟩,⟨(R u44 Z580 44),(R u37 Z1973 37),Z3756,(R (R (R Z7135 u34 34) u55 55) u98 98)⟩,⟨(R Z773 u77 77),Z2382,Z4504,(R (R Z7603 u55 55) u85 85)⟩,⟨(R (R Z1198 u85 85) u88 88),Z2850,(R (R Z4842 u8 8) u72 72),(R (R Z1198 u85 85) u88 88)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R u91 Z1590 91),(R u64 (R u56 Z3278 56) 64),(R Z6740 u40 40)⟩,⟨Z640,(R (R Z2165 u98 98) u108 108),(R (R Z4008 u8 8) u72 72),(R (R (R Z7253 u34 34) u52 52) u98 98)⟩,⟨(R Z824 u72 72),(R u64 Z2438 64),Z4664,(R (R (R (R Z7744 u34 34) u40 40) u52 52) u98 98)⟩,⟨Z1345,(R u121 Z2942 121),(R (R Z4901 u8 8) u72 72),Z1345⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1394,(R Z3102 u108 108),(R Z5221 u22 22)⟩,⟨(R Z352 u103 103),Z1765,Z3384,(R Z6926 u77 77)⟩,⟨Z688,(R u44 (R u36 Z2237 36) 44),Z4252,(R (R Z7371 u40 40) u77 77)⟩,⟨(R u91 Z979 91),(R (R (R Z2567 u34 34) u52 52) u54 54),(R (R Z4759 u8 8) u72 72),(R u91 Z979 91)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1496 u77 77),Z3202,(R (R Z5990 u34 34) u98 98)⟩,⟨Z510,(R u101 Z1899 101),Z3550,(R Z7025 u55 55)⟩,⟨Z724,Z2345,Z4388,(R (R (R Z7450 u34 34) u54 54) u98 98)⟩,⟨Z1141,(R u37 Z2719 37),(R (R Z4796 u8 8) u72 72),Z1141⟩⟩,⟨⟨(R u36 Z161 36),Z1541,(R u64 (R u56 Z3266 56) 64),(R (R (R Z6538 u34 34) u40 40) u98 98)⟩,⟨Z596,(R (R (R Z2061 u72 72) u103 103) u120 120),Z3823,(R (R (R Z7178 u34 34) u77 77) u98 98)⟩,⟨(R Z799 u8 8),Z2401,Z4528,(R (R (R Z7689 u34 34) u40 40) u98 98)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z2858 u103 103),(R (R Z4856 u8 8) u72 72),(R u56 (R u24 Z1219 24) 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u91 Z1597 91),(R u64 (R u56 Z3282 56) 64),(R (R Z6810 u40 40) u85 85)⟩,⟨Z671,Z2170,Z4052,(R Z7296 u77 77)⟩,⟨(R Z829 u72 72),(R u64 (R u44 Z2447 44) 64),Z4688,(R (R (R Z7757 u34 34) u55 55) u98 98)⟩,⟨Z1356,(R u57 Z2955 57),Z4923,Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u91 Z1422 91),(R u121 Z3136 121),(R Z5441 u22 22)⟩,⟨(R Z455 u77 77),(R (R Z1814 u100 100) u103 103),Z3441,(R (R Z6936 u34 34) u98 98)⟩,⟨Z708,(R u44 (R u36 Z2243 36) 44),Z4272,(R (R Z7390 u55 55) u77 77)⟩,⟨Z1025,(R Z2592 u98 98),(R (R Z4767 u8 8) u72 72),Z1025⟩⟩,⟨⟨Z88,Z1501,(R Z3206 u128 128),(R (R Z6062 u34 34) u98 98)⟩,⟨(R u91 Z548 91),(R u101 Z1933 101),Z3596,(R (R Z7060 u40 40) u77 77)⟩,⟨Z739,Z2361,Z4420,(R (R Z7493 u40 40) u85 85)⟩,⟨(R Z1147 u88 88),(R u101 Z2738 101),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z1147 u88 88)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z1546,(R u64 Z3270 64),(R (R Z6550 u34 34) u98 98)⟩,⟨Z608,(R u121 Z2106 121),Z3866,Z7196⟩,⟨Z807,Z2412,Z4596,(R (R (R Z7694 u34 34) u54 54) u98 98)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z2931 121),(R (R Z4869 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R Z295 u72 72),(R u64 (R u24 Z1626 24) 64),Z3321,(R (R (R Z6846 u34 34) u55 55) u98 98)⟩,⟨Z675,(R Z2220 u108 108),Z4096,(R (R Z7312 u40 40) u77 77)⟩,⟨Z898,Z2463,Z4728,(R (R (R (R Z7764 u34 34) u52 52) u55 55) u98 98)⟩,⟨(R u91 Z1379 91),(R u121 Z2976 121),Z5021,(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u91 Z1426 91),(R u121 Z3143 121),(R Z5462 u22 22)⟩,⟨Z472,(R u37 Z1880 37),Z3469,Z6986⟩,⟨Z714,(R u37 Z2291 37),Z4308,(R (R Z7415 u40 40) u85 85)⟩,⟨(R Z1037 u88 88),Z2639,(R (R Z4775 u8 8) u72 72),(R Z1037 u88 88)⟩⟩,⟨⟨(R u65 Z115 65),Z1507,Z3211,(R (R Z6196 u34 34) u98 98)⟩,⟨(R u91 Z558 91),(R u101 Z1940 101),Z3746,(R (R (R Z7129 u34 34) u40 40) u98 98)⟩,⟨Z768,Z2374,Z4464,(R (R (R (R Z7589 u34 34) u40 40) u85 85) u98 98)⟩,⟨Z1194,(R Z2802 u120 120),(R (R Z4817 u8 8) u72 72),Z1194⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R u91 Z1580 91),(R u64 Z3274 64),(R (R (R Z6558 u34 34) u54 54) u98 98)⟩,⟨(R Z616 u108 108),(R u44 Z2130 44),(R (R Z3980 u8 8) u72 72),Z7242⟩,⟨Z815,(R Z2430 u103 103),Z4620,(R (R (R Z7738 u34 34) u54 54) u98 98)⟩,⟨Z1324,(R u121 Z2937 121),(R (R Z4882 u8 8) u72 72),Z1324⟩⟩,⟨⟨Z300,(R (R Z1654 u88 88) u128 128),Z3351,(R Z6901 u77 77)⟩,⟨Z679,(R u44 Z2226 44),(R Z4132 u22 22),(R Z7347 u77 77)⟩,⟨Z921,(R Z2483 u108 108),(R (R (R Z4736 u8 8) u22 22) u72 72),(R (R (R Z7815 u40 40) u54 54) u55 55)⟩,⟨(R u91 Z1383 91),(R u121 Z2980 121),Z5033,(R u91 Z1383 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12194 ok12194)
