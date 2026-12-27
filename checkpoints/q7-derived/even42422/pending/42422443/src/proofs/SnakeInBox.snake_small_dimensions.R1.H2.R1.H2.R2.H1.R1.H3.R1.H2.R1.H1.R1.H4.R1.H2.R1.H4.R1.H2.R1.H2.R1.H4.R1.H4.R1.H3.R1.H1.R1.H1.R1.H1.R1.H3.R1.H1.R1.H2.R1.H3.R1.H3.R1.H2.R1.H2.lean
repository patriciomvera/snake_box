import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s29542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 7896161321232462676012) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151175) (lf 1153052358504087662) (lf 5839151175) (lf 5839151175)) (node (lf 2056437) (lf 8707755018878469062716) (lf 2056437) (lf 2056437))) (node (node (lf 94568470126724) (lf 131953475846196) (lf 94568470126724) (lf 94568470126724)) (node (lf 93696104730989123072213014) (lf 1035945575461994582) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701915) (lf 9445723832432693313544) (lf 69825498701915) (lf 69825498701915)) (lf 70926889361469)) (node (node (lf 14832607389) (lf 8264916047727113371672) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810925) (lf 846775145363636232) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547813) (lf 90170288537626) (lf 16443547813) (lf 16443547813)) (lf 141304224751857)) (node (node (lf 8412526040113757855876) (lf 8855247895680004816936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 680003) (lf 1071955127940530202) (lf 680003) (lf 680003)) (node (lf 62129856929895) (lf 8707655920994969059354) (lf 62129856929895) (lf 62129856929895)) (lf 3522881))) (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 9150611975841031946284) (lf 16040452263) (lf 16040452263)) (node (lf 6510256153) (lf 103363220307976) (lf 6510256153) (lf 6510256153)) (node (lf 8389599349) (lf 8191345275000580702288) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838725143) (lf 131954281152576) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 8265105231896812109908) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 130851279847436) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131228)) (node (node (lf 12819095707) (lf 8855193845887406506012) (lf 12819095707) (lf 12819095707)) (node (lf 139100905971869) (lf 806241099718197260) (lf 139100905971869) (lf 139100905971869)) (node (lf 8121016421) (lf 129753378816036) (lf 8121016421) (lf 8121016421)) (lf 3178761)) (node (node (lf 3288670217) (lf 1080973873006903336) (lf 3288670217) (lf 3288670217)) (node (lf 126458200129735) (lf 990890336124108848) (lf 126458200129735) (lf 126458200129735)) (node (lf 140203907735727) (lf 8707863086577828479002) (lf 140203907735727) (lf 140203907735727)) (lf 3244369))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 8855274923874838855732) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846151899) (lf 6493992579054663139336) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 9445804952201567518828) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 138552693194836) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9372062999808240975958) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 8707601870102859120652) (lf 70925010313297) (lf 70925010313297)) (lf 9445881521099734106334)) (node (node (lf 1008911880251736216) (lf 9150593952646429409308) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953575583) (lf 1112519959240359948) (lf 12953575583) (lf 12953575583)) (node (lf 909419) (lf 140750105870396) (lf 909419) (lf 909419)) (lf 3326235)) (node (node (lf 7181131823) (lf 8855464068462118993960) (lf 7181131823) (lf 7181131823)) (node (lf 5436465223) (lf 1112518863621029958) (lf 5436465223) (lf 5436465223)) (node (lf 7584210993) (lf 7674737337554715590692) (lf 7584210993) (lf 7584210993)) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 102266124582956) (lf 92919001325703) (lf 92919001325703)) (node (lf 417827) (lf 1135017070146060352) (lf 417827) (lf 417827)) (node (lf 123709890978005) (lf 8117414143935113560072) (lf 123709890978005) (lf 123709890978005)) (lf 8389615675)) (node (node (lf 981886983818403986) (lf 131956831289446) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026797) (lf 9372063008604333998182) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772475619) (lf 9445624755439914237964) (lf 15772475619) (lf 15772475619)) (lf 70926889590897)) (node (node (lf 99517413499043) (lf 6420241649148895789096) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806492703664571351088) (lf 14764703795) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 132507057873125) (lf 129757271130206) (lf 132507057873125) (lf 132507057873125)) (lf 3244337)) (node (node (lf 33538393350181) (lf 8855247897879028072492) (lf 33538393350181) (lf 33538393350181)) (node (lf 16107839688) (lf 1153057308252569680) (lf 16107839688) (lf 16107839688)) (node (lf 132507192107185) (lf 8117459201921619902512) (lf 132507192107185) (lf 132507192107185)) (lf 3342703)))) (node (node (node (node (lf 155655) (lf 1144046255204073539) (lf 155655) (lf 155655)) (node (lf 846773498580074636) (lf 8265105209906579554348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1108007568553951430) (lf 6493884492663606050824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 8707800060372300988486) (lf 2056439) (lf 2056439))) (node (node (lf 11745353863) (lf 116560715481146) (lf 11745353863) (lf 11745353863)) (node (lf 1515671) (lf 1035953272043389028) (lf 1515671) (lf 1515671)) (node (lf 69825364451415) (lf 8781713103371979554824) (lf 69825364451415) (lf 69825364451415)) (lf 114852675792889672658288700)) (node (node (lf 52231030431771) (lf 7896161310237346398232) (lf 52231030431771) (lf 52231030431771)) (node (lf 95509714830349899516968988) (lf 990890333439754248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7449927751) (lf 114359544709146) (lf 7449927751) (lf 7449927751)) (lf 141303956250817)) (node (node (lf 15503532199) (lf 8855274917277769089064) (lf 15503532199) (lf 15503532199)) (node (lf 15369674885) (lf 891811143516471332) (lf 15369674885) (lf 15369674885)) (node (lf 69826572574767) (lf 8117459189826991996954) (lf 69826572574767) (lf 69826572574767)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 9371981911925203976236) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054145634328) (lf 122054918258696) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980582645) (lf 8707863116264642429008) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 14362935382) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 9150548947436481200212) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479582) (lf 7305604284502109274124) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9335178535360133824700)) (node (node (lf 10671595673) (lf 7084324429206577840156) (lf 10671595673) (lf 10671595673)) (node (lf 9298023808194401697948) (lf 891811141905858572) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121016361) (lf 114361021104176) (lf 8121016361) (lf 8121016361)) (lf 3326217)) (node (node (lf 101716705222821) (lf 7896161319033439420456) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399367) (lf 1062947930162167856) (lf 14027399367) (lf 14027399367)) (node (lf 1144046262788374758) (lf 9445795899922336022554) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3162451))) (node (node (node (lf 1237127) (lf 105564391079976) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 1035937877538422836) (lf 132504104607919) (lf 132504104607919)) (node (lf 9224371956933029675162) (lf 8117306057544056471560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2089207)) (node (node (lf 10404369013426501156891) (lf 136353804124246) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341787) (lf 9150666047623862812768) (lf 4228341787) (lf 4228341787)) (node (lf 15101321437) (lf 7674638245168773726220) (lf 15101321437) (lf 15101321437)) (lf 9408965512754617893054)) (node (node (lf 1335331) (lf 8855473069064303984668) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 16577151002) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 129755660517446) (lf 15906726115) (lf 15906726115)) (lf 3195173)) (node (node (lf 1342130966965354530) (lf 9150620980841263448104) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449731143) (lf 990906279244038224) (lf 7449731143) (lf 7449731143)) (node (lf 8657969261) (lf 8781541981979301953572) (lf 8657969261) (lf 8657969261)) (lf 3309929))) (node (node (node (lf 110511187370117) (lf 117659287601196) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466515) (lf 9150593972437638709312) (lf 1466515) (lf 1466515)) (node (lf 121510733455517) (lf 8191246156226359771144) (lf 121510733455517) (lf 121510733455517)) (lf 16980599019)) (node (node (lf 51129237069837) (lf 139654083887216) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 9372081032898448162936) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 8781587004781436207116) (lf 1876069) (lf 1876069)) (lf 70926889525313)) (node (node (lf 95119098552453) (lf 8264916056523206393896) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557171377) (lf 15839158380) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307900350637) (lf 140753327095916) (lf 130307900350637) (lf 130307900350637)) (lf 3408183)) (node (node (lf 59927477755949) (lf 9297996777246626889772) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698586323) (lf 1062970470351863900) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347153) (lf 8117504237917893689392) (lf 141303419347153) (lf 141303419347153)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 13423018008) (lf 548883) (lf 548883)) (node (lf 1062952877763625100) (lf 9371909854331165917228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798001593970114710) (lf 8117197971152999383048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 8707854103567829532742) (lf 2056419) (lf 2056419))) (node (node (lf 11678236806) (lf 126456320278586) (lf 11678236806) (lf 11678236806)) (node (lf 1466519) (lf 1117019164847833190) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 90169349013516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719085)) (node (node (lf 1302683) (lf 8265105198911463276568) (lf 1302683) (lf 1302683)) (node (lf 139100906021037) (lf 1071955126732570632) (lf 139100906021037) (lf 139100906021037)) (node (lf 127008828350631) (lf 130852219371546) (lf 127008828350631) (lf 127008828350631)) (lf 9482770506747171569856)) (node (node (lf 15503581351) (lf 8855301938875533361192) (lf 15503581351) (lf 15503581351)) (node (lf 125358554284164) (lf 1062947929356861476) (lf 125358554284164) (lf 125358554284164)) (node (lf 110620845065368920025317422) (lf 8117504225823265783834) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162443))) (node (node (node (lf 1122437) (lf 138548935098396) (lf 1122437) (lf 1122437)) (node (lf 62126769446953) (lf 9298276000423524368428) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869851) (lf 6051225685288554807304) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 9445795929609149972560) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 16644636792) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 9150593984532266614870) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 8707556834106585333772) (lf 6510338141) (lf 6510338141)) (lf 70927023726687)) (node (node (lf 15100797081) (lf 7084360458003596869660) (lf 15100797081) (lf 15100797081)) (node (lf 4362592303) (lf 990890333708189708) (lf 4362592303) (lf 4362592303)) (node (lf 8121098281) (lf 130853695766576) (lf 8121098281) (lf 8121098281)) (lf 3260685)) (node (node (lf 6789194545579406164104) (lf 8486466136592473571368) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745551) (lf 1112497972228702268) (lf 745551) (lf 745551)) (node (lf 1144045712696983726) (lf 8117360116132747804708) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3178845))) (node (node (node (lf 13356032135) (lf 123156577386536) (lf 13356032135) (lf 13356032135)) (node (lf 864788446912544936) (lf 9298023806540972556346) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057749) (lf 9445471630853560107016) (lf 68725987057749) (lf 68725987057749)) (lf 1056889)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 9372063005305799114848) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345474257) (lf 8781442889593360089100) (lf 141302345474257) (lf 141302345474257)) (lf 70927023841377)) (node (node (lf 15235080355) (lf 9372062967922403770396) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 12617932860) (lf 1581121) (lf 1581121)) (node (lf 1126030764565946594) (lf 122059750096976) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3162411)) (node (node (lf 3288702989) (lf 9298239969427482083368) (lf 3288702989) (lf 3288702989)) (node (lf 184724396580942) (lf 1062963868517138483) (lf 184724396580942) (lf 184724396580942)) (node (lf 70926084186161) (lf 9445669804630327558180) (lf 70926084186161) (lf 70926084186161)) (lf 3309933))) (node (node (node (lf 900812293645844612) (lf 131952938975276) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716799950966136882) (lf 9150620994035402981440) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218653) (lf 8117504215927661133832) (lf 139103322218653) (lf 139103322218653)) (lf 17114816731)) (node (node (lf 10537361549) (lf 6346382606463792283672) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860061) (lf 1112466082901360648) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 8781641047976964751372) (lf 7315693605) (lf 7315693605)) (lf 70926084087873)) (node (node (lf 99517413499013) (lf 9150359772062875484200) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728433) (lf 17181335680) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104396091565) (lf 7674584209669826576410) (lf 139104396091565) (lf 139104396091565)) (lf 3522875)) (node (node (lf 59926403915789) (lf 9298023798844391161900) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 1153057309057876060) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731837136) (lf 8191345257408394657840) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 9298167914032467279916) (lf 7449485359) (lf 7449485359)) (node (lf 8120967255) (lf 9445363544462503018504) (lf 8120967255) (lf 8120967255)) (node (lf 1859763) (lf 8781650087062056714310) (lf 1859763) (lf 1859763))) (node (node (lf 945853788618670227) (lf 116561118134336) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1368215) (lf 1144046260170244208) (lf 1368215) (lf 1368215)) (node (lf 123710025195679) (lf 114358605185036) (lf 123710025195679) (lf 123710025195679)) (lf 141304224522429)) (node (node (lf 1564831) (lf 8855473066865280729112) (lf 1564831) (lf 1564831)) (node (lf 139101174472877) (lf 12013633548) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108012517094375590) (lf 108862657576996) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162371)) (node (node (lf 26940786663433) (lf 963880282695057448) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736550504854511682) (lf 846775148047990832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140203907735787) (lf 9445669799132769419290) (lf 140203907735787) (lf 140203907735787)) (lf 3293515))) (node (node (node (lf 1105927) (lf 131951999451166) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678124) (lf 1035937877135769646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832853203) (lf 8191047997842755108872) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 9445732885811436437596) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038683667218440) (lf 123159530176596) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526425) (lf 9150621006130030886998) (lf 12953526425) (lf 12953526425)) (node (lf 8657838175) (lf 7305649320498383061004) (lf 8657838175) (lf 8657838175)) (lf 141304358985951)) (node (node (lf 15101075613) (lf 8855274910680699322396) (lf 15101075613) (lf 15101075613)) (node (lf 4228341791) (lf 1062947927746248716) (lf 4228341791) (lf 4228341791)) (node (lf 1621361844068057128) (lf 120958896275516) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3162395)) (node (node (lf 828759099802173576) (lf 9150593959243499175976) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876635) (lf 1112510067527876678) (lf 876635) (lf 876635)) (node (lf 62129856946257) (lf 7305757420083579682852) (lf 62129856946257) (lf 62129856946257)) (lf 3293533))) (node (node (node (lf 1188972292462395396) (lf 136350717116456) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1080969475564863656) (lf 9150539925943575281722) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839492374438441861204) (lf 8191147077034557440008) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 136905708437688)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126003273486450842) (lf 9150666049822886068324) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564942032) (lf 8117459182130410602508) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023808577)) (node (node (lf 88253503491431971867082756) (lf 9150539910550412492830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779568176) (lf 13959299123) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13429734148749317144620) (lf 122060555403356) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309867)) (node (node (lf 7315234853) (lf 9372080988917983051816) (lf 7315234853) (lf 7315234853)) (node (lf 184725470445649) (lf 1071971072536854608) (lf 184725470445649) (lf 184725470445649)) (node (lf 7583965233) (lf 9445732855025110859812) (lf 7583965233) (lf 7583965233)) (lf 3244399))) (node (node (node (lf 147337511018500) (lf 102266661453876) (lf 147337511018500) (lf 147337511018500)) (node (lf 1098981675520925874) (lf 9298276011418640646208) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1135030266232520860) (lf 9445669789237164769288) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2072701)) (node (node (lf 121506572230797) (lf 8264898033328603856920) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221912093) (lf 806234502379896840) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369789605) (lf 9445732841830971326476) (lf 15369789605) (lf 15369789605)) (lf 141304359002361)) (node (node (lf 8412526040113757855906) (lf 9297942731852075089960) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 1112503467505221658) (lf 17248559289) (lf 17248559289)) (node (lf 1135039063399415980) (lf 7305703371390492999706) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3350935)) (node (node (lf 130304007577765) (lf 1035937877001551916) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 1153057309192093790) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731607728) (lf 8781650074967428808752) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 15033172035) (lf 155653) (lf 155653)) (node (lf 130304812884133) (lf 8265096202707324796972) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054855) (lf 1153057310265835630) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 8781641074365243818044) (lf 2007267) (lf 2007267))) (node (node (lf 10470137988) (lf 136351522422836) (lf 10470137988) (lf 10470137988)) (node (lf 1515699) (lf 1080981571735781462) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 8707863076682223829000) (lf 69825498701911) (lf 69825498701911)) (lf 68727329366109)) (node (node (lf 990895282651873420) (lf 8855211858086892765208) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810909) (lf 891811141637423112) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008066820260004) (lf 96767358402586) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751809)) (node (node (lf 3154452519) (lf 9297969753449839362088) (lf 3154452519) (lf 3154452519)) (node (lf 15369674953) (lf 806241101328810020) (lf 15369674953) (lf 15369674953)) (node (lf 69826572574827) (lf 7305757414586021543962) (lf 69826572574827) (lf 69826572574827)) (lf 3547567))) (node (node (node (lf 89070240841860) (lf 98966515908636) (lf 89070240841860) (lf 89070240841860)) (node (lf 16040583343) (lf 9371972904725949218860) (lf 16040583343) (lf 16040583343)) (node (lf 8120868889) (lf 108860778528776) (lf 8120868889) (lf 8120868889)) (node (lf 8389566549) (lf 8707854109065387671632) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 8412679184486756958292) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612319) (lf 140746884644876) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345131196)) (node (node (lf 14966579355) (lf 9150341751067296202780) (lf 14966579355) (lf 14966579355)) (node (lf 139100905906333) (lf 1112485874379390988) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040425) (lf 130852890460196) (lf 6913040425) (lf 6913040425)) (lf 3211529)) (node (node (lf 97318121824421) (lf 1117002670025932840) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661167575174) (lf 990888683031461936) (lf 117661167575174) (lf 117661167575174)) (node (lf 131407411994799) (lf 8781650062872800903194) (lf 131407411994799) (lf 131407411994799)) (lf 3260753))) (node (node (node (lf 10134560903) (lf 95668786282536) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849709) (lf 9297996781644673400884) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967070875) (lf 6936714436824497684488) (lf 14967070875) (lf 14967070875)) (lf 974951)) (node (node (lf 50031738724379) (lf 123159664394326) (lf 50031738724379) (lf 50031738724379)) (node (lf 9150449853405299277976) (lf 9150612004428334268512) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838161) (lf 8781388846397831544844) (lf 8657838161) (lf 8657838161)) (lf 9445881521099734106302)) (node (node (lf 123158188507292) (lf 9371954881531346681884) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114341567) (lf 1153019920293822476) (lf 17114341567) (lf 17114341567)) (node (lf 876643) (lf 114362497499206) (lf 876643) (lf 876643)) (lf 3375389)) (node (node (lf 1342104577880981538) (lf 9150611973642008690728) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376005711) (lf 1071965574978715718) (lf 6376005711) (lf 6376005711)) (node (lf 70926084202577) (lf 8117459195324550135844) (lf 70926084202577) (lf 70926084202577)) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 105564659515436) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482931) (lf 8265105220901695832128) (lf 1482931) (lf 1482931)) (node (lf 139103322218715) (lf 8781496930589865377800) (lf 139103322218715) (lf 139103322218715)) (lf 8523833451)) (node (node (lf 981886983952621714) (lf 136354877866086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026781) (lf 9298276037806919712880) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 8117504218126684389388) (lf 15504007331) (lf 15504007331)) (lf 70926889590881)) (node (node (lf 125905692565667) (lf 6862963506918730334248) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575613) (lf 14764925020) (lf 12953575613) (lf 12953575613)) (node (lf 139104396091627) (lf 130856782774366) (lf 139104396091627) (lf 139104396091627)) (lf 3309873)) (node (node (lf 26941055082509) (lf 9297969755648862617644) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107962577) (lf 999920069864292403) (lf 16107962577) (lf 16107962577)) (node (lf 141303419363537) (lf 8191246178216592326704) (lf 141303419363537) (lf 141303419363537)) (lf 3391859)))) (node (node (node (node (lf 286727) (lf 1144050653250650179) (lf 286727) (lf 286727)) (node (lf 1062952877965025444) (lf 8486466138791496826924) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1108007568553951382) (lf 6936606350433440595976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023651) (lf 8781587036667273412678) (lf 2023651) (lf 2023651))) (node (node (lf 1294470) (lf 117660227125306) (lf 1294470) (lf 1294470)) (node (lf 2023609) (lf 1080989268317175908) (lf 2023609) (lf 2023609)) (node (lf 52232909938719) (lf 9445795890026731372552) (lf 52232909938719) (lf 52232909938719)) (lf 141304224768189)) (node (node (lf 1288063580369010710) (lf 8265096191712208519192) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115557187765) (lf 999897532694511624) (lf 106115557187765) (lf 106115557187765)) (node (lf 6912794663) (lf 120956614574106) (lf 6912794663) (lf 6912794663)) (lf 141303956119745)) (node (node (lf 11745419427) (lf 9297996775047603634216) (lf 11745419427) (lf 11745419427)) (node (lf 15302557896) (lf 1112497970618089508) (lf 15302557896) (lf 15302557896)) (node (lf 69826438324327) (lf 8191246166121964421146) (lf 69826438324327) (lf 69826438324327)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 9150666019036560490540) (lf 62126769446959) (lf 62126769446959)) (node (lf 1549304248956272664) (lf 129751499767816) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114405) (lf 8781650092559614853200) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 15034024032) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 9150593983432754987092) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621446814) (lf 7674539165976971395084) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445872510601273245884)) (node (node (lf 12953313437) (lf 8855211860285916020764) (lf 12953313437) (lf 12953313437)) (node (lf 9298023808194401632412) (lf 1112497969007476748) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121098341) (lf 120958090969136) (lf 8121098341) (lf 8121098341)) (lf 3178765)) (node (node (lf 97318121808009) (lf 8265096200508301541416) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 1112518862144634928) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317913796782) (lf 6936768495413189017636) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3227993))) (node (node (node (lf 1368199) (lf 13423149096) (lf 1368199) (lf 1368199)) (node (lf 132503030833321) (lf 9298167918430513791028) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810525) (lf 8191093033839028895752) (lf 1810525) (lf 1810525)) (lf 2023655)) (node (node (lf 10404369013426366930962) (lf 139652339056726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8254873627) (lf 9298240000213807661152) (lf 8254873627) (lf 8254873627)) (node (lf 141302345490641) (lf 8117360102938608271372) (lf 141302345490641) (lf 141302345490641)) (lf 2105473)) (node (node (lf 303139) (lf 9150620974244193681436) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 12013830180) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 130855172161606) (lf 16846266603) (lf 16846266603)) (lf 3227941)) (node (node (lf 1417261) (lf 9298194933431208296488) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1112510068198965328) (lf 7449862223) (lf 7449862223)) (node (lf 7584194641) (lf 8117504231320823922724) (lf 7584194641) (lf 7584194641)) (lf 3178861))) (node (node (node (lf 110512261243017) (lf 123156845821996) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 9298167925027583557696) (lf 1482805) (lf 1482805)) (node (lf 139103053766813) (lf 8707754990291166740488) (lf 139103053766813) (lf 139103053766813)) (lf 16980599003)) (node (node (lf 51131384569883) (lf 138555109113976) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 630578718045208584) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693667) (lf 9445669791436188024844) (lf 7315693667) (lf 7315693667)) (lf 70926621089889)) (node (node (lf 125905692598437) (lf 8412490009113151242280) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559225) (lf 16577822828) (lf 12953559225) (lf 12953559225)) (node (lf 139104127639725) (lf 140753461313646) (lf 139104127639725) (lf 139104127639725)) (lf 3424567)) (node (node (lf 59926672416781) (lf 8265006130714777223212) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 1071977669606621276) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 8191291214212866113584) (lf 141303419347121) (lf 141303419347121)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 116558433779736) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 8190984947447971807240) (lf 6510272597) (lf 6510272597)) (node (lf 2056403) (lf 8781641079862801956934) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (node (lf 1564839) (lf 1135033563357347942) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 96766418878476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224719037)) (node (node (lf 12819095707) (lf 9150548914451132366872) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138605) (lf 1112519958971924488) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143297191) (lf 140747824168986) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506746634698944)) (node (node (lf 15503515783) (lf 9150449844055423057960) (lf 15503515783) (lf 15503515783)) (node (lf 15302557828) (lf 1071955128611618852) (lf 15302557828) (lf 15302557828)) (node (lf 110621361578709332567638062) (lf 8191291202118238208026) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681343016) (lf 9372062976718496792620) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376087579) (lf 7305604282303086018568) (lf 6376087579) (lf 6376087579)) (node (lf 16980549845) (lf 9445804936808404729936) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 16913072252) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 9371954913417183887446) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 8781343810401557757964) (lf 53332690051153) (lf 53332690051153)) (lf 70927023595583)) (node (node (lf 15101075615) (lf 8855247889082935050268) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 1112510063635562508) (lf 4362592287) (lf 4362592287)) (node (lf 1621361844068073572) (lf 140749300564016) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3293453)) (node (node (lf 828759099802173604) (lf 9150548923247225389096) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876623) (lf 936857586157355078) (lf 876623) (lf 876623)) (node (lf 1974385) (lf 8191147092427720228900) (lf 1974385) (lf 1974385)) (lf 3195229))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (node (lf 1080961229026328744) (lf 1035937877941076026) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332555767837) (lf 7305703361494888349704) (lf 53332555767837) (lf 53332555767837)) (lf 140754200477940)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 9372081019704308629600) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305041) (lf 7305757406889440149516) (lf 15101305041) (lf 15101305041)) (lf 70927023841345)) (node (node (lf 1017911383462019235) (lf 900812295054360606) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738356260913) (lf 16577429564) (lf 35738356260913) (lf 35738356260913)) (node (lf 1941613) (lf 129756331606096) (lf 1941613) (lf 1941613)) (lf 3195179)) (node (node (lf 7315267629) (lf 9372026945722454507560) (lf 7315267629) (lf 7315267629)) (node (lf 184725470322766) (lf 1062963873282097232) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129722499121) (lf 8707854084876131860516) (lf 62129722499121) (lf 62129722499121)) (lf 3342701))) (node (node (node (lf 7379454317793297612932) (lf 136350985551916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103916265447589) (lf 9150666030031676768320) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053717661) (lf 8191291192222633558024) (lf 139103053717661) (lf 139103053717661)) (lf 17114816699)) (node (node (lf 12684861595) (lf 900812294651707416) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977645) (lf 12013600776) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564517) (lf 9445723834631716569100) (lf 7852564517) (lf 7852564517)) (lf 116061638510497148659695712)) (node (node (lf 125906229502117) (lf 9297933724652820332584) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559293) (lf 806241100657721370) (lf 17248559293) (lf 17248559293)) (node (lf 139104127590573) (lf 8191093043734633545754) (lf 139104127590573) (lf 139104127590573)) (lf 3178813)) (node (node (lf 59927477723149) (lf 9371810775139363586092) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 1062971569863491678) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 8707854091473201627184) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 9371954890327439704108) (lf 11879702695) (lf 11879702695)) (node (lf 6510272537) (lf 84671522357256) (lf 6510272537) (lf 6510272537)) (node (lf 1728691) (lf 9445732873716808532038) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 1135043458961997944) (lf 2023591) (lf 2023591)) (node (lf 123710025162911) (lf 120955675049996) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527069)) (node (node (lf 1826975) (lf 6346436651858344083484) (lf 1826975) (lf 1826975)) (node (lf 139101174472861) (lf 806229005090111500) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108016365720617126) (lf 114360215797796) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195139)) (node (node (lf 26940786647049) (lf 1008916278968844328) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027664488512300269574) (lf 891811144321777712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507192090799) (lf 8191345245313766752282) (lf 132507192090799) (lf 132507192090799)) (lf 3342667))) (node (node (node (lf 1543577607) (lf 136350046027806) (lf 1543577607) (lf 1543577607)) (node (lf 11216124835161333678120) (lf 9372026949020989390894) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16846135515) (lf 8707556831907562078216) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 8781713149551467921500) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893321) (lf 125358553464916) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 9150666042126304673878) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 7674584201973245181964) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887647)) (node (node (lf 15101075609) (lf 9297996768450533867548) (lf 15101075609) (lf 15101075609)) (node (lf 8523341855) (lf 1112518859728715788) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 122058407919676) (lf 1925227) (lf 1925227)) (lf 3195163)) (node (node (lf 828759099802157192) (lf 9298167911833444024360) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1486246157188972610) (lf 999907980940656710) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129856946225) (lf 8117414159328276348964) (lf 62129856946225) (lf 62129856946225)) (lf 3342685))) (node (node (node (lf 9740061028098481635332) (lf 138549740404776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 9298167921729048674362) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406669852) (lf 8707655911099364409352) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140754200477880)) (node (node (lf 837756402579759250) (lf 131956697071716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004372998078618) (lf 9150666050922397696102) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 8191246158425383026700) (lf 15504023779) (lf 15504023779)) (lf 70927023743073)) (node (node (lf 88255274378863047984037892) (lf 8412724190796216795166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806492703664705601592) (lf 13960110160) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788193594314407980) (lf 129757136912476) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326251)) (node (node (lf 4094009357) (lf 7084333445201925619756) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353737) (lf 1112519963803762768) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926083956785) (lf 9445795905419894161444) (lf 70926083956785) (lf 70926083956785)) (lf 3260783))) (node (node (node (lf 147337511141389) (lf 105565196386356) (lf 147337511141389) (lf 147337511141389)) (node (lf 1098979476296319140) (lf 9372062987713613070400) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135028616763703452) (lf 8191345235418162102280) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 68727732019293)) (node (node (lf 121508719730843) (lf 900814493674995736) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 1112479277041090568) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 8781713105571002810380) (lf 16443613413) (lf 16443613413)) (lf 141304359002353)) (node (node (lf 8412490009117514285188) (lf 9371729708147047514152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559281) (lf 990890334647713818) (lf 17248559281) (lf 17248559281)) (node (lf 1135037413930598572) (lf 7674638252865355120666) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375425)) (node (node (lf 103915728511117) (lf 1080973873275338796) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443482325) (lf 1071986465699643500) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011597390000) (lf 8781713125362212110384) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 16107044931) (lf 286725) (lf 286725)) (node (lf 130303739076749) (lf 8855392013067104190508) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 76974940848136) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 8117504250012521594950) (lf 2007251) (lf 2007251))) (node (node (lf 11543879812) (lf 138550545711156) (lf 11543879812) (lf 11543879812)) (node (lf 1564857) (lf 1117010368754810966) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 8781650052977196253192) (lf 53332690001951) (lf 53332690001951)) (lf 68726792364093)) (node (node (lf 1302559) (lf 9150359763266782461976) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 1112497968739041288) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 103364428267546) (lf 1892455) (lf 1892455)) (lf 141304224686273)) (node (node (lf 11745435815) (lf 7084387486198430908456) (lf 11745435815) (lf 11745435815)) (node (lf 14295834757) (lf 1112485875990003748) (lf 14295834757) (lf 14295834757)) (node (lf 69826572574823) (lf 8781496940485470027802) (lf 69826572574823) (lf 69826572574823)) (lf 3162439))) (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 1071961176731410598) (lf 8855473077860397006892) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967193) (lf 114358336749576) (lf 8120967193) (lf 8120967193)) (node (lf 8389566517) (lf 8781641085360360095824) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671562903) (lf 138551351017536) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 8486466160781729382484) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621479638) (lf 6493947545257412608012) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445872513900345000124)) (node (node (lf 14966579351) (lf 6641602571436743295004) (lf 14966579351) (lf 14966579351)) (node (lf 7084401006900703232156) (lf 846775145632071692) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8121098343) (lf 103365904662576) (lf 8121098343) (lf 8121098343)) (lf 3227913)) (node (node (lf 92919941079177) (lf 1135017068535447592) (lf 92919941079177) (lf 92919941079177)) (node (lf 126457260597382) (lf 1112511165563125808) (lf 126457260597382) (lf 126457260597382)) (node (lf 140203773485231) (lf 9445732849527552720922) (lf 140203773485231) (lf 140203773485231)) (lf 3293521))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783081) (lf 8265006135112823734324) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 7305649318299359805448) (lf 14698569883) (lf 14698569883)) (lf 974935)) (node (node (lf 50031738707987) (lf 126458199326806) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 9150621011627589025888) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 9445471633052583362572) (lf 123710025212113) (lf 123710025212113)) (lf 9445881521099733975230)) (node (node (lf 123158188507288) (lf 8855464061865049227292) (lf 123158188507288) (lf 123158188507288)) (node (lf 12819325103) (lf 1153057303689166860) (lf 12819325103) (lf 12819325103)) (node (lf 1007723) (lf 120959567364166) (lf 1007723) (lf 1007723)) (lf 3359007)) (node (node (lf 1342130966160048162) (lf 9371972902526925963304) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449747535) (lf 1153030368271532102) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202545) (lf 8191246171619522560036) (lf 70926084202545) (lf 70926084202545)) (lf 3539303))) (node (node (node (lf 110512261111943) (lf 13423181868) (lf 110512261111943) (lf 110512261111943)) (node (lf 1532083) (lf 9150548936441364922432) (lf 1532083) (lf 1532083)) (node (lf 123709890977949) (lf 7674737322161552801800) (lf 123709890977949) (lf 123709890977949)) (lf 8523833403)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 9372063014101892137072) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772442787) (lf 8191291194421656813580) (lf 15772442787) (lf 15772442787)) (lf 70926889590849)) (node (node (lf 125906229436579) (lf 7084324435803647606824) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575601) (lf 14899634270) (lf 12953575601) (lf 12953575601)) (node (lf 132507057873069) (lf 140752387571806) (lf 132507057873069) (lf 132507057873069)) (lf 3391797)) (node (node (lf 59926672416805) (lf 7084387488397454164012) (lf 59926672416805) (lf 59926672416805)) (node (lf 102157552558725185994768402) (lf 999920075568562268) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419363505) (lf 8707755012281399296048) (lf 141303419363505) (lf 141303419363505)) (lf 3506547)))) (node (node (node (node (lf 548871) (lf 1144052852273938499) (lf 548871) (lf 548871)) (node (lf 1062946280693858444) (lf 8855401020266358947884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108003719927611542) (lf 7305541231908302716936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023635) (lf 9445669823322025230406) (lf 2023635) (lf 2023635))) (node (node (lf 1425542) (lf 123157785346106) (lf 1425542) (lf 1425542)) (node (lf 1564851) (lf 1117018065336205412) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 9445804897225986129928) (lf 69825364418591) (lf 69825364418591)) (lf 139105067180253)) (node (node (lf 1288081174635470870) (lf 8412670144302153367576) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 139101174472891) (lf 1112511162878771208) (lf 139101174472891) (lf 139101174472891)) (node (lf 108203214782563297027211302) (lf 122056126218266) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 9482770506747171700960)) (node (node (lf 15503515811) (lf 9371783751342576058408) (lf 15503515811) (lf 15503515811)) (node (lf 14228717700) (lf 936847139790258212) (lf 14228717700) (lf 14228717700)) (node (lf 69826438291503) (lf 8707755000186771390490) (lf 69826438291503) (lf 69826438291503)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 9298239971626505338924) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 130851011411976) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 9445732879214366670928) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 15302459492) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 9372026969911710318676) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088606) (lf 8117261023746805940236) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 2089087)) (node (node (lf 15100797085) (lf 9297933718055750565916) (lf 15100797085) (lf 15100797085)) (node (lf 9298023808193998979228) (lf 936847138179645452) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7584129065) (lf 122057602613296) (lf 7584129065) (lf 7584129065)) (lf 3195149)) (node (node (lf 101716168319113) (lf 9150539916047970631720) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399305) (lf 1112519961656279088) (lf 14027399305) (lf 14027399305)) (node (lf 1144046262788374702) (lf 7305703376888051138596) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3277145))) (node (node (node (lf 1630343) (lf 116559507521576) (lf 1630343) (lf 1630343)) (node (lf 132504104607917) (lf 9298239976024551850036) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332555816989) (lf 8707601867903835865096) (lf 53332555816989) (lf 53332555816989)) (lf 2023639)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (node (lf 94905178124558541550665754) (lf 9372026976508780085344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321425) (lf 8191147079233580695564) (lf 15101321425) (lf 15101321425)) (lf 70927023841401)) (node (node (lf 11208532131) (lf 9150666010240467468316) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 12013928496) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 140750776959046) (lf 16040943843) (lf 16040943843)) (lf 3309861)) (node (node (lf 3288703013) (lf 9371981909726180720680) (lf 3288703013) (lf 3288703013)) (node (lf 1712209) (lf 999913478498795600) (lf 1712209) (lf 1712209)) (node (lf 7584194609) (lf 8707800041680603316260) (lf 7584194609) (lf 7584194609)) (lf 3195245))) (node (node (node (lf 756688309476966532) (lf 125355869110316) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538930286629) (lf 9371954901322555981888) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103322218709) (lf 8781541966586139164680) (lf 139103322218709) (lf 139103322218709)) (lf 16980598971)) (node (node (lf 51131384569869) (lf 139654620758136) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 806221308240166920) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778806309) (lf 8191345237617185357836) (lf 6778806309) (lf 6778806309)) (lf 70926621089857)) (node (node (lf 125906229469349) (lf 8486276985408123666472) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728441) (lf 15973376110) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104396091621) (lf 6936714446720102334490) (lf 139104396091621) (lf 139104396091621)) (lf 3522871)) (node (node (lf 33538124849165) (lf 8855301941074556616748) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698602707) (lf 1112519964609069148) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 8707800048277673082928) (lf 132507057660081) (lf 132507057660081)) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288719399) (lf 8855446056262632734764) (lf 3288719399) (lf 3288719399)) (node (lf 8120885333) (lf 8707493781512778776584) (lf 8120885333) (lf 8120885333)) (node (lf 2056371) (lf 9445723866517553774662) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (node (lf 1564823) (lf 1117024662405972080) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424395685918) (lf 103363488743436) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224653533)) (node (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 106115557138589) (lf 1153019920025387016) (lf 106115557138589) (lf 106115557138589)) (node (lf 1108016365720846534) (lf 96768029491236) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9482770504547611443392)) (node (node (lf 8486285992611741450374) (lf 9371810772940340330536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1153019921904435236) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332299202606) (lf 8707800036183045177370) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3244363))) (node (node (node (lf 1155205) (lf 117658348077086) (lf 1155205) (lf 1155205)) (node (lf 91882494649641645491191848) (lf 9372080991117006307372) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 104576584825608357357961242) (lf 7674539163777948139528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549813) (lf 8707863122861712195676) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 17047289982) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 8855464093750886432854) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 6493992581253686394892) (lf 70925010329693) (lf 70925010329693)) (lf 115457138711704186634747966)) (node (node (lf 12953297049) (lf 9297969746852769595420) (lf 12953297049) (lf 12953297049)) (node (lf 8523358271) (lf 999897532962947084) (lf 8523358271) (lf 8523358271)) (node (lf 1621357445350457384) (lf 108864268189756) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3326221)) (node (node (lf 792726454291169416) (lf 8486511172588747358248) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 745539) (lf 1112503470458011718) (lf 745539) (lf 745539)) (node (lf 7584211053) (lf 8707655926492527198244) (lf 7584211053) (lf 7584211053)) (lf 3244381))) (node (node (node (lf 9740061028098481635332) (lf 126455112319016) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475564880044) (lf 1135017069743407162) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725987057693) (lf 7674638242969750470664) (lf 68725987057693) (lf 68725987057693)) (lf 1153058410315284664)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004373065261234) (lf 8855473108646722584676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17248821469) (lf 8781496932788888633356) (lf 17248821469) (lf 17248821469)) (lf 70927023808625)) (node (node (lf 1351717) (lf 7822176178857304195102) (lf 1351717) (lf 1351717)) (node (lf 35738222010417) (lf 13289021510) (lf 35738222010417) (lf 35738222010417)) (node (lf 68726792429613) (lf 130855843250256) (lf 68726792429613) (lf 68726792429613)) (lf 3244331)) (node (node (lf 4094009381) (lf 9298275998224501112872) (lf 4094009381) (lf 4094009381)) (node (lf 1513271053890756686) (lf 1062963869255565392) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8657969233) (lf 8707863092075386617892) (lf 8657969233) (lf 8657969233)) (lf 3162479))) (node (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 9298239982621621616704) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135030266232520916) (lf 8707800026287440527368) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16846250171)) (node (node (lf 14832345243) (lf 7822176175558769311768) (lf 14832345243) (lf 14832345243)) (node (lf 35738221977629) (lf 16577003528) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676963) (lf 8707863078881247084556) (lf 15906676963) (lf 15906676963)) (lf 116061638510497148122693696)) (node (node (lf 125906229436549) (lf 9371720700947792756776) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526449) (lf 891811142845382682) (lf 12953526449) (lf 12953526449)) (node (lf 1135039063399416036) (lf 8707601877799440515098) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277117)) (node (node (lf 103915728511141) (lf 954873083708735532) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241820755) (lf 1112518865231642718) (lf 6241820755) (lf 6241820755)) (node (lf 1085498367919390896) (lf 8781641067768174051376) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 8486529189186280128556) (lf 12819243183) (lf 12819243183)) (node (lf 8120885273) (lf 90169080578056) (lf 8120885273) (lf 8120885273)) (node (lf 9224480056518695862450) (lf 8781713137456840015942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 123158187999296) (lf 2080579607) (lf 2080579607)) (node (lf 2023575) (lf 1144050658216755320) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 122055186694156) (lf 140202833862815) (lf 140202833862815)) (lf 139104664527037)) (node (node (lf 14966841503) (lf 8412471988117571960860) (lf 14966841503) (lf 14966841503)) (node (lf 103915996946589) (lf 1112473779751305228) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870067985174806694) (lf 120957285662756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 3288670245) (lf 1026930677478359080) (lf 3288670245) (lf 3288670245)) (node (lf 12027736546106338197510) (lf 1112497971423395888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735783) (lf 8781641055673546145818) (lf 140203907735783) (lf 140203907735783)) (lf 3178833))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161333661736) (lf 7084387492795500675124) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832853147) (lf 8781343808202534502408) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 8781713150650979549278) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393353) (lf 131955623329876) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 9298239994716249522262) (lf 12416524441) (lf 12416524441)) (node (lf 6510321745) (lf 8117306059743079727116) (lf 6510321745) (lf 6510321745)) (lf 141304358887615)) (node (node (lf 105563720745112) (lf 8265006121918684200988) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575611) (lf 1071933684510515212) (lf 12953575611) (lf 12953575611)) (node (lf 7449976939) (lf 129754989428796) (lf 7449976939) (lf 7449976939)) (lf 3277083)) (node (node (lf 3959808045) (lf 9371954888128416448552) (lf 3959808045) (lf 3959808045)) (node (lf 1925339) (lf 1112511167039520838) (lf 1925339) (lf 1925339)) (node (lf 8657969263) (lf 8707709969688055742500) (lf 8657969263) (lf 8657969263)) (lf 3162463))) (node (node (node (lf 1188972293469052934) (lf 139649252048936) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 434227) (lf 9298239979323086733370) (lf 434227) (lf 434227)) (node (lf 12839492374438441861148) (lf 8781442887394336833544) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523849851)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 9298240003512342544486) (lf 1548349) (lf 1548349)) (node (lf 15772459235) (lf 8707754992490189996044) (lf 15772459235) (lf 15772459235)) (lf 70927023743041)) (node (node (lf 95119098552483) (lf 8855473070163815612446) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806492703664705601584) (lf 13959618640) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13429788191944845590572) (lf 130856648556636) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178801)) (node (node (lf 7315365933) (lf 6862999537914772619308) (lf 7315365933) (lf 7315365933)) (node (lf 131956429430984) (lf 1153035865829670992) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419363565) (lf 8707709976285125509168) (lf 141303419363565) (lf 141303419363565)) (lf 3285391))) (node (node (node (lf 1206988891270258692) (lf 123157382692916) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1098981675319574692) (lf 1080980472224153684) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1135030266232471708) (lf 8707854069482969071624) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889492573)) (node (node (lf 12684861581) (lf 7822194189957278826520) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311901) (lf 806241099449761800) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 9445795892225754628108) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002337)) (node (node (lf 8412526037914533249156) (lf 6862999535715749363752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545776) (lf 999897533902471194) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1135039063399366828) (lf 8117360110635189665818) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408193)) (node (node (lf 130304812916909) (lf 1117002670294368300) (lf 130304812916909) (lf 130304812916909)) (node (lf 134155184283858) (lf 1112519965682810988) (lf 134155184283858) (lf 134155184283858)) (node (lf 111830139851395718072385586) (lf 8117459208518689669180) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3211649))))) (node (node (node (node (node (lf 548869) (lf 1080987063388209219) (lf 548869) (lf 548869)) (node (lf 130304812884109) (lf 9150539918246993887276) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976631495) (lf 6051162634893771505672) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007219) (lf 8191291226307494019142) (lf 2007219) (lf 2007219))) (node (node (lf 11544002701) (lf 105565599039546) (lf 11544002701) (lf 11544002701)) (node (lf 1515687) (lf 1144031966519083094) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 9445732839631948070920) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658419772)) (node (node (lf 52228882915351) (lf 1080973871933161496) (lf 52228882915351) (lf 52228882915351)) (node (lf 95509714830349899919622172) (lf 936847137911209992) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913024071) (lf 108861986488346) (lf 6913024071) (lf 6913024071)) (lf 141303956250849)) (node (node (lf 11342766215) (lf 7822257249148155150376) (lf 11342766215) (lf 11342766215)) (node (lf 15369576581) (lf 846775147242684452) (lf 15369576581) (lf 15369576581)) (node (lf 62129856897071) (lf 7674737332057157451802) (lf 62129856897071) (lf 62129856897071)) (lf 3211591))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 1549304248956272724) (lf 120955406614536) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 7852433461) (lf 9445723872015111913552) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 139650862661696) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 8855401042256591503444) (lf 4362543145) (lf 4362543145)) (node (lf 1008928926708973726) (lf 6936669403027247153164) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445872513899808129212)) (node (node (lf 14966841503) (lf 6862963500321660567580) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401697964) (lf 1112492471449255948) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584145449) (lf 108863462883376) (lf 7584145449) (lf 7584145449)) (lf 3293449)) (node (node (lf 97318121824393) (lf 1144024267790204968) (lf 97318121824393) (lf 97318121824393)) (node (lf 126458200121478) (lf 1062946276330856496) (lf 126458200121478) (lf 126458200121478)) (node (lf 140203773452463) (lf 8781713113267584204826) (lf 140203773452463) (lf 140203773452463)) (lf 3342673))) (node (node (node (lf 13355786375) (lf 102265856147496) (lf 13355786375) (lf 13355786375)) (node (lf 132503030849705) (lf 9298023803242437673012) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846119067) (lf 7674584199774221926408) (lf 16846119067) (lf 16846119067)) (lf 2040055)) (node (node (lf 10404368998033204142098) (lf 131955757547606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094124059) (lf 9298194964217533874272) (lf 4094124059) (lf 4094124059)) (node (lf 141302345490653) (lf 7305703363693911605260) (lf 141302345490653) (lf 141302345490653)) (lf 9445881518900173848766)) (node (node (lf 123158188490904) (lf 9150611967044938924060) (lf 123158188490904) (lf 123158188490904)) (node (lf 12819325087) (lf 12013748250) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 122059079008326) (lf 16040960235) (lf 16040960235)) (lf 3440927)) (node (node (lf 1342130966965370924) (lf 8855473075661373751336) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6375989319) (lf 1153057307581481030) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 8707755005684329529380) (lf 62129856716849) (lf 62129856716849)) (lf 3211625))) (node (node (node (lf 92919001325701) (lf 116559775957036) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466531) (lf 8855446067257749012544) (lf 1466531) (lf 1466531)) (node (lf 139103053766869) (lf 8117459179931387346952) (lf 139103053766869) (lf 139103053766869)) (lf 17114833147)) (node (node (lf 33537051025421) (lf 138554572243056) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 9372081028500401651824) (lf 33539064504365) (lf 33539064504365)) (node (lf 1053968771944571042) (lf 8707800028486463782924) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926889525345)) (node (node (lf 99517413531813) (lf 900814494748737576) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 16577708126) (lf 17248559295) (lf 17248559295)) (node (lf 139104127639781) (lf 130857722298476) (lf 139104127639781) (lf 139104127639781)) (lf 3359031)) (node (node (lf 33538393350157) (lf 8855274919476792344620) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 999920071542030428) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 8781541988576371720240) (lf 132507191877809) (lf 132507191877809)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 92369177608216) (lf 286739) (lf 286739)) (node (lf 1062952877965025420) (lf 9150548925446248644652) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108007568553853078) (lf 7674476113383164837896) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023603) (lf 8191345269503022563398) (lf 2023603) (lf 2023603))) (node (node (lf 1425566) (lf 125356808634426) (lf 1425566) (lf 1425566)) (node (lf 1466535) (lf 1080990367828803686) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186958) (lf 84671790792716) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180221)) (node (node (lf 10671579287) (lf 9150539907251877609496) (lf 10671579287) (lf 10671579287)) (node (lf 103916399599773) (lf 1062947927477813256) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407143526599) (lf 129752707727386) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171700928)) (node (node (lf 11745419399) (lf 8265006128515753967656) (lf 11745419399) (lf 11745419399)) (node (lf 15302459524) (lf 1112511164757819428) (lf 15302459524) (lf 15302459524)) (node (lf 110621361578709332567834702) (lf 8781541976481743814682) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 136349911810076) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 9372026947921477763116) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376104027) (lf 140746616209416) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 8781713142954398154832) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546503) (lf 16107765872) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 8486511197877514797142) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8191048000041778364428) (lf 1843297) (lf 1843297)) (lf 70927023824991)) (node (node (lf 12953313433) (lf 6862999529118679597084) (lf 12953313433) (lf 12953313433)) (node (lf 4362592315) (lf 1112503466565697548) (lf 4362592315) (lf 4362592315)) (node (lf 8120999977) (lf 129754184122416) (lf 8120999977) (lf 8120999977)) (lf 3244301)) (node (node (lf 101716705222793) (lf 8265105207707556298792) (lf 101716705222793) (lf 101716705222793)) (node (lf 114362699792520) (lf 891816092325429308) (lf 114362699792520) (lf 114362699792520)) (node (lf 1144046262788341934) (lf 7674638258362913259556) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3490139))) (node (node (node (lf 13355901063) (lf 117659019165736) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607913) (lf 8265006138411358617658) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725718605853) (lf 8781388844198808289288) (lf 68725718605853) (lf 68725718605853)) (lf 2039929)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 9298276029010826690656) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248821471) (lf 8707655913298387664908) (lf 17248821471) (lf 17248821471)) (lf 70927023841393)) (node (node (lf 15235063971) (lf 9298239962830412316700) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 16577331248) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 120960238452816) (lf 16846282987) (lf 16846282987)) (lf 3326245)) (node (node (lf 4094042157) (lf 9150666016837537234984) (lf 4094042157) (lf 4094042157)) (node (lf 1513271053890756686) (lf 1112511167710609488) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186193) (lf 8781587017975575740452) (lf 70926084186193) (lf 70926084186193)) (lf 3260781))) (node (node (node (lf 900803497552822404) (lf 126455380754476) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325524299813) (lf 8855473088855513284672) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709890928797) (lf 9445624753240890982408) (lf 123709890928797) (lf 123709890928797)) (lf 17114816747)) (node (node (lf 1279072875734867994) (lf 139654889193596) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 68723570860077) (lf 630578722608611336) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 8707854071681992327180) (lf 7852630117) (lf 7852630117)) (lf 70926620958785)) (node (node (lf 125905424130181) (lf 8855211866882985787432) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559217) (lf 16577839214) (lf 12953559217) (lf 12953559217)) (node (lf 132507057823917) (lf 7305649328194964455450) (lf 132507057823917) (lf 132507057823917)) (lf 3359035)) (node (node (lf 59927477723173) (lf 9150449846254446313516) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134419) (lf 1153042462899437660) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 8781587024572645507120) (lf 141303419117745) (lf 141303419117745)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 5839167513) (lf 8781280757807751200776) (lf 5839167513) (lf 5839167513)) (node (lf 1859795) (lf 8707863110767084290118) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 1135039060915486832) (lf 2023615) (lf 2023615)) (node (lf 123710025195735) (lf 108861046964236) (lf 123710025195735) (lf 123710025195735)) (lf 141304224653501)) (node (node (lf 1302679) (lf 8855464059666025971736) (lf 1302679) (lf 1302679)) (node (lf 139101174472885) (lf 1153057303420731400) (lf 139101174472885) (lf 139101174472885)) (node (lf 1108016365720846502) (lf 103365099356196) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9482761497348356702400)) (node (node (lf 1384489) (lf 954873083440300072) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 1153057305299779620) (lf 56630687948871) (lf 56630687948871)) (node (lf 110621361574202983892762670) (lf 8781587012478017601562) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3260747))) (node (node (node (lf 1351813) (lf 123155906297886) (lf 1351813) (lf 1351813)) (node (lf 11216124826914795126824) (lf 8855301942174068244526) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967087323) (lf 8117261021547782684680) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 8781650099156684619868) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910025) (lf 117661971955796) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 8855473100950141190230) (lf 12953526441) (lf 12953526441)) (node (lf 6510338129) (lf 6936714439023520940044) (lf 6510338129) (lf 6510338129)) (lf 141304358985967)) (node (node (lf 15100780697) (lf 7084387479601361141788) (lf 15100780697) (lf 15100780697)) (node (lf 4228341807) (lf 1112511163147206668) (lf 4228341807) (lf 4228341807)) (node (lf 1621361844068073512) (lf 114361826410556) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3424537)) (node (node (lf 828755251310133384) (lf 8855446054063609479208) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876611) (lf 990900781685899334) (lf 876611) (lf 876611)) (node (lf 70926084202605) (lf 8781442902787499622436) (lf 70926084202605) (lf 70926084202605)) (lf 3277149))) (node (node (node (lf 1188963496369373188) (lf 131952670539816) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1080969475564880040) (lf 8412670162993851039802) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725718556701) (lf 8117360100739585015816) (lf 68725718556701) (lf 68725718556701)) (lf 1153058410315284664)) (node (node (lf 120407194820755) (lf 139653010145376) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029082) (lf 9150621013826612281444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821457) (lf 7674737324360576057356) (lf 17248821457) (lf 17248821457)) (lf 70927023808609)) (node (node (lf 55528894308389) (lf 8264898036627138740254) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567473) (lf 16577511494) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314408036) (lf 140751448047696) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260715)) (node (node (lf 3020201997) (lf 9372062974519473537064) (lf 3020201997) (lf 3020201997)) (node (lf 1513271053890756686) (lf 1112518864292118608) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8657969201) (lf 8781650068370359042084) (lf 8657969201) (lf 8657969201)) (lf 3211631))) (node (node (node (lf 147336437276676) (lf 139649520484396) (lf 147336437276676) (lf 147336437276676)) (node (lf 846777897163571364) (lf 9372026958916594040896) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1008927827197329564) (lf 8781587002582412951560) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16846119099)) (node (node (lf 103914386186381) (lf 7895963151853741735960) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311925) (lf 806229004821676040) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 8781650055176219508748) (lf 130307497681061) (lf 130307497681061)) (lf 116061638501487749844697152)) (node (node (lf 6641602578041397330052) (lf 9150368779262130241576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695665) (lf 936847139119169562) (lf 141300197695665) (lf 141300197695665)) (node (lf 1080994218402152620) (lf 8781388854094412939290) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309885)) (node (node (lf 97318390243469) (lf 963880282963492908) (lf 97318390243469) (lf 97318390243469)) (node (lf 7852499029) (lf 1071978769118249054) (lf 7852499029) (lf 7852499029)) (node (lf 9445818464107209818288) (lf 8707863098672456384560) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 8855464070661142249516) (lf 16040468655) (lf 16040468655)) (node (lf 8120967253) (lf 96766150443016) (lf 8120967253) (lf 8120967253)) (node (lf 2007157) (lf 9445795924111591833670) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 125357211287616) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361316282518) (lf 1144052857240010876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 129751768203276) (lf 140202699612375) (lf 140202699612375)) (lf 139104127525053)) (node (node (lf 10671579287) (lf 8486258964412544385052) (lf 10671579287) (lf 10671579287)) (node (lf 139100905971885) (lf 806234502648332300) (lf 139100905971885) (lf 139100905971885)) (node (lf 7584145509) (lf 122056797306916) (lf 7584145509) (lf 7584145509)) (lf 3383707)) (node (node (lf 2751766537) (lf 1035937876733116456) (lf 2751766537) (lf 2751766537)) (node (lf 127008023044231) (lf 936847140595564592) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507192058031) (lf 9445723842328297963546) (lf 132507192058031) (lf 132507192058031)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 139648580960286) (lf 4764803079) (lf 4764803079)) (node (lf 97318524526761) (lf 8264979113515059462196) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070931) (lf 9445426594857286320136) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 9445795937305731367006) (lf 991351) (lf 991351))) (node (node (lf 101165338640520) (lf 136353669906516) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622825) (lf 9372026971011221946454) (lf 16711622825) (lf 16711622825)) (node (lf 8657838173) (lf 8191093036038052151308) (lf 8657838173) (lf 8657838173)) (lf 141304358756543)) (node (node (lf 123155906789528) (lf 9298023790048298139676) (lf 123155906789528) (lf 123155906789528)) (node (lf 12953575599) (lf 1071955127001006092) (lf 12953575599) (lf 12953575599)) (node (lf 893035) (lf 130854501072956) (lf 893035) (lf 893035)) (lf 3293467)) (node (node (lf 7181131821) (lf 8486529186987256873000) (lf 7181131821) (lf 7181131821)) (node (lf 1917146) (lf 1062958375723958342) (lf 1917146) (lf 1917146)) (node (lf 7584211025) (lf 8781496945983028166692) (lf 7584211025) (lf 7584211025)) (lf 3277151))) (node (node (node (lf 1188972293469052932) (lf 95669054717996) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 483379) (lf 1035937878343729216) (lf 483379) (lf 483379)) (node (lf 12839492372788973043740) (lf 7305757404690416893960) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615707)) (node (node (lf 981886983952629915) (lf 138553766936676) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026805) (lf 9372026979807314968678) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 8781541968785162420236) (lf 15369789603) (lf 15369789603)) (lf 70927023611969)) (node (node (lf 125905424130211) (lf 9150666011339979096094) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806492703664705568816) (lf 16577593424) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13429788193594314358828) (lf 140752253354076) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211569)) (node (node (lf 7315234829) (lf 7084360466799689891884) (lf 7315234829) (lf 7315234829)) (node (lf 15034097864) (lf 1153035862407045200) (lf 15034097864) (lf 15034097864)) (node (lf 132507192107217) (lf 7674737344151785357360) (lf 132507192107217) (lf 132507192107217)) (lf 3309935))) (node (node (node (lf 95118293049477) (lf 125356405981236) (lf 95118293049477) (lf 95118293049477)) (node (lf 516153) (lf 1008923977697722454) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 8781641045777941495816) (lf 1826911) (lf 1826911)) (lf 70926889492541)) (node (node (lf 14832345229) (lf 7895981166252251250712) (lf 14832345229) (lf 14832345229)) (node (lf 33538661785629) (lf 1112485874110955528) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676901) (lf 9445804899425009385484) (lf 15906676901) (lf 15906676901)) (lf 141304358904001)) (node (node (lf 8412526040113556504708) (lf 7084360464600666636328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1112511164086730778) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 8191147086930162090010) (lf 1957999) (lf 1957999)) (lf 3440961)) (node (node (lf 130304007577741) (lf 1135017068803883052) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 1153051258992459884) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8191246184813662093372) (lf 2023669) (lf 2023669)) (lf 3309953))))))
set_option maxRecDepth 524288 in
private def p29542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c3e887dd0f821dd4399807b181a066c1358cb88613156c1844f93839607840f48ea91b8d3dfe3af8f7e9f23132c1f14f8f808202327c6c7dd0ee93e2e0f481e719b93e263bc87349bff37fc1e1811b1a8d3e1e1e18d468ebb1d443f5875c9f0b0ec479ccf390f951ece3f687b29f07156c6a44f81802e007c1354f7d81d612f422e4f57832e01b27aac4e9072537fe1e28f571eaa0f0c7a88dff18d231b45828c6f099e1aec25484ab087e022c7b7c049081937fe7ab83c31ede3df46ff87cd0fda1d7c04782131eff068411b4f6f878a0f0c7ab8f551ede0f3411386a70bf6239a7bec3c5099e022c0248d4b1ef71aec2548f7989563dde21f8f758c9a10327b9c2c7112d3dc60d080589edf3da47b58f6d1eb2385c7a28cda9edb387c7a28ce09ed738747a28cde9ed33d3c00b808a9ecf068411e4f658f9e3a0422e4f63895e0f627b0c3b304263d7e16381c69ebb10dc2544f5b8426023a7acc4370d76131c2544f57839e074c7004f55876635242ad87cd0fda1e7c7a94f45804e3d12184ce01044e33747a587ed0ebe08e411e8213032e024400e8017003e01046358027033601e46e387330f821ddc13580e501da039c70886ab1b1909ae184826b041e05da7a9c4c307b13d2e7a58f518082022a7a6c7350ef21e9c1ec4dff8766385c7a68dfe9e9f03fc0414f4d83d2156a7a5c72d0f9a0ecc2ad8c6b19ba3d2601380789e8f3c7c3d24f4587663cca7a1c64d0c9212b27a0c28f0c32145a79fc0770e561cb43f587ed0e721c8c0638f3d801201623a3c101028d1cf60138058821b1f7439e409f8192032c04f874702193cee03d872b1e731fac39c82c701911a4e35d84a88d171a2c349861c9e6f011c1d583a49e6b06747474f339e4e01e2798c1f504a13cbe34281f301da3cb62ad8e4f00f53cae78a87b886cf0d9c1bc829e9e5309a413380229e4f393c2ad4f2583d63a32791c4bd19d93a3601381a11d193c8638b85a10e213c7e3e087629e3b046c2534f1b9e363c7425b84bd1c713c7678d8e27096238b278dc4b9098612fc7104f19822e046414f4f1780620e3a78ac7c10fa13c4e1de84a68b3316641df4f11815a102a3b3c64906921d9a362c6490d893c3e15f81b89e1b098c15982789e1715bc0b9820a85a709941694f098bc60f8a783c7eb0e413c1626484788f371e6c1dd476f80f20f443a1c7350ef21e9a169c34705a503be3b787f70e8603ba781c72f00b23c063f387249d47191c751465b8c8e196a77fc2b700d93bf63f687cc9daf3b5c13842cd84be03041664efb84be0b323fac7f70fe93be634f84789def39443954ef587ce1032779c7bd0fd61e723c0c7810f061fca778c7f70edd195632386549ddf176c2e885c51c5d195e32386569ddb18c42b686a09d3f0d342d5474785023a7c3a3427184ba09c2775c6490cce1b02774c263062e0abc31a82789dcf18c4352427d84c609f2772c6670d453b8e13182af04f13b8630886a09dbf34140748d389dbb18d43524edb8c8e18bc15a86549db3136c28c4ed78efa1d963f887648ecf19cc362471f8e3e1d9c140477f8322167c28d47378e6e1fa43bf4ed58c2a0a7a769c63904f505be132816e84f7098c13d4ed183ae0764667416f8ce605ba767cdb503be32d2766c1df0a7e156a765c6670d853b2615e8ec29d8f028c05f4ec5920a107c47e4ec3815202fa0cac14d03291aae21e80dc84ef098c13b46a78d5618043534ec18c9a02a41f3840a9d7f191c315890e9d7b18c43548ebb8c22140a75cc26505a53ad63238eb49cbb18cc354435f86620d7c1408e5d0ef53a5e3238e969d6f192c0c684e30a2d2656300861307f9264e4ca898f0dae264a75ac2bf0c5a1962759ca6d159a1bb45684eb194e62b8c3698ae49d5f03fc756c03501051f2615e81b88e3b1c743e44eab840a3aa601980849d4f0adc0dc8ea585260df2751c2bb0cb53a8601a838e9d3f1fa43b54e9b8c8e3a6a74ec03501093a6e15f865a922b0adc15e8144922707dc04241bb8312146a0dac1b5050e06ea487c2bf0cb1242e485890f1226104c48a4e998582196a74bc2c10cb126b648889b31372104c4d64911922226bc20a89aa9223106420f89a89217242448884151215242620c841f12113a5626684aa9d27064426d85169d2318ac3294e8f8056078c746c0791d1708dc744c72d0fda1d7a743c08b011a01c403780b106960af47244e858fd61d42741c7311d031f743db4e7d8a8e39f400d81530a3213fc2d483930aea19c43198e7f87d2187273ec18d031616aa73dc6310c3939e6014819f00b139de38e87589ceb151c1df4e738bda0f8a3a6c7c10e9939c621f861c9cdf177c2a385768ea71fb43a94e6d88860efa726c02b1c9a01e2735c19b1cd300fc02c4e678a8208640e246578c52195a732c2bd0365398e3f887e28f0b1fac3c24e618e921fb43914e5f8a7e156272ec7f70ecd396e0d580709cb31d443f5872a9caf177c1f04e558a1227e237ec34f0cce1bf2729c0bb053d39463f587389c9f1f443e087329c9b056c397874b8fce1d2a725c4f10ab11bf6324849d0dfa1b12724c64b03120a7a0b7c34905b5057e0af816f0045391e7238adb0a5a2722723c51f0a46273a722c51f15292a8e0c48516921b107c2128419121a2a8c721c0a9081505a63218645157105760ae81690045) (ReplayFast.packedGroup 6 0x89c1d987390eb2156a206c08b00922f5c71884cf0d763eb4255843f08191d663e687ed1efd1ce617282f710c2224c43c820b0b3e059c7858891108e148c44743558116005c7c2808f04263da41d98e2f1c4a365c0f4826b8d0a262a04fc309078e0f0404f8105023604446c981cf19ca039c1d88f3a813f0c247e183c707823d4404f835304d630921a9cc9901da353a135cd511aa63d646ab81cf0cfe3d1464c4199828604fc15c837c813f3d4418483c11f86073c1e383b3013e303c6398c7503323cbc63841999ea20ecc7ac8c790cfe3cb204fc09f06120f040e783c7033209ac7108ce51c521a147a2426b8612027c0cc83c1039e089c1a98ce700f61ccc3e087630eee08e411e8213032e066c0488dcd002e007c7ee826a86a70c2404f819907823f0c0e7822707660d4c1e081cf07660ec433f868519c6389c03d8fad0e661cac22187c10fd636447e587590e723f4a0ccc3c1039e0f1c0cc8ce500f63d9c399419987823f0c0e78227099210dc7ac8f4303322f4c673807b0e661f043b18777047208f41098197033602446e68017003e3f6413541998782073c11383b303320d4e7a2855b0f9a1f3c3f687dd0ebe1dd411c823d0426065c0cd80911f0232ea0ccc3c10cf219fc5ee8fb6813f3d4418483c11f86073c1d98fdb013e303c6388f2f18e9027e1848fc30782073c7a88fdb078e0ecc7e383091f860f040e78f511fb60d4c1aa835706a20f1c1d88fdd1eaa2f445ea8ce71c62009c7d6807b08861cac3968d950fd61fb416387390e46027c0cc8e689eab0c241e083b30762156c3e687cf0fda1f7439187c70f6e3d14671845f07e633ac26786bb1f5a11047aa86a90c620684734802507253d56388864f034239a429c80251ea93f761e08fdf0d0a3f746734fdf8782338c7eec02700f61cb43f687231fad3f6e1ab83c707823f6c6398f5918f13f6e1e383c11aa20d5c1e084c9086e3d647a18e3119d62f747a28fd98cf23eda7b2cf650ab53f5e0d08e689fab0f0469b47e38fc617f23b9c2c707621dca7e9c0cb001e07227e8c3b3042608e43af8753038d3f3e0cb82349f9b0b1c6cc4fcb858e36427e4c01f02f53f1e7108ce51e5e38a27e2c213020a023a3b9c307019239443b94fc387920f046aa4fc189d215627dfc3c7078235427d5c4d3086e3eaa7d9c45b17731ecc3cf4309861234d2392c7cd0fda1e7a184c30917723ecc6a4405f8fce1c9402ec05f000201727dec67f1a993ede7de84749e970fec1fc8fae977335245dc84d306122ee47db867f1a9a0f8c2f18f4a9f7b0fec7ddc3f91f613ee60d08f3e9f6f2ee42628437061219e47d5cfab08e93ed60c282249f5710dc262811b1edf3d0c253808b07ce3dba7c3c26505a92ee66a18309078a0f0c7c38fb51f5619e408d808f0116012c0248bb90d0a2f045df8e1d1f6e387a5dcc11b176e2ee47098e151f6f0d9c11184cf0d761c440a282c1053d3ed670786851c2d3d9e3e087631ecd3ece3428d449f2f03fc7cb8f4e9e0b10dc7824fb19f5e0efa77ac64d1de93ebe2a7854d0c393eb608d86929f5719fc3408e109f0f0c247d58f871a853eae6a183c51f5619fc6a44fab8236352c7ac8d4c9f53005c00f820f02f53e9e7d18e0b0796381a7d1c3c507863862772c4371eb23b942544fa189a60f7a349c4cf0d253e7e2cd83be9f3b083c75c89e69f371aec2d64f9588d60efa7c9c6290d5119b633682d49f1700b40414f8581e2020a4c5cf5f1bfe156a4c1c98b05be260a783cf070ea13e0e1638f5f060e1d443f587729ed712d422e4eff9dfe051a3e8c3b10f961f443f587c10e721ccc063800300f93d7e1d98f5e9bff3a143e543099a6a0c241138f9b1bfd3d2e6a583cb1a8d37fe1848f93076637fc7c14f3d89ae3c226ffc3091bfe3e4c7a58105023604447b587cd0fda1d7c7b08f3d008200b40468083042604a47ab82369ec31b2c1ab82390426023400b8f4f01061a9c09588a49e7b3cf41e58f611a9a3db626b83e29ec3352c2f18d4c9e7b1f343f687230f961fac39c83b11b1631a47b080c700063cf27b5c3b3076238246c38f399e72156a7a5c3091f260ecc7a8808f04263d2c7c14f61834231a27a5c7cd0fda1d7c11b81a118450c2669a8dff1f160c240728f851ed63d2c0888f6d07963e546838f8b076603ac0738cdd19b2156c26987cb0f9a0f8c3f587ed0bc61d443af8ce11ec20d5c046823d00823e7a7caccdf01ce363a7b6ccdb01ce362a7a5cdff1f160c247b580e51f0a089c7a58fa3011e1fb426982130ebe3db40a14f6b99ae3dac0738f510222361a7c2cf8b02363d2c7a887ed0ebe3dac266808f0286084c7b6c35104713dae7048cd71e8a3192184cf8b07660ec4184810502223dac2ad8cdd1e7636327b5c7d11f0a1f04654873300f50c267ce8dff1f163e5411383091ea23e8c1ab8fa109a60f2c1f18f6b0bc63db46374fa5841e21c27d1cf511f420f2c7b5820f10e221d42f186a69f43385c66d8f4518d13e766ff8f8b1f2a0ecc08d84cd1e96022c0478f510fda00e410987230ebe08e411b8351028a02d47ce855b0fa21f04399807b1f3f06846064f9d99ba31ac01380569ed73dac6364f9b81ca3e660418f97810e00cc1054f95876638247968cd686133e2c1d98f4b0fda1d7c11c823d0426024400b801f00820c240cb8f8b044e)) (q (ReplayFast.packedGroup 6 0x194e32386528d8f1924363409984d2026213cc26304f1146632585188a3b192c28e45158c961452551c64b1545145e32585168a37192c28d415384ce054a721c64d1c851026326840888231934208440b8c9a102a207c64d081d183e3078f4082d318fc0b447db8b26124c3ed87bf8fba1efa79dc6510a713ce601b83fb1e5f14041c94f1d8d622b92184c43b06113c2e32888e49d87086c0ca4e9584360a7a3efc7c10fbd398e1d7838e9c7f1ac42c94e39886e132478e4e23843e16aa70fc043008a0a7a705c53d0b2514ce28485329c1303fc7c54e01804e3802394c7790e51380603b87358e6a1de43d383d29b4b00ac68b4d9b8c621a8a5eac4d107c5262e342845c84d700fc39e418184d6060469b4235850217f47318768830308d41e085d31c0105e60c0801b02f11f36025822101191dde31886a88ec70fa4224430988721872135c26b1f7e09ac11a83091a8510367d383c7079238aa184c3c10786174c70b426b846a046c13587cd07820f244c583090d4e10340478223039e022c00b822710ea083c7c28eb9112e3f342e88776861308d408d826b0f9a0f0404783c9131610dc26485a5095109ae08d826b0ec608d418483c90b9a38ba135c235078209ac18445a58b4a0efa3b6c2810f061db24ecc7131f261c5239dc7ed0e75262e7778e328f9b1f3470485db1c3d1f362e885d31c191bfe107818086130c2470483c51c390c262dd85d31c150ae622181230dfd08d611a8309078e0ae469d47c7834201723b9c7230e5b1fb439642b9846a027c18482b9099a046c1f1808f01162f542d080490f8d1d460b581b48e7300dc1c742d5804e3f5a15cc3c91a7d08d604f830907920f1c113823501ca0ae439c8d631f320b54088875119ea039c6d0475182221d440468041193a07a40738c391b4a19fc7a2475183d20444109875101ce34323a8c3b319f232bc33f898a85ab0394047808b044600740cc84d306aa036c06e8265088e0b5239ccf3d1ac51bfe06e86f7803a022a1aac35519da03ac657435581ce03b46cd42b9899a046c7a8808f027e050c19f82b903320f8c37f8ec31d2908d604f830907920f1c11383551ac6276411a8e350dee3e647118f3d01e238fc6d083570d021ce404781050ee51ce61098f828def0f1c71a822719ea079c79e86a71c7e1a041078874846b0f1c1e48d6313b2089c1d981e90e723e6479e86f70ab61f2c3e687eb0fda1d443af823500823d440168f8f0252084c6b2806d06ae3f3a11acf3d044e3e640788235011e3d846b24bed8ce21b1211ac21317da0d5c11a81a11ebe30e25f6cf5f1b491ce60f483c70792358c4ec82271e1601047a8808d020a0464088820f1e7a1a9c79785a10e7219fc5f6812d12591ce61d98e3919f2369434287389e5f083c7ce892b145a04ac17289ec9e5b1a142ad4f0b83d20f1c1e48d6313b23c2c7968c7b1e5e321a796c1e9078e3cb46768cf91e5f12fc63a4f2d83d20ecc7a28f2f0cfe38e2785c5e303d2089c7d249d9844e134c7cb8fa107c6178c4ec8cf51c7e079c1ab8e89075a320a744c027034201e4744823c93b33e841d681e909a60f8c2f182271f2e0ecc4ec810502223c2c6098c87187219fc39c4f0b83d23c2c1ab867f1e8a1dcc6574f0b876233e46d280271f7127660f482271f2e023c448821304461684107819908d62fb44ec8c8697db07a411383570cfe27c451a8a1906fa1b5c15d8a3093b33a3467c49d5804e3cfa1aac09f099a046c047808b00920f8c1aa8bd50b421f1e21f8f751d291ede4ea89bb0dae27621aac09f0f6e046c0458017010a072c1aa80490096023c7a8830907921f1c6b38d5d18ea12fc6b547c786120f246b3809f099a02140e5821306120f241d98bed0d0a156c3e687ed0ebe08e404f84cd044e0d443e34bed844e2fac5f683670f8f051405f828504491ede04f82270f6e083c3e381cf10e11f1e266811b011e088c5e8819906aa2f5422181028f6f046c04782131ea20c241e487b719f632240f38e8c8f6f027c1aa811b0116005c04782131ea20c241e483b3076207a4785868518ea156c3e787dd0f6e117c1f983b303d21a142ad87cd0fda1f1c1c984e91e5a305c20f81a10a713cb61d98f2e9e1733c47468c7e9c6313341f143558236023c26684371f560f8c2548f4317aa0d341aa4e23839607847548dd48def19fc3428e388d7b1af411185ac868f194437b42d784ca0d1c16b4e21807e373601380790e5a1fb43918f7098eb0ecc1d886851ec9303e453889d0dae228a5eac08f0b4212a25e8c4cb1e1122467cf808e8fa3099416b4775800a071239cc7d10ab50d5637d8eca813f0c2404f8fd484d7046c3b1409f86120f1c1e08227013e0d54135811b0222364c7cb80eb1c410d5604f8309078e0f0411383b3076209ac082811b022238a46c98f97039e38843428f3884d7027c18483c9078e0f041d98f691ea2022c047801704263e141aa81cf04d6103439c8c75131630d2135c3b31c5238841358d928e730c241e0809f07920d5439c8890881b1dd471186810819224618483c1039e027c04580171f0a023c1098f69076608e43af87ed0f9a22443ba855a9123073c7e88777858e36523bac67f0d0a1d8c7134739813e022c00b8f85011e088c18483c1039e0d5c39c840c8ec7022c0248759899e3dea39cceb90426) (ReplayFast.packedGroup 6 0x1c743c650e1a1521f0286fc34f0d91437633c8474a1b714ec33c8578a1b311dc23e842d0cf21da43e5855a922700cc48950d7886e129a86ac3bd0aed434e1de84769f3f131c7cf50d187fe3e7a061c7530e5a14fc0ef879100f601e406180050391433e7408458a05315f42bb86692051433601c90c8a1973ba40bc50c98236022a833c45b085e419a863c6170aa142f639690bd0f3e0f42862c4752187152c2a483fb21830fe430e50bd807e1cac39787851e0242f285fc027192942f602b841b073542d60ec90bc82b7056c85a50bd8b9614fc278855921461d3e3a787d2a177172c85a50b99c8a14f43c950b78f3a0f3a85ac02905961f043d3c7290f4d42ce35d84aaa163075c68b50a5878242943e150af8d2a11d2827c4ff209d42b627f8e6282b71c8c39087490f0a056c28f839ca1571ccc395874d0f0a0e74293851f02b5428e0a5815aa05b0f04013909d205a428a854c7890f41429e3a18076a14700fc39187872145429601f80770e561cbc3c28f0121470e74293826aa14314fc2ac87250f81427e3d283d29c9f15647278078a13b009c84dc7c121331d0c03c509788621e4284ac11b0fd109463f4821f1e320dd40d48250a127136c1d25091898e11e2847c5470b5942260cf90889f9f3f3c065508d875e3a82845c21920ed422601484f1059639840ad50778a7e1e6c3a0875b20ed405e1e49016824b0494045508789b6187283bd077018d4216220843f20d1420e29f81d32103156478a876aa0ff137c0c581528f271e243c9507d8a7e1e4283dc53f03a6071283cc53f03891f5602383a50faa0e8a83bc00f038941d607c80828ce70a6411243498ce60d24361507383fe0212838c7a90f1541be1f383fca0db26542a8506b888e111483450598246110c045808f077e007410e905901c541a627a84fb0c39419e74083baa0cb100c5415063831a138c0a950618162103a82fc3cb0ed13a560458e9501191fde02087f69d2b0d2c74a4e5b805e010472d505d87de3dd282dc2130119416633a8f86a0af10dc23a50558a820712829c04900960a7a828c037088e11147a183929c8b0f24722504f83f205e2826c01f02f9412e028829ea093151c736504789fe3f42165c19f1cd10b2616482cb0469411610280330101410e0f18078a08318bc13c503f880640ba81ec40320771424540503982363d42810c40308b6408481750378f9a3c647a8503589aa11e2819c509144940c628283a6a05f0f242848398a05b1cb403c502b8a9640a62a4861c9e3b194478e50278af20efc33c842d08bd409631c827ca04700c427f81f903560e4c0bc817b0c76007c03680bd04f140863c487b4a03f100c1cd501d83a215047a48f890f35406e0e88f48a0330c2430e854b077d405e2a08790a02b15dc2bd86950bf1404e30b840aa02316f432886f2a01f06d4425500d804205ea805c4ff0e713fde0f1819b1fee09aa804c2b504f1401e2a281c6a00b078c0cd90039e921dcc39e5001801639327ffc1110121159e27a84fb07060c2423d8567077d3ff6222861c9ff71a6c7fcc309077d19b61a2866c9fa3151c0fc8fd09fef1dcc7a44fa780623e9a7fac5910fae1f643a987891cce3fce005839c9fe31f8c0364fef8d2a15d27f6c3ab09fe3c5a7f5c02b029601f472c8e669fd318ec13c4fe783fe3a727f2c72b00f93f8e01b84ff07253f8638b87150cce1b227efc3490ce61b227eec5c11d193f6e26d85169fb3022c024829e9faf19e422f4fd587ce102a7e8c5e10aed3f3e08683ba9f9b18ec7864e53817a394a22dc42f08b53f2e7c480768fa30d143e84fc789221efc3c54fc389f615ec31983929f7f18cc3524fb98f0a1c827d5c3eb01313e9e1d5804700dd3e8e73b81c49f3f1aec25242d78cee0b5a7cec67d0ba2157a7ccc14b03893e4e338861c88b712c422d47198e321c8402c4f8389d20e3a7c0c6370a053dfe02380229ef702640114f718cfa17442ad4f67838a1d6c3cd4f658c263dd27b0c14d00453d7e1bd85e504ad3d561dc845c9e8713e4280861c8d27110c3494f418d761c4a79fc031008e0eac0384e879ca210c406380110ed13916284839c9c030e74484c5910fff1f7c3c647f7805e06ac03647f1804e01da3f6c21f01191fae0f58f488fd3087c04747e7809a02423f2c67306923e1a3f1c1a7035e0a7a3eec04d01151f560208e868f870f0470047c187820f4a3dec1eb1e891ebe0e68ed08d6b1094484450d8c861432320c6410d690e661bf8398873b0dfc1ce47838a4239121cdc37f073519b6132866c881b10343bcc3c11f451dc63c1877085031fa4140475b8ef21d6a3a7c7790e9d1d063bc87408f231fb43c840158fda00523a4c7ed0e9110d63e184348f5b1fc43f147458fee1d123d5c7c10ffd1ea63ee87ac8f331f9c3d547898fce1e221f2c7eb07c91da63f587688e331fac38c47978fd61f523cac7eb0f7917f63f285fc886b1ebc21a43e58f520f921ddc79707751e4e3ca83ba8f231e4c1dd476b8f320eea3b4c79107750a063b582808e371da414040158e36005238cc71900291c263848ea29e230fbc7884ecb8c923b2a3bfc64b0efd3b663258ed89d33191c74c4e918c8e3a42487c647121d3a4e3258e928377192c0dd46c18c921b0216dc26505b50b6613282d88d93192436446c38c921b0a32cc6470cb1))) (q (q (ReplayFast.packedGroup 6 0x448a484c3c91212448a8e6ca710dbe2b128e5c5910fc31d6c3f051c987b6234a8e3c4db0a293ee67dc805aa38b1e9c02c51c387a61e9c39e4e8b8f821e9c1354e69802e02123a3c02d01091cfe01f8e691f7239121dbce8b00f50c1e3408306876b0dbc3a34011876a00441db91bf058e1cfc73b81c8a38303f40fd8080a37f0b1c07580ca81f303e47c5410f812e043c06e51bd81fa0202063c0e9018d46ee741807aa2ff15048bf51b989fa13dc30e47db8116023408282130fb516563d2879d0fbe1e54249848f020a0ffc04883a7042614142ca51b7825a1f728a1c4b3228546d61b9836f0bf10e460188390a3671a1429e8f26a3630acc05f51af8bb20f628d6c3c507a50eee29f81dd058e0eec3b5810d1cee032c0079116a357081c0434fc7807e100c7e3839a9f8b394474280c91f8a070a8d4c1d30ba614fc8d3c3d50e4a15628d2c3a90715460e1de856308f5448e01f839c872f460c6aa8397234a448c21b8d63078e0ea46a55123a30635541cb84d307c646941d491831aaa0e5c2698d4b078e358c08d9122a34b0e5c8c18fa11aa9468e0cd8058a3431f7404680b10816185c888519f87520f828cec1eb00f1465e27a84fb061211d2764c3b303e215621eec1d100f10e5e1ee8d4b078e358c1cb903918590e5e1ee8d4b078e358c8c18d551c620f746a583c71ac6460c6aa84cd230635541ee80531a960f1c6b18d5d16da2dbc8cb85ef1a620684764811b0116023c024804b0efe0d9c0a280bf0f920b0442a8859072e107c4278ef510993b260298d4b078e358c5b68b6f10a206ec467839711863b2408d919b81160514024804b06cd465e6b584bf0ca2234c3298e9b1d2218b4428915f033e348a1eec3dd009a460c6aa91970fba0ea41d183e7233302c42055197a306355402683a907160e94749808ca32704443ee449787520e321eec49723260f741c69183075235521eed1831aaa13341ee519588ba3f2e7e587ba87bb359c01a83dd006e348a1eecca1230635541d481f1230635541d983dca327125c6b391831aaa0ecc1d491930746101c1fe8637071e3a8401b8ca11a4607c48ca83dd87ba16cc87e5195a30613346aa5193a30635541d4801700a20e3c31b83fd0c2e101c28b83a0892f460c6aa83a907c2460c6aa83a92016348c2f68d31033a07342f48d6b1aba2db45b784bf092e464c2b08f17036a259a8c9c3bf087e42141c5857b133718cc1fe4497a30635541d4900b1a4617b4698819d0aca15bc78b838f036a005c1d183bf092e266a8c8d05b046d463e0e58e9ca31b1a5c2be518b86d206a412c50af886e131c85751898bb23a328c1c3c11a960f341e19183230f046c3ee518582461f728c1cd51078a358a825c04f2095460609180e2a2ff1ac42c7517d8baa0f621ebc4c307ad45ee01a8392a2f300f438f5177942e108c50151758b660f528b9c04d074545c600b904ca2df0f142e383d2a2db20bc20f882aa2d700840be5169a09a01b28b3c0310725017e02f872e8c7f07b403e449d81fe021a156c46d0c661a82140c49d069e1b1a04ec63f055a0274140516580d60eba8b1c40b0d6945867a1915f806e0e4a85fc2f905fe0bb451e4927924e457449282df125136966d290bf1815457649382e305d2277a89dd13b134614944cf49e9878612dc1e849e584c627a48ae89e305e224924eec40b074d249e49389dd05ea27928aec9e905d60ba449649e984ca098c4f489dd0606249a8a8c26504c6454289cd139198d456e080832aa2b345644f889e305be27a28acd15913ca0bac4ef515985ca0bdc4ee40a78342067c5c240a3814e028c01151578b3e0e928aac8530a62236a8a9c1010d3211f28a8c10106e61a64194514f8bba43ba8a6c0ad0045452e0be860304f1452628783a6a28f192c32485b09b5718ec13d486983e607c46d5435f86be37740f68db486bf079c0f18dbc845321ac434841910e5060e114818306bd451625b914387860f5a8a0c1a1033a313289fc5dd0ae925262948948a27b3bc43f7513b8a62149c548509f877a2aae32586490b512aa6073807a9543013c1d2490b8472027c78f909e8d6b242c35a8aa10836105c5554aa19552108455846b588461ad420e8aa0933b267489d8a8b0a5e2a5289dc52d0a622a324cec9a1134614ac4ce51398806333289bc5d90f8144d629e83c50ed144ce2e983d4a26304141ff8494a25f1e7c1e9512d885e0f0c3c8512b86960892894c4bd07a1449e0378071030a3992892c02d20e5448e04784a91ede1bec23a5121857a06da793cf2700f9447e07a86aa8fab00c41d587d4a23b0444045511b82223d4288cc74307a9445e29f81c8a22b00fc1cd51138d8e1b0414286010ca944462cf910f8322145a886c44301bd442e0118f2903160a7a335c6690cd60efa884c017003e05fa883c223220b046404751038432071a880cebf1d6a0e4287fc7150e2618a448750fd805613c472750fb89a60f8a87cc04d0119197632e86408df71bec1a685a11d9543de19a835aa1eb0ccc1ad50f3a1e6268c4cf8521133943ce879852f0a522a22879ca910a462a32878c5d30f8143be2a38578a1db199c3624f6b885e3daa875c437077d42b601b90aca1d300ac0f880788b5717842d550e7878a16fc1e950b986fe42e2872c5090a69438e01f90e19c8a16fc87045358a6a) (ReplayFast.packedGroup 6 0xa7a98cc1df00f14c5e1e18e3ca62b01341d29313a1f206448954f85a6123e12988c2c722054c3e08d8bcf179a3c62986c2c70d02225a985c11b01213cae795855ea613005c88e50b79eea12b255ac4bd156a16e41e290b6a60f4514982d0a90e054c0e39283ce9beb37842848df4a603193432484aaa5ff08642a0814b1ecd4bf63cf9228a5f71e443eb4f5982363d6297cc68501d6117288fc111223d4bde3d09144a5eb18e413c52f39f9a09e431a847ca5e343e43ee81191e32442c0c881ad9e220e9a05ec02f017a06b2977c43107754bb619f8224a5d714f490b52e98a7a0f243b452e78a7a0f243c852e586861b1a971c43120f917f682f8d2c886b10d42fe52e184264b127e2c0eb1f894b7e33a82d8a5bb144c1d352db829e139a96cc53f03a6156a96bc19702f94b5625e83d8a12310dc84852d38b4e0e9a18ec31d02f92ad62189134922f245c56c841d156919ce14a86729ec310cc7b052d184c6099c0be427782ce0ac418e8276a59f142495852cd8a821642915c5bf24554b2e1e992c99e8e08da963c00b0e0549f693e879ca58b14fc0ec8f98a58710c407583baa5830d1411252b18a824ac295fc34d067e1c4295ec1e91e591bde09186f701c54aee78880229cbf074c72f52b9842643e295bc53f21461d3c2ae52b5a26a1e72959c43d01bd44ae3ee912b21f14ac610c8590a55f01040178f28a55b0874047834104a9403600c900ca557098c133817ea553236446d92a78a4a2372952ce8300f904960248124a54710c4074845ca54331bc25d8c68a53f0dbc196529d877a15e274ac04b1d294a6e02687dd022e3a5294cc64b0c9a4a5e02683a6a52b044406f5293a526039c0768d9ca52736140748e02a30715f48c1857aa523039c60d4dbf83ae076c6df528f843a0464048528d886210bc61c528b878a0f0c71b5289878a0f04636528787820f0c63440af843e498488385470bc216b405782550c2a0dec3625099a1320f4a942c64b074d4a0e0fe91f8a0ab052c82a52818aea0ef423a527f878a16fc1e7527d878649ee2198768a4f305e488482470119417e217854120bd49de01f8e44a4af06a492b5275886210bc6c95273878a0e5a938c123011549be07a811124db1bdc35541ad835a01b27fec4471ff949ae1de857aa4d31e7c8a152678c6a09e2932d11900ed498e03c83c50e69498608d808ea4bf1424484525784e605e27eccf191fb102be10f854724ae1fb42d6825304aa023c057834f056e392292ec03920b5496e19380cf0659496634b90eca40b094c12a82b7036d3c1634f81011e0938fe1e58e3e95bf14242de86b115bd0da61b48258a36713640a1517fa4421e723b2c6d10ec90a9e0f991b283070a9c0c14f6f8fba3dba344ceeb0d11031e07480c685571b941554fc7878e3f1a8aec3cb22fd42fe85f915ca14b009c85250fd83e243f27f5c1d11fd546fe21891be86430c84902411d899e0472008c01300212aa60f98aa890d307ac4344bd58bde2f5292bc21f0b550f961c083e4a4ab18b432c515389aa454a349c1150d25494e18a8ee2a4a300d41c64dab856636aa927c0a91de93c463268f10a49b15040e448ef91da229c37288eea49710f41df5249899a39ca923c43d01ea11e2922c42f0921490e33a855089273bcc24952138f0e391274fce9f0b512a8e017921289b7136c5515241886e132423b523f8b960f4a91ec3ab1e2d09861d68f1684bb098412e802b02b148ee21d9068a47310f407d847aa46f03cc167811301b548d608a844301e60372919c207010948c626283e2a45f17b41f0522d9ea244ac7c7522b8a1223828bcc20b1d391d2e3a5875486b745e43bd835aa4530f0c25983d0a44f08142bd50b5805242d240bc817083a230a912c62d0ca53ec61fc84611f61488e1e285b907a51dce01382d50ee64672910c37f085e0f1c3b450b5833e42d290fc03f0e05487601f872b0f0a1c0a8bac3c3096e45d216bc03107560e3206cc0d905ad486e1f38408a43301047a88031075a0f7c098806ea42f10bc82f52158b961f0280fc0410fd93f3e0f1807c86230c443364f61858e15047e7478180a23d82381c3c7203d1a26363876706860caa343c6610d11189668180e9192509c6312827085570aac31082e50cc20d6c3c086868caf1c0c15d8656a42706ac0bd52118c52194a907c6611df548361a686c6a4170ca477bc34505b51df607490768ecb0cd43b2877d06b5071e7428e51038e070c1dc800f0195031e21880c71dee01ea904c69908f1481e158863902da09ea901c62f2405481623989951cb9480e15a8658a403179c87d4ee38c763b8a8ffc02b23fb075c3b751fb8e4a156a02acf0100a947e634f85789df3040477c51f783be01f28fac65111a547ce3168e96823b1afc08e84a88deb0d5c34086f4a37b00b48de51f1846e0a9c11c51ef83ce03b403d51ed897a0f528f5c14b1ccd410e0159042a3cb10dc8f25179807645e28f4c04d0045479e74b8146a3cb131425451e39f5e43aa8f0c033040202127e2c431058e46fc0078fc4a3bf012c112430786ae0c1a881c5412205471601f91c50f813da608d8f68a3bb0acc13b4595809a1e942ca87df0772163a8edcbb908b9476610f90f8a3af18bc78651d5802e02028e9c7cd04a13f2600b8fc8a3a3007c75b83a4859700a416551cf8792)) (q (ReplayFast.packedGroup 6 0x184c86353699faa11ea270c4e10a2d48fe3cf923ea693009c9a951ed9e2a1e948f6533d804e498a979c00100f94bc60dd91c71d6e05ea934c1f124c54936358923ba6fa1e3291cc4e9211948be8969268a39f07ec74e51a7813630728bac2b325e545760918090a24b0ebc39c50dd9e7200dc1c984e909f2155c18490dca1730e5485650a38d2a4a02811c4392475407e85e80788b0f161c82a4ff38cf248e2263c309098e11d438983f90d7218727f8c2bf036d3ee62df802b1d87075c84c4e5b8fbe45725fec3c90806487c358878b0f7e123a5fac1d517e91cfe014873e97eb0b1c9264b8b807e2dbe1e490b88e7f067c39f4b6786fe10bc537c793243d249633e93488a6b14242da819f09e214d48e748f183f603dc04347f7807e067c7dc8e448fc723c48ee89248c7f18d413e409ba03e026c5b7863e8fb319442018ab0813718fc94c8b57207218fc3f187d901364e7c5fa409b813606ac31f860d0c1217fc14b8fe303f213fc81183fd201a0dbc34f911f05b6456a3f1c09b207218fc3ec8913171601043ec85b9079a14f42a983c906fe026c0d587f7207218fc3248647203e14240ef8789042602449c38131025e17c438886791d9a1f2c3c2879725d240bc2c7848916cd1f6604d90390c7e4a6472d83ad14dd1e2629e83c90b221f5c3ec87530f123fcc83c463f81361fdc05d92f1008202f494781ab005e396c80f933d1d86086c0a691c70a2a3cc48a540f9a0564d8a04dd01f01362dbc04d92990fc603e481c8a6f0c7e2cac5c5d39f166d18fe04d929900821f8c81c8a6f0c7e2ef42df91450f3e1d4c5c580310c1a182c14d829d02a6008c0eb8bfd20a932ae38e853697fb084c0488bcf82220262537c64b0c9a2ed41228bce81f300c4020809b0c1a182c2ff829b053a4494281815322f6008c1fe80f9013118fe31f83c50a1216fc7c787c104264e8a31fc63f0fc7026c30585ff075a098491785028c7f2d7c04dc0410c7e1f8c04d901f0faa352a3f1d2190fc524660ec89188fc700c402083950136407c81c840d2236358c6aa8d11080610cc04584b700824a3c082811709223fc43f187bf272e1e8c8ba495d89d2428a48cc53f09e2172c8d3409b81361cde020863f80623ca21acc0e7034f00ac31f409b80824a3c04d802d034e4e6403641a780824a3c0d387e28137486404d42458a12100c462409b81364e949d4939d0b7e010481c87d51a8e45142a0814b03ae1e7c3a9905b038902e62f59368813740e404d8d1b273e347a04dc031223640e404d93a11955026e020911b20724ebc04685bf0a120e54020928f203e014c113821b1ca6146c7f8806d0136045c11f8245048e25745fe8a6f123207b419982a906b21cdc05c53af87920dfc6a893af1a1132ae1e4837f195633949d7c54108661e4c81f4581873216048a253ad8f961562809ceb702a6404c1d353ab89ba15443008502a7531f5464b53a78ca22b229d2c7d51a314e8e3d287df2599206620e8818a74332749cfc5bf25ef4bdc81f539d8faa350a8e5c5412396415297bc78925ed4e6e278896aa733394c10d8f8e815302a4207524d829649329cbc041251e394c10d938686d307f41b453958e4a4cda0d7c1d92145069e0d381af00824a3c1489393853a3f629c8cb6b16d20a7a9c7cb1d16360a7a9c6c9b1156e14c455c538b805e4d829c4c1d519a540ce28486510b7a2b6a5fec5bf206528761e283c319ed25ae50e896b0a5228825fdcbfb17fa0a7a9a6c5d5269943fe08890fe93bb186c30789dca67b01a499e5387808202440978256a70b0dec26a81469dbf3b7c07380ed1a154e0e2018398a7031ac446b537f8a961b0a1b8c1fd06e14df63ef858e94fb29f4483842315294dee07180dd01e63e1a1b8c5eb06e14cce34f9332a6f3396482a53778d324cca3b4c1df0ed13b563048ed4925b0bdc4964dbd83be36f289dd13b152a2a3c29489a0a5234a446104dbd83b636f29bacf31034706a40d1829ea6e70f041e8418fa216063c14f50b183b642c29b8c1db1a6d4dbe1d883b31fa54db63408f6aa6d7100c25c86b115654da634a84d50e2542f61e090bca31b07f48c65367877a11ea6dec1d71b794d960eb8dd28ed3075c6e3444d889a1da29b1c69f0af5460e62480e9186110d634f91828803100421a437186e209629b0c26304ce05da9afc19f21454c6e131931aa6bb1cb498c535b8d5a303c36c86df11a51d2e3a590a2a6b3044407150ff81e604f27f0c551077d243e7f090ff121e1804364535788920efa92fc5b524bd4d560cb91c2a6a7077c931525783ea495a9a8c7df269f1e949114f3186de3cc29a6c4bb079d4d2e30986a08c6318c435053498a7a16dc2ab534789a611e29a2c6490b5d4d0e1ed85f0a56b4ad4911534184c60994192533f81da357a38ac6470c921c5299ecf291ca54cee0ef8f48814b02940a35339858a036a052c0a502854cde29e85b90ab10a9e07682a69fcb0b1c07381c71fc94cd614380bea66710f407d8478a0af131482b52638b72498a978c041017a00bc81c9299255e4bc202fc19b00be410a998c2c7038d4cbe02080bd206d4ace07a92b2a65b0dcc0798140a52b03d421e9294a65719f47935329878e49ea993c14f00454c96139829e928b14bc4a253238322146a990c27305854c7e080847ca63b078c6e3531b855e) (ReplayFast.packedGroup 6 0x4bf2a01c7410fa54bf62e09414835f06bc3a78e5ea27b42142b483be93c7158c1df4305899a046c092808f07c60c0c1828f7493bf16b42d481910a31129e39692fc860b184c21f940309510c0e25384ab0882500a17ec2fd06060c1417f8a4686070bf44f8830313bd0bf617c82fd05ea278a51ed13d1df50d862d38e9286bb098c158829e84ff0d8413f835c86031b7456942ef86020bbc51e542b8db21b744e74ed188fe3c6a767ced11d9d290e17082fb05e6290aa0dcd3d1b7a076465b53fd89ea406238cc37f007e1c62655ccab0f1939ae0148e6a988706840ce8c429bbb076c6ee4a798d5a29e2994c6d927f92d1e01b8b46a5370dfc994518b83ea462a197d29925350aae19782aaa02f0dfc80b51eb839a47aa9d9c4f72835407e07e901ea31b00dc9d947d58e6e1f5282ec5eb231902b6056905c97a706c45e9490b879a242a3edc3cb0fb50b2612f82c88b2b0f2c2ca47938a821e4c93b4e5ba4ee142472d878ca85319bc1df40558336009c8218e4d0e5e002c02a47f780521fdaa13c72d0f3e46baa12c3c7007e4c1625b9304a84712e42198bfca8431f348838fd88997132c69d541f86fe4ba26eec1df03a237727d9c3d507e63ecaa0ec14b033a4f428d1c0292345506e0a7850f27c940d62f58695253a40d2a0cc027213147160cd91c4a82f185c28153d18b824f42a0ac50904322422a09c5a91d3e2fb2730c05b1cc24d7aa08c6170c060ff2a07c3a91f41503633e86851a814c760f5931ca817107448341a781da069aa04c0e91a0d1ffe3ff94078b6a142429e83c90b21501632889fc863b0c740bd54038b420d34361486980320074038435f90d20d7aa00c1e303d6374a758d04d04492ba619f834b02892b9e5738ae91d614ffe53c88ee95d32b9c5744a7994f23ac457393fe94f31b5436e86cf14f12ba63748ae895cf1bb436c8ae6a7ff1b543668a7495cf1b9457353fd8d9a1b5c53553fb8522186c20551a1a2e601341d291a107c14fe61b58146a7ef168c0c884e09f0348f41d5804721263e02982d30507a140d634a90349ebf087c7af53f5a1860efa26dc047074a136c03853f3802e01447ed838ea57b1d043cd514f8a7a16ec95e4123824612a27a0c4cf1e81421e21f8441077a1aec2ee914f0aee16a43489086a2af455c1f04f81a47a3e0416b53f18fba0f7c24d9172a5a7127c96953ef8bbe0f8a9f6c0e90fe14fae1e29128a5ff009c03e44e3808202420c6c18d09c614627aacf550ab942fe0e692fe926f18b48374927924e42fc49b892f05c224c249bc2f305ce24da53dd3eb14f629a436e8ad094f71b6c3788a7aa7d71bb437586d514d94fa636688a4a7cf4d6c46b53e58a92139a99ac29926694f8e05580cd1f554f862e78d40a09b02341a5808a80e700bc8268072a7bf13fc01b817a9fa71a548a7407781d201da421c3ef015a02623adc62d0ca908ae42b88490456210a3a0c7410eb63f4a9eec5090f11030e3969319000e030a9edc5cb005607c487e83b321314f6602683a4a7af45bc2e3879f21321d4c9eac0051ccd4f4e221826504d246029e0c69f263d46ae07e91aaa3d3099c13491e8a77b151c875501f84ca098c0fd901ea1ab223443e82eb11a942ae0788f8a96cb42ac84d4b47851e0a0c9d990d503f206e22c3c5250a6221520d8c58716ca4ed45a3826704d2008c01c8737051e0a0c9de93d303624ecc0e593c0a7a74ef45a3826704d2008c01c873721aa4f3c9e0d00315e54ef65a3826704d2008c0268737032e43549e793bd205a2bca9ded3c117354356133826309fe05f25a3cb4716324ef45a54b478e6e2c64141828f02aa06c47c29233169a2bcc0cd8265108e2d441638b4697130ff48bd458796ca4ed413382690046013401c809b0c320a3c1418b8902aa161c057851d27a600ac0eb886f00f21cbc3968f010f3e06dc86a87c10a4e21029e9cfe71631161e7f385871631435673c8b028b0f072c5c4826704d2008c026803916aa00ac03c872b0f0a1ccc73b809b07820e7484d85050b5642f42c38b1097133f9c13382690046013404d90d5039607e458f8af9205a2e2286ac26704d2008c026809b276602bc57c8b8921c62e4a80fc36f06492d965b2803115e52dc61328269022203cc06d4b65806e00d458c8b691696075c80f80351632009401b8b4b03ae01e4396879f0e6639dc0a58b4d0336399c7268b6d09d2151c1df8b650b66176c86a857516e21a5c1044b65806e2d2c0cd80351632005c7478213261645145b253d19cce08643aec75d046d4f3e0e881d71705407e00b90c90fda0a444ee802500f21cb43cf877907a2407c25b8bbaa03f009480f53cd841a21029e5c21917d5019e364870c80c3019c03080229e8f3d1c1ec53c98bb23cd29e3c4ff04114f160cd81cd108147162e991c4a78717640d091c490f721ec44382eb11494f06581819b17114efe17b82e514814ef601a820527654eee01a8f28a773009c2e59098a76f0fcc274917aa76b0a3c146828305224e429d9c26704c613fc0bf53b18f3a44a29d7c41b07a14e2e0d5938aa753140c1c945ab843e151c2d54f7f84ce09a47bf46f788861bda49fc93f05d624da9d2c7a51ea54e8602693a0a747067c02e53a1a2e6474495d5135801a44d29cec4f90aa14e661d7838ca72f077c03d535da6ba1e7a9c3c40b26fb)))) (q (q (q (ReplayFast.packedGroup 6 0x2c3a1f7c0fd1d590d960d0819d15f10c5e2b78e9c862b0ea498a42cd960e179c57e417584ca09a4216843123022dda0b2cb9b213a2bf2062c88505be225a060c4c31a65005600a80c5222d020624f8bec80d3234c46a86cd11ad018e8d8813b00d20b3418a830b062e0acc097836306e63b4c9038175010203040318364818311f40ba9207070601c2040c06905663b4c0ba92070c720b3413180810c460e0c022807081030b34034808102760dcc1598ed302ca05d49038363025e0c54185831708a20d94060882886cb098c0388869008a387c06d858706c90306031882b106622fc45c88890182008c20c883507de22da415c82b11a6008c4468837082a030446183ef106920ae209841f1192008c42183ef87de443472147f3a6ce47e222ac4550fdf07440eb8db088af373c0eb8ce880d346c4166831300d236ac31d845704c60694311c3631ca6155630683fc834b00bc0d2433983a63b3a034c13b01020b3418987ef059a0c5418b8451010201a41668317115622cc19c85551076237219cc4570672356a040c62f059a0acc0404069859a0acc034862f01030dcc32a406980d20b34189813b0fdd01a68d887f3027620ac22b8339059a0c4c18a80690102188c6f981df199520ee20f88ba90570b3418a831708a11fce15980bf059a0d8c097813b10560c4c18a830b062e01ac03487f3201a2a8c06d858706ca4c6a3f9c2cd062646f409d845706720c5418b87ef08a21fca371c6e30da228ca3f9d4010fe520ae1b982cc8fe733bc0f28cbc8fdf21ac439841f10cd1dc619f910a837b26340de897a8d0f10f421c8098890b0fb49b444578276115a241c1d11d9d115e8d882cd062a0c5c23e8dab062600bc22b81a5834a2a8a22bc2cd062a0c5c18582630b0e04bc1b18e5306e64acc1b2d30108ad0ce61b28587059a0c5c189926b062a0c2c09d812f06c60dcc06f83392636115e323864d09062dfc5fc848508ad198614d8e948c470dbc16644539812067c65a445188a61142310c5470af5187e6af80e919451216242861f018220ac37188308c3f225c371888c890b20dc371883c88af20bc44a80c11075115666581cd19790d96097943a867349ac25442cd85663b7c16691dd034a02fa166cee90566410422a82cd286e225409d9437083e2232166c45505660d9476f8293027645b41be86cb025e121422b862305e2198434387ef1de209e431c82cd0672107c4ab852f12b50ce6097883a859b0ce416644858276235424284559f9a230409a813b1f9a11f445c916d05660d9476f829306fa1b2c09794371f9a1154310895914b20ce406082f10cc23bec3b887f304f2187c3434621a2da115415983651dbe0a4c1be86cb025e04ec14d94371f9a098c31089550a5e261c1788d25033a06846dd8c611c3e00bc13c86050c72391c48649879f9a0acc97a8a568d0f0bc4343495592aa261c19c80c105e2198451e8686a2db475c09a813b1f9a20a6415917510513c3669281d31a79288e4ba852f14453b7e7868fcd1dbe04ec09a88291db645b28bac41f105d3b7e1318edf052e0d9a8aacd3d039e333a7f2c51921e52a2e21e84748f071e0c5454f0d82763c32723c0e522ea47748868e47151a02040b080229e1b039476f83410b0e50dc7e682b304f23ba48ba860508a63c348868e4309063562786c0e522ea4774a1a8a8c88a70394a1f8452929734dc0758d08919730dc60880e718c120fe69280ed01d6329241ac6511b3d121620f88ea8907252c242883f090620d21aac3551a75121e6a08d3b097634da242c485090e232a76fc2b328824c6a724c1db1fc9391e1598e46992b014496e4c8f8bde0f8a551c14d02f52a3676f8c8f1929252e46b88c3091a20da4a4cd3d27c234da48fc6470c921c321b2d20306c9149e2938949123e149449049498a622522293c923129a149c4a5436585664bd41b245878c920d0c98d4365856602fc15982790bfe161c12691dd154605341b2931a8b0f161c8ee8e4904a62a340b991551e19161e7868e4904924aa42c385310a5223822c3c58710ad4aa619f864b03224c6a786ca8d1e1a18e446e4e49a3ba05b41278a8d0566098c1b28e49255151062ff82788f071e0c548852b151d323e76f8c8f01d6326a99fc6cd1379391e13c860501312b6699f8ca2951b13a48ee8fcd22bd2a2e5468a890a4a2a2a4e0c9690a5e285a4dfc9bf1c8e2b644e08ad6a87f115c22a88b8a87b0cf47c3543b8096022aa1cc04b04360242a1bc2b3067a09e43008f8688a3114c41584511051114e41888c108a62352a1ac03301054c567b79314a72b16f43288ae4a463168411251e58a9e0efa8abc02b0edd3dae33e8f6aa0af4e549114f6f809a455c87c46fb8ca22b6a262c4c5086e046c918926123ca3dbc37d90568dfb151c3e6821f0b563b6404785ad0dfa15d2a19c6531d2218a42ba54318ea641f410c801320f550be33786c0a85b100c25c842686971afc1a584a8a82b1f74a0a808aa6bf4d7c6d881a118914d7e0ce819f18ad4d5e2188b8a9d77180475d44df89be054a525ca4b05be29aa7aac6170c2211225b3c7b31dfa3d5256ac02926bd271e1e38b669387054c30b861109ca4d5a4e0c527138526fe4df8ad5138214844e34ad58a5e14a456a49bf8a62149429589be873f3c44011839f282b02cc20752fd8a82) (ReplayFast.packedGroup 6 0x186430381f7006a140c731424f82ca20ac41a80c71d3a026c368824f15da2ca493b85350f0e2c7c77e86e309d24cda127c1650c1e031c04d86d1049e395441dd33d1605093e12780c701360eba41ac291009a461c4ee482b818e093c0b2860f0c0e0a0c3b98bb323d243e49ec8037048e0e1c5c6865927351dce063809b160e1b4429e85b324ee14d43c38b8d1dfa3f04371424f9d3a059430786d10aa6031c04d85b30c321854303877309d2140c01b883726c2065c1278551077e10b441588338a7a2c0c1bf92e9275920ae4158b2921ca49da415c53d04ca098c013855917161f4c7c491f701ca249c9a08bae90532c545e2879386fe0f243c947738506181c06385ef0caa0594307809b051e098c93c81b710521dcc9cd8b94905328844b88523144d1dce063809b051e0a0c1319279036e0a3430a81650bde1b0c51180c701360a3c141826324f206dc30385ef0caa059430786d70ee643cc1ed89c08ee70a0c303865512d51c1658385ed161d1b8e01b882904964aaa24fc503093d1b460b28b6c818f0594146828f10761c140b286e31066031c2f48c010506181c32a828d0c2a1b0c3078b4d051e2c440dc81a10ee60f6c328897113ae26e42b886d10f6d1dce41e90f28e0b1c1487c46e3851a05941478773051a0594147883b050620cc06385e90c0e19540b2860f169a0a3c0dc882b06ca20d43718638906b2d3441980c705060a3c0dc882b06ca17a43038655106a20f62b78966906b18641478fe48ee7005c112808c8dc70a0c1478833018e06e41ed86070bd21954146861502ca1b0c5a6856f0ada25a44b986e30ee520ae41a92d08ee72f1497e8b148e0b0a3c14681650449031e9da828d02ca0a3c1128f8f10aa2d342d9912b011a023c00b81050e0a20ac43480c716124f2c3f587331e2a3c7c72f84e910bd031e21880e9051a059414782251f1e2d34063883d1621031e5a681650fd61ccc0638e77001e399c3b98bc290d30a340b2828f044a3e3c5768b3f16522cc4433c3c906fe10c43c9482b82ca2d3442a828d051e08947c7912b011e1c14415485f84ce098c42f823725ae0832415c28f051a0a0c148811b02222df45c08af7271e2dec5ba83cb085e0dfc80e4705851a0594147822522563e3c30a86190aa221545a6828305220efc216843d0e0a2e0457b938f16ea20ac3f5470590aa0a340b2828f044a023c30a86190aa20efc4338437011a005c8958f8f169a16cc141826704c621a42f981b90e0a4544107817713ca0d945c38da509e206ba434c53f10d245442f9486984ca098c107892716022c9469d8baf0fd64a6c395486784ca098c080846b0256083c8ac8b5090ab059430c8615051e0a341128551011a0efc00b8f4f051a05941478225011e023400b808301a2185430d811b089120f6581837f0792422a41dc2251f1d20de1d493d8906b15bc9b0483396b605940d885530be920aea0f872a88a30994131897f05d62612100c26504c6260c132826305ca0bdc4be41658c32181c147828302ca1cdc10085530bc2177c2ee81b108a23aac0dc8b9f0caa0d945c6882b0a322ecc16587230e922b542748638905708040b283170402177c2a981b102ca1cdc2f08eab173e0d942ee82830c0e195414781b9009a02342cf863884031cdc303828f050608045e984510bce178c0dc865517fe2ea40d0865110b1080614186070402179432a873702ca186430a828f203e244c35181b70a0620ac2788833172a2e1c33f885a90570994131887f111e21b446f88dd049a0bac415889e90670994131852f09e2225444188eb05d62e1a100c283051e1cdc0dc81650c32181c4198835059a08041b2850310a5080630a860704ce0994131803302ee08047a78b011d5a2c2435480f10d0a3dcc57b483582ca1cdc4198283051e06e40d08841034220d41f7820a906b09944238263108a1854303803323c23d3c354885b05d62d42419c6150c0e09947568eaf01fa03c45d086a917322dcc3428f7290571b946a04623818648fa16ac4f1163d0b3627484f110522be20b2c5b3051e0a0c133826305aa05941e685e70bbe2ea4590853f21fa2e0c39b82cd0372009c03c8733006e3c547e0817c82cb1cdc16a862317a616cc415883315fa2c840b290b523d200dc5c148338b66186430a828f051a179410f90950fd243e436281110a3216c429d883316522cd458d837f24fa1f02419c83316062c2c57b837f24fa4852419c027205a2eec1e1909890570b543118bd30b660b345968b9f004e14fc2f2807921fa3ccc5ee8733171a19fc78a80371a6e15640fa84e92555188e2a985e103622e7a16ac2d50bbe161e2a981b116b50b562d982d50b0e1cdc30c86070c4613a4281803723d23ca401c882b165a4284594482b9b9a2c0c58387259cbe1c9490a462385060a3c11381b90c4620a601b92d08e4f4ae4746462385060a3c11381b90c4518e642c88550a42214a2c3c283044e0a3c39b81b90b0e00dc31145878e6e161c141828f044e06e4133826302fa188e1b293cc8b0f0a3c14182270e6e06e430385e30caa47a439b8af30c360a440d0885910960f6c1c18f7512210b5611385b3051e0a0c59c8bd30bc62ffc39b81b9161e06842c3803723d24b445df84e905aa1c9c38e8f3a8b0f089c5c8820d2789127e303861b171111460d88b070bbe)) (q (ReplayFast.packedGroup 6 0x27ec3a889a080a3014428983a48dfb142410c91ca8df7142410c87888dc71f8473346d18c660fa41fe46678782100c25b84908c8b1d748f5462f885e3e7433e84b5219e1f3a30dc4bd0edd186629f81dd1e591646237846908e63eda2c6c5470bc24a0a2c5c3fb1f61160e2f68e73043e43e437e4581898245f22b1c1d127aa0f722afd3270c39149676083a6893312643ee451d8bba3e6a129c08d0092094c95681a2899b4fc48d0449f869a199c8768ecb0d4a4ef4351445185761952202c2bb0e161d6a1ccc34317d90d963179008819f033c16942b58c5e0ad413d40b3816645320c3c18702b90b56a178eeb0af10b360e7910284cf100c1dc83b3096e099c3df848f0b06162c8a28269a1520e62133c40307661e2c3d1858084cb12e45fe42558a7a271a100c54107921e6a0dec5bd1cb505965a6809b02c9060e29f8505078a16e42c84165969a031c30c8615051e0a341418165043e1fb484a90f9002e14642d786c51e7a0dec7af8255036e05ac731417591c620644624165837a2d3441a82650aa606c40b28b0717662f645e4927702ea405c3c34165851e0a0c5a381b702ca20d430780c70c0e186c14883e30306492426b86591eea3ca401c820117862c446008bf71726096e3288403033e26ca100c2910c363dd41008bc50b7a096a100c6070506196406385091c8a4e343c382670402405a133c40317c909960b288350c1e06f4063860705060ebc1f18183095e135c26686591e5200e41328bb717d22fac5f785090b6a1bea132c28f051a0a0c148820104ca2c3c5df8bf317f62ff45ff42658522186c7ba8607050619640638265178630045fb86510b92100c55d42658b6a2dbc12d4201885a10c4217820116f9096e30a828d0d8a181c1418659018e2f1478e8bba84030994134935882eb05d42178bcc82cb20d430780c707c205945a38bd304022ecc5ec85090b6a2a3a100c0c704c5059630780c70c0e0a3c14181b702c906f65a681bd230e186c1488f751c7106f6579825b037a08040638bb3075e06c4131c5cb115d096e148804d0fda27720ded3fb0c0e0a0c32c81bd018e18641478395007e146412d8201075e2f3489d81b10b960f049aa425b8c320a3c1ca85190c0e0a0c32c80c7080608041d78a81150614945424201818e43ea0c1c3ad051e0a0c01b8387036e060a0dec1bd1632181c30d803516b63f9c48980830402096c23783fc84b7031c1f142018c32181c9d441bd8c32181c0d8855316323abc489849e8307031c30c8607051e0a0c1d486590a3226fa0b2c6592275031e06381cb030605940de918d279d06f610081bd04c6059406381cb051e0a0c0e98b2104b62e0a131c165018e072c147828317222ce412dc2670e8e06e20dec201037a05945908eab170506f61468165051e161c2ef82251f1e08042c385df04b62cfc10c8b1f0bd22d0c14186070caa0a3430a86c302ca031c0e5828f044a099413181b915da05e40d0856d037a25dc366897884b70a0c30385e90caa0a342ef8165018e072c14782250e8e06e47558b93172a0d9410c865112ed08061008165018e07340ea8b98840308048d58165018e0734590420182ca031c10081cd175105960b285ed03072da412d818284cf099c131803702ed096e8c780c68403076406341658b0e0594063825b04022f4a12dc16517a6031c12d81df163d096e06381d917a5080610081ef1695080680f8b5082cb05945e9891303072c640ef80c682cb031c0e5938b168d031e063809b0306096c5e98b4704b6060c0d880c717a617ac5ee82830c0e1954146861502ca1b0c30782011a6e07f404d87050da20a3c0db8b8d033e25b44ba89710b1a1b644b0824912c9096e0b2860f059a20dc12d42cd818e0a0c30385ef0caa0a3430a81650d8608040c185ed1a7a2ffc30781b101361c1436886190a120b34126824b03ea140c5c890f3033e0f6c4c989cd0db22722166c9f91452289c1ed86d71425080606381830362026c38286d10b660b5412d82010bda17bc5ff85090a82396c4848bf304264982100c201018e060c04d8b4717a5080616e80c7030606c404d87050da2059430c828f05060b5428e825b080a17b416681b71722067c284820112da272c1268450880b031c0c181b101361c1436885b3051e0a0c5e98b8d0bd606dc5ee819f1cb614245e6896d0486498216ac2dd0306031c30a860704ca098c87c82490486456449382cd17a617ac2b18f950d490b3630a86070bda17bc351425b830606c40638bb30bda2efa127c4c902363d720c1c0c7049e090c87c8b55018e093c1218183011a00e414186070bde1954125824d02ca183c368853d0aa6026c2d986190792142412d850321e60f6c722878d0fbe163c28482cd09e214d456b865116290b365ca86512399096e36885090792031c1278243030617bc87c853d0aa6026c0b285b30c321854371855109d20efc2168829106649dc3c3878d1dfa1f7c38e855f0b1e1b342994183818e093c12190f903061dcc5d941838aa605942f886cb018e093c12190f904960934307809b0da24984415883b05aa142430d82910822096c1328263059a297c4cf8a811472292452981f50c8a060c16f84051a750b362a986070c32140c16682d50a122a2241dc0c70136093c12190f9075d0b5641d8b28859b0b3499e82d49057) (ReplayFast.packedGroup 6 0x1ecc218837f0782425c29d8b2508621cec1e0837f20fa30ac9e183ef000646fc69e4b25a08a3f8c27f80e507e63f5c9134a35946a2c9468183ef2072349469692291b9a1e7c004873b237d2c9651a85d9226e1e9478f8b251a023a740ce81cb16f92c9670f91370f3a1e9478f85d9005a48cc7c5808501ca072c5bd8237033a4cc468b4a35946a34046818b25183528d67228d15183e00d416583ef0e42021469281cb1469391689b879d006a0fbc04281cb1c8a44dc3d08f010f3e1cec9e18e6b000646fc68b4e45946a308270fc3ef22f138061bf907c9b9b0f049824dbb807e39e4391874915a9056e01f80291cf2067c0a5815a9b6345fc9144da588621a147be4cc188820efa5b4c0eb16d12c661f38b18996b026c63f4c01a77a30525ffc5471fdd2ff669093bd1a3d2fee01491c4802b052c0ec853f0ea600543c841ff83fe02ba5fcc041224e3e3a5fbcaab1ce20efa5f9c1f91fc613fc1fc90c30af61a3458c444fa0fa3b34227897a8c370f0430d4b6580560f040a581d716ca01e25f7c4b70edd2fa62e78be897d720c431f882297d313049324be58cd611225ecc79f179b3bf483e8e5f25b210b427486790726162c7db4bc58af619ac58c4bc3869e2efe2518b0296e74ac43ef8b7297771d4c77e92d9018641f483c9117089e085c0774bb7a2de1e7c5d7c72d0ea6158a5d4c54113252e860e782190a823fd25cfc2090aed2e6e0eb909a9733172c7254b958b962e225c9d2210f952e46a088392971b4ce40e14b89a3da18625c3c5d320fa44ba16cc67705b12e0e27881ee970300449614b7f8ba6074c37d4b7d846e2dee1098f8e96eb39dc9a74b738f4a45ba5b6cf39071e0e3427c885e96d3150421882c70e8208025aac5cf0cfe47ec3e04b518c964d125a5c1d720592d0e01390bd26312cfe21b8f9e966b4ebc88a423d86ae08f2594c4ff0af92c9601493c28f4f1e9c914498b81da262a590c6850ab631d49814b1b8c0a11221adc2a906b5191610c819b039a191258cc17b02f2053c31d861c962b0f1c1bf854104324bec71f44c783123b621bbc4af0aa606c42f5869509ea13ec48f830908ea0fe48348377218615e40e5847901ca01ec25b837b0e261adc6b1872d0f3e439a1bbc91f098e0ddc35c86590e1907be34281ee95672ac436c8ab2962338142588e06961f260c64c4b0b8da61b6447543198632083a581cbed28521b1246dc8db0a5e2392580c19d189d20a658085b50a7a43f46d7882924c52c066da8ded005616fc84d4183809a43e41098183074d0e861d483a327e60e8257ec1a1033e36ca138c2a304e12bde1b9871695e7009c78192fe95cf4d946774ad79a1e34f40758d5a95a7327c0e98c9295130a2c9334a859b7e07546614a819bbe14246f7427185ee09c252fc289053206e252ccf75016212a252bc34d2461294e0e7931092ab04044aa420186fe0802524c09b18410bbe17d82ee94630d445184a298d9628a2478c8f120b112861f684a0947b427c73e4a3987963d8251ace511f8928c653c8ae694530f3478d4a27805649a2511c37f25cd0c2e19e82af06160df232ac2871d49181e14186070ca924fe952845c9277174c4bd471983361c62496c44123c905c60ec92b682c305840b880228fc724fc16f82f712750bf641d8d4105fa24a449687e294430fac1fe4a13887a39d24fcc0f3022a44324f8c5e91ed927be0e882191fb927961e1934c93bb074469449cb8baa34ca4e4c9751db216a2375c64b0c8e44ea36bc6d70dd6286c36a8a16938335040f38d328dd71b6c3758a328daf28ac51786d7142926ce41b838e931b0c8c4c6499fa4a23a841f984e91e56117a4c9c3c91c0126362398fbe930f3b142108425140d26160e88d2a9307077c6a941238886048a3bac1df0eea4c624bfc3ab0a3125f61a0833f011d09fe76b827e8eef15cc3bb40a388e63972030c2bd0146018405f430f861e033a4bdc73500f503be077920e92f3414c048497785761d6a4bac5a9032216b24b9c4ff0aed25c601581ed00f125b60c680228f5f17541ea474b8e9647aa241c33909061ebc660483d83ba3c3241dc83d107525ae14c81b283df10c407581ef1e5611724b4c547155625961848e7492c3080c2be495b87b60e3a07cc20301f1256625b915692af2b2456586e514cd255626a920892a3235446986e51139250e88c904292831b24388491185ae0fe41fd923d008e0eac018843b111e3dfc849861c921b174c0f5909892133a44912839291bf0dcc7a048c180f222ee396879f13d122ae2018a848fff1ffc81f489f8ca250b20c9c51b0efe064c04648978a1248ec93b4895a4d611e2447c64d0c960e82446d02324d5222632884b90855221634f86990be5220e01f8703078e1424926487f83c6426202ac1e300a921a65688ad30dca29b242fc3091f75215619391591a4920f641e89f10d9a27ba41ec6d90da628c241dca3513e61b9451947f38d3e1fca41bd0851ce920d615782b702f920ce0e59098905714fc0ec855890530004870481985260a140dc44a1894246623ecd11f0222007404847a385b60ca23cdc7b30f22436c22e449d9e9e43ec24e801704860232266c3a90999136e01884da8f1326548bd4773880e0e9a3aec43f077d1c2e38589510dbe2502385c6d90dde250a382c4b90fb1144e1fc93fc874b))) (q (q (ReplayFast.packedGroup 6 0x1e8439f8025002a487c8948cf71c7233c2136c26d01360cda2b0d1651d36205c4694337866e00540128c92866f06742ec826d066e0f0425e83d10f4a3c7c020856084db00941364563a06e0a144288b03057e0adc9f34561839a464219bc563072a0f341d78025002a0cdc6088af10aa606c42b08e75180210ec21c8c13081212dc2018a7f08c241a41c545618ac60e541e683af004a005419b8c1115e2154c0d88c170a1216fc97b8c13086e0efc2a490c30a2a0e2c2b08a8e8c87130c8fa4563866e026c012801507820e542b185b30b7e17642ea8ccb19a234cc2a38bff1cea43ac4e4842d199a44e435684b7091e3bcc9b9461b8a8e43ac64e45fd839a08da2b1c5630a8e154c0d88025002a010481c8f51209a1f340828031077e10b42c78ced166e10ec21c90371ca641a40369167056e16442c581468b1f12dc3338ef307b1158e2b18025002a334481c92f71999158e3e0879f0ea6009400a90390062158c8f58cf68ac7009400a83cd072a12dc201939f19e224ec67f85f909132424785444f8b7e176466844018136305a19bc337002a009464f439da42a1e743c287a50fbe172c1e085090a7a4384817858f091244d219bc5cb242a13c43cf8efd10550096012902d0396009c9e190e30c36348c19b9425073a425468a439d815e36ca19bc61b004a009c85e93191a41009630d91a70049097e1e0837f0b9648540ef853f0f3e1e7484c87911dfa1d4c0618785000a00047668559222e0e741cd865f09de13ac12f864308010096012861b1a29009601291370f3e1cb43a985d9066e186c1e081d107ba158c4bd800101d237342fe86b72092113a35bcc4b223635ca2fecc4f2072375a227d03918610cde012861b002a0f041bf83371b6a172c90a879f1dfa120c2274337804a186c1e0837f0bb244dc3cf872d03a20f744bd800501da03a45dd8d7522363132012c61b004a345430d83c10bb244dc0e890990f3e001400087531cce373468e855317fa348a012c61b1a2a0054241861b0782176489b909912f61e7c0028efd0ea600946e98ecd222e030c83c82f1066e03ba012c6b70c3600942fe8c4c804b186c1e080150906176484c91370f3a1e14000839b07fe3734012879f0d6e08341e6837f0fde2cfc2fd88708fdf01047948dd5171e2f3235bc015041a120c30d83cd0bea1adc4148db68d6f1764438461b9696186c35b87ef16ca2c025d0c0390fd92c0601583c1196a16fc76147ef8d6e0f0443f8c57078221fc01590391be21fbc38c46b797421adc580802b03ae0f0484d876f0e321754685809b212a321a685c5e106ee2ffa682c69509aa4a7448f90c50af12c0658085d50b7e00ac72281cb03da342c6828101206939161ca87190136323464281251adb38e477a90ae9a17026c6314d059a823c1404d8c8d273e321a35bcba11a0a4f6c0d883c110fe2c042d985d51a661a545ff84d509f613d448f830908ea0fe483486b70e1a1c4c1bc86589a0b0f0443f8b0117f716fc6984bd9896e100c49d4ba197422c045b285bf27b6359a5d0c3c110fe4f6c6f98bd90baa34cc9ed83c110fe2e846fd802b002a3d6424187191bed2f661e0802b002a120c84c4ba1878221fc00a83cd090620a25cdc4d526652d963f6803916c921fe01585d910fd2e66446847a972b10dc84a9261049e0efc10e937e96c710dc84a81251c72093c5b183be96fb133c8cd4b639eea19bc8634b6188760efa5aac4d911a1099e1338c108c37075c30d4b35887a2552580c02b17352bee00a8c9e95f3151c5cf461b8056186a49dc4d50d2a230c90d8409087211d2445c403118d1d2600a8ca084cf099c1e084bd07a21e741bf92168e4b18ec1fe45fd87820dfc2e985fd121a1f0457c8afb004a2f6238cc3c117dd17f61e08545804e24322a1c70319e9147600a8c90877703b49b642d38a8e1472137c1eb127509b600a8c04846b0ebc5b6421583422c020e3c42f0966476c8a1415b8bfa34c200acf85002902562848ba0802b3abc00a40938aa6015e1138e1e802b005475680fd00ae0e546858d39058e3d4481c906105a63564201888a802b025475680e51d3a072c48980352382024c02b83c106fe342c6138d391a3a00fc163814b005214fc1dd8015222e2d5421684330f0e2dd46af8d59222a357426790d0812b015c685809300ae0f041bf8d2b184e2fec8788d1d0f3e1e748f087531a7207a429f8b8714a649ec5aa842d1aba35647d68d5e812700d402b809320e6356a049c0571a16015c01a8b6116c634ac6138d5b246634e416381cf1d5a3aac0728d1d029600a40cd8e6b0e321c8c3908093012a1d243a981c702b2072410b821504da09bc2a285430469015e01a8b7d0e4a0f0474e91c11226072c02b8d0f0a7e48545ca879f1ada3bf45cc40578136056c1bf8431122600d48e083c1258641f46108d170e461e1c3cf803f00522cd402b415b9d3a072c48983c11a42056c6154b7d9fce1c92592d2391cbd28d62e585bf1bf507060e681c1046d1c961e0837f146a1c946818eab23c234bc9618d248e4b1c9451a83c1164a3aac8f08d0f172a3412592d1370f3e0f041bf87b30862425c29d8b250a8241f40d88b6b265e359a392ca3507820dfc3928d0308623aac697907d16f71e7c90a4725946a0f341ca85d916f63aac68792390e492dee51a91370f3e) (ReplayFast.packedGroup 6 0x34ba03bc1b1002a00040138025006e0f0474587c32132065c07481cb03a22d3c6818d2f09fe3f8c2a38e75088a2f12000c0cb00ee20cc2a9866302b60f041ca800107a2488c25b8b631909000641980150f3e1cb40008025006e032c1ca866303ea4bc403b88330aa6056c1e6837f185a4ad4915842d12aa17c2065c663004a01dc0ad8395044e05941e68af50aad01de419921505e201dc419815b06fe30b455a839d0e32306c61480e5057100060ef9319000201ea03bc15b184e198c3cf883302b60f041bf90950fd20444946907c80071cec39680e90862425c03b807b037e000c06546638cc61cb43cf92150cc61cb43cf815b105244dc62d458f89fe163a000c0010f81227660d80e911951f060ad8015072a4a4461080ed184e447c0568dcd1139198e41987c10cc5205e0748c1a8f83056c00a83c106fe307c2e988170f81227671c8c288cc7198c419c15b185620a6012900b02b60f341ca83ae8e93065c79842f182b6309a12fd0a5002906ae0e88c1e81df0bc4077415b81361d240d592150f3a00940ad92150f3e1cb400a825f263200046e6415b80822d3c5a6837f265e43240ad47498e9206ac2e987c1002a06ac2e983c106fe205e3cf87ef83d61cb403c80050ea63bf496c911705e22eea3a4c1ab0cc61cb45bd4663a72e005219bc10106c605020d5c09b0356198c19b8d2e8e4303b469241ab813600947f184ff0356198c2bf81b1002a0f041e68721169e16fc87090c3000220cc80a4721866e198a1fac1d127ad06ae331857f004a00bc1ca8721035607e4978904f09fe480c01281ab07e91c863318015078216fc87080012132261433185bf0782438487387a50fbe1e7401c857f06fe4324967815a8e33005487090e70002429a331c09b0e3206c43318d668e3306c4331802503622dac9974663804a3f8c27f87490cc634c401280150e9213fc7f1866303a240e400a8d630bb21c6400093068cc7005401283c10a8e13bc73a932f2236119c390866301ce2d223a4c7490fde34c23a4c01507821fbc40b81d10e92446c94948178fde009427f8203034a48b23fdceb101191fbe35b80248e9317644bd473f83a225ea35bd32f0c121ada390c5750af616cc0e5897a8ac3136478d85608e171c2c49e46b7a65e39d481c860d22361122341cfc30ccf0ff41f48e74845b2144116889c8cc72d4c997458f8d3e25822abc0370469147627e84f712d113be1019362813b486c7f1405d8d0613bc2ab4015802a027402e851d212a327228ec09d00ba2e846e6444f8bba2ffa134cf39006e0e4c96d90c080bb113c28e803f1b9a0e541e6805d004a014c01b809d002a09a48788b4d164608d22a1c6511575147601280150a3a4abc576451d813a113c02e8395004a00541e083cd06fe147481c932f223614e45918b1d08662e1a28ec03715e208d2227c025072a0f342278053215a2bea227c1b100ba02741ca8025002a0f3428e844f1fc64ef490d8539080612dc73a8461118514e659b932e88b31a0469e4427883a22c202ec427002a324c1e08395004a0f3402983af20162bec878879d0f0a44543d08f010f4a1c742e980370342017420e8f830a71113e1d7900b1829109e00a809d004a113c22c8427169a150a22cc09d004a00540d884590a872c8c9978c08884f174c00a8025013a113c1e0837f07a61e7c21380411ea2446c3e69107017a045c971938e884f174c1e984270f3d116600a8025072a02740d8851d226e2ee422c451d982a2cec9974459879a151c80584ff1fc60ebc1f984590cf215d42bd85dd040614743408b27265d14765a2932e88b312f422c842d1ce9113e5998b31089d109e77e853f170e074c2138f71085a3eb460c444fa65e3042214c43125f1027600a809d1941109e608912d18250b4607982d101bd027604e8429079a17d4012839521c6109c017804124564c8c28a851b12da138c30b8299179d10a604d801521c2438c01c8c1521920e746094427802a30245bf8c1487ef0fe47f143f58a1218e446c852f11c50cde2e383c1066d09a600a83c10f3a1e1488a83ff1c723272133c01922d506ee2a58cc0813b06ec04e417f82fe297c1ae41bba1c61d2204ec395004a00541e6809d04ce09a481c809b008206ec67b80bd245614242fc84d5119e3ce47f186592436238c20c88c484d300541e08c171826142471c90e707fe09a2133c09d072a009400a83cd04ce026c02081bb089e02f41fa850907ee17e467f865b1e150fde23f839517b10fd61e688e10bf2135425b88ce84cf00549cf8c16813b00541e0809d04ce40e404d8cf7089e333419bc50916e5099e00a83c1182e304c28485bf21ce43843d280390fbe4c2c10992cc813b0054133809b089e027497b8cf0813b005404d844f08fe0f34259809d0bf22d5204ed2290f421e643ce87950f0a10bc2598025002a026c22783c10d960cdc284850b167a100c2c7848f067636c43318fe30c820fcc3fd8427013a10a219bc3c1270506ee02080bd005e471c97885151d6e06ec101914a84cf00541338c1684db0fdc1fa87ac804b09b4012851c84db09b41e082cb0e421e1488a83ff2246141478087a1217600fc0128015066e44a432f86670b56150c6778b3f19f9199e1368053072a0f341d7819f201d197e2ea8f52866f09b416583c10e421e1488a83ff1e02)) (q (ReplayFast.packedGroup 6 0x13b41df815903864e8c736842d054a35f4210841b07ca0b22154c19f17c62f9c6f8904303c617649e4893b00be40143998e89001600ec01e871d05520cc4726876d09da1f14212850d0a6d128e10f8e750fce128c8474a3d878628f257ac5fd015e12f487c8213156b075c01580790e6639dc7cc83b30edd2756074843113a9272e015814b03ae3d243b789cb0e6517f62fe8c9a94ff0ffc24745fd897a02bc2c5819f23b243e41098c930bb246bc3d28f1f0bf9272e1d98fa292cf167c1d3486b886203ac3d7458b898e3012169c6512866136456440af815e00946a240af9396162c26380af05a6154c0d88025033e259c260886b03c64f2443f900304260ec401c8fff261602446c5810501d22752435c547173a378c69983bf10d6082484349679276259a4e5c9cb0b150b4e0128c5320861cb43cf82d30b0231ba057ca7f033e02bc0e58ba120052a3e0768d3494ff009461142d3a0861cb43cf922918d20b4c10993c8947b12cc8fe49cb89660f0c8ff47a78f4e39e22c5c025192d131e3e6809b0a8e0efc2c584c6930b1944675470f86e23afc3874967804a349a4b0c9611b5a073c6dc496183aa07346924829905232e40ed8db89053075c9c443ed905211241f68c94927b34540f38d169277509c821492381da499248ec5d91395237e0eb8dad03ce36e246cc2090af923061d5804705ae48f41d184fb20dd01461d58fa71e7e014473247378056075c460458b8f9a441c88d903900823d4439b8031022e155c08086870046054c26f860b22ce3f64729858b27f1131e2a383bf223640e40208f510062045c2ab86870046137c8b384671c12131a465c61301310e761ce83928f5f1a048ed87ae90d7177434b88de8f5f13043d744c7841215ea05ec66b1db90096012854721d602f2178c02b1a3502f605e822702ca0e542f0821f211e39d42a384c7089e15d45818467069e0e4c00b8090817b009405e8eaf05e11ade0738d088a3b346c6ab819d04791046274844e817b1adc0128001072a010473a8f5120721f3421c8117082221ac95780bd0a3a4cbc9878be10c8e100c32888c890d71adc0128e751ea2045c3e69107008200c439b86870046054c26f860b22ce3c6472985910b163bfa28ec44f0bba1472419c2091fa51ade0008d29000230947fb8001072a42b468d45ab96be2d6c30e4563925a2fda165c0fd1a6d0a4e25a8cea804b00046a786b70526411c2a980250002158c69b80ed015e072c03d872f1e02346c1658c24898f178410f908f0a8e2aac73a85ab106e06fc2638f5f17d91ade04d82928ac70a4c0fe80ae87e312fc95142938526000469442938aa6009441983950ac639d42a383f122ce15d41f4866b05250fc639b8041006239d427a86b7147a0fc235bc5471cea1cdc55589c90ce2421483584488ac71adc2a980250002074441980310bba16cc4358563071e15bc748940490d701046e88853a0b63cd22b1c547077e010401885dd018e446c81c8f1b09b23d543e6886b105225fc2b78609119e233429185628d6f031c1ca900b0d6e0eba419c1d100023884612404585320a1c0228099221520a622489c307e30fc401140cb81961f0e7df8fe28f8308d438cc19d180d198e7aa83be889b1114103917b073b266c2ba42218cd62c6c3524207a0d60efa012c025040e327c1f78d3d1f0a3cf488386a71d7208846ad423d8bae08f2110cd69261a343a103c0011aa5056e6218d2480ef05f40c689be804b056c2a38077072a113473a80250bbe0e7473a85470bbe27240df8662804b0004103802504411b4627d857304fa1a0a110c6d11cea08840da80010a8e097c38c839d873a45ea295c921123a14ac491473b90ae214c29588588e330e5474e8547000234dc27d8573139209f43f286838d06216a12fc25f18aa067462346d19cea08841ca8e9d0ade4232341c84505d6211a012c2050049081e1038747072a42b40da80010d06097c1d789668d070004612422180823e3c7a8802d1f1608840689039022e155e4e1802307e20262226c54700ee0bc42ef8e75089a155c73782090a8e177c2ab85750d2e1a7490c8e75089a06d41ca8e310f9a194c4df851928223d5498483928aaf486473a85df0a8e13a422685568cc727c47188bec8aaf30146dd8c90889b13fc7f1839d8da215d2178c00119310a4e88d90390891097e0d0819f1b5d094e0e78de8846b068422940778396000403b82351d3a026c10f80af19ce179c3e69204846b00040ad8913043e339c59c8b3b0bce094a0adc0010b0607fc64c407780ee072c74e84830396056c74e8c9282b7072c00083951d3a151c0e5815b0bbe39bc55590ef139206fc0e68b1f106e073c92c8cb682b7073465d407780ee072c11a8ea902b6327a11ac05300020e548568d52837f0a4c76c8e9e80ef00040e580771d52486460a815b89fe39ba03bc1cb004b005474e8ce6802b00dc7f185470d05000600a8001168606fc03b802502b60f3485c81b1006e0f341ca8d5b16d608d2065c547040625ca03bc37f078200540008027019601dc0dfc39502b600941e690ad0002438c6b3407786fe0f0400a8001004e01dc065c25f03be14fc98c876f089a1caa03bc07700020054012904704be03a43f481111a1d01de06585b300ed032e01280150002009c065854712e6072c81640cba786) (ReplayFast.packedGroup 6 0x193494242c99a820a969ad88ee8527240c515841d1419097612e8a4b14b5097612e82f705d6293a12eca3f05ca291211ec8a111461b5445342358e76236c298852d11b908ce2ec88ae83ff4efc52682df14b9031643d80c505ca0bdc43c41ed89fe006a0f1cce3052633920e0ca7b1d662b2436c8a6682b314ac0ac8531128905664a6852d128d00f601e915905de291c1738a50807b0d4452191588077411c00dc03b004a350c00d8eaf0079055e3c4876322f500f68c3804d00364eec01e403b80363abc01d40af8d3a15ea01dc03b004a02bc68c41078cee3e1a057d1870036154c0d8803d806a3e14057403b803646ac00d8e75020e412416c8025007607fc263803d18be30cc163815718a500f60e0801b1cea041c82482d9004a00ec0ff8961098e06d40ac819b24c243244238213007200f411987611e02468a0e0c01b006a041c2a981b10076131c0128bb1075e26ca083c01b03fe39d401d84c7004a041c6298c5f1f0a0b6461982c702af06d40ce8846820f006c01d84c7004a041c73a815705b207fc0ac819b05b206d47568e9d108e1b4401e917b10920fa492984490cd61a0a0accd79058e06d40cf884682af39d416c81ff1bfa34ec6c18d25033612cc1e181b5235e17643d3879f0f4a003484b8f1f0382211a083cf85003502be94c804d1cea50843e682890aad017e02f898e8077461c00d8035009a00ec73a83ed015e0c5c3c440af803639d401d804d006a0fb433892990aa606c42a389750aae0a24a10403b898e00ec08381b50bba006c73a844508863a742b7917b1e3613641fe863b015d041e00d85530362151c555844d1ce902be43e885102ae233201dcfe7003700ec00d8d1a8077006c012803b1a85015636584d88077006c64c803b00aa1a7c2c692991cea02bc068c1cb279e2232057c02b00f2131c00d803b005601542c6825f0d3e151c3998f1f0e9a34a405780c703c502be73a843908764a642c69069046a16cc1f24055803634dc0f6802b0076476400d8d37142620cc69486b700fa1ccc78f851c807700ec02a405f93761b4c4de40558036326201ec2df05ca211431f885a8077131c8ec81b50036097c0eb803d18e2015461a80e900763154026805f005601f4399874d054a124c63c403b803634dc01584c7186a03a403e87331e3e31542a3823d18f2177401d4055898e006c8ec825f036a075c01e8c55160e43e410980d1098e006c0578c70807b00f402a40d181a2041a02ac01b1a9d00f60ac84c723b206d400d825f00aa34a401e805f8b664ae479a403d9a520b7401580790e661d3412e8f1f009a0fc416484110932017c2eb8bdf007912666cc84938bae214a208c02b00f21cbc78085470d2e15d42748e4d0016468a1f8ce752532151c87c82131d1a08cc2eb835107e22f746cc9433106e15d42bb832301d214aa1f8c6970d76126438942c9805601e4399874d054a38b42eb805e854b151c34b81e392ba15d202ac02b00f201340f180550b66214a02ac01b1a6e03b43988e811cea10b42a3820921de15dc813867909d21174210805483c7006c69b802b00f21cc47408d7b03c61774699868107e1078e00d8d7b169a34dc01580790e623a042a381e31bd60eec699803b8d7a00ea0f1d2990a8e20dc5cf4159898e4764824802b036a006c12f8079015e1ccc5b88e77020e01347ff811101e6084c2cf83a702963c445c6410984263ffa083c5472532081c73a85750d3a1a5c7fe94330a1e26fa057ce75003634dc07680ae81a316cc79a40af8fba034440f403d83c63d24399874d0056052c01e815880bf416c746403d83c63d243978f010e663c7c4ea873d00be04140848107007a0a943f3871f04261dec79a82330bae43d201dc2c704123ae44b1401b804a006c68c801b1922006c2638c1d003600ec8ec855303624a6473a93bd059216cc2ee80af0396128c49e40af804e3d2484c872d07861e7c05742c99cea10e421d92990aa606c483482358a8e124a057cf531bb1006e2638025003602bc606803b046a314c82185d90e5a1e7c9de914518d108d6263801b004a02bc606803b0b1a20a401593bd250e1dbc68592a0815f006c2c5803b0036131c8ec93bd18520f0c43f8c1e8037006c01280af192d006e11a803b1cea10e421d855303624a642a381cb20d222347fd84670a1e0e4c00d84e6846b131c01d80af05924a642a981b123b239d421d8439046a41a4227891d1926328c4f287a51e3e0f9695c8236859302bc30d803a815f0b2401d802507ca0f0c2088e750aa606c4057887f0396237c5ce84a38d3e2232208c3c3005216344148bee87cb0b2401d8025277a351a164c03b23b20b241e183e4815f067c0149099015e104448e43e583ae39d421c843b253200a42a390990b660f94249c5750d3e2be21f2c553036241a2164c1d7007647649de8afd1e9202bc39684e90f3e113c32f8d64815f4004801403b898e00ec60e803b015e3242154c74327d902be01d80251a32476401d90f9042634540e891888077131c05785fd15ea00ec15481d718f60f0c4ac42a98552315c95c93c885531784251403b8bfa1cdc01d41c38786124c1e8403b8bfa2bd405780250afe4764154819f0bfa2bd401580af0a8e43e410993c908aa2e8c7a4900302962ad4399872b0e5e002401d803d1c9a1d3473b8f0109e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ae08383be889f48947f14025804a35121b2c1d712790d4e03a889c867b17049674339813648b2182c3c9112d0bf616e8a8482f3074c0bc415d839a0572155ce9105550a3e37484ac809f0a3c02742f3a55e4cba151c5990bc616845e1808e84ff0cb417e42358aa620f20f6c55306710636151827e82f316ec37d415d8b821bf2075c015202901de29f877480cb0e0c26d404f8532198201dd187060900be37886db114d0096a048c9680370cf407680ea802b006c2a98025009e0d4c01d80150bba00bc17985470d221a547f1900b12e60194510815c805f063400d80150bba07b42a98025009e0d4c01d86970d2a05e47f1900b005e26fc03b941124ce0a1c4bf418d83da154c012804f06a600ec00a86970bba006c2a386f902f200bc2d4818d06ca05f2075c0eb195105e602780150bba07b41d78234819703b48ca401582f2154c012804f06a600ec00d892d277a032c2b8801487330a2c14d81b882f3154c012804f06a600ec00d8fe302f2119c73a4179803605e4027900b1fc6486c2b0417983da154c012804f06a600ec00d8547073215c40bc93df031a113c346869f151209a2227c025009e006c2a9835300760e642b88fe303da05e431a8666889b0fa41df43998aa6009402783530076006c7f18e750cd6119c065435383622eca19eccd31b0603a46fe403b807640e417942678e4a099a15dc11b216d00ee01d81ed0a5508d6456884b0a5a22ba01dc03b00360bcc017804f004a151c19e80411cea10ec11a85751fc62424230808d0efe09a45da8643178d08d627b84fd0ade25a2034c0e71a0d00ee00d8eab00360cf410181ed0076013c01285471fc615d491284d91e360aec034823512a10d0666387211bc10cf60f686208617286c4f586d314310bee43988750d9a21da15dcce113820aea17cc1a1198d0aee7068e1519c2386c6a0891d05750bce02783af0a190aee07683c312f508d61cc8598840b09cc193404f80363fb400d81ed046a08140278fd1089e151c2778a130aa60aec141828f018e06c45968607037215d469b86b71cea11ac0ac42bb8036013c94c8f390036013c9d98964846b006c027854725324ecc2bb857b018e3fea09dc235027502be8bb890080c7018c05786e90dda23aa057c8a30dc22292027c0af0036013c10193b30a8e07b42bb857b018e1a74347875d25321872155cedb1d3605e2057c2ab0036013c10193b30a8e39d494c8445088e161c7fe91b9015d0aae00d804f0406151c0f6857b0d1e14bc73a423d981e4d6c9f386ef11d908d626084bb03a233b2118c11101b908b611684b5098237aa116cdf1097637a20f1c61f1a25066647288e90d9a239a0c3cacd15961b4c533413b83a2078a027c01b1d56013a09ac9271a4904be4938d3681c3228444982e511cd013e00d84ff009d036606c80e105f20bb444340e190c20b8c43140d9904a2084170882681af246c49582311251013e298801b0a3a013c33587c2810308f404086ed0dba23b2069c2f3110102f61a98d368103239436c88e8809f151c0408103009e03541df404f8102040c01d851d009e3a6c40c8ea70036151c2bd854702ce39b40628b0309323502040c03b0a3a013c74d8ea70036154c05e84990fca020454682aa817b350456c80bd104e20c40b382f71045020674d88191d4e006c04080df221a49ac5818167093203146a040bd9a822b64413883105f62082040c01b0a8e15ec40c8ea702ce39d406280d7177e35040c38f0f0931018e47388e50dca2282027c03b0a3a006c11a804f1d3202f40408135025e04ec0cc8295067a018c226826701b5020628e804f1d32020408182351cea03542a38e6d00364a64027851d026e034c7e68fe281a745c416484f30b3a1492040c04f003600ec28e808124d605e4806836509262a3406e80e1026204543f282a515b208b2040c04f0a3a154c0408a8d1d320aac16c8e74810314742a38e6d236639d400d9299009e14742c3811301b2035c5df80810566412c0b040818a3a013c0988e990bc1013e11a801b0aae013c2b890ca809f155c00d803b0a3a0204081812b01a6013c228862d1fc5034e9358179201a0c2c071404f803614742ab8081020604e42a38e751cda035422283990576034c771804f22c50aee28e858c8103155c00d803b0a3a020409f82bb1d46113215dc58b08861362040c01b0076147411a834102660df415782bb22e239d406c80810bc3113408a858d8b1a3c6c86a458d9a82121c034444d951a124a116cd251a82121c116844c817b15c405e8178846b163428e8e99046916362ab851d1d4608d22c5c0dd01be0c2c13345578a3a151c2ab81030222051473684d88aaf14740a3918709b114c67f6801a8a5f11241f48fe28a3b006c7f6852b0bba1472295c547227d14763358547077e006c9d98aab01961a445a38e7f1fc51436805801a81a7151c0b080d3077d13ce06393b30a8e18f47fe83be89db210c01144c792ae131c56786ed14d5131e37486e70dc229a2256c6cf0dce29b2251c7e3125e24d41728930893323bc58593e91145124e40f882d0a5e20ba155c825105e20c41558826889b286450b86e513d510463db933f13710fc61a78b0287db101c21f83a70b3a12b2040c59d01020e9a164c0c505910c5e45988b10d9a22d2177c86926522b3c3698a6885d7) (ReplayFast.packedGroup 6 0x7941cf84031c0a2c445c18d8683df34dc2748ebd03ca0e7c2018e05162207bc6c341e59a6e2af43428d4e80d7486c204811322f5010e169806b00861672039d1bb1315010e018921b081e010c1c9921b07fe074c281857c80d701cc16981e505260e4403582d689fb135434c8af680d701ac27e8eb511163704278891689fb07941068a051206105c5064391806210242078f110c0a0a2414c804312da19640d989be852701cc169811308120a4c035839085270b4c089840905260e460f282d7841a25bc506819d073d0a4e0f28ebf0525044e302941680e70b4c08985c305ae0e4427e80732406267216bc2d30226170c16b85011d2e44ec32582f3238d170e0188f1702d6170c2ea81eb13f517568328cd68b87486c1c644fda3e6267216bc03100dd0b3e2018cd6822700c45fc406582260b3c27e405185ae48f474e8f3f00a201922d0cf11077e4fdc1d3405182d601422cec88b1a85140e20486050c2e140c054840f051202cc32c81631456108c481457d940a2a9c0b192ba8597288c0f4c787207d04be192812e810f072c0f482cb010d14c62dd853d100a485a295c4d502020dcc34c80a5028e1c5c16080be8a1b48743f5439f88063702037c04100dd0a4e106829283cb07940f58cba85a734b46b08d510002174c28682d3073d0c3e1d28ea085a7478469d80351f0a3abc7568e9d100a14ac3ee830f02560b4c070452b9a76027c6c592c31c1d0e7e6a885d3073e15f2286cc9d1aa20e7c2868001006e14c42ce8c2903d600dc8f492990ba6068401387eb0a563a24746890d0e6612bc1a8821307661ef478a871d0fce19e486e8d65022e168438b459d83d6174c2ce81a1004e1fac2958e891d1a243439984af06a2084c1d987bd1e2a1c743f386790ab2045c274915f0b421c5c78d45a1809a193c29b8fd52061167663d84bd07b216663cf872d0ea64ae403b45318ba6336c63483af03d606841d2838e8a1b0e7c0da8d510ba614c410681ed12dd0e7e6a88001073e3a742868e171e7e48f40b58f808a1b3a741f78e09000214342cc8f3f02d648f22ccc5d31a76383c04f8b888a1b00047c08d46873f3544000839f0faa385a1cfc39f00021f5466d8bbd05e614321cfc0310b1a011c1d58f370746418c1cf458d8002336c9ed8dc48afb06d442b853195fa0674625452da4ba400a295d4270fd514363bc83f51c3113de1d588ae898f2e2469d44b58002351a22bc5d3115d11463398978860300046f142ff8d323ce401b837312aa454c26a843b08720c2438b8f43029e0b569018eb502f90b4e33582538d523974797422d8e8e19ac3bb8e5d22f506be278819d0b9a00ac0d7413b844e05940fc8f3905fd032e36580150196124c09d81878d620c0209dc13b0196015425c80151bde1b2c24981870d3e34dc1ab8a670cae4e9a09dc0150d96032c249805505a61ac41e5852d096a1b2c11680150926114416a8a2f027600d491982531a6d114636580150a62080c295413b8d96005416a813b145d0b4e00a86cb0196124c02a8def09ee114422b8ce905a63a7222bc01509ee1b2c0e88a1505a715ac1694451802a1b2c249850c8197032c02a852f0d6212e400a86cb1dd6235a17fc4ff07ee40a2065cfe7002a032c35882ff060312e429642ff8b7a032e06584b911a1032e00a805517b6089c0b286cb01960a3c91284b9098e4b94180428fa32e4a02065c055002a33a471284f7085e0a3c0fe81f91a6e373c01580ca851f1b2c00a82d50afa0a3c27f84fb08a2115c36b4063a47a019416b40558b1a1b2c03182ff0b3201522c6c2ff0b19018e00a82ff0d9616740318198830f1b2c565852d030e1b342d08ac88a1b1b2c565852d030e1b347518ac885ff0bfc00a85db0a1916864bb845109f64a022cac4fb0ae90bfe17f86b10b2916763658015244a3a44a19865b0ca624248b3838b05120a1c3028017075e102c27083a68a5b1b2c56692e51dd614b22cac5c30d9600542ca8eeb11d1165600a85c30d9616544748063a5ca018a2cad11311d1061e365818685ff0bfc0fc81cb0baa3f9c1e184bb002a32841ea879f0e5a01e40158d22830f061c296d113098d0bfe2ea8fe70a5a1b2c00a859505fe166634d86531e150bfe00a84bb0a5a3f9c2ea86cb0b2a0bfc26c82fd142916562be84ff10e20bf617e8dbf19a90c0646b86cf11a90a3e147830114d514b600a852d0baa1b2c25d8b548b2750bc3608671077d163625d88d08ac3013435883c309761e742b085950f2a084c28287e722620e9a2c5c3b1232914c669b8357044e0864298920d0b1514ae6e582190a55162e53b8655044e08649768a3a8b0f171458a4577a4ea10cc6c84561809a170c25d83cb0d621e943ce85950fbe1e542828e3f074e0ee453f455788062afa298ca3b25ca28da295c5410a5647aa297c0151aa914b6365869f250604040fe836f253e50bc76d93fe8a571f842c940cb8d02032a292c9711d060eea28ec9912856274a249c91d092502be4c380ae85ff3f8c4b986691f7d088611083be85db11b47f142e985da24ac4f082e913cd0bb628e82ff05da290228ec93905ce24ca286c5c31a6113f607980de81a721c406988a089ef389425a8e2a83833c6c26c81c089e749946ae80e91a2113be23a813908f5136e54a8a990d9a2a5a256c1f91651124e2de85d71bdd)) (q (ReplayFast.packedGroup 6 0xc40238363066b3a6476d8e9b1d2245a2023ce1f008d03065908c750772476c1e74047801e0e8c25d85cf01820cd43ea84c300621b2c1eb84c92272011a1ebc0310d9624249d34335801e12ec1d183351a2a48f427485cf21d21ccc3968f150f3e3b241eb433589760e8c19a800f09760e8c2e7800121d21cb43cf91452072378a060c4bb0746003c2e7800f0d96030481c8b5489770e8c69440479212011c2a143a38062003c365890906c71744785428f897644ca08ac115265903f61b58363053d018e1d191d109d901460798142801f40e40318051051e098c00a830104c60054206828f00c63824755800f0a0635140ae8d1c801f00b47558f8b01fa02140e580e5215613dc0078d3b273e34d2007c5c70a56341c2828011001d14ae1bf854116d248bc686400f8a82086485f8f671b8a35bc0078a388a0b10c42178d8a8a07000470940a982ba346a031c263002a018c05482cf051d0f560008cde8153098c2a9828f03620f542818d3309aa1a540438d05123e02a2281c01500c6005420683f509ef00046a543d5851e098c00a83d511820c061808d27273e34c21eac00107aa23046a343d5800200541e188c1096e17641ea879f175e352a245c81b118e107420b88e51d6a22f2147cd291aa2098c00a806304c6350c29783cb207e1e343ef833c81530a3c86193c71fdd02764608d4280db02a4207809d00da0a244b544578a12100c55b427b80563f3a00dc4b300364992050c3290656080c13d40678142019a131c263008634ba1a0cded0002379219dc16322f5098e131804306763abc695433b8086098c699844b035a0ccc6944335800236b2169c4b71231098e0218c9304c60cec0218d330a56098c1a082d300860f0c19a8c57004e0e9625b83a4866b12cc1e18334874b077c3b742638682010c131435b8002331a131c3330756098a1a1d3db1b590d060218d288677010c6928d2903ba172c7d243358b96077c1ea879f0e5a3d2460f43338002349a18dc4d501ea044488f813f02860de476342f581da10bc3ea8ddf0962262c3d887bb0f0a3e24979870284bf16d415341c7800234946f083410d0a071a0b7c20d02de0caa119c3c714dd02ce24883ff0305028638b83430e19010e05080b3008607960008d488143028475780b3014235a40d6c25f1c3d02863ea80a0831301348959313035a1e02050c0b3193e010c2ec80430166028416983c3096e45144a1879f0e5a06240da914106b6376a0c4c1892036322a0c4c4d503ca083c6ee8a1482170c6c06d40a181420eac1198042814302cc02180a103120b4c2ec8d3d07860f543cf87a50e5a3c7c0858cef18fa079c7a4410b809a34f48f78c15034245548c840a18086176402182d3078606241ea879f0e5a0b740598c9f1286348401b83a503a210bc1e183d50f3a1e543d287df1e3e1e7c3a9872d009a0cec1d38505256243e4109823923e20bd424781c301420ccc87a877b0e8a042c19a807b193d0cd60748c9e85eb0cd417a90f6867710bc02683ff1e2249142478023020a05243f38e6704260cea1d2ccef203631f219dc33b047247c487a82f58ef61fd43208665200d062602184b705a502ce0c482f505a6010c70f80351d5a3a7405983a487cb17fc2aa43a58ba60f0c40288c7096e44cc468879f025a20e4245907c873f000469a43919f6645ea1b0c79f1dfa2c921adc4d5136d0c3e25b91a885eb062470f81890086174c1698ead236e3abc468825f1da10b3e0008c9683ff250c68c4189808606242e9820d090621c20c4c2d30086062416781ff05e90bfe2e991450f3e0f0c17f8e012862337a17fc2f31c022caa17ac5d30002338425b91450f3a2cac17988d119be13542988cd8859f174c27b41898312328c16981ff0085062602182d303120b3c2e981b50f82215a167c3c3059e12dc2e9894318390b3e1e185448313010c0c482ce85af4184a0a42cf875e115a149c41d1505062602185d305a6062426a81e5096e074c1078a148313010c2e982d307860a4c257913303120b3c60881a10f4a3c7c0e983e4859f0f0c2e984af22661e7c217880520f906261e191330f3e1cb40f5807b0ba606248ce429380860b4c0ff8c9b0786174c259842f100e2e1a0ffc3c30ba60f4c3cf81eb12f642640c4c0070fdd059e8218d1c810f1354080837309fa454c8f9814680e706d442040439aa617340c48eaf031201cc8f0804305a6059c0438c6518e207fc29f8b92810f06240b38043010e06841d7830e82cf010c0b38c2483ff34dc30c8c7082cf01cc0c491e11a6e021c021825f1c4e1a9c34281a113a228b440c81671d4e293453a82f503fe253c0788eb884bf478401b8f85009a3ab474e90f90fba41348db812b022e097c0b180231e2202641d3861306c2276212fc78902ae27642d286c883cb45441b984d50e2a0bfa0c4c04303ca06220f7c35b00b107960e98c250e4e32620c4c2d3008601cc01b83af184a06844d08a5f2202103c541818903d60b3a0c4ca9513420e943c181890f92502a039c5cd008606d412f885680871734021406b81da01ca023d21b0812044c8b3404380863e0491e83ab008e0e8c0238f1102be3cfa021c03105a6010c75690ab1c1203f474e8d37013e072c03580b3111638145c08d868167486c207917b02c602ca035cd3700d607bc8bd89951cba) (ReplayFast.packedGroup 6 0x1f748c3804d006a244c75689c30046210c9f183a71fb645ea128cca107de3e146a583c11a2208b469f41bb818232847f38d6682df0444a1c836f01e643fc0a1912106e21362060c0c109ee461c8c98d63004e112c1e184b30b9613ca060c0c1004e05bc8c390f9065e464c10981bb1c7a368c27f8e4924ae34fa0ddd19324521e7c39693ed1a2105be00083cd215a3872060c0c10376461c87c9193042605bc399872d1cee1e7c91492c51bad06ee0008dc921d21ccc3968e770f3e4b8493089e91c31030606091870fba464c082816f0e5a1e7c9148dd71b46067c4ea40c1800238746e480c11b1e4fb43978f01037639e48668e188183000408880c10377009c51e41a5878612cc922416fa7da3d240eb8d768183386493892610376110c00e821d26f5006e0b291d90fd24254088801b034a0304489816f19b62cdc65783c123a608b40fa8d3a82df172c3f4811123b20f0c259842f22861e7c3ce87b31dfa05bc0fa82510852380466942518c32329a0b7c7e902221f348ec825102de2cac58e853b253503061e68165003606943f4909523b2005422583391d3a0fbc75681cb01ca04b409582ff04ee097469d86850182130485a8dd884bb0f34259842f04ba0d0634280c086730ce485a8cbe8673172c8a1879d0a7e42d49108cb884ef1f342f28f5f1fe21c5a12ecd41075e252433e899e834b1fa408887ed0092425488391d9079a00540d2891319ba32c459d8cf50782474c0d184b303ea3d7c69e886b19f906963f48111020a42548ec83cd002a097466e8cb1034a33d212ec7e9212a0f3400a844b1d3a0fbc7568d3d019e0bfc6b087e9025604b407283cd002a0f0c259842f0f5e09746b482771ebd0bfe33580a31d7a45ea00dc7e902221fb40248039212a441c8ec821f06720d0400d85e51ebe2d440d1401b8002009c2e5801b1c360bfc6c5401b8002009c03a844b0786470c3a4801a8683000403a83cd002a1da47a4872d0f3e48a42c6433980021fa4088909523b20f3400a8e171b1a129c9f64055879a350402a8d3a86031da43b742ff81d20bfa035c1f300d50bfe260867d0b162fa217ac06b07621dba179c5cb25a90b8e218854117ea075473b80110ed508b60ee8b80834b10c42598fc682df474c10f9146821f49dc854927e8183172c06040a983b6506204ed1931dee43e204ac5cb07865062036c677077d003e3ea806d07de003c1678094808b33dc8f58cbe801f0254036800f008e02a42fa8045013a3c140878300813b003c02280a90bea02544608332808b003c023806d015217d4018809d22a62e6c1fc8041011a413419c829b0089027600780a90bea230481c80950002003c05485f5008e01b41f780c70b6610340b7809d004a1cfa0b7c00102de12dc43f8dc481531f5404a800101522d5c17940a980da0fbc0078047002a02a47c081a5012a07fe00083431bc902a61b980a8834b02540008015263a003c03683ef006216cc020911b041a02347a880251042084c0948f57076d05be00081fe812b02543ea8d42821f24444aa40a982021a6426a9247021d025603683ef193234a404a80a9001e17d403684ff0406069419c40a9872a40e404a840d01510256020806d001e011c1b9809502021a648a984d5011a051c8f98f2082a71cac8fb410f82de083438882b50659027659a80f306e61a5c7f184ff04060f940d2926b065a01940879324812b40e46a88f51020a01040468213002a074488d903906fe0f1c2bb809505e62f5c5e5877d16f1025681c911b0aee005400785b31aa6420c2788d1a80db027404a806d02a5071e8e3851b12da0e4c14c8faa82a740e43ea830080db02543ea839f012a01b4007804709aa02742fa8695248e1f5481c840d1c1216cc0a984ed192d054e00080959a5234dc007809d0faa16cc81c840d012a350a04ec00f00da011c0208031018e02347a8859b022e0efc3438023013a0bcc5a7806d1c12005488d800f008202342cd83bf085a0bcc5af8213041e441c75c87d5018e16cc0c083a302a60b8c1cf415385e640e459d82ff0a7102767a881170f9a441c26a815309be182c8b38e5306ce16440a3406da0721f540e3809d06021f540209039001e17d4036840d1bd22a046ef8def1bd610bc2588403207e1e2c3df8491020a138c3bf88c4813b1f5481c800f038e17d420685b3013a3ab4755874701ca072c2b7822d05ea140c000941d1b850bd625a84b3085e0e42116c40d0152350a04ec7d52072003c0e3840d013a0e7c2d9822d05ea0f52036c03100d90bd61168c9d079e08b60f3897b000203b46a2409d8faa40e40e3800f0bea16cc69b840d013a025604a8d54838f003c02390390faa16cc00a822d0a5e34941a081c7207237a46648deb03ba0bd2297c015001e011c116820f22360e8c5468103104108b67a88041011a3ab41169179025604b417986471e410b8e4bd886105c6242a0e3c001038e378a295c3c30c4513b60f3806912f502a60548d54897707ac55480e7058e1ccc395826f1cee39449b744899b5610ec3d143d7800235121e7d39f192d0e8e0e98ddd22a90d8e1b38710808f17ec00a85f8801f011c00a800f0d96124c01886cb0911011e0238d2f0062003c36583630bb612221b1c0471aa50cd62018542808f003c3658031008e0cd41b185cf1e150d8e694800f0d96))) (q (q (ReplayFast.packedGroup 6 0xa248c99187193601340c689c304ea210c01190f9232609d43ee82130816128430286130c2e0f9c04e910f27b20e1c15d89cb1a390aee1e68f1b096e417469d835502060aea0c6ce3b1ba62b9c9bc8f48822b13fc7f181f9006e4a64197919321f206a413a89951631034e1ba828921f2215c45082b1057a122c11f8fd51102034c45e8627031902ce0598027022a461c71b88bb263104569a480b399e2461c8c98ced195a10cc3ee810519da16e41e28115228a1e943ce87df0f2a02ca171c5bf096e38f212fc25f11290b7e7ef86890d2e0caa168c4af0d2a17ac1bb8fef123e430c85141ad879a121c39a81ac84ef15ec175902a84bf11e423e888d0706223a0d6c1ad0fe107062f58d04835b039c4b88d0082af12dc71a4115896e3c8a032c34504a1000e0018065183d030691a827680cb0194001833280cb000c03283cd002a013494c844b02ca030401a8f85230e387ca1090f90fba3a740418289025603841d385a30b3e169c1df81ad04c6055c74881c081c300d4788840b00460f9c19d40c180ca0f3400a804d2532059408a930b0426097c69984cf0d263eb435d862501820ef421f80e106e61cb43cf92d50b661c4c2d4850f0d15097e12f85808183349441f82d10f3e0b7c01387f11bba1cac17184bd01810b8e9988d8085bf0bcc66742d18f661cb4692883f0fe2333c6d28ca4822b01941e68015022a097e3cf872d1926009c98c8d2e822b4b54914801b1bed0376668856119990366339804d25320362032c16500ca00d48c381a480cb0b7c1e680650aa617d42e5804d089604447ff80dd0886097c69289f905a206ec9608287266a064408a8d330692196c4df86310331097e6498d31004e097a06ec111009a3ffc1e685530bea172c22582630d96130433e82e30d4e03cc33980dd221e180c77042e38d961364565406580ca0b7e69890e70f3e1cb468193ed192506ee40c8fb4834b01340c7d29921f21f74826811701b344ac9898287074e3c440c7406580ca34ba054c56104c501960268fff2532112c1e6816501b2110c73693f7074e101c10380a91a4a27e491a8065258200647da9335072624dc4df85f9022b133c08a40a99a6216fc649927301510366225816f17f603620b7c04d1ffe0444079867301ba443c74981912582036c00c8b9081bb01341d38f110816111406e40e18fe2324a06ccd251a5a0f0c2598c93004e248a00dc3cd0b66173c13140038006006c066401181d210c400840cd8002308a00dc003009a036474e803512263f9c3f681cb03f6020c52480e5097a03341a08c89078a006a066c03501061f7402687ed1226033206cd1d900060594616918723261f74225832f01b243e4144827501c2043e20584a10c26185c7f040e1878a112c8c9918721f20cbc144827510860ffc3ee810506ea0a1c02683cd02de07f49ec84bd0816128430983e7077e02747f1853b2026008c1c3905d09b20b9407280e10f3a49fa070c7951d0e069461c40d9985a013494791931d720dd48c3928d08960f14546810301c203642dc84bd18421a1422e87b91e2a1862070c44b21f20a2413a87dd1842102c25082de81b3112c60a8d3d18760d4c008c54103b60b1c00892bc819f3f8c627401b9a7a30ec1718c4c8007112c00d810f00063a7401a89131fce07ec87c87dd0106090c11f8241019e0bfc06c40cd91e203340dd802281b303642dc80e110ae067c68b40d99a7a16fc07040038036043c0b2800301b101b633a806c82df43e48c9816e80070594001810e85cb0c9415981468007461c1978289089615fc8c990f904ea102c30b86130fba128400185531fc109d602683a702df443c9fb8662800715fc8c3832f2326013494787dd020a0a241e283ff1e22102c30286130c2e0f9c36482e5000605bc13a91288007112c8c3832f2326013487c828705120dbc1e68fe3221e404c9ec8023070e417478d84d90ca60f44401823d0f3e000c68942e5a30e15fc026832f0512102c1f386170c0a3c4422590f9050e0f3464f8fe3221e404c9ec8023070e417478d84d90ca6233c469852111990b7e30283e705770efc7f1827d0553249c2b584a284eb1e7c3ce872d0f2a1fc40d28cf4840f13ec10342519f0e19d4235421b85120a1c80941bb809a43e43ee821b023e404a06cd193009a4a3c75c832f06ea461c1e2844b151a040c40080d91a76417c9d840d9904e209414480d905be0b944118beb106209d40b081f911961aa20b7c0e91a1d043e15d837f021e09440dd410f837616e429e816f0552043c01f9261042614244c942519d3a072c1f789130b7214f41e2922f098e498410982511712345a128d0551bfe094215dc16f0376325c74e81cb0b720f148f682518b7214f41e692390ab106ee12881ba821f15041bf844b0b7e043c9178f22855305bc64b42778236022c00e812508861bdc9bd87e50c260aea0ddc16f04ee0f140dd8c9684ef473c64b41bb92263f9c7c28dc71a7a0b8c6c6416f84ee00040b793eb0f3e1cb454787f082df0f341d793eb0f3e1cb49f6816f0376402c154416fa7d61e7c39687f101ca0f341d7844b05720794805816e855300041e28d6f0b7e075ca0c4277804e4d749f54251897a043a103d02b040d06ee0008d8d0552439a060c1f305e9006e2258165003603040dd82511942097687c821b2326) (ReplayFast.packedGroup 6 0x327a02ad3ff1ad1001e0d89187000e000c11383cd002a0152050c6730121015601a81a4800f461c003800d879a000c1138015006e0622003d1870362001c1e68015009a4a640018227001a02842ec80548143089c945845519e21764a0c400d879a005402692990006089c2e3800d00ab015486183fb07f20efc184846108ce11a427a825f0aea08248da80a1074e390c250814081434a6486183bf087a0fec1849063008a144415d87e705123c6202ac003044e06d40d0804d01424f641d38f11223e023478883cd002a19cc20586050c2610e477b83bf01d60e1c02a84d50bf2194c4df405588ea4f0434a89e30ad609f402a898912de0b9c4c040eb872641fc01140a1879a000c11390f9008b00549fb910f1d26064430180eb044a4b041048285067e1a7c08080a0801b171c1e281c0800f001c00183cd002a17640d484bd07b21e7c39681e4800f461c00185c7078a0f3400a916f001a1e7c2a083f5000e1d4c9178044801b0f140d0916f0f3e1e743d087531e02016400683f520be01120f2c3dd1941070e2ec8002838319141fa8cbc82af12f40ab418d844e06840da88568307089c1e685b30bb6010a09dc5c70002191468c410f80020f3400a8d4a80ff013494c807f21f21f74895904d024a4f8c143910a81bb07f416f86970bd61c3c82e40d3897a0702066c21d220900be08281c2803710bc3c94003805e307c00d8eaf000502a601a91870311006e01780030152033479c801b079a00540b28001198e2e746f291250b9613e418481df01a64ee2066c02f000602a400d83cd002a07fc1ad801b879a0054697929902ca324c06e8f39019a077c1e6801500363ce401381651e92426439983b31e2a156427480d3077a10ec184850f04d1037664983cd002a07b47a487330e5a3c543cf80d100360f4c1d983c3031a1562068c43721f2169412740cda532013487590f923c6168c3b940a9805e033405483cd0002331c6f39349215a3792054c165005e000c06680ab01a2037405440aba532013479c80371fc60fdc8619019077e4c9c3438289052a02ac22840a9879a37ec51a85f51bee02a48d640dda532013479c8165086e43e41df93f7074e101c8158d2e81a300bc1e685530b9617d40688263021e334406e922281a300bc068810fa69234c2068c003005e43e410985cb19a20f1491187a50fbe382c356824e819b000c0178333019a34c4697929902ca0f1464985bf28320f4c3cf872d0fe20394068869f06c9034606893f508f50336000810f019a331a087c10f0aa60f342fa82630036060c8d68561027606362788db2830733449ed8db68277154c00d91ad20ae158406e81f11b65043e21b90f9077e4fdc0da8553079a17d451a81ed041a4eac4b78a250a46287a001c02f000634aa066cde7144e36b204ec101248100be017809d019903e60008c6a812b02541ac409d813a000c0178eaf184d02768ec8165000600bc613809d180a30b494c80f9078a3ee460e409d98563014616804d230e0cbc046808b031a0a241ba810f03060e9c3eb910f27ee3bf430883bf013a04ec99b84f11839070625b8c7a805f00bc0e0825d079a00540f28913000242d468c425da3b2070210dc2d925be0efa0e0c02f000607047f381e51d3a07ec48983d70002346401a90750002352c69a8d0716ea2fd20e0c02f035b3abc12e41a98052348a059ca950526241a017c02f0352009c00181650165034e01381df26323d1439686790f3e3d8c7db40b380020f3400a91d90fda42541d7801701a638445e08e1716da0f0c05940d38fda005c3f481110f9a42548ec8001035a0e341c783fb07f23b640698b571f5d06b60008e0f0a5636220d4c02f23b20b3a069d1070fd2087c1df8e230b6217945df40959cb22fd2017c00302ca00bc1eb82cf079a034c8568095000212d44f4879f0e5a3d243f881cb105203940e0869f06de4a7c34482b509323532069c001004e0f345b1840d01a638741d28e1881a7009c00093531a9102ce25b8300812b04946b68b94805f000c0b280b3012a461c06981a9253203e4013804d065e464c87c828906ea086c15d82d304f206b417e839704ea42641688593005e35aa0d6c3c504ea0b442df81ac84f34f64749838a8353009c13c804d065e063487c87dd05120dd408783a703524fdc88783bf0c22027409d4279878a4c5a0d4d09905c61dba09dc1cb1b7a04048ad846305c9034e8c380d3193d03e679c83f7027607e427f81a924f203e413c40d39942059494c832f0352034a169c1fd0d3e04045cc42bb809a0fe404c840b00460e148b941a9806e06a45f940d382ca0cbc1ba804d251e034c2df84af096e130c65f8cf9033e17ac487885681a705941978c9d1922067c2df83d90ac2328c2f580d284eb3f8c013876f07a2072c3cf872d0fe203942b384352161045621b83bf2532430c2a484372532013487c87dd27ee0e9c203849b20321a6c23a4095816605942a98115230e06348c38553065e1f74144810f0576077c04a827485774d440c14275a7b6375a08ad187022a154c0c6c037009a0cbc87c87dd0512043c1d38eb727ee008c34383be822b461c50e832f0512045467b82d3198504562dc90f904261f742a9810f03061f5c3ef87530f4a45149628cbe816705940599187031a04546ad418da1f2084c1978375050e)) (q (ReplayFast.packedGroup 6 0x2772175c00112950b9e000937085c7000471742df800234da16cc00119d10b460008ce6859f00045d942bb80022d6a14ac00119d50a4e0008bda851f000471442798002354a13ac0011bd909be0008dee84d300046f4425f80022f2212ec00119c908ee0008c72847300045ae423780023542111c0011aa9085e0008d5683ff00045af41f180022d620f6c0011c5507960008c7683c3000471941c9800234220e1c0011b2907060008d96837700046b841b180022dda0d4c0011b2506760008d908323000461a418d8002361a0c1c0011af505be0008e0682cf00046a141578002319209dc00119ad048e0008e04822b00045da410f800231c207cc00118f103be0008c5481d700046e840e18002346a06ec0011975034e0008cc881a3000459740c38806232204fc0011849024e2de8f1c80ff164c56840798bde3db203bc0011a9d018e0008d2880bb000464c402b9ed63502009c74f1055001e03193a080030f3400080058136003a001c0dd09b1000603f8001184600141e1807f1852000c0688092800700141d980930006004c03f80070ba600ac25780d3125a013494c811b21f206a409184a9087e01dc5848c37098643f425d8c81189231841b9805c80ef12f4015405da2c2266c070402b8006004c00390f9042646bc3cf872d0ea601da002c00100fe308c00180070ba6017401587350896000c009800703d6174c03c800507a61e7c3a98efd03d614fc061809e80bb0174049801300fe001c06980eb0986188c6408693186d03ae25e805c813f01dc0e48ecd042e03ba02ec0070006004c2cc9132805f17d4131402b8026000c13780068027004c000807f1845004e03f80070006174c1138553079a461c04f8aed18260f0c01580131822074c0178c0721f20f4c25b8213044606943cf87a52352098c77e8f1f09d21b2c96c823922be2c0c9128679146100be1e18007000613c41874013a30e027c015857f00fe304c5758aef000e000c2e991430f3e1d4c77e842f09660f0c0e9853f1cbe4b645c38f7100ba13ac33d8013070241ec3d68213042e1fe43f3865d005d00ae03f8c130006089c0038553079a17d40158c16813f3abc049807f000e000c2e982270aa6034c02693bb03ca387a049c07f185a000c003916f0f4a1f7c3cf8efd078a174c0e98e5f04324ac429192ca80ff000c00381a100fe07ac296918880ff01fc04982ce80ff01fc00180070ba6089c2a983cd01f203ac04f803723d243e410981a504c63c940018093044e001c2a98ad30006068400385d3046e3c7c9d240eb81f2013400181a10126001c2e982270aa60f342fa82630d96164c075803712120234109810f04761d7c78f872d0f4a1fac50e83d2821f013404683510376147207cc07f009a000c00385d3079a43e407c81a9049d03e611390f90342154c2fa81bb10ad01fe00180070ba601fc0f5872680ff024c64d8003000e074c00190f90426068400385d300fd038694c804d21f2046c7a086bb099e3eb479083ed0956110449b9160813f024c00180070aa601ca049c003000e174c1e6855301c2024c8f0809f06c20f4a049c0030126001a070ceaf0006089c00385531c3e4a6407c804d277650841448e9d21f2461c00180070ba6089c2a983cd03ca03845149149074e444413140f9800e000c2e980f9078a3a740e581a1021d03e607c84f6821f08649654063a7b2018c749915c805700ac13140f98006089c05480eb800e154c00183cd044e17d42e9818c81b31ac440440ab858e1d0203fd2c925a901ee4ca83fd0aa2113202bcfe922e100ae1e285d30ac20a3a003c00700ae03e4000802b1d5601ea015c057000e3114001800700ae06741e68015005631b203dc3cd002a015c0038c6d2512000c1fa8c0c80af00040038d49000e043c03d8eab00ad01ee00180070275015e003810f0006001c0008bb7192d01169fb83be801b06740154007801a001c615400d801a06c41e680150006089c01a804d25323ab487c904d1d3a036489e807f22f500ae0a581cd27a100360d88007185600ac006804d00560f3400a80371fc613fc0018227015643e40dd9411221e0e9c20382670f0244aa015c02b022a0f34001822700ae1a7c0268101011a00540268673008a0e9c242840a80af0f3400a92990056000c11381b5022a060c026820900ae43e421e83bf21864fdc13c83a71e2203ac1c3886d1082148c4374057800600ac08a8183009a0f3400a905b0386055c0c8402b80ae000c0c1802b01a60f3400a81c30006089c0b78c051e9a000c03d881702cd00ae1e680150386000c87c821302ae4614015818383a23012015c0030056301c0ce92ca805725ec84c802b2305015e0018183079a005487c821300ad060e11381ab180e0784605405782ae070c00182270306015c0028c7f26be4f420c8c0030322301c609819d096e3d1c11b4191a52225ea0c1c057213230420abc1c300060f1460b8c4f042a3a3a02bc003044e0f4c965879f02b61cb48f78718800f06447578003000e06448c380570382060c0d8815703cb013494c94211d5a43e474e8289236e03844b388d08383089c01a818880af001c0018057032106a696985a4834b00dc79c804d2532167c2cd83a7077e3c44993830880e7089c241820d034201ca0c8c007000643e4109819103a2327a0c8c5d91d1a) (ReplayFast.packedGroup 6 0x15bc2c983bf22f63a84234922507b6380c258841081030c1416f8eab006a3f9c0ad81b50d96020c1f18139015206ec0408307869a2c0a182c2df0d9600ea17ac2df0d960bd401d8d3a85eb3f9c69285c50afe0b7c755815b036a1b2c18a8e9d08fe1ac42c989d30ade064c8bd89c5139a489429089d685e7437c36482e3869a023a166c19f1a3d0b167c2803b08910ae60ab8c7e84eb14641c0426f8cd61c44338942884d7457c39c826907b60954567426995922b8c12bc66b05590956319835883b70f441df41cf8c6e144a08ad2990229034e0ed81cf01a5080629f86190862500a0f6c5530899079e0f388ff141e108c50041e783ce23f420e8a0683cf105c20a890483cb28245018417082a240474c8a1683ab19dc77b41d18d2a465a0e2c493002a06a20e0c2f315a506a62eb85c904e9067644c88a3082a226a0c8c8b71192108c40a418f831e22fc20e8812831f105c20a881c83070054001410f9902043c25c803b18f505be1ed8a8682bb0744371833c82af309c2bf92190005054e2848c68829314f42da8304825f184c220812f14b21292097c4412851043629e85b71c7d042693b8de2805700ac69d40ed8a7a16d444140e9a1be1c4205ec1df08b1003e00781e4815308ac12b8d248007000c03b4009886608ca001c0031f0a002400181ad07de3a7416f81cb0392088c5b481668007002404d8003015202f48c980f3057203a404f40bd813602f48c3805d013e009c064822303920bd40b3843100fa3e2410040bd80ba026c04f80bd01d3088c13c823704aa059a05ec0270fba041411b80c9044609e40e4853d0796054a001c0a906de02f408880f301da000a05ec05d013602f48c390c9007203a40f2819102ae1504218837f07921e4490940e9a30e088c0e4886702cd02f6064809b0179032607481c8817b02f408287dd013e088c11b8541138e059a05ec09f046e088c2a083cb004e0724743872b0f6201f422d81d707e63f8c07040a985be02f405480ed01920172076d2612192087400e80c08193026c0ed809f2326009c03e872b0f0a06740f6919324ee05ba054c2df00ba026c05492610426027c0138e49039102a6054840d044600440e440a98136461c87c8213013e009c0648027015207241e58010819339240e040a99c9206a2001c003028502560ed81d501b901661bf90668053088c070815d02cd0026004802907de0172014c029001e027c031822304f216ec0f582191d1900a6004802923560172014c223001200a4031800f013e080c0138541043207441ee8baf0e661c8c73b81c50016052439e819727bd00a6031800f013e07447a487331cee47ac0704009801200a403b82df00b2025413782d905c63e140e080a9030208b204ac05900c609e416f914f0f963a140978f8500b90166111806305be003c0e8809f1e921ccc78a8386805300a470f805c805301dc1118075017a0bc41af82df00fa1ccc78a8279229e018a004c0091d56017403b822305be003c04f84ff1fc6018c1f9802701da079c7a483970e661cbc73b8f01059a399c162800b00b204bc11b81970222110c13380e28013088c04a80e100ee0424007809f05be01747c28e9d05d6072c0e4854100520b1c5fa84310e821d543ab878f1e0204347c691bf01920aec0ff839502ce0024082819b060e487c02d8217046e02d45be4109809a01748c393bb006a063a04ac2df001e038404a810904d2043c091819b23d63c1c1354109834e1ccc73b91eb00c5025603a82df012a09a405e8fea812b01340ed8541034e1ccc04a8e7723d63e64084818282e305c40c844598a7e4202229c7c108a503fe07f9434884f109c4544455a0e2227a228c3f3113d06fe1b28547139206fc58141bba44a3a448bd417182e206ea226c5b30ba2098a0ced21f02cd05c60ce868502e110964288859083e1064212884d109e493c407443f8c0a4d2a21ac00f047510ae29f81df1e6510a629f81df0cfa172479941539d0e054a203c4f1033e076473043ff9e96492a1fec6a527fd0fd61f48f9287db2d9c3c343d78ca219f41eb43d993ee23ec20e89fc87af172457143d187d20f421eac4a31a810f4e5f283be87a3266c2ca83fc87430e8422c43cf8b9a175c64543cd88060e6a1e2c4f103b22b52129c66b04a50f0e1ac8ae2878300a464843a18d0a19f41d043b7a82241b21cdc39b0f161ea421543ad8e8e09841d6856f07c10ecea08807a876319fc79343a59d2248941c543a3a04a09f431d917a8743132c6a0439f922601721cbcfcb08b5061e2bf8186808716cc7778042872b3f9c0314391a83e308a1c3d14f04f105c62788029033e05c20d2c0c7034903068c280c085cb0dac1724253806e094a119c37f0465010e1138042819711fc0654381877a504a19ec3c90679013e143804e86ef160c00a4371a7de00521b3ce5700290d962ef801485931c44164436187f6217a1adc03716d9099e1f5826686b319ac3504355a44a3a448af4353897e0bba1a8c50919550d266098cdb0a6a33d21a1d36b185d0d061d48739006e0e8424b84f907ce102c14c851715410cfe6cd833ba7fe00f46a0433989a24dda0aec3c902b904be52981c88003000409740bd800202f2199c0010d6d0bc600082f0861f000493a43018002261217fc0010b550bf60008b0e85eb00044c142f38002)))) (q (q (q (ReplayFast.packedGroup 6 0x40e408d90c9002e013402481b127323bd410a81810182027405490392192005c02690951c3e06c49cc83e5284250440248ef524c2046c0bf891506063c4c2b186370c7645c20c0c0c1036202a4864804d030105fe0608ead026e04e486480a9009a40e400b90951c3e06c49cc809d07ca0214a1081bb075e0e3c0b9816b0585030604e90c9003a425481c825f0076027c0bf9107018105fe00a807700c609e402e80c90382009c0bf821684bf4324024804d02361d62118c2b706ba00f20bfc5d102fd085626790b283632f4401d417f8a7e4caa04ece3909924ef421b90c90092013408d8f751dea181404e8ee508e9032602e80c900ed05ee0bf817a83030b3c1bf8bd327a606c40b28f6907de097c16f82eb03024bba0c4c6cb038a011c4b740338066244c0c44207809e441c2f3821f0a9e153436285190b5d07a61de911d0222007404780e3068a4dea07cc00501f1057635884af05e9033e1bf83c720cd01962018c2280b326543b1401193e2133401d801106ca39d413a90fb1eaa447400b80ce802301644f8803b190e19440548c13099a31a46428153079216f40328c3902ba39cc2f6804f09a6146c63d8adb00223a6c32d83691a7505766438c850b7a054c63480a91826057462c406580b227c401d8c870b7a13340a98c69223a044401c808f04262ea202cc059223a044400e808f03d208c407180f300c907a64f884cd08fe0164088941524de447400b80cf0096146c1be81e9042a023c18383bd088a50cc0d38393040e0cd40b24215962e2c1458985bd08ad07a693782b90222023c88e804b003a27c42f6827b03d248dc11241a7877a49bc1e840cf86ca151c73a81bf088a0e7202cc47f019e085406784cd13e201641be82b9102e07a413d83e3095e0afc6378c8d204240fc1f987871fc61cb40d38c50857f1a041dd85250f721ed43d58799057e313c63684511fc50afe358901084f717b40c985b308fe0b5c258827b18de0e1c646427b89621a041dd87b90f5609ec62e8357068d09ee35886f5057e314a0f4cc5f1a8209ec631415189720b12067c47f13e243ec1b28593099a134c16b8c23068630b202fc3fb07f2073c80c815127c9016602f805908fe27c426682d703d215fc0ab80cf0b2643ec26985ed26d634ca0f4c1e918ae31741b290fa80b3017c23f844b00b213340f48c5d042b0cf473a41e988fe0b5c4f8837703fa0dbc2f68259191a164c6368e9b080619445328abb0dba2b0202cc3cb0afe017c23f89f106fa164c40b84cd019e08540f48fe30a820fcc02c42bf9a6609ee258827a83d3072c1bf83cb085e0afc73985ed095e1e6c0f442bf83ae310210ac47f05ae12c420182151a6609ee35882f4842b15fc02781fd0bda146c5058a110b0a2832067c4cd0afe11fc4f8859306fa31bc62980cf0d62013c0fe836f0bda09640db82bf0ca228cc0eb8c44819f15fc23f834106aa31bc62985bd0ca21ac42f68ae480bf11fc113835f042a0e0415c842f13e20df41df8593102e14ec18a82d7019e3fac13d803704064bc41aa805f0669016640b805884f731442c38c44819f205c61e8c6d06fe0f1c94d90670e560fcc13d80ce8703134c77c4215877a0d7c23f89f10b26085487d919f1eaa0b5ca198515066b0e046468c6d0bae0cd21c0c5c108ae3c74637421586be11fc4f88593099a0b5c02fc35f099a064c4f8805f097230ba02fc2270702323463686510806017c80581b5042a266202fc3db15621c2474d844f2422085402f438187020e1e2848403155e0f6c81d438198de0b1635885b305890df64f880a9182e306435884b9099a0bd4606435f88fe0d9473a90fb067b3d5413ac36513e21f348cf8274860b134407483e285330a6402487fa85eb0f2c2018509207e1e343c587df0f7e123c24a83b9020a3d6c2cb42e38d9619f42e486510ca60f0a0aec2190a82002e0ae800b1325049e361812705c50b1646b88b507b623a211dc435013608ea116c3c7045908061638200847b007c41a837d03723f241899170800f0ea40268037000e1ce2074c10109a617cc442895521220dcc21d824d01d2050a0fad26f03ea08f2126c1010e12051c74c91f322a508f690c940f098a34bc6968d270a7e307c0048d0283eb134c26290fb0b6649bc04d8bd52402090c126824b0b26023404790f9002e00e408c8909047a0b140fa83b5016a0bd416683051a92100c381878b0f5222246458ddb0fee3902182cc831baa385c3fb8e3c859b19e476687cb0f0a109416687031a32067c61142cd859a30a217ac10109a64d1c244931e858b084469d8d411e7212e4177866b0d4508f604d82c5047a07d469d8d4119a6302c0768cd4847b026c1628211047a0ed2162ccb119ea305467e8cfb2846337211ec0b5013608f42008cc30782101a11ec23d183233843fb8cc483b72d1459b8b2b01da2bc2054c0a9002a3abc001415b8a96152417f40c5a5324fd2054cf85018a45ec74e8035010602a42b285e9077e11a41f48995058902a601a80831d3a03148bd815b1d56020416e83a3043602a41f1415b8ad615c423981da82a3007c0a887fa818b3aac04082dd07463a742b783e3006a020c2b98f85043602a609c80c4810300d491982df075a02044f88d4081031b2c16f8e9d006a020c7558fe7036a056c17a83051a7602041b285650ae2) (ReplayFast.packedGroup 6 0xdbc87f80b51f0a111474884af009200e400f8017009e1f7428d94150136001c05f80610516462c067805b8022359401580271a9a0f1c90f83cd08061e3c9c687290a52016a0a9c3bd09ba490c071410b822200ec0868e730bda0ddc04d8007044e1f74045801d002e042c01980db01c605944f88447087a0ef4a198139034e0e4c8358ee700220482085c1fd0116012408685ed009e042c8c58ed502a5042e2f681fd021615e42a581e8821717b4045809b03fa0074027810b04b2448487f410b861a042a0a9c1e912e504866b28bc71806006c5f8410d843a048404740ef804e24fa061c4ff036903061f18247049639a404640bd811e08fc16140b187b602c48e48413117d02c620a84191171028620988f6813f060419340659bba08d48aa402b99c233143fb8cfe802713c400983c480232c0c9ff400d8bda467a005d04d22160232003c007184e03040a9803b021a307c614842f001606bc60e400b807630a40868c1f013e002c01b915f092e13a461185cd06fe0f1c05e400782a614fc01d8c290182001c04f817f00160434008802b09a643ec79e9107281e0b5c2d98c2f1606308c032837f078e039486c4007802230ac0868c1f185a027c0bc800d183a001c611406589720794107824d02024c7c18c870a80a30444028400b80ca004400580a10a823222050c00b00ca14f4616400b80ca30b405080c102ae170400540a19846027c032803b021a01341d4917307ce102c05880a080cb027c032803b021a03bc62c8aff169a50841448fd51e7a48942668d330ca2030c62940659e7a30bc00883cf0076133490d91071606489403283e3185212bc008865104d22b9455d867914f21234099895e80cb019401d84b918510196328803b099a486c91280c102fe0fcc03281ab1852194400881b1034622ac63541b19156319a0d1c62f09e2068c60e41ab8ca200441ed838315622b0c0d5840318d6319c278867d04d631120d5c03b0022320c63d84f10cfa09ac62540658076133490d922509a62ac40328c28834713a439c417f821a06aa0b9c1cb040a120a0abc10d183d054e0088c2a821b0044615809f099a043404f815518590436086804f007615fc0ab851b0346054c2da81b1190e19f40bf8c870ca205ca0d8c09f0b6a17bc470417f8022321c33e84bf0ca206b49a1817e835b2b1c9088ac48347308c0868157085e0b2a086c1a3043e06c400881ad0be20704109803b0056043460987ff099a3032086c1a3043e06c400881ad0be2070412482430076483410985b303be081c26681d5042a20ec33c8ecd0f961e5c086940718d108566b287ff18dd075676d9211244a11d454581d5064e00f461042078346087c0d88011035a134c2f841c1834606b4121821f036200ac60b8c8d03be194443981ad0346087c0d88011007648341218249191a00ac60b81df190a12e432881c126860e920e0ca1724220c2a0d1c7d921f2023404780170072012404f81c1035a179c0d8803b0b26013c2698193018e24240d18b0d190e054c78c865106ea473457041a383461ac425c865115a1068e0d18433187d070626981ad0bce06c401d8c6d191a3214484840f0e0906c65ea809e835b43ec04f41a3991a2dbc637418180da0b6a0bfc2e315ba18a456d4173952248445494155843e023c8ec85e700763cf41f882070b5904760d1825882370bb4256410f8b821504005c2190a12002a008c011013d03fe35884b91435033e3358e7a816702cc90d8a7c818300ac602403384a204841a2808e8057046c75780cf057200ac74e80c103f600cc34281cb00763e140d6928d185a14f42da855b07221f2a067ceaf013e3a740e5802b019e16cc2f385e3062a314c62b8d330a7e19f42ad87cb244200ec62c40cf813e00d404183e301fe043c1f98eaf013e467c1f18035010603942a9802b18a6315c29f80cf18b23e444968d3303760ab41eb410f813e0f8c74e8035010600ac0b285530726043c57f875128423cf470f8139026e06ec0b982c2821f027c01a83e3010603fe09687e8818300ac60f403394923492015c02b01823aac60e402b813e30ac0198f3d023a03fca1a91e101e2086c353802b186e32040878c61058e19fc1ab8a5b02722942015c11d1d52072c0198f3d23c250d407880e5007650341e792d90f9e3a040158201183500ce0608c1d1f0a00ec8f080ff286a3aa401982b901ca072c6158c2118360554642822d18d905562dd8200823b030460e411b815230aa060c2270152055470f40ad833e06846d6409d82020b9201dc09d015a00ea04ed187013a000c0608e39015a02740928f65024d030604e824f000502b60568165044e0a340c040ad899e046c04e80ad00063d7435c843701824c048c3812523363dd49278617215e3f82060c09d015a046c26790d7000502b608d84cf230e049493080ad06960d347bc40ad899e046c980943b2336498404e80ad02fe0892056d0c9002e04944f89187015a493c7ba8113072502b606080ad230e04947bb811d00f20606930811b2876027411240ad8182060408d84cf260200dc0d88f5d1e721ae48c383e7015a3bd414880490abd06c604e80028303046c267809d006e3f8c00184371eba0e4c1df86b9273903060bf80c1219105fe267811b21ae027464780028183133c08d84ab0d7e02748ef9260813b)) (q (ReplayFast.packedGroup 6 0x32030c40309022aba02dc3db153900f60048d3a8037006c26682788037006c01e803b051d00f60aa804f0036026c003803b1c2e38f403c851b00b635943c685090b7a194438e8537033e37541aa88e28037006c0aa82788037006c6b3401d806e4e6200dcd490136001c90f8787003610cc80b401b8032070c6c6804f00760b5c6d080cd02aa01e43638da70a3636a40798ade801b00740aa803d003a006400680a9003603348e78079030234f4353807b06ea2b5c05e82b3094604dc094806107c502f603d8375003a003403c91cf122602f406081bb07460b0a05ec07b001a00741ba8079239e244c7568e9d03760e8c09680bc80f703341138165001a02a401e804f27264e4200dc00d093a0072006c03d193e00ec00e8e7309a6003400d8ca0801b003400e401b992e007400c809b000e006c6768cad0866099403c8cf28037006404d800710ce006c657403d803a026c01d8155009e133428d80dd00f2033436380f7044e059406d8fd906ea00f42698019000e01ec6578cdb19ee4d5c676407b803a01e407b86510a7e026c01d8155009e133428d80dd019a1b1c113816501b63f641ba803d09a6001c03d8cdf138e33c203dc01d00f203dc2e4809b0076055402784cd0a36037406686c7044e059406d8fd906ea00f426984af000e14f41e586b101da01ec66c867d0de61ff484b880d2422202a01ec3e3099a154c003865101f6336c67b803d01c614240a48cbf0dbe0d5453840fb85ae12e446b86b119be100c5318ab30da6484446a40f7803a03740aa804f099a146c01d82d719fe33841228cf881bb154c066822702ca013c489849d239e01e401a8ead1d3a06ec1d180dd01ee090c11f824107c604dc1618fd90bfe182c1f293a881ef01e448980cd044e0594027809b000e023c095812d02520f8c06085b305863f640098b9681bb01e48e7849d0d4e033411381650076013c06e808d011e0124095812d025203041618fd90c1a0f948b140dd8486090400840db83b62d0206ac6090c1618342248fe080f7006404d800719520524659401d803a09e41cf80e101aa01ec06d8eaf0b6600647568e9d07de03940e5824305be43e409182010319036e0ec814b0136422400340d5873e026c003807b003a16cc06e407b844e059402e80d503fe013c0fb92ad1fb20a241ba807a81ab007402e8019013600d47a791c105be09e40b8801d00ba00d47a791c105be09e401d80191d5a3a7407281cb00ee0c3c04bc6850a7e0b1c3a087d30f7615749db845e810b00640e440218d9219bc5b0401d8152017200cc0fb02221fa48c9803b003a025c042809b01b61f6494a911f241a19b400c83af1212008406a40db803a04443f4800281ab036c10b4097812e03543f680f703f6475206ac0d5003a017206ec2d10026037207dc085003a026c003803b1f0a04448c9825d052a04ec3f481bd05b1035606a8097003a005404d8007004e0214113816503fe085c13c85c908560ffc7f940d5812e007400a809b000e021410b802700ee10a413c40978222035407d926c80431f641218247223e008400c811101ea092409e8097013602fc1598177058202d4042803b252a1d9c00e929f05ce09fa067c0cf27fd036e26d80db153e1b5454d40db8d9e1b8454e40d5803a000a042c01d02220dec3f4800301ea13540a1407b83ee4ab408e40618116023c00b82430109016e71e92771c2d007603c801c807b0d2467b4033896210bc077401d803a087c088808e803b49bc02d810d00761b1c0858153003a17fc30486a10222023c12486470931007603d804f00b6031c086829f0076133416b815324de1b1c08580d509723e140888375011e090c0b783db003a43fc35380330932480c91282ab007a506c4fa89f7082e23ea00ec10d021600ec363805b24de054c06a8111223a007425c837502de018422383db011e090c00b82b3026e036c083929f055a0e320b7c11100a205143538e9905dd035602d84cd007649bc2d9810b1f0a0444047821301aa38d46768e0f1c6e077c9ee40d580b604440478243223a00741ba803b02a649bc08686c7021605bc1ed806102f204f487f80d50d4e34ec1d08a6113fe0b8452a4179821a044488e801d00b6018422383db011e090c00b926f056604dc06d8107253e3bb41c7416f822201440a286a71d320d4a0abc6510a1206b20a9c4cd007635946b58d4d0216044404782130ffe35a208fc04d270e0e9a079c6b1080605bc9b540e399b60d242848cbf06aa2a441ed8ac480f7012408f808a80b7089c0b281110116007400b83e300b601ec355846f072501ee02d8111011e022c1f1801f002e007402787dd0a36043401d86c702160e4c9128061077a111c27382ad01c6036c0798139026e01ec1f2863b1fb20b0c11f833a81c7044404583e300b6005c086804f0fba146c1c9810b003a023c0308447055a4894024809b01aa041c1b790ff23620cb411f89be80c3038c036937a80b7042c088808b003a054c74883e30fba043401d86c70136001c1f083bf2496111c1c18f8500b6036c07981390d4e00440909051204a084419f405b8076044404583e3021600740a9924b1f0a1f7404d83bf1d2212bc01c804f0a3650540868007020e0dbc87f80b500c2180c27c83592242016a030c03b0222022c1f1810b003a054c1df810d020e) (ReplayFast.packedGroup 6 0x1e6000804522be0fcc79e800d06aa133401d8261000e013c6998b9d174a00fc22a870280d3011401b8f3d001a0d548af83e3018e0dc4883803b284209cc1b5817d22e20144990814f011602340c0812906c2166c194843f07a5013e0d08424808b000400683710032120c01d800d099a3cf400c826105ae0dc4022800106e2441c00392031d323a8c908814502220604039820d10a90116000820d045100f600082f8806700dc41a402587e20c1c047401b841a120c114401980023ab4072917b001a3c241f1922505463a740e580a90076387c0788eaf07de094c3c48763112204ac1528018801b000401d800d01523a8474e917b1d5a0f6c0e5846f01ca387c07883ef0272441c79e835504a62c0c9ff80199aca35040548d5f1a2635a42178096801b000400680e50076098400384d3027246dc8838f3d025a1f34581808b002e007c01c838f07260f6c9128019132a50441f289df04ae07a49ff81031a66006c18e817b032e072c010caf31e7a328a00dc073000d003626b803b001a0f6c1c7838b002e02342cd83bf08c2265488e8762801b00ec006915f234a0e4c00b84d300024134581808b05ae447409981310302006c4ef8547041a120c4108a8d03ce0ad4192401b8a9a198a008c6110a9e277a006c00d0c121854308836113290036000801904ae00ec13084d307c2441c3e6919f28220f941c292251606277c0f4801b001a000488381810f9a50841448011041e09cc07e832880230004144818102f6007c045813300220cac69981e31a82019411880d680370004106848310420bec0f140199cea151c23083d0801b0a0c0dc92d080130834000c03b00360084000800900f217b487d804f06ee026c28d800d06ea0dbc75181b700790036113816500360084004800106ee01e42c985ed21f60334027809b000e00340db865b1fb209642ff8609024207f41fe400d80360084000804f00120ddc28d8019019a060403c85ed004a3a6c158803303fa0c9419380e50cf201140068d651ac640cc6a3400d801a00040048e73095e026c003842f01de11743d88785243e075c68c40458042000400480790bda43ec73983771ab2357c6a2815d1ab900ce03480010032002406681810bda43ec00d800d00ea026c003810321622a3402282a90cf234ec0198d3880d3000400480790bda43ec00c8221008b000400485ed21f600640068075151a040c066818100f200441ea402580420024000804f06ee146c03c85ed21f60da40129433007b002400085ed001a01d400c8103151a149a012c0210012000400c80cd030201e42f690fb1ce60ddc006807502062a340128edb055234ec6a08d3502ba34fa012c001001217b412c856902b10086266800080370024000822702ca17b47398fe3095a046c335801b00f23efa00dc001001239cc2f6811b1fc607e4956804f23160f947ec4001807600241bb8003007a4a6402680850036089c0b2800d00320cbc947802521f21f74027828906ea00840c08069017201141d38eb71fb64fdc8878023077e180c1c2865305a60b7c13e80e700f6128c0008571047e056203dc46502521ad2022c00906ee000c1138165007a0cbc1ba804d251e008405c801903020a243ee90f92532021400d800d09423f5420583bf05a6181416f82e704fa194c07382a9025246dc161823f015d00f600d80e100120ddc1118237010a10cc00483770006003404d800702ce487c3fb82650f1e02d410b85eb270a021c07281d70a8202ac16f4025a2e64f6487c87dd0942011200dc00906ee000c1138165013642b47f183f709fe3ce40fc804d018a119c13b4009804a0024009c03b046d0026009803d004a006c04d80070a7e00240b340138fba089c0128165065e0a248ec800321f2013423f801b0136001c034807b077e12841d38eb7004600dc11180e10b6a004a03dc04f09c2047a034c04d0d0e168201ec0190392009601e81550076006406a807b007a055401d80790b26133400d80190136001c034853d004a35946a689c7014900961138165009e03347ec8289099a00ec006809b000e009c00c853d0b6e009404e82a71a76351c5c5853524be10c410993751ae500962db853d095e133416b800d00ea006435880bd004a35142828f6b0fb61ee43d880171e2a485c492880909d2256a05ec6b101e6155a03dc03d099a055400d80690a7a0f8c027851b00f200ec03d8d65013a12fc33e81571a8d027601d8d5880f7164c16b80190136001c03d809d26d602960048d9e813b164c0a88e1480f7164c04d80070962271c9c08d4c80d300f426681550076006c6a5853f1ac6006404d8007138e00246ce403d80d213340aa8d4b00360554034803d085a00ec29f809b000e08cc6b1403da1f616cc03c84cd0076003404d8007004e0efc29d8d4b007e01ec01e81f3013a002407383b11ac9027600c8d10807b006404d8007007a361203dc3bf1f4243ec2d984d30076133404d800d06de0ed4080824d014a02fc15e934721a60e0c92b82cc80d3006c29e90fb0b6601e4266807b013a003404d8007004e07cc0348fbd1e4d01a6006801900d1027603d8019019a06042698155007601e42c984cd044e0594027801b001a01d40ef81f5017a03fc5de809d1a7502f65e38d41013b02747ec407b8036026c00392770f0e1cb404d80072676))) (q (q (ReplayFast.packedGroup 6 0x133416b800b007e0e0c022804f909e21342098417082a2144407885909ae3a62022c00100421d4475f87c903cd00fe000884b0ea2219200fc01f0002133400587cd1db200ec16b8f3d004a3a440df8d33007e009c27481df0b9214fc727403f800205a401d8b4d1bee37945d58ba70972487c20183c7007e5084328878b15822ac41cd82a115721ea435986af09a602dc283850b113e1c6c1368df2803f007c01cc001008a00ec00584e9099a00e416b804f09ae27c41ef83e31bca37dc1c185b3243e100c028c5090f1a2abc552871d083e14ca027c0010076133401c804500a6002c7488d33009e378c6fb86510b7a40cc27f807300f1013e000803b004a34cc35884b90ca24e5402d807e808b000401d8053001637ec6fc84ff018613344f88db71bce0b5c748825b1a65007e00f80011a61007e0008553004e002c274853d099a007c7d084d321f603a493783830b6634940ef85590fa63e2403e80e501ce11dc6bc842d1715007e000803b099a0b5c01c800b09d2007c26b83e30b6601146f08df11bea052403082ca808b000429e803b004e0a9c692837300a201144e38d26808b00046f193571afd007e00085531a6617cc012801f124a1f2c3c281090b6e0364975401f800237840768df0802f105c4d7400da43e49dc67b400b8002002c00b873907b600342668039006e457c0228261137e00843e489bf22be007c0ba848b0a3e4a9a022d2031d6a01a200bc00b09ae0004027804504c206d400684cd0072002c4df81bb24064894751865324220e4c30080170116023488e812d24161f441048134809f000413081b5001a133401c800b07b60e2c027922521e5013e00083db036a00e438390f2808b000413081b5001a133401c800b008a0f6c1c590f30e0e4892022c00104c2001c0d081b5001a133401c800b137e0114826808d044a0a1c26b865a808b000400684cd007226fc005801700960e4c92a8405050a08941154039a646146c025808c806b00040548e1e801700040068261000e0f7c1d4800b0c8e0e6401c8035009e00045ce8bad170a14d45d54035800200e41ef826100160e64324800d07c60ea40c985b3000e017c5ce8bad014e00d201cc00104c2002c1cc86490c8e0a6c14b83e3001a00dc01c86cb0be61fec02b823d00f500e600083df04c2002c1cc8647053a193400683e30752064c00380391a662e745d685e90a122eac29e925f042602348b891b102e900e600083df04c2002c1cc8647001a0f8c1d48193000e068431c40358c9a01e428489b5083226c2005c001001a0f8c005826107be0ea42f48083006a017c022844f006e064c00381a10c722064010803906ba08f4884857104060944164405f800217a40c98007036a0684428885d0c72480c751865b2422211442482a110b609c417b8764806b000400683df07520f8c00585e9010634cc02f80348107164c097812680bf000400583df001a0f8c1d48193018e457c02f85e9089e00dc130808300d2099c02b81610ae2012c152897d0479015e00080568107000400683e3001601142f4844f006e098440c802100720d7411e910900f715c4152403587c6002c2f483df075200341308073006901e61a8927680e700046998007033e02b46db803b0b260b5c0798afc806b0f7c1d4803500760b5a01ac00107be09840da83e3001617a400683a9032600d49128638806b00040da8393002e1fec143865b1359007e77a81252435006600c88f88037108420d89a88033028447a400b80020f7c130800b001a0f8c2f98019002e00d41c2904d01161fec241820d266a02bc38487010036480c019401b84a2007a00cc001001a01141ef826100160f8c2f983a907263bd400c820b1d3a019400d828504a208a400fc00100ca082c00392030e121c0403988548037495411440198002003402283df07520e4c77a800b0032022c04687fb03160a1c011925527c6020c00d40198002003400583e30be6012c00f828506da0894047801900f20834019863b01d20eca03cc0011c3d00ce92d809e803f000402283e30be6031c92a829f003225f403d40198002221431983b28017000400683e30be6031c01b915f0032007c022803324aa01a403c800b00963f2414f8313063e01ee95f8711069e023a03cc26707d60ce404c4069800205f48b8814d0ff500ce000828704e645c43fd401f800200648af803707be00341f183a90326031c00f80450066020c107805795463f243fd40338066015c826404580020a62019c29f009650ec0ca93e32215007e000801922be00dc00683df07c617cc1d48193018e0a1c3fd801f22e23f2416a80330c76083c75683210e2201147cb83b6808b0efc96d83f4803300048af800d07c617cc1308a5f10323ad4010835d03720adc00c80392212083c13780011d5a457c00683e30be6028c388803b05e500e60008021001a1fea010c04b030a023200cc0011d6a20641f185f3050e0adc15882bd0ff64424000803b060a051c1918995128100360008261000e00ec0068019220e3cf41f187cd1606031c0228197036a3a6c52f83990f920d740dc915f122a0adc088814701ca16444ca8763077e166c04680392212072c4c682a500410116000800d07c6031c1b88019008a00dc8af8079284201a437f8fcd041e3ea4157900d223a4c9c0a383610205) (ReplayFast.packedGroup 6 0x45c2cd83bf08d2119c0ff83630146479a003c007012e00241c983fb07f200ec006800b00ae010402386cb1212003c937808b011a0c1c08b8011013225b401185a909ca0bfa007c6cb00d200ec020800f010e024c140920d0121002600380970076003400580570706001475d81130812004c012802f00121b2c4844013801a044c02087cd24de022c26f81171ef5002636580690076003c36086b115ca2afc20a8aac800f00ec006800b00ae00b41c6838f00da001c1fc8013001202744fd4013811e002c020800d0066009403d87cd0132057c01e400d801602a40098017001a0d9403e8222802f002c03f800d06ca00ac014800d06ca01a4020800f006601ec0b384030062071c01d8fe324361424462401380160172006c00b001a004c080869f002e13bc9b3843b087215d427d84f505fd005e00a803b001a1a7c2c7802b07f20fec0ad857507060e249d080288027007400681010026005401582dd01021a7c00d93670fe615d41018e9109d24ffc00b80f8803b00ec00980150b25006e0068013002a0b74040869f244a4ffc07c829500fa078200bc29503c203ac0d082f10039004e00a800d0d3e004c01d84fd22a6255426a91f308761c4c03c86c880270dcc006c00b0026002c054805900ce402c02784f509f60b7c00a805b002e003426a8e912276011430781ce801b402c0548059002e003402080311e520e34861801b0af1005e145829b002e1baa033c0a9002a00ac038806701a20a4c087811480e3016c03882df002a01641c184fb09ea135402282170c960a4c8198114808b00ac26a8217008a0d5c15d83090ca213bc53940718152191c03384d51d21019e02c8575009e01c48af405b87c6032c054801508fe016410b891f00b6019c2ba804f00e301c4861406788fe005402d838307124e848e3921b02ce40f4111405b923e11d494081d1087613ec141865900cd016602c869500b600ec10b80cb046d016e1f180598d2a016487d821680b343ec02c868d0d2a118c73a803b0d8211c4236869b01520b7c02d8fe304fa006c04a943d008a0ba204ac02b05be0d5c4f989db13da16241114059a1f61a6c34a849f08c611c423682df01523f8c04a8e75008a01640188069001e0e4c3588573145d01660229211012a00ac00681a100b214744e78921062204cc18080df066500b60168f4e814725f41bc8fd8806b0dfc1e3853f20fa3d9c3c392c6803300d4757800b01423e141f782df286a039403b8019039102860058278813f4fdc94b409d801600ac0e98278801305ac004401f850e0a1400f409b878e41da029c053075d01be02980be801b014c006400780de001a036c06d000d025e1d58006811f02ec00340318062001a016c02d000d0106020800680ab0154015401983ba0062043c47f030d00760e6874a800b001400e40859d120182041ce8d00c101fe3ea800680fb27bc030407ba2360c6a03cc119066d01ce3e380608087010c0154071a55e2d1a036c04100e10006000802a80d300ec11d40458d960112032c04d2291018e0d08061801600aa02bc5b300ae011a02fc01505f901560028007004e00ec02a8f32800300040f6405b8002034a02cc0010311015e00081a8805f0004017400f8002003a02ac0010899014600092ec809f000446c40478002098a022c001038900fe0008a56807b00047324039800219ca019c001008d00ae0008062804b00042fa4021800217da00fc0010449006e0008208802f00040d9400d800206d2005c00d1d3a072c90c803f0002005c266800d1d5a039474e81cb1d5e3e141f7803b2432001c00584e90036349400f8df11bc235f490f84330f1e14fc055401f80021a146968d27243e12c41f6401ba432068400340198862025a00bc001001600641c1803b099a0b5c90c800d1d3a1d4405480070036005c0d080011a5d006e00c800d1d5e0fbc75680a90076135c1ed8139037600943538054803300040068eaf1f0a3ab4054803b07be0f8492884d7025a016444885f2801b000401d800d07be135c01280211ede002c3e682d7220e00647488fa12432001c00f80330056114c00d850106b20c5a019c001036a05b43a887c9037214041ec82b706b20194019817321fe023c0368ef6805700ec4d189a71332105420e899711e6095409889a512a61b342468d648043000400c800d07be135c2f983e08033000401d800d07be135c012800b07c23a4490c8007003e154c27f80c3099a0d9c2b6801905ae001c4d189a7134a2664366841d00550036000803b2432001c00f800b001a0084667803909ea09d473a40198002001c22984ff0342333a006c00100164864003801f0032114c28085530076003474880250036172401e84d307b60d640cc403d801a002c74883a900760b5c1c1805707c5003626b83e30b6600041d4800b1e7a471c26b9219000e007c00c803d00760b5c1c184e9004244e466880510019008690c80070342006200dc001034234ca00cc00100760ea416b800b07064864003801f009e01140108f0f0f9244e40c84017935a18ac74b80190036005c4d5401f803e014c0d0804480af02c446188b7083e2322022c0010076133416b800b007e011442580211d7e1f242138810808b000401d84cd05ae002c1c1804f00423afc3e481b9056e1ad40c7819d07b608bc463403f8076)) (q (ReplayFast.packedGroup 4 0x9e400c802b0cfa01740f5853f00a9000e0008002800f000403b400581520062000c03b000e002c0078009002600041fc801f0072102c037809f001a010c0038053004a495405940018026000401b80111e52002c00481ff001e00ec0068005072613e47498025005e4a5c3658f11241a3a443c0805126fa033a009c001006e0044794800b03fe3ce4009839309f23fe2009c011000e002c00481ff001e000401b83f9002611bc07a801f007201bc04c8ae92215004e0058009001a00ec021800f002613542368021008e483400f875b0331004e1fc8011000e002c00481ff001e000401b801f007201bc009809922161dc408c81408027044409f4011801600040268005001e022402580490012001c028801f00de0514237813c8013002c0008011009a0aec0044011800200dc0058f29002200260ff80088023000401b8f291d5e002c02f800f1e7200ec003800d2532069402b80111e224c9c01183610726057c0b1806312dd004694c929700ca168c7fc400fa1f23abc005800d000e018401d827900ba08dc28681668013002c003805306b50006005803b00120004757800700c2017411b80e10fd6066c747872b04261e1490f90f902cd002600680a0800f00c40208f29001a002c004839307f6001c019802509aa1f34045808d007e) (q (ReplayFast.packedGroup 2 0x10bc064809d04f2059c0e4837f0135000e0058003001b001402e4003800e000c0078015001a0104034807f011a10bc1098279006a059a006c03b046e000c006800f80ea017a006c009000600547a4872f1e0210bc013803b00ae09e40f8823900c6020c2588073066201ac0f74009801600040c1800100ee) (ReplayFast.packedGroup 1 0x1600ec00081830012000c002802f008e16cc006800f010900160008007000a010403f808d0116084c08280690222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29542 : (runProg 6 (evenMask 217) (s29542,get4 s29542 0) p29542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h71 h72 h74 h80 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3979 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z5473,Z1138,Z1138⟩,⟨(R u44 Z2172 44),Z6710,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2931 121),Z7702,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4834 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),(R Z5763 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2385,Z6873,Z2385,Z2385⟩,Z3174⟩,⟨⟨(R u80 Z713 80),Z4959,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1518,Z5986,Z1518,Z1518⟩,⟨(R u98 Z2587 98),(R (R Z7174 u10 10) u74 74),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3301⟩,⟨⟨Z935,Z5348,Z935,Z935⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6286,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2807,Z7340,Z2807,Z2807⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4753 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1193 71),Z5496,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2236 44),(R (R Z6753 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2947 57),Z7803,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4855 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,Z5789,Z1394,Z1394⟩,⟨Z2421,(R (R Z6915 u10 10) u74 74),Z2421,Z2421⟩,Z3205⟩,⟨⟨(R u71 Z764 71),Z5084,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1545,Z6054,Z1545,Z1545⟩,⟨(R u52 Z2649 52),(R (R Z7212 u10 10) u74 74),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3351⟩,⟨⟨(R u52 Z1008 52),(R Z5378 u36 36),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6470,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2841,Z7389,Z2841,Z2841⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4784 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1229,Z5594,Z1229,Z1229⟩,⟨(R u101 Z2316 101),Z6794,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7852,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,(R (R Z4874 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1430 91),Z5836,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,Z6956,Z2449,Z2449⟩,Z3258⟩,⟨⟨(R u80 Z826 80),Z5175,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u91 Z1585 91),Z6096,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7247 u10 10) u74 74),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3449⟩,⟨⟨(R u21 Z1057 21),Z5404,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1959 37),Z6592,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u52 Z2866 52),Z7531,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3756⟩⟩,⟨⟨⟨Z175,(R (R Z4801 u8 8) u72 72),Z175,Z175⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5715 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2356,Z6833,Z2356,Z2356⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z669 u69 69),(R (R Z4894 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1502,Z5867,Z1502,Z1502⟩,⟨(R u121 Z2525 121),Z7008,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3275⟩,⟨⟨Z914,Z5313,Z914,Z914⟩,⟨(R Z1632 u16 16),(R (R Z6209 u10 10) u74 74),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2780,(R (R Z7284 u10 10) u74 74),Z2780,Z2780⟩,Z3547⟩,⟨⟨Z1106,Z5439,Z1106,Z1106⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6628,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2889,Z7654,Z2889,Z2889⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1142 u85 85),Z5481,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2217 u108 108),Z6719,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2935 121),Z7773,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z343 71),(R (R Z4840 u8 8) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u91 Z1381 91),(R Z5774 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2394,Z6881,Z2394,Z2394⟩,Z3181⟩,⟨⟨Z740,Z5021,Z740,Z740⟩,⟨Z1526,Z6006,Z1526,Z1526⟩,⟨(R u52 Z2600 52),(R (R Z7180 u10 10) u74 74),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3308⟩,⟨⟨(R u91 Z971 91),Z5359,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1758 98),Z6366,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2815,Z7364,Z2815,Z2815⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4759 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,Z5502,Z1206,Z1206⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6759 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2973 121),Z7809,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),Z5793,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2432 u103 103),Z6923,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3209⟩,⟨⟨(R u80 Z804 80),Z5091,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1549,Z6066,Z1549,Z1549⟩,⟨(R u52 Z2656 52),(R (R Z7230 u10 10) u74 74),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3359⟩,⟨⟨Z1026,Z5382,Z1026,Z1026⟩,⟨(R u98 Z1845 98),Z6482,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2853 u103 103),Z7396,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3697⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4788 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1236,(R Z5612 u36 36),Z1236,Z1236⟩,⟨Z2325,Z6800,Z2325,Z2325⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z642 u5 5),(R (R Z4880 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1461 21),Z5847,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u80 Z2465 80),Z6974,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3263⟩,⟨⟨Z830,Z5183,Z830,Z830⟩,⟨(R u91 Z1592 91),(R (R Z6172 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),(R (R Z7262 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3489⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5409,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z6606,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u52 Z2870 52),Z7537,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3799⟩⟩,⟨⟨⟨Z182,(R (R Z4805 u8 8) u72 72),Z182,Z182⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5735,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2362,Z6851,Z2362,Z2362⟩,(R u121 Z3136 121)⟩,⟨⟨Z680,(R (R Z4900 u8 8) u72 72),Z680,Z680⟩,⟨Z1506,Z5872,Z1506,Z1506⟩,⟨Z2541,Z7014,Z2541,Z2541⟩,Z3279⟩,⟨⟨Z921,Z5320,Z921,Z921⟩,⟨Z1643,(R (R Z6222 u10 10) u74 74),Z1643,Z1643⟩,⟨Z2786,(R (R Z7291 u10 10) u74 74),Z2786,Z2786⟩,Z3574⟩,⟨⟨Z1110,Z5452,Z1110,Z1110⟩,⟨(R u121 Z2096 121),Z6662,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2899,Z7661,Z2899,Z2899⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1146 u85 85),Z5487,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z7784,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4844 u8 8) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1385 91),(R Z5780 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,(R (R Z6903 u10 10) u74 74),Z2404,Z2404⟩,Z3195⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5029,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1535,Z6022,Z1535,Z1535⟩,⟨Z2636,(R (R Z7186 u10 10) u74 74),Z2636,Z2636⟩,Z3313⟩,⟨⟨(R u91 Z980 91),Z5369,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6390,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2829,Z7371,Z2829,Z2829⟩,Z3661⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4766 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1219,Z5506,Z1219,Z1219⟩,⟨(R u37 Z2285 37),Z6765,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z7816,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z5820,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2436 44),Z6929,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3219⟩,⟨⟨(R u80 Z810 80),Z5116,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u27 Z1558 27),Z6078,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2665 52),(R (R Z7236 u10 10) u74 74),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3376⟩,⟨⟨Z1036,Z5392,Z1036,Z1036⟩,⟨(R u37 Z1879 37),Z6500,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2858 u103 103),Z7506,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4792 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1248 u72 72),Z5661,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2341,Z6805,Z2341,Z2341⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨Z648,(R (R Z4885 u8 8) u72 72),Z648,Z648⟩,⟨Z1483,Z5851,Z1483,Z1483⟩,⟨Z2475,Z6980,Z2475,Z2475⟩,Z3267⟩,⟨⟨(R u65 Z872 65),Z5191,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1606,(R (R Z6190 u10 10) u74 74),Z1606,Z1606⟩,⟨(R Z2748 u85 85),(R (R Z7267 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3517⟩,⟨⟨(R u21 Z1098 21),Z5413,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6617,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2874,Z7545,Z2874,Z2874⟩,Z3816⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4809 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1330 u10 10),Z5744,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2371,Z6857,Z2371,Z2371⟩,(R u121 Z3143 121)⟩,⟨⟨(R u80 Z699 80),Z4906,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1510,Z5956,Z1510,Z1510⟩,⟨(R u52 Z2554 52),Z7025,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3284⟩,⟨⟨Z926,Z5324,Z926,Z926⟩,⟨Z1647,(R (R Z6230 u10 10) u74 74),Z1647,Z1647⟩,⟨Z2794,Z7312,Z2794,Z2794⟩,Z3596⟩,⟨⟨Z1114,Z5462,Z1114,Z1114⟩,⟨(R u121 Z2109 121),Z6672,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2906 u116 116),Z7673,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4746 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1152 21),Z5492,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2229 44),Z6730,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2943 121),Z7789,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4850 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1390 91),(R Z5785 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,(R (R Z6909 u10 10) u74 74),Z2412,Z2412⟩,Z3200⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5047,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨Z1541,(R (R Z6034 u10 10) u74 74),Z1541,Z1541⟩,⟨(R Z2644 u116 116),(R (R Z7206 u10 10) u74 74),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3317⟩,⟨⟨Z995,(R Z5374 u36 36),Z995,Z995⟩,⟨(R Z1786 u36 36),Z6450,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2834,Z7376,Z2834,Z2834⟩,Z3668⟩⟩,⟨⟨⟨Z88,(R (R Z4780 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1225 u8 8),(R Z5546 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2307 101),Z6774,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),Z7836,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z4869 u8 8) u72 72),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1426 91),Z5829,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2441 44),Z6950,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3240⟩,⟨⟨(R u80 Z819 80),Z5134,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u27 Z1565 27),Z6090,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 (R Z2673 u36 36) 52),(R (R Z7242 u10 10) u74 74),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3441⟩,⟨⟨(R Z1040 u116 116),Z5400,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1885 37),Z6580,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2862,Z7513,Z2862,Z2862⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4796 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1253 u72 72),Z5677,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2350 u38 38),Z6824,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z660,(R (R Z4889 u8 8) u72 72),Z660,Z660⟩,⟨(R Z1498 u85 85),Z5857,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2482 u108 108),Z7003,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3271⟩,⟨⟨Z904,Z5282,Z904,Z904⟩,⟨(R Z1627 u16 16),(R (R Z6201 u10 10) u74 74),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2776 u38 38),(R (R Z7278 u10 10) u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3524⟩,⟨⟨(R u21 Z1102 21),Z5417,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6622,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u52 Z2878 52),Z7560,(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3821⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4826 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1356 u74 74),Z5750,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2379 u102 102),Z6862,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3158⟩,⟨⟨Z706,Z4945,Z706,Z706⟩,⟨Z1514,Z5974,Z1514,Z1514⟩,⟨(R u98 Z2577 98),Z7030,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3291⟩,⟨⟨Z931,Z5338,Z931,Z931⟩,⟨(R u80 Z1651 80),Z6264,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2803 u102 102),Z7334,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3613⟩,⟨⟨Z1134,(R Z5468 u36 36),Z1134,Z1134⟩,⟨(R u98 Z2148 98),Z6688,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2910 u116 116),Z7680,(R Z2910 u116 116),(R Z2910 u116 116)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4023 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1139,Z5474,Z1139,Z1139⟩,⟨(R u44 Z2175 44),Z6712,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),Z7721,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4835 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1378 91),(R Z5764 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,Z6875,Z2388,Z2388⟩,Z3175⟩,⟨⟨(R Z722 u74 74),Z4962,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1519,Z5994,Z1519,Z1519⟩,⟨(R Z2589 u116 116),(R (R Z7176 u10 10) u74 74),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3303⟩,⟨⟨(R u27 Z941 27),Z5350,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1752 98),Z6354,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2808,Z7344,Z2808,Z2808⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4755 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u71 Z1194 71),Z5498,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2239 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2952 57),Z7805,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4856 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z5790,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2424,(R (R Z6916 u10 10) u74 74),Z2424,Z2424⟩,Z3206⟩,⟨⟨(R u71 Z765 71),Z5085,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1546,Z6056,Z1546,Z1546⟩,⟨(R u52 Z2651 52),(R (R Z7213 u10 10) u74 74),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3352⟩,⟨⟨Z1016,(R Z5379 u36 36),Z1016,Z1016⟩,⟨(R (R Z1813 u97 97) u103 103),Z6471,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2845,Z7390,Z2845,Z2845⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4785 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1231,Z5596,Z1231,Z1231⟩,⟨(R u101 Z2317 101),Z6795,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z628,(R (R Z4876 u8 8) u72 72),Z628,Z628⟩,⟨Z1446,Z5840,Z1446,Z1446⟩,⟨(R u44 Z2452 44),Z6957,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3259⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5177,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u91 Z1586 91),Z6098,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7257 u10 10) u74 74),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3451⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5405,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z6594,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2867,Z7533,Z2867,Z2867⟩,Z3763⟩⟩,⟨⟨⟨Z176,(R (R Z4802 u8 8) u72 72),Z176,Z176⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5725,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2358,Z6837,Z2358,Z2358⟩,(R u57 Z3116 57)⟩,⟨⟨(R Z670 u69 69),(R (R Z4895 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1503,Z5869,Z1503,Z1503⟩,⟨(R u121 Z2529 121),Z7010,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3276⟩,⟨⟨Z916,Z5315,Z916,Z916⟩,⟨(R u80 Z1635 80),(R (R Z6211 u10 10) u74 74),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2781,(R (R Z7285 u10 10) u74 74),Z2781,Z2781⟩,Z3550⟩,⟨⟨Z1107,Z5441,Z1107,Z1107⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6653,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2893,Z7655,Z2893,Z2893⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4727,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1143 u85 85),Z5483,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2219 u108 108),Z6720,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2936 121),Z7774,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R Z4841 u8 8) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1382 91),(R Z5775 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2395,Z6882,Z2395,Z2395⟩,Z3188⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z5022,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨Z1527,Z6010,Z1527,Z1527⟩,⟨(R u52 Z2604 52),(R (R Z7182 u10 10) u74 74),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3309⟩,⟨⟨(R u91 Z973 91),Z5361,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6368,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2817,Z7365,Z2817,Z2817⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4761 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1210,Z5503,Z1210,Z1210⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6761 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2974 121),Z7810,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z5799,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2433 u103 103),Z6924,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3210⟩,⟨⟨(R u80 Z806 80),Z5098,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1550,Z6068,Z1550,Z1550⟩,⟨(R u52 Z2658 52),(R (R Z7232 u10 10) u74 74),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3372⟩,⟨⟨Z1027,Z5383,Z1027,Z1027⟩,⟨(R u98 Z1848 98),Z6484,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2855 u103 103),Z7501,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1240,Z5636,Z1240,Z1240⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z643 u5 5),(R (R Z4882 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1467 21),Z5848,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2469,Z6976,Z2469,Z2469⟩,Z3264⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5184,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),(R (R Z6178 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),(R (R Z7263 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3491⟩,⟨⟨Z1095,Z5410,Z1095,Z1095⟩,⟨(R u37 Z1972 37),Z6608,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2871 52),Z7540,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3810⟩⟩,⟨⟨⟨Z187,(R (R Z4806 u8 8) u72 72),Z187,Z187⟩,⟨Z1307,Z5736,Z1307,Z1307⟩,⟨Z2365,Z6853,Z2365,Z2365⟩,(R u121 Z3137 121)⟩,⟨⟨Z681,(R (R Z4901 u8 8) u72 72),Z681,Z681⟩,⟨Z1507,Z5953,Z1507,Z1507⟩,⟨(R u52 Z2542 52),Z7015,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3281⟩,⟨⟨Z922,Z5321,Z922,Z922⟩,⟨(R u80 Z1644 80),(R (R Z6224 u10 10) u74 74),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2788,(R (R Z7292 u10 10) u74 74),Z2788,Z2788⟩,Z3575⟩,⟨⟨Z1111,Z5457,Z1111,Z1111⟩,⟨(R u121 Z2100 121),Z6666,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2900,Z7662,Z2900,Z2900⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4742 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1148,Z5489,Z1148,Z1148⟩,⟨(R u44 Z2224 44),Z6726,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2940 121),Z7785,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4845 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1387 91),(R Z5781 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,(R (R Z6905 u10 10) u74 74),Z2406,Z2406⟩,Z3197⟩,⟨⟨(R u80 Z753 80),Z5033,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1537,Z6024,Z1537,Z1537⟩,⟨Z2639,(R (R Z7187 u10 10) u74 74),Z2639,Z2639⟩,Z3314⟩,⟨⟨(R u91 Z982 91),Z5370,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6394,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2830,Z7372,Z2830,Z2830⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4775 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1222 u8 8),Z5507,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2291 37),Z6770,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2978 121),Z7817,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),Z5822,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2437,Z6930,Z2437,Z2437⟩,Z3221⟩,⟨⟨(R u80 Z813 80),Z5123,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1559 27),Z6080,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R Z2668 u36 36) 52),(R (R Z7237 u10 10) u74 74),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3378⟩,⟨⟨(R Z1037 u116 116),Z5394,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1880 37),Z6570,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2859,Z7507,Z2859,Z2859⟩,Z3743⟩⟩,⟨⟨⟨Z141,(R (R Z4793 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1250 u72 72),(R Z5667 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2342,Z6820,Z2342,Z2342⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z651,(R (R Z4886 u8 8) u72 72),Z651,Z651⟩,⟨(R Z1494 u85 85),Z5852,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u80 Z2476 80),Z6983,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3268⟩,⟨⟨(R Z878 u85 85),(R Z5198 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1608,(R (R Z6192 u10 10) u74 74),Z1608,Z1608⟩,⟨Z2753,(R (R Z7269 u10 10) u74 74),Z2753,Z2753⟩,Z3519⟩,⟨⟨(R u21 Z1099 21),Z5414,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6618,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2875,Z7554,Z2875,Z2875⟩,Z3817⟩⟩,⟨⟨⟨Z191,(R (R Z4810 u8 8) u72 72),Z191,Z191⟩,⟨Z1344,Z5747,Z1344,Z1344⟩,⟨Z2374,Z6858,Z2374,Z2374⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z700 80),(R Z4942 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1511,(R (R Z5962 u10 10) u74 74),Z1511,Z1511⟩,⟨(R u52 Z2556 52),Z7026,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3285⟩,⟨⟨Z927,Z5325,Z927,Z927⟩,⟨(R u80 Z1648 80),Z6246,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2797,Z7315,Z2797,Z2797⟩,Z3598⟩,⟨⟨Z1115,Z5463,Z1115,Z1115⟩,⟨Z2117,Z6678,Z2117,Z2117⟩,⟨(R Z2907 u116 116),Z7675,(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4747 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1180 71),Z5493,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2230 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2944 121),Z7790,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z512,(R (R Z4851 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1391 91),(R Z5786 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,(R (R Z6911 u10 10) u74 74),Z2415,Z2415⟩,Z3201⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z5073,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨Z1542,Z6038,Z1542,Z1542⟩,⟨(R Z2645 u116 116),(R (R Z7207 u10 10) u74 74),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3319⟩,⟨⟨Z1001,(R Z5375 u36 36),Z1001,Z1001⟩,⟨(R Z1787 u36 36),Z6458,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2836,Z7383,Z2836,Z2836⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4781 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1226 u8 8),Z5583,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2310 101),Z6776,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),Z7840,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4870 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1427 91),Z5832,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z6951,Z2443,Z2443⟩,Z3245⟩,⟨⟨(R u80 Z822 80),Z5136,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u27 Z1572 27),Z6092,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2700,(R (R Z7243 u10 10) u74 74),Z2700,Z2700⟩,Z3443⟩,⟨⟨(R Z1041 u116 116),Z5401,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6582,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2863,Z7516,Z2863,Z2863⟩,Z3749⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4797 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1254,Z5691,Z1254,Z1254⟩,⟨(R Z2351 u38 38),Z6826,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R Z665 u69 69),(R (R Z4890 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1499 u85 85),Z5863,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),Z7004,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3272⟩,⟨⟨Z906,Z5292,Z906,Z906⟩,⟨(R Z1629 u16 16),(R (R Z6202 u10 10) u74 74),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2777 u38 38),(R (R Z7280 u10 10) u74 74),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3525⟩,⟨⟨(R u21 Z1103 21),Z5420,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2054,Z6624,Z2054,Z2054⟩,⟨Z2879,Z7565,Z2879,Z2879⟩,Z3822⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4827 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1357 u74 74),Z5751,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2380 u102 102),Z6869,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3166⟩,⟨⟨Z707,(R Z4956 u36 36),Z707,Z707⟩,⟨Z1515,Z5976,Z1515,Z1515⟩,⟨(R u98 Z2584 98),Z7034,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3292⟩,⟨⟨Z932,Z5339,Z932,Z932⟩,⟨(R u80 Z1652 80),Z6270,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2804 u102 102),Z7335,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3614⟩,⟨⟨Z1135,(R Z5469 u36 36),Z1135,Z1135⟩,⟨(R u98 Z2160 98),Z6702,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2911 u116 116),Z7685,(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4035 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1140,Z5477,Z1140,Z1140⟩,⟨Z2188,(R (R Z6714 u10 10) u74 74),Z2188,Z2188⟩,⟨(R u121 Z2933 121),Z7770,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4836 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1379 91),(R Z5765 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,Z6876,Z2389,Z2389⟩,Z3178⟩,⟨⟨Z724,Z4963,Z724,Z724⟩,⟨Z1520,Z5996,Z1520,Z1520⟩,⟨Z2594,(R (R Z7177 u10 10) u74 74),Z2594,Z2594⟩,Z3305⟩,⟨⟨(R u91 Z967 91),Z5352,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1753 98),Z6356,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2811,Z7351,Z2811,Z2811⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z4756 u8 8) u72 72),Z35,Z35⟩,⟨(R Z1196 u85 85),Z5499,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2242 44),(R (R Z6756 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2953 57),Z7806,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4857 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),Z5791,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2429 u103 103),Z6920,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3207⟩,⟨⟨(R u71 Z768 71),Z5089,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1547,Z6058,Z1547,Z1547⟩,⟨(R u52 Z2652 52),(R (R Z7227 u10 10) u74 74),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3353⟩,⟨⟨Z1018,(R Z5380 u36 36),Z1018,Z1018⟩,⟨(R (R Z1814 u97 97) u103 103),Z6476,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2847,Z7391,Z2847,Z2847⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4786 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1232,Z5601,Z1232,Z1232⟩,⟨(R u101 Z2320 101),Z6797,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z637,(R (R Z4878 u8 8) u72 72),Z637,Z637⟩,⟨Z1447,Z5844,Z1447,Z1447⟩,⟨Z2463,Z6958,Z2463,Z2463⟩,Z3260⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5179,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u91 Z1590 91),Z6100,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7259 u10 10) u74 74),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3460⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5407,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1961 37),Z6598,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2868,Z7534,Z2868,Z2868⟩,Z3792⟩⟩,⟨⟨⟨Z177,(R (R (R Z4803 u8 8) u36 36) u72 72),Z177,Z177⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5729,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2359,Z6848,Z2359,Z2359⟩,(R u57 Z3118 57)⟩,⟨⟨Z671,(R (R Z4898 u8 8) u72 72),Z671,Z671⟩,⟨Z1504,Z5870,Z1504,Z1504⟩,⟨(R u121 Z2532 121),Z7011,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3277⟩,⟨⟨Z918,Z5316,Z918,Z918⟩,⟨(R u80 Z1640 80),(R (R Z6214 u10 10) u74 74),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2783,(R (R Z7286 u10 10) u74 74),Z2783,Z2783⟩,Z3564⟩,⟨⟨Z1108,Z5443,Z1108,Z1108⟩,⟨Z2086,Z6654,Z2086,Z2086⟩,⟨Z2894,Z7657,Z2894,Z2894⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4731,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1144 u85 85),Z5484,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2220 u108 108),Z6722,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2937 121),Z7775,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4842 u8 8) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1383 91),(R Z5776 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z6883,Z2401,Z2401⟩,Z3192⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z5023,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1530,Z6012,Z1530,Z1530⟩,⟨Z2620,(R (R Z7183 u10 10) u74 74),Z2620,Z2620⟩,Z3311⟩,⟨⟨(R u91 Z977 91),Z5362,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6370,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2824,Z7367,Z2824,Z2824⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4762 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1212,Z5504,Z1212,Z1212⟩,⟨Z2276,(R (R Z6762 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 Z2975 121),Z7811,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),Z5813,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2434 u103 103),Z6926,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3211⟩,⟨⟨(R u80 Z807 80),Z5100,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1552,Z6070,Z1552,Z1552⟩,⟨(R u52 Z2660 52),(R (R Z7233 u10 10) u74 74),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3373⟩,⟨⟨Z1029,Z5387,Z1029,Z1029⟩,⟨(R u98 Z1857 98),Z6488,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2856 u103 103),Z7503,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4790 u8 8) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1242,Z5648,Z1242,Z1242⟩,⟨Z2333,Z6803,Z2333,Z2333⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z645,(R (R Z4883 u8 8) u72 72),Z645,Z645⟩,⟨Z1470,Z5849,Z1470,Z1470⟩,⟨(R u80 Z2470 80),Z6977,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3265⟩,⟨⟨(R u65 Z859 65),Z5187,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),(R (R Z7264 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3495⟩,⟨⟨(R u21 Z1096 21),Z5411,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2011,Z6610,Z2011,Z2011⟩,⟨(R u52 Z2872 52),Z7543,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3811⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4807 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1318,Z5737,Z1318,Z1318⟩,⟨Z2367,Z6854,Z2367,Z2367⟩,(R u121 Z3138 121)⟩,⟨⟨Z691,(R (R Z4902 u8 8) u72 72),Z691,Z691⟩,⟨Z1508,Z5954,Z1508,Z1508⟩,⟨(R u52 Z2545 52),Z7022,(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3282⟩,⟨⟨Z924,Z5322,Z924,Z924⟩,⟨Z1645,(R (R Z6226 u10 10) u74 74),Z1645,Z1645⟩,⟨Z2790,Z7309,Z2790,Z2790⟩,Z3579⟩,⟨⟨Z1112,Z5460,Z1112,Z1112⟩,⟨(R u121 Z2102 121),Z6668,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2901,Z7664,Z2901,Z2901⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4743 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1149 21),Z5490,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2226 44),Z6728,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2941 121),Z7786,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4846 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1388 91),(R Z5783 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,(R (R Z6906 u10 10) u74 74),Z2407,Z2407⟩,Z3198⟩,⟨⟨(R u80 Z754 80),Z5039,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1538,Z6026,Z1538,Z1538⟩,⟨(R Z2641 u116 116),(R (R Z7203 u10 10) u74 74),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3315⟩,⟨⟨Z985,Z5372,Z985,Z985⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,⟨Z2831,Z7374,Z2831,Z2831⟩,Z3665⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4776 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1223,Z5508,Z1223,Z1223⟩,⟨Z2299,Z6771,Z2299,Z2299⟩,⟨(R u121 Z2979 121),Z7834,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z565,(R (R (R Z4867 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨(R u91 Z1424 91),Z5824,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,Z6947,Z2438,Z2438⟩,Z3233⟩,⟨⟨(R u80 Z815 80),Z5125,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u27 Z1560 27),Z6082,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R Z7239 u10 10) u74 74),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3380⟩,⟨⟨(R Z1038 u116 116),Z5398,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1882 37),Z6572,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u52 Z2860 52),Z7509,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3745⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4794 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1251 u72 72),(R Z5670 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2345,Z6821,Z2345,Z2345⟩,(R Z3100 u116 116)⟩,⟨⟨Z654,(R (R Z4887 u8 8) u72 72),Z654,Z654⟩,⟨(R Z1495 u85 85),Z5853,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u80 Z2477 80),Z6990,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3269⟩,⟨⟨Z883,Z5199,Z883,Z883⟩,⟨Z1617,(R (R Z6198 u10 10) u74 74),Z1617,Z1617⟩,⟨Z2771,(R (R Z7270 u10 10) u74 74),Z2771,Z2771⟩,Z3521⟩,⟨⟨(R u21 Z1100 21),Z5415,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6619,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u52 Z2876 52),Z7558,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3818⟩⟩,⟨⟨⟨Z247,(R (R Z4811 u8 8) u72 72),Z247,Z247⟩,⟨Z1348,Z5748,Z1348,Z1348⟩,⟨(R Z2376 u102 102),Z6860,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 Z701 80),Z4943,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1512,(R (R Z5964 u10 10) u74 74),Z1512,Z1512⟩,⟨(R u98 Z2573 98),Z7028,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3288⟩,⟨⟨Z929,Z5326,Z929,Z929⟩,⟨(R u80 Z1649 80),Z6258,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2800 u102 102),Z7317,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3602⟩,⟨⟨Z1132,(R Z5464 u36 36),Z1132,Z1132⟩,⟨(R u44 Z2118 44),Z6680,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2908 u116 116),Z7676,(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4748 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1182 71),Z5494,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2233 44),(R (R Z6750 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2945 121),Z7794,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4852 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),(R Z5787 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R (R Z6912 u10 10) u74 74),Z2418,Z2418⟩,Z3202⟩,⟨⟨(R u80 Z760 80),Z5082,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1543,Z6040,Z1543,Z1543⟩,⟨Z2646,(R (R Z7209 u10 10) u74 74),Z2646,Z2646⟩,Z3326⟩,⟨⟨(R u52 Z1002 52),(R Z5376 u36 36),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1788 u36 36),Z6460,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2837,Z7386,Z2837,Z2837⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4782 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1227 u8 8),Z5587,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2311 101),Z6777,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,Z7846,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4872 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1428 91),Z5833,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2446 44),Z6953,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3246⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5141,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1580 91),Z6093,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2703 37),(R (R Z7245 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3446⟩,⟨⟨(R u21 Z1044 21),Z5402,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),Z6584,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2864 52),Z7519,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4798 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5703,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2353 u38 38),Z6827,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z666 u69 69),(R (R Z4891 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1500,Z5864,Z1500,Z1500⟩,⟨(R u121 Z2519 121),Z7006,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3273⟩,⟨⟨Z910,Z5303,Z910,Z910⟩,⟨(R Z1630 u16 16),(R (R Z6203 u10 10) u74 74),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2778 u38 38),(R (R Z7281 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3545⟩,⟨⟨(R u21 Z1104 21),Z5431,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2058 u102 102) u103 103),Z6626,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2887,Z7640,Z2887,Z2887⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4831 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1358 u74 74),(R Z5757 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2381 u102 102),Z6871,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3172⟩,⟨⟨(R u80 Z711 80),Z4957,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1516,Z5982,Z1516,Z1516⟩,⟨Z2585,Z7035,Z2585,Z2585⟩,Z3293⟩,⟨⟨Z933,Z5340,Z933,Z933⟩,⟨Z1654,Z6274,Z1654,Z1654⟩,⟨(R Z2805 u102 102),Z7337,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3615⟩,⟨⟨Z1136,(R Z5470 u36 36),Z1136,Z1136⟩,⟨(R (R Z2166 u74 74) u108 108),Z6704,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2929 57),Z7699,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4659,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1141,Z5478,Z1141,Z1141⟩,⟨Z2207,Z6717,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z7771,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4838 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1380 91),(R Z5767 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,Z6877,Z2392,Z2392⟩,Z3180⟩,⟨⟨Z737,(R Z5017 u36 36),Z737,Z737⟩,⟨Z1524,Z5998,Z1524,Z1524⟩,⟨(R u52 Z2597 52),(R (R Z7179 u10 10) u74 74),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3307⟩,⟨⟨(R u91 Z970 91),Z5354,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1754 98),Z6358,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2813,Z7362,Z2813,Z2813⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4757 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,Z5500,Z1201,Z1201⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6758 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2956 57),Z7807,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4858 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),Z5792,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2430 u103 103),Z6921,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3208⟩,⟨⟨(R u71 Z770 71),Z5090,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1548,Z6060,Z1548,Z1548⟩,⟨(R u52 Z2654 52),(R (R Z7229 u10 10) u74 74),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3357⟩,⟨⟨Z1021,(R Z5381 u36 36),Z1021,Z1021⟩,⟨(R (R Z1817 u97 97) u103 103),Z6481,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2850,Z7395,Z2850,Z2850⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4787 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1234,Z5606,Z1234,Z1234⟩,⟨(R u101 Z2322 101),Z6798,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z640 u5 5),(R (R Z4879 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1455 21),Z5845,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2464,Z6973,Z2464,Z2464⟩,Z3262⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5180,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u91 Z1591 91),(R (R Z6170 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),(R (R Z7260 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3463⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5408,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z6600,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2869,Z7536,Z2869,Z2869⟩,Z3794⟩⟩,⟨⟨⟨Z181,(R (R Z4804 u8 8) u72 72),Z181,Z181⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5734,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2361,Z6850,Z2361,Z2361⟩,(R u121 Z3132 121)⟩,⟨⟨Z679,(R (R Z4899 u8 8) u72 72),Z679,Z679⟩,⟨Z1505,Z5871,Z1505,Z1505⟩,⟨(R Z2537 u97 97),Z7013,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3278⟩,⟨⟨Z920,(R Z5317 u36 36),Z920,Z920⟩,⟨(R u80 Z1642 80),(R (R Z6216 u10 10) u74 74),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2784,(R (R Z7290 u10 10) u74 74),Z2784,Z2784⟩,Z3572⟩,⟨⟨Z1109,Z5450,Z1109,Z1109⟩,⟨(R u121 Z2093 121),Z6655,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2895,Z7658,Z2895,Z2895⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4735 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1145 u85 85),Z5485,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2221 u108 108),Z6723,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2938 121),Z7782,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R Z4843 u8 8) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1384 91),(R Z5779 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,(R (R Z6901 u10 10) u74 74),Z2403,Z2403⟩,Z3193⟩,⟨⟨(R u80 Z751 80),Z5026,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1534,Z6018,Z1534,Z1534⟩,⟨Z2632,(R (R Z7185 u10 10) u74 74),Z2632,Z2632⟩,Z3312⟩,⟨⟨(R u91 Z979 91),Z5366,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6384,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2827,Z7368,Z2827,Z2827⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4765 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1216,Z5505,Z1216,Z1216⟩,⟨(R u37 Z2278 37),(R (R Z6763 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),Z7815,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),Z5818,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z6927,Z2435,Z2435⟩,Z3214⟩,⟨⟨(R u80 Z809 80),Z5115,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u27 Z1554 27),Z6072,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2662 52),(R (R Z7235 u10 10) u74 74),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3375⟩,⟨⟨Z1032,Z5390,Z1032,Z1032⟩,⟨(R (R Z1869 u108 108) u116 116),Z6498,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2857 u103 103),Z7504,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4791 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1245,Z5656,Z1245,Z1245⟩,⟨Z2339,Z6804,Z2339,Z2339⟩,Z3052⟩,⟨⟨Z647,(R (R Z4884 u8 8) u72 72),Z647,Z647⟩,⟨Z1476,Z5850,Z1476,Z1476⟩,⟨(R u80 Z2471 80),Z6979,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3266⟩,⟨⟨(R u65 Z866 65),Z5188,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),(R (R Z6188 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),(R (R Z7266 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3496⟩,⟨⟨(R u21 Z1097 21),Z5412,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6612,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2873,Z7544,Z2873,Z2873⟩,Z3814⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4808 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1325,Z5743,Z1325,Z1325⟩,⟨Z2368,Z6855,Z2368,Z2368⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z4903 u8 8) u72 72),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1509,Z5955,Z1509,Z1509⟩,⟨(R u52 Z2552 52),Z7024,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3283⟩,⟨⟨Z925,Z5323,Z925,Z925⟩,⟨(R u80 Z1646 80),(R (R Z6228 u10 10) u74 74),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2792,Z7311,Z2792,Z2792⟩,Z3589⟩,⟨⟨Z1113,Z5461,Z1113,Z1113⟩,⟨(R u121 Z2106 121),Z6670,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2905,Z7665,Z2905,Z2905⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4744 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1150 21),Z5491,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2227 44),Z6729,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2942 121),Z7788,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4847 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),(R Z5784 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2409,(R (R Z6908 u10 10) u74 74),Z2409,Z2409⟩,Z3199⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5043,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨Z1539,Z6028,Z1539,Z1539⟩,⟨(R Z2642 u116 116),(R (R Z7204 u10 10) u74 74),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3316⟩,⟨⟨Z989,(R Z5373 u36 36),Z989,Z989⟩,⟨Z1782,Z6400,Z1782,Z1782⟩,⟨Z2832,Z7375,Z2832,Z2832⟩,Z3666⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4777 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1224 u8 8),Z5538,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2304 101),Z6773,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),Z7835,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4868 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1425 91),Z5828,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2440 44),Z6948,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3239⟩,⟨⟨(R u80 Z816 80),Z5127,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u27 Z1564 27),Z6084,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 (R Z2672 u36 36) 52),(R (R Z7240 u10 10) u74 74),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3434⟩,⟨⟨(R Z1039 u116 116),Z5399,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1883 37),Z6578,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2861,Z7510,Z2861,Z2861⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4795 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1252 u72 72),Z5674,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2348,Z6823,Z2348,Z2348⟩,(R Z3101 u108 108)⟩,⟨⟨Z657,(R (R Z4888 u8 8) u72 72),Z657,Z657⟩,⟨Z1496,Z5854,Z1496,Z1496⟩,⟨(R u80 Z2481 80),Z7001,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3270⟩,⟨⟨Z898,Z5201,Z898,Z898⟩,⟨Z1621,(R (R Z6200 u10 10) u74 74),Z1621,Z1621⟩,⟨(R Z2774 u38 38),(R (R Z7271 u10 10) u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3522⟩,⟨⟨(R u21 Z1101 21),Z5416,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6620,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u52 Z2877 52),Z7559,(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3820⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4812 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1354 u74 74),Z5749,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2377 u102 102),Z6861,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z3150 121)⟩,⟨⟨Z705,Z4944,Z705,Z705⟩,⟨Z1513,Z5966,Z1513,Z1513⟩,⟨Z2574,Z7029,Z2574,Z2574⟩,Z3290⟩,⟨⟨Z930,Z5337,Z930,Z930⟩,⟨Z1650,Z6262,Z1650,Z1650⟩,⟨(R Z2802 u102 102),Z7318,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3603⟩,⟨⟨Z1133,(R Z5465 u36 36),Z1133,Z1133⟩,⟨(R u44 Z2129 44),Z6682,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2909,Z7679,Z2909,Z2909⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4752 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1184 71),Z5495,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2235 44),(R (R Z6752 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2946,Z7795,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4853 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1393 91),(R Z5788 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,(R (R Z6914 u10 10) u74 74),Z2420,Z2420⟩,Z3204⟩,⟨⟨(R u71 Z761 71),Z5083,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1544,Z6046,Z1544,Z1544⟩,⟨(R u52 Z2648 52),(R (R Z7210 u10 10) u74 74),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3341⟩,⟨⟨(R u52 Z1005 52),(R Z5377 u36 36),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1811,Z6462,Z1811,Z1811⟩,⟨Z2839,Z7387,Z2839,Z2839⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4783 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1228,Z5591,Z1228,Z1228⟩,⟨(R u101 Z2313 101),Z6778,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7847,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4873 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),Z5834,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2447 44),Z6954,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3247⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5146,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u91 Z1584 91),Z6094,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7246 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3447⟩,⟨⟨(R u21 Z1051 21),Z5403,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6590,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u52 Z2865 52),Z7520,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4799 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5712 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2354 u38 38),Z6830,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z668 u69 69),(R (R Z4892 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1501,Z5865,Z1501,Z1501⟩,⟨(R u121 Z2523 121),Z7007,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3274⟩,⟨⟨Z913,Z5307,Z913,Z913⟩,⟨(R Z1631 u16 16),(R (R Z6204 u10 10) u74 74),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2779 u38 38),(R (R Z7282 u10 10) u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3546⟩,⟨⟨(R u21 Z1105 21),Z5432,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6627,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2888,Z7652,Z2888,Z2888⟩,Z3824⟩⟩,⟨⟨⟨Z290,(R (R Z4832 u8 8) u72 72),Z290,Z290⟩,⟨(R u27 Z1363 27),(R Z5761 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2382,Z6872,Z2382,Z2382⟩,Z3173⟩,⟨⟨(R u80 Z712 80),Z4958,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1517,Z5984,Z1517,Z1517⟩,⟨(R u98 Z2586 98),Z7036,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3299⟩,⟨⟨Z934,Z5341,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6276,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2806,Z7338,Z2806,Z2806⟩,Z3616⟩,⟨⟨Z1137,(R Z5471 u36 36),Z1137,Z1137⟩,⟨Z2170,Z6706,Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7700,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29542 ok29542)
