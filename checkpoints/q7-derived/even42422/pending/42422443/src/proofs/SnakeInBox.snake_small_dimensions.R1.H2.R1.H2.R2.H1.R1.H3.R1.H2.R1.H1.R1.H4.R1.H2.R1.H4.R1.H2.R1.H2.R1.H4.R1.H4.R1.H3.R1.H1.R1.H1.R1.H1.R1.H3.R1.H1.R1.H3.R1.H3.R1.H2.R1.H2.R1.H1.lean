import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s35777 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375425) (lf 7231970443788607258660) (lf 155655)) (node (lf 3959808043) (lf 954873082366558232) (lf 3959808043) (lf 3959808043)) (node (lf 6376005711) (lf 16577200160) (lf 6376005711) (lf 6376005711)) (node (lf 8255266859) (lf 8707583856803861233678) (lf 8255266859) (lf 8255266859))) (node (node (lf 14026924169) (lf 3424633) (lf 1062971565098647594) (lf 14026924169)) (node (lf 1515699) (lf 8486511165991677591580) (lf 1515699) (lf 1515699)) (node (lf 12691900407449786155032) (lf 846766893926080548) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023603) (lf 122056126218266) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682651) (lf 1135014319756378152) (lf 8707863116264642429008) (lf 121506840682651)) (node (lf 68723839311925) (lf 109963243290676) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 1112518865231642718) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889607277) (lf 129756331606096) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454621) (lf 117660831318102) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 1008923971792142422) (lf 1859779) (lf 1859779)) (node (lf 134705812644005) (lf 1071931485487185928) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 7305649331493499338784) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3293511) (lf 8117504231320823922724) (lf 1597579)) (node (lf 61026049810447) (lf 9150593950447406153752) (lf 61026049810447) (lf 61026049810447)) (node (lf 184725470445649) (lf 16577511494) (lf 184725470445649) (lf 184725470445649)) (node (lf 1135037413930598604) (lf 990869989521440782) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893331) (lf 864774700667502616) (lf 8707908141265799938108) (lf 10268893331)) (node (lf 4362543157) (lf 109961766895646) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 135802839924778) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564565) (lf 10738466848) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915343) (lf 1135014320561684532) (lf 8781713149551467921500) (lf 52228882915343)) (node (lf 139101174472861) (lf 1135009369001164858) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329633) (lf 8781289765007005958152) (lf 70925010329633) (lf 70925010329633)) (node (lf 1139548161054572732) (lf 15838740588) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10773348927599102173218) (lf 1035953267949748324) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12027664488512300269574) (lf 1135043453861691504) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118798886) (lf 891787501600555016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490073) (lf 1071944679626719264) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 891816085010481194) (lf 10134560903)) (node (lf 1581231) (lf 8412471988117571960860) (lf 1581231) (lf 1581231)) (node (lf 121510330785989) (lf 15972810803) (lf 121510330785989) (lf 121510330785989)) (node (lf 110621361578709332567638062) (lf 8707745986390446866446) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 87971199107208) (lf 878294296783290396) (lf 8781641078763290329156) (lf 87971199107208)) (node (lf 16711688377) (lf 9150593959243499175976) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928845) (lf 990895278289027123) (lf 123709890928845) (lf 123709890928845)) (node (lf 974951) (lf 14764703786) (lf 974951) (lf 974951))) (node (node (lf 7010483411371519295630) (lf 1008913531800387648) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 9372062987713613070400) (lf 8523341871) (lf 8523341871)) (node (lf 1013431976714698912) (lf 7305604282303086018568) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023841393) (lf 891797393312661530) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6912598055) (lf 1135043458626453624) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147913) (lf 882803942382665736) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755045) (lf 8781713103371979554824) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424553) (lf 891800695740088352) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13490135177) (lf 3539303) (lf 1044943972181000234) (lf 13490135177)) (node (lf 103916265447589) (lf 837755300114546716) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951430) (lf 1071941381091909658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084186217) (lf 8781650056275731136526) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6862900449933387776138) (lf 1135014318951071772) (lf 8560280150977884684358) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 9150593962542034059310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 1071965570952183878) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523849851) (lf 114362363281476) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293657) (lf 126457260564582) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288241696) (lf 1144037464077221984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 59930430971941) (lf 6936714436824497684488) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926620958785) (lf 8117504225823265783834) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10920940896786378424328) (lf 8264898033328603856920) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1794253) (lf 806229005224329230) (lf 1794253) (lf 1794253)) (node (lf 136904835915977) (lf 9530507278) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473717) (lf 8707908125872637149216) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1161964990027153414) (lf 3522881) (lf 8781496945983028166692) (lf 1161964990027153414)) (node (lf 4093992997) (lf 1035937875659374616) (lf 4093992997) (lf 4093992997)) (node (lf 7449731143) (lf 417834) (lf 7449731143) (lf 7449731143)) (node (lf 16846266603) (lf 7231862345302922264590) (lf 16846266603) (lf 16846266603))) (node (node (lf 1319049) (lf 3187075) (lf 127551939608618) (lf 1319049)) (node (lf 2023609) (lf 9371954881531346681884) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 990882084149420068) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 10335813658) (lf 1859795) (lf 1859795))) (node (node (lf 120957017759898) (lf 107214061568046) (lf 8781695128555888640080) (lf 120957017759898)) (node (lf 4094074909) (lf 9298167918430513791028) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446814) (lf 1062977063395098728) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 68727329366109) (lf 127558113624156) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8265006124671624773784) (lf 1026943867054456899) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 178127595151426) (lf 1035951067114553440) (lf 178127595151426) (lf 178127595151426)) (node (lf 130307497435301) (lf 8781496930589865377800) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244301) (lf 8560027928508030550048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 8781587017975575740452) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 1143997876692451352) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6107619411) (lf 14764703795) (lf 6107619411) (lf 6107619411)) (node (lf 1135037413930598604) (lf 1071934784022069262) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671546515) (lf 954870333587488792) (lf 8560181070686570725444) (lf 10671546515)) (node (lf 4362543145) (lf 9371954882630858309662) (lf 4362543145) (lf 4362543145)) (node (lf 53332555767837) (lf 122052099334186) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114405) (lf 108862657576996) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615255) (lf 109964250529850) (lf 8781713150650979549278) (lf 88521357615255)) (node (lf 9298023808194401697948) (lf 1117002671636545600) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313297) (lf 90169080578056) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023726687) (lf 7231844337501482516506) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517145063557) (lf 1135032459752079460) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 135798813253640) (lf 118210990497927) (lf 118210990497927)) (node (lf 131407277777095) (lf 936823497874341896) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490077) (lf 8117414157129253093408) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 1071960072789655594) (lf 11208351879)) (node (lf 434227) (lf 6641611578635998052380) (lf 434227) (lf 434227)) (node (lf 134155184283858) (lf 720660606197432346) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773452463) (lf 8191246159524894654478) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101165808427144) (lf 864776899690758172) (lf 8781650085962545086532) (lf 101165808427144)) (node (lf 9150449853405299277976) (lf 1026913081534218280) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890863261) (lf 936856486645727300) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023655) (lf 15972810794) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843072142) (lf 105562445316160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 1117009269243183188) (lf 17114341567) (lf 17114341567)) (node (lf 123709823778976) (lf 720650709988802568) (lf 123709823778976) (lf 123709823778976)) (node (lf 70927023808577) (lf 1044919782924959770) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503581351) (lf 5829873772398985314328) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 990890333439754248) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500754985) (lf 87970459942926) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244331) (lf 8707800039481580060704) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1269899) (lf 3309933) (lf 990906273405468714) (lf 1269899)) (node (lf 1098979476296319140) (lf 900825489059872796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 87964353118240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577380161132323242064) (lf 1044913187466313742) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 8043618172539877081226) (lf 109961767116830) (lf 8707863110767084290118) (lf 8043618172539877081226)) (node (lf 35738222026805) (lf 7896044232040197341236) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 1044949474772582480) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833403) (lf 129755526299716) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516225560) (lf 136352865214584) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575613) (lf 1144039663100477540) (lf 12953575613) (lf 12953575613)) (node (lf 107598678076773038304280612) (lf 8191093033839028895752) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 116061638510494949099438144) (lf 8560280126788628873242) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 15637749927) (lf 6641611576436974796824) (lf 15637749927) (lf 15637749927)) (node (lf 1925315) (lf 882803942785318926) (lf 1925315) (lf 1925315)) (node (lf 136904835899561) (lf 7231817309306648477710) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 1062937481580478496) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 8191237164420267802660) (lf 1335429)) (node (lf 892971) (lf 1144024266716463128) (lf 892971) (lf 892971)) (node (lf 7449731087) (lf 12616958003) (lf 7449731087) (lf 7449731087)) (node (lf 1941613) (lf 8191093037137563779086) (lf 1941613) (lf 1941613))) (node (node (lf 10109185075051814371347) (lf 3539325) (lf 7305793462074738245692) (lf 10109185075051814371347)) (node (lf 1564839) (lf 9150620974244193681436) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 1062939679261089828) (lf 14832853203) (lf 14832853203)) (node (lf 2007157) (lf 107762877497376) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 878304193998700596) (lf 1071971069114302544) (lf 1302559)) (node (lf 106115557187765) (lf 1144013269855240244) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051153) (lf 135805256335464) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180221) (lf 127558247841886) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1017911383462019235) (lf 123158389456992) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125908377182341) (lf 1144037459111051360) (lf 125908377182341) (lf 125908377182341)) (node (lf 8707908163813707907236) (lf 8560172030501967134728) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162383) (lf 846764694902751264) (lf 3162383) (lf 3162383)))) (node (node (node (lf 107763146489989) (lf 3244369) (lf 990882086565675044) (lf 107763146489989)) (node (lf 12819226767) (lf 7822131141761518780444) (lf 12819226767) (lf 12819226767)) (node (lf 14698602707) (lf 14899634270) (lf 14698602707) (lf 14698602707)) (node (lf 69826572574823) (lf 8117414147233648443406) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7895918115861830975622) (lf 83572212760600) (lf 8191291225207982391364) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 954873083440300072) (lf 8120639529) (lf 8120639529)) (node (lf 12839366271999406669852) (lf 127555362160682) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549845) (lf 127554355527716) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326807) (lf 1116999922454822970) (lf 1071984263253835880) (lf 122606352326807)) (node (lf 1564735) (lf 1008911877164236864) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 108860778528776) (lf 6510223393) (lf 6510223393)) (node (lf 140204578824383) (lf 8707583863400931000346) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 810740302977712260) (lf 126456924340326) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1035937878814244998) (lf 135805658841139) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 8781641045777941495816) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178785) (lf 8117450185926272122912) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7305658333200028598407) (lf 3277151) (lf 999906875724562474) (lf 7305658333200028598407)) (node (lf 1482931) (lf 8264952078723155656732) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 891797393312735258) (lf 1761367) (lf 1761367)) (node (lf 139654017630382) (lf 8117504219226196017166) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 50029859676187) (lf 954870333855924252) (lf 8781713136357328388164) (lf 50029859676187)) (node (lf 94905178124558541550665770) (lf 1116985074618597416) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9298167940976811344076) (lf 1112519962998456388) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8121032761) (lf 114361826410556) (lf 8121032761) (lf 8121032761))) (node (node (lf 35736342749213) (lf 1135014321366990912) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 117661166862422) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 7674566185375712411656) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590897) (lf 7305793443383040573466) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 22542605918217) (lf 900805697581842456) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1062947927477813256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642281) (lf 107761669537806) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 8560280130087163756576) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1216014782356905990) (lf 3441009) (lf 1071971067906097194) (lf 1216014782356905990)) (node (lf 466983) (lf 1008916278163537948) (lf 466983) (lf 466983)) (node (lf 8120967255) (lf 882793495881351200) (lf 8120967255) (lf 8120967255)) (node (lf 111830139851395718072385586) (lf 87971265249306) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093878299) (lf 878300894658461736) (lf 1044943973791891526) (lf 4093878299)) (node (lf 4094124085) (lf 9150422829054728552500) (lf 4094124085) (lf 4094124085)) (node (lf 123710025195735) (lf 999920075568562268) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980598971) (lf 120959567364166) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805829785) (lf 963886881576763476) (lf 10805829785) (lf 10805829785)) (node (lf 12953559201) (lf 138551887888496) (lf 12953559201) (lf 12953559201)) (node (lf 128108474425509) (lf 846751500763217928) (lf 128108474425509) (lf 128108474425509)) (node (lf 3318163) (lf 8707863086577828479002) (lf 3318163) (lf 3318163))) (node (node (lf 101716168319113) (lf 6862999526919656341528) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173263921290) (lf 1044933529370951694) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1117020816129425576) (lf 720654008523685902) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309881) (lf 891802890870800420) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 8117459195324550135844) (lf 1335431)) (node (lf 1351139265865924644) (lf 8265105198911463276568) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 184724396580942) (lf 13154803780) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389533805) (lf 846754799298101262) (lf 8389533805) (lf 8389533805))) (node (node (lf 945853788618670227) (lf 3309953) (lf 8781532987974186729532) (lf 945853788618670227)) (node (lf 2023591) (lf 9298275991627431346204) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 103358119960618) (lf 16846151899) (lf 16846151899)) (node (lf 8121131061) (lf 122056528871456) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165847) (lf 1026919680415924276) (lf 999920072146010204) (lf 52229017165847)) (node (lf 139100906021045) (lf 109963645943866) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838175) (lf 6936615357632695353352) (lf 8657838175) (lf 8657838175)) (node (lf 139104664395965) (lf 129757942218856) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3557105701) (lf 1135030264486920288) (lf 3557105701) (lf 3557105701)) (node (lf 8412670170696942895236) (lf 1035953266137808996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 990879885126090784) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 8781713118765142343716) (lf 2617319431)) (node (lf 131404458745999) (lf 6862945485923151052828) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 15838576691) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826438324271) (lf 7674728318260832927758) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825410057) (lf 1135014318682636312) (lf 936856483223175236) (lf 3825410057)) (node (lf 12416622761) (lf 109962437984296) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 8590352426) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443416757) (lf 12616957994) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 109964250579008) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 1116998268758130752) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 127552476479496) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555360443547838) (lf 7674584209669826576410) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1026919682161262724) (lf 136348770959472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 9127780360) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 8781650052977196253192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326241) (lf 8781532972581023940640) (lf 3326241) (lf 3326241)))) (node (node (node (lf 145138219294726) (lf 3391845) (lf 107760730013738) (lf 145138219294726)) (node (lf 1482805) (lf 9297969746852769595420) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 990890334647713818) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856946257) (lf 8707854072781503954958) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421711769747) (lf 1008892084880957468) (lf 8707800060372300988486) (lf 87421711769747)) (node (lf 138001394393243) (lf 1008916279371497518) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 1112503470458011718) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 136905708437688) (lf 129754989428796) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53330676293663) (lf 117661167542358) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567457) (lf 1035951073020133472) (lf 70922862567457) (lf 70922862567457)) (node (lf 8634112179769926238370) (lf 8707583853505326350344) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525313) (lf 8560172040397571784730) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 57727112224777) (lf 900806797093486616) (lf 57727112224777) (lf 57727112224777)) (node (lf 876623) (lf 135798813884424) (lf 876623) (lf 876623)) (node (lf 13282196226605860028456) (lf 122055320911886) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457327) (lf 8560289137286418513952) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11745222791) (lf 3359091) (lf 1062970465587003434) (lf 11745222791)) (node (lf 974911) (lf 1144024266984898588) (lf 974911) (lf 974911)) (node (lf 6510256153) (lf 1112510064977739808) (lf 6510256153) (lf 6510256153)) (node (lf 2007251) (lf 107762474844186) (lf 2007251) (lf 2007251))) (node (node (lf 51131384602653) (lf 1026913083346157608) (lf 8560280156475442823248) (lf 51131384602653)) (node (lf 8389107771) (lf 864790092018352180) (lf 8389107771) (lf 8389107771)) (node (lf 140202833862815) (lf 1071977669606621276) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846250171) (lf 13288603718) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813401) (lf 1117009268907638868) (lf 10805813401) (lf 10805813401)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 134706081112293) (lf 990866690986557448) (lf 134706081112293) (lf 134706081112293)) (node (lf 3383707) (lf 8781713113267584204826) (lf 3383707) (lf 3383707))) (node (node (lf 15637881001) (lf 900822190256504856) (lf 15637881001) (lf 15637881001)) (node (lf 14832738501) (lf 10335182874) (lf 14832738501) (lf 14832738501)) (node (lf 1925227) (lf 7674566188674247294990) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 1044925280483098660) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286727) (lf 3408193) (lf 8117414159328276348964) (lf 286727)) (node (lf 7181033515) (lf 963880281621315608) (lf 7181033515) (lf 7181033515)) (node (lf 7449747535) (lf 12013830180) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609002) (lf 720654014295048206) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1319055) (lf 3449251) (lf 1071978764487606314) (lf 1319055)) (node (lf 1564857) (lf 1008892085954936860) (lf 1564857) (lf 1564857)) (node (lf 1549304248956272664) (lf 1112496871106445348) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056419) (lf 127553684439066) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730843) (lf 1144021519011135528) (lf 8781650092559614853200) (lf 121508719730843)) (node (lf 4362575901) (lf 1144024268595511348) (lf 4362575901) (lf 4362575901)) (node (lf 1144037465621479638) (lf 1071978764487606323) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889492573) (lf 130855843250256) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12953329817) (lf 1117010368419266646) (lf 12953329817) (lf 12953329817)) (node (lf 1613893) (lf 9150593984532266614870) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 74775380967432) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 7674584212968361459744) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3342663) (lf 8191291207615796346916) (lf 1335443)) (node (lf 61026049777679) (lf 9298167903037351002136) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 13959299123) (lf 15101206729) (lf 15101206729)) (node (lf 138554371817700) (lf 999877188910399502) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 8781695117560772362300) (lf 10671562903)) (node (lf 3825639465) (lf 1144024267119116318) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 114354578415658) (lf 1810525) (lf 1810525)) (node (lf 7852564533) (lf 11006197796) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882882575) (lf 1144021519816441908) (lf 1062970466929311836) (lf 52228882882575)) (node (lf 139100905971869) (lf 1144016568390123578) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510321745) (lf 639585922467348488) (lf 6510321745) (lf 6510321745)) (node (lf 1139548160517701820) (lf 15972958318) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 99517145063587) (lf 125353654616164) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736546106338197510) (lf 1144050653250650224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214755541699262988326) (lf 8117504215927661133832) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162395) (lf 87969520500768) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 990895278289027114) (lf 11208302727)) (node (lf 1581225) (lf 8486258964412544385052) (lf 1581225) (lf 1581225)) (node (lf 134705007206597) (lf 15973376110) (lf 134705007206597) (lf 134705007206597)) (node (lf 110621361578709332299202606) (lf 8781532962685419290638) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 101165808427158) (lf 878297595318222876) (lf 990899678751719492) (lf 101165808427158)) (node (lf 12416524441) (lf 9298167911833444024360) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 1044938474622779443) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 14898937898) (lf 974935) (lf 974935))) (node (node (lf 8191075032088930599054) (lf 1026926277485690944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 9372081002112122585152) (lf 12953575611) (lf 12953575611)) (node (lf 123709958095008) (lf 7674539163777948139528) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023841345) (lf 936833390257455130) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503532199) (lf 1144050654123114616) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 891811141637423112) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498665) (lf 1062924287440945160) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457321) (lf 8117504229121800667168) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13490266249) (lf 3309929) (lf 1062958370958917674) (lf 13490266249)) (node (lf 134702859460773) (lf 9150422815860589019164) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951382) (lf 84670985691162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129722695761) (lf 999877191192526862) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8043492070650799079562) (lf 1144021518205829148) (lf 8707854103567829532742) (lf 8043492070650799079562)) (node (lf 1126003273486450842) (lf 9298167915131978907694) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451359) (lf 1112519963132674118) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615723) (lf 120959433146436) (lf 8389615723) (lf 8389615723))) (node (node (lf 10625612834976808796184) (lf 13422911600) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11806492703664705601568) (lf 1035953272043389028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 64328477483077) (lf 7231862342004387381256) (lf 64328477483077) (lf 64328477483077)) (node (lf 70926084087873) (lf 8191291202118238208026) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 11342766245) (lf 8412471985918548705304) (lf 11342766245) (lf 11342766245)) (node (lf 1925325) (lf 1112477078420455438) (lf 1925325) (lf 1925325)) (node (lf 136904835915945) (lf 6051225688587089690638) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506485) (lf 8781695102167609573408) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7305793448880598712356) (lf 1106053)) (node (lf 352293) (lf 109961364242456) (lf 352293) (lf 352293)) (node (lf 5302181903) (lf 1466410) (lf 5302181903) (lf 5302181903)) (node (lf 16040943843) (lf 7305649321597894688782) (lf 16040943843) (lf 16040943843))) (node (node (lf 1712265) (lf 3219847) (lf 1071986461069115434) (lf 1712265)) (node (lf 1564851) (lf 1026906484464451612) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 990890335318802468) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 90170691190816) (lf 1859763) (lf 1859763))) (node (node (lf 990895282853224602) (lf 1116999921649516590) (lf 1044949471350030416) (lf 990895282853224602)) (node (lf 8389107765) (lf 9371954894725486215220) (lf 8389107765) (lf 8389107765)) (node (lf 1144036915530088606) (lf 1071984266676387944) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 114852675792889672658419772) (lf 129757136912476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1335331) (lf 1026943873429831776) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 9298194964217533874272) (lf 125908377215173) (lf 125908377215173)) (node (lf 134705543946405) (lf 7674728314962298044424) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260685) (lf 8707601881097975398432) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 8191345250811324891172) (lf 11074084997)) (node (lf 11142328850567594819598) (lf 9372062965723380514840) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 14765416540) (lf 14430150867) (lf 14430150867)) (node (lf 138554371768524) (lf 78073915850766) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 8707755023276515573828) (lf 14429642899)) (node (lf 4362543129) (lf 1144001175227334686) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 122053777408042) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114389) (lf 114360215797796) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615247) (lf 1026922978950807610) (lf 1071978765695696990) (lf 88521357615247)) (node (lf 1135012671898730652) (lf 1144024269400817728) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332555735073) (lf 9127149576) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023726655) (lf 7674566195271317061658) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 125906229469349) (lf 1135032463510175844) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 135802974158899) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777063) (lf 8191345235418162102280) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359007) (lf 8560136014899087638560) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 891820483057057834) (lf 13355835527)) (node (lf 483379) (lf 8264925057125391384604) (lf 483379) (lf 483379)) (node (lf 134154714497220) (lf 738675004706947098) (lf 134154714497220) (lf 134154714497220)) (node (lf 139654017663206) (lf 8560181040999756775438) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1269787) (lf 878307490923020316) (lf 8707908145663846449220) (lf 1269787)) (node (lf 1531963) (lf 9150611973642008690728) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 990899676335603763) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 1048618) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140077751713934) (lf 107215269527616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 1144030867007455316) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 6936696422425988169736) (lf 6913040483) (lf 6913040483)) (node (lf 70927023743073) (lf 1062934181702877210) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503515783) (lf 6198808653873847435288) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747652) (lf 1112510063367127048) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642341) (lf 90169483231246) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 8781587015776552484896) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2195484) (lf 3285391) (lf 999913472794427434) (lf 2195484)) (node (lf 1098981675319574692) (lf 8265006121918684200988) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510272597) (lf 135800423792672) (lf 6510272597) (lf 6510272597)) (node (lf 13577380161132323209296) (lf 8781713106670514438158) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1286173) (lf 1008893187278503966) (lf 8781650087062056714310) (lf 1286173)) (node (lf 4362575931) (lf 8264979113515059462196) (lf 4362575931) (lf 4362575931)) (node (lf 105784551419033653416149022) (lf 1112516665268830288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833147) (lf 130855037943876) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516209176) (lf 138551888470140) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575585) (lf 126457259884646) (lf 12953575585) (lf 12953575585)) (node (lf 107598678076773038304034852) (lf 8707601867903835865096) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 116061638501487749844697152) (lf 8707854079378573721626) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 12416524453) (lf 900815593186639896) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 891811142040076302) (lf 1925339) (lf 1925339)) (node (lf 128108474212521) (lf 7305604285601620901902) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 1071944680835235872) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8781532974780047196196) (lf 1597573)) (node (lf 499749) (lf 7896161310237346398232) (lf 499749) (lf 499749)) (node (lf 1712209) (lf 12617932860) (lf 1712209) (lf 1712209)) (node (lf 8389501035) (lf 8707601871202370748430) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403111059) (lf 3383707) (lf 8117450201319434911804) (lf 10403111059)) (node (lf 1564823) (lf 1116978477548830748) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 1062939679999754276) (lf 16846135515) (lf 16846135515)) (node (lf 8389599349) (lf 108862389141536) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 878307492533633076) (lf 8560289170271767347292) (lf 18144022454287)) (node (lf 106115557187741) (lf 864793390553235514) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329693) (lf 135805658988654) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067049149) (lf 129757271130206) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1351717) (lf 1117015862219309152) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 9298276029010826690656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003056068993060733092) (lf 8707745983091911983112) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 882793492458586144) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3260753) (lf 8707863092075386617892) (lf 1105927)) (node (lf 16040583343) (lf 8264852999531353325596) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 15570722920) (lf 14430134419) (lf 14430134419)) (node (lf 62129856897071) (lf 8560136005003482988558) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 107212585173016) (lf 8560226106682844512324) (lf 1253401)) (node (lf 8120639513) (lf 1008916278968844328) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861148) (lf 127551335628842) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549813) (lf 129753378816036) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 1135014320964337722) (lf 1071986462277091436) (lf 122606352326799)) (node (lf 4362592315) (lf 9150593972437638709312) (lf 4362592315) (lf 4362592315)) (node (lf 8657838113) (lf 114358336749576) (lf 8657838113) (lf 8657838113)) (node (lf 140203773386943) (lf 738675004102967322) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1026919682362613922) (lf 1117019164512288870) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466154191170060422) (lf 16576938035) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 990866693402886152) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211553) (lf 8191237162221244547104) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1044942872669356074) (lf 1122313)) (node (lf 1532083) (lf 8412526031313100505116) (lf 1532083) (lf 1532083)) (node (lf 5839151175) (lf 936833390257528858) (lf 5839151175) (lf 5839151175)) (node (lf 1144045712696983726) (lf 936826796409225230) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10404224882845128286226) (lf 963856091493089308) (lf 1071964472044535876) (lf 10404224882845128286226)) (node (lf 94905178124558541550665754) (lf 6862999539014284247086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265136760400524181660) (lf 936857579513495603) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445950943288) (lf 120958896275516) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53328528793629) (lf 1144019867797536832) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 1117010368754810966) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 8117288043145546956808) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590881) (lf 7674728324857902694426) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 57727112241161) (lf 7822122132363240767512) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747592) (lf 1112518859460280328) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196226605860044900) (lf 108861181181966) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 8707854082677108604960) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1216014783430647814) (lf 3457393) (lf 114357799878698) (lf 1216014783430647814)) (node (lf 516147) (lf 109961632677916) (lf 516147) (lf 516147)) (node (lf 6510272537) (lf 936836688792412192) (lf 6510272537) (lf 6510272537)) (node (lf 2023669) (lf 90170288537626) (lf 2023669) (lf 2023669))) (node (node (lf 6241361947) (lf 878307491728326696) (lf 8781713137456840015942) (lf 6241361947)) (node (lf 33539064504349) (lf 9297996781644673400884) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862875) (lf 1044956066809086003) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816747) (lf 127556637229126) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954585) (lf 1008922877850550356) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953526433) (lf 139651399532656) (lf 12953526433) (lf 12953526433)) (node (lf 130307497681093) (lf 882780298319052808) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326211) (lf 8781650062872800903194) (lf 3326211) (lf 3326211))) (node (node (lf 128105521160357) (lf 7084360455804573614104) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432133) (lf 1062947927880466446) (lf 14027432133) (lf 14027432133)) (node (lf 1049465172316979368) (lf 6936696425724523053070) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3326265) (lf 936838887815594020) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 8191246171619522560036) (lf 1597575)) (node (lf 1433647) (lf 9150548914451132366872) (lf 1433647) (lf 1433647)) (node (lf 184725470322766) (lf 13154312260) (lf 184725470322766) (lf 184725470322766)) (node (lf 13429788193594314408036) (lf 882783596853936142) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2080579607) (lf 702645114081869848) (lf 8117459208518689669180) (lf 2080579607)) (node (lf 2023575) (lf 9372062967922403770396) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 103366105989162) (lf 14967070875) (lf 14967070875)) (node (lf 8389566565) (lf 127554087092256) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121423) (lf 1026927929504596020) (lf 8707908158857985982556) (lf 34636831121423)) (node (lf 139100906021021) (lf 1144024268998164538) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510338081) (lf 7305550239107557474312) (lf 6510338081) (lf 6510338081)) (node (lf 139104127525053) (lf 130857453863016) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6778331173) (lf 1144037459983581280) (lf 6778331173) (lf 6778331173)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273482311) (lf 8191246156226359771144) (lf 57731273482311) (lf 57731273482311)) (node (lf 3326223) (lf 999887084515049504) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 1062939680603734052) (lf 4764803079)) (node (lf 1071961176664227982) (lf 7084306414808068325404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 15839158380) (lf 6241820741) (lf 6241820741)) (node (lf 69826438291503) (lf 8117450176030667472910) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330428900450345598984) (lf 711654512359882780) (lf 8191345268403510935620) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 1117002670025932840) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 16576938026) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298276040562678857908) (lf 13153894442) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218076303) (lf 954870336271843392) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 1135012667536048192) (lf 4228341807) (lf 4228341807)) (node (lf 123710025113761) (lf 129751499767816) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148553160883421374) (lf 8707601877799440515098) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1026919682362613892) (lf 136352529055856) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 110514274869385) (lf 16577003528) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 999873892657643528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 882793496485330976) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188972293469052934) (lf 3457381) (lf 936857579513495594) (lf 1188972293469052934)) (node (lf 93091568025198314593337380) (lf 7084387479601361141788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631495) (lf 999883785980239898) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202601) (lf 8781641049076476379150) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 102815008792731) (lf 85771236016156) (lf 8781587036667273412678) (lf 102815008792731)) (node (lf 138001528610971) (lf 1117002670428586030) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976408625308) (lf 990900781685899334) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1121531563521933496) (lf 130854501072956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 35736342732825) (lf 123158725681248) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862534689) (lf 123158725001312) (lf 70922862534689) (lf 70922862534689)) (node (lf 1876069) (lf 8781370829800298774536) (lf 1876069) (lf 1876069)) (node (lf 70926889394241) (lf 7674737332057157451802) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57728185999369) (lf 8264852997332330070040) (lf 57728185999369) (lf 57728185999369)) (node (lf 876635) (lf 9529876494) (lf 876635) (lf 876635)) (node (lf 136904835916005) (lf 127552879132686) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506479) (lf 8707863089876363362336) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11745353871) (lf 3424627) (lf 1071977664975962154) (lf 11745353871)) (node (lf 974887) (lf 8265096193911231774748) (lf 974887) (lf 974887)) (node (lf 8120868889) (lf 1044923081459916832) (lf 8120868889) (lf 8120868889)) (node (lf 2007219) (lf 108861986488346) (lf 2007219) (lf 2007219))) (node (node (lf 6241624093) (lf 1026927928699289640) (lf 8707854109065387671632) (lf 6241624093)) (node (lf 68723570860061) (lf 9150449850652492824628) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 120954869743667) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846119099) (lf 120960238452816) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863938201) (lf 1135023667417153620) (lf 123705863938201) (lf 123705863938201)) (node (lf 1614019) (lf 9150548947436481200212) (lf 1614019) (lf 1614019)) (node (lf 130307766132933) (lf 999873890375516168) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178761) (lf 738678302637850656) (lf 3178761) (lf 3178761))) (node (node (lf 15637749897) (lf 900825488791437336) (lf 15637749897) (lf 15637749897)) (node (lf 15906480325) (lf 12013748250) (lf 15906480325) (lf 15906480325)) (node (lf 7449976939) (lf 8117288046444081840142) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 1062939679261016100) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 8560136017098110894116) (lf 548871)) (node (lf 7181131819) (lf 1008916277895102488) (lf 7181131819) (lf 7181131819)) (node (lf 5436465167) (lf 11006828580) (lf 5436465167) (lf 5436465167)) (node (lf 16040960235) (lf 738668407033200654) (lf 16040960235) (lf 16040960235))) (node (node (lf 14027071631) (lf 3473785) (lf 1062977062656868394) (lf 14027071631)) (node (lf 1515687) (lf 9150593952646429409308) (lf 1515687) (lf 1515687)) (node (lf 1549304248956256280) (lf 936838887815667748) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056403) (lf 129752707727386) (lf 2056403) (lf 2056403))) (node (node (lf 121508719763613) (lf 109964250431534) (lf 999913475076243536) (lf 121508719763613)) (node (lf 8389140541) (lf 1008905280094470196) (lf 8389140541) (lf 8389140541)) (node (lf 1008928926708973726) (lf 1112519964743286878) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889492541) (lf 13959692368) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15100813465) (lf 1135024766928781398) (lf 15100813465) (lf 15100813465)) (node (lf 1459221260487139394) (lf 9150612004428334268512) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 134706081079493) (lf 7231970428395444469768) (lf 134706081079493) (lf 134706081079493)) (node (lf 3178765) (lf 8117306070738196004896) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3162443) (lf 8560226089090658467876) (lf 1597587)) (node (lf 61027123585039) (lf 9371954879332323426328) (lf 61027123585039) (lf 61027123585039)) (node (lf 123159329734856) (lf 13960110160) (lf 123159329734856) (lf 123159329734856)) (node (lf 130307833233612) (lf 1044913185855193102) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268893319) (lf 109961363873816) (lf 8117459212916736180292) (lf 10268893319)) (node (lf 3825639449) (lf 1008893185466564638) (lf 3825639449) (lf 3825639449)) (node (lf 53332555816989) (lf 135803645329450) (lf 53332555816989) (lf 53332555816989)) (node (lf 7852433461) (lf 103365099356196) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030431759) (lf 878307492936286266) (lf 1071977666184069212) (lf 52231030431759)) (node (lf 864795044787683484) (lf 1008916280579457088) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 8657838173) (lf 84671522357256) (lf 8657838173) (lf 8657838173)) (node (lf 1139544861982818492) (lf 6051252716781923729434) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125905424130211) (lf 125357412712548) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 1144052852273938544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 8191291192222633558024) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195163) (lf 7231970441589584003104) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355786375) (lf 3195229) (lf 1044938474622779434) (lf 13355786375)) (node (lf 12886327464) (lf 756690506821730332) (lf 12886327464) (lf 12886327464)) (node (lf 1098999269653364932) (lf 16577839214) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 131407411994799) (lf 882783600880680974) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101165338640520) (lf 878300893853155356) (lf 8560289157077627813956) (lf 101165338640520)) (node (lf 16711622825) (lf 9371954888128416448552) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 1071960072789655603) (lf 123709890928797) (lf 123709890928797)) (node (lf 2040055) (lf 15570108458) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843104918) (lf 1026927930309902400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 1008922878186094676) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714698912) (lf 8191047997842755108872) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023808625) (lf 990876586591207450) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11745419427) (lf 1144050657881211000) (lf 11745419427) (lf 11745419427)) (node (lf 114912455598217) (lf 936823494652878856) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 1071931486695702536) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 8191291205416773091360) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7379454317793297612932) (lf 3391851) (lf 1071965570347876394) (lf 7379454317793297612932)) (node (lf 9002857885867424759972) (lf 9297996768450533867548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 738678303241830432) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926084186193) (lf 8707908115977032499214) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8043618172539944263818) (lf 864777999202385950) (lf 8781641079862801956934) (lf 8043618172539944263818)) (node (lf 1126004372998078618) (lf 9371954891426951331886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418639) (lf 135802974634054) (lf 69825364418639) (lf 69825364418639)) (node (lf 8389615675) (lf 122058944790596) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756950164884652056) (lf 13423370352) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806492703664705568800) (lf 125357748256868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 57731139018789) (lf 7674584199774221926408) (lf 57731139018789) (lf 57731139018789)) (node (lf 116061638510497148659695712) (lf 8781587012478017601562) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 92919941079177) (lf 756688307798474776) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679499) (lf 806234502782550030) (lf 1679499) (lf 1679499)) (node (lf 128108608430249) (lf 693632410759413774) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522869) (lf 1044923083070963744) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 7674728330355460833316) (lf 1138821)) (node (lf 7315218469) (lf 1117002668952191000) (lf 7315218469) (lf 7315218469)) (node (lf 7449862223) (lf 974890) (lf 7449862223) (lf 7449862223)) (node (lf 16846282987) (lf 7674584203072756809742) (lf 16846282987) (lf 16846282987))) (node (node (lf 1712289) (lf 3391869) (lf 129750962896938) (lf 1712289)) (node (lf 1466535) (lf 9150611967044938924060) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 1044925280483172388) (lf 6376087579) (lf 6376087579)) (node (lf 1728691) (lf 10737762336) (lf 1728691) (lf 1728691))) (node (node (lf 120958896808090) (lf 1135014320159031342) (lf 8781713142954398154832) (lf 120958896808090)) (node (lf 8389107741) (lf 1116991671688364084) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1112519965414375528) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 130856648556636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11208532131) (lf 123154631360608) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 1117015860944175200) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041039229124) (lf 8117450172732132589576) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293453) (lf 8781388857392947822624) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 8707854084876131860516) (lf 13221568645)) (node (lf 11745419407) (lf 7084261378811794538524) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 14764925020) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 7231970431693979353102) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 1008889888743620632) (lf 891820486949388356) (lf 14429708439)) (node (lf 8120705081) (lf 6862999535715749363752) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 135804584968234) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114357) (lf 120957285662756) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014166282395) (lf 107214866874426) (lf 8781713156148537688168) (lf 105014166282395)) (node (lf 1135011022429913244) (lf 8265096213702441074752) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 70925010313249) (lf 103363220307976) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747966) (lf 8117288053041151606810) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125905424130181) (lf 1144039659006836836) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575462789314) (lf 135803645329459) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608413863) (lf 8560280116893024223240) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440927) (lf 8781496943784004911136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3162463) (lf 936856480001851434) (lf 13355901063)) (node (lf 417827) (lf 6862999529118679597084) (lf 417827) (lf 417827)) (node (lf 1098999269653364932) (lf 84665818234906) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 131407344877742) (lf 8707754993589701623822) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 17044376608787) (lf 109961632899100) (lf 8781695121958818873412) (lf 17044376608787)) (node (lf 33539064422427) (lf 1035920280788975656) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510330736797) (lf 990899678147739716) (lf 121510330736797) (lf 121510330736797)) (node (lf 2039929) (lf 107764756545596) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 1116998270033264704) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 1008923977697722454) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 7231844327605877866504) (lf 7181475939) (lf 7181475939)) (node (lf 70927023743041) (lf 7231970438291049119770) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8486285992611741450374) (lf 6641530511643681980440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 936859236700815496) (lf 999897532694511624) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454227497) (lf 9529802766) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375405) (lf 936836692013875232) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171471) (lf 3309935) (lf 1044949469739221034) (lf 1171471)) (node (lf 466995) (lf 864776897878818844) (lf 466995) (lf 466995)) (node (lf 8120885333) (lf 846764694902824992) (lf 8120885333) (lf 8120885333)) (node (lf 13577380161132188991568) (lf 1062927585975828494) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 2214830107) (lf 107212987826206) (lf 999907977518104646) (lf 2214830107)) (node (lf 35738222026781) (lf 8412553066105004310580) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 1071971067906097203) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599019) (lf 13154385988) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805829789) (lf 139651399639166) (lf 10805829789) (lf 10805829789)) (node (lf 12953559225) (lf 1117019164847833190) (lf 12953559225) (lf 12953559225)) (node (lf 130307766132963) (lf 8781388844198808289288) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162371) (lf 990876589007536154) (lf 3162371) (lf 3162371))) (node (node (lf 11342749833) (lf 8264925054926368129048) (lf 11342749833) (lf 11342749833)) (node (lf 1794187) (lf 1112497969141694478) (lf 1794187) (lf 1794187)) (node (lf 136904835670185) (lf 693632416530776078) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473719) (lf 846766893926006820) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 882795695508586532) (lf 1138823)) (node (lf 892965) (lf 8265096191712208519192) (lf 892965) (lf 892965)) (node (lf 62128917192783) (lf 12617441340) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930661) (lf 8781388847497343172622) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161207443) (lf 3473791) (lf 8560172059089269456956) (lf 14161207443)) (node (lf 2023615) (lf 1134992876326748188) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 1071946878650048548) (lf 14832853147) (lf 14832853147)) (node (lf 8121131109) (lf 114359947362336) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 109964250480692) (lf 8707863122861712195676) (lf 52229017165851)) (node (lf 139101174472891) (lf 9298023806540972556346) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051105) (lf 78074452492296) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104664527069) (lf 130856782774366) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3557072931) (lf 1117015860944044099) (lf 3557072931) (lf 3557072931)) (node (lf 7822338331541218279556) (lf 9372063005305799114848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 8781532959386884407304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 891800691847544864) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 8781650068370359042084) (lf 1006706695)) (node (lf 16040452239) (lf 9150296715071022415900) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 15570231400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826572574767) (lf 8781496933888400261134) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677910025) (lf 1116976279800709144) (lf 8707800059272789360708) (lf 1677910025)) (node (lf 94300641436780481642561560) (lf 1026930677478359080) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12839492372788973043740) (lf 130849266098218) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547861) (lf 130852890460196) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 1144021520219095098) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 9298167925027583557696) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 120955406614536) (lf 70925010214945) (lf 70925010214945)) (node (lf 1148555360443678942) (lf 6936714446720102334490) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1026913085091496068) (lf 1135033563021803622) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035945575395639430) (lf 9127223304) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394278) (lf 8560289124092278980616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244321) (lf 8560172043696106668064) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188972293469052934) (lf 3514795) (lf 1062957271447273514) (lf 1188972293469052934)) (node (lf 1466531) (lf 810733702350274588) (lf 1466531) (lf 1466531)) (node (lf 6376054855) (lf 1112503467505221658) (lf 6376054855) (lf 6376054855)) (node (lf 62129856946281) (lf 8191345238716696985614) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10404368998033204142098) (lf 963877533110681628) (lf 8117504250012521594950) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 7084360467899201519662) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344028) (lf 936857586157355078) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 136905708437736) (lf 122058407919676) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 35736342749209) (lf 1144021520621748288) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 1144031966519083094) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 8191075019440519381000) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590849) (lf 8117450182627737239578) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 31338833158153) (lf 8264843990133075312664) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 1071955126732570632) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040680) (lf 114358739402766) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408175) (lf 8781641058972081029152) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1216014783430770703) (lf 3482023) (lf 999920069864292394) (lf 1216014783430770703)) (node (lf 417831) (lf 1117002669220626460) (lf 417831) (lf 417831)) (node (lf 8120885273) (lf 936847139521822752) (lf 8120885273) (lf 8120885273)) (node (lf 2056437) (lf 10335109146) (lf 2056437) (lf 2056437))) (node (node (lf 4093911069) (lf 109962438205480) (lf 1062958372301406278) (lf 4093911069)) (node (lf 68723570860085) (lf 7822284277342989189172) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 1044956071842349148) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 129755660517446) (lf 17114816731) (lf 17114816731))) (node (node (lf 12953329823) (lf 1026937272601968724) (lf 12953329823) (lf 12953329823)) (node (lf 869299194305118368) (lf 1144050658216755320) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307497681061) (lf 891787497708011528) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 8781695098869074690074) (lf 3514795) (lf 3514795))) (node (node (lf 128104447385737) (lf 900818891721572376) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832771277) (lf 98415821193230) (lf 14832771277) (lf 14832771277)) (node (lf 9150634525732254580904) (lf 7231844330904412749838) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359035) (lf 990882084149346340) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 8707755005684329529380) (lf 1204363)) (node (lf 25841409253391) (lf 8486511163792654336024) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271053890756686) (lf 16577495108) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104127639781) (lf 891790796242894862) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 8560280145480326545468) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 9372080982320913285148) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 103362079457322) (lf 14698569883) (lf 14698569883)) (node (lf 8389566549) (lf 129753110380576) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165839) (lf 107214464221236) (lf 8781695135152958406748) (lf 52229017165839)) (node (lf 106115557138589) (lf 1008908578629353530) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 8559928836122088685576) (lf 70925010329681) (lf 70925010329681)) (node (lf 1139548161054703836) (lf 15570305128) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 55528894308389) (lf 1144037459110920259) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1117018059967430756) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 8560181037701221892104) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391763) (lf 1044923081459843104) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543626759) (lf 3211609) (lf 1071946879858491428) (lf 1543626759)) (node (lf 12953444521) (lf 900812294920142876) (lf 12953444521) (lf 12953444521)) (node (lf 7852499029) (lf 15838666860) (lf 7852499029) (lf 7852499029)) (node (lf 110621361578709332567834702) (lf 8191237152325639897102) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 101715631349897) (lf 878288799225069596) (lf 8560280149878373056580) (lf 101715631349897)) (node (lf 16711622837) (lf 1144024267790204968) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 882808885621522483) (lf 139103053766869) (lf 139103053766869)) (node (lf 991351) (lf 13288128554) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 963877535526600768) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1144019866925006912) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 130851011411976) (lf 123709890896033) (lf 123709890896033)) (node (lf 9408965512754617893054) (lf 8781388854094412939290) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3154452519) (lf 138551552344176) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035271) (lf 98415417835528) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 8707908112678497615880) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 8560181050895361425440) (lf 3375401) (lf 3375401)))) (node (node (node (lf 145138219417609) (lf 3359079) (lf 990900775847247914) (lf 145138219417609)) (node (lf 11363716799950966136882) (lf 900822190524940316) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118211661586583) (lf 1044919782925033498) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913489) (lf 990869991937769486) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102814874558611) (lf 1116978478823964700) (lf 936857582734803014) (lf 102814874558611)) (node (lf 855787295844221082) (lf 1144024268192858158) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 1062958370958917683) (lf 1826911) (lf 1826911)) (node (lf 136905708339384) (lf 12617515068) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 53328528777241) (lf 125357748936804) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806208975238779568160) (lf 1117015866312949856) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 57731139264581) (lf 720650715760164872) (lf 57731139264581) (lf 57731139264581)) (node (lf 70926621089889) (lf 8560181047596826542106) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10920940896786378440740) (lf 711652311524687896) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1486246157188972610) (lf 12013649934) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 128108608659657) (lf 129751902421006) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375413) (lf 8781650066171335786528) (lf 3375413) (lf 3375413)))) (node (node (node (lf 783713206178758790) (lf 3473779) (lf 120954869743658) (lf 783713206178758790)) (node (lf 974871) (lf 8265105201110486532124) (lf 974871) (lf 974871)) (node (lf 8120967193) (lf 135800424497184) (lf 8120967193) (lf 8120967193)) (node (lf 2056439) (lf 114359544709146) (lf 2056439) (lf 2056439))) (node (node (lf 10478164998020239958042) (lf 107213658914856) (lf 8781641085360360095824) (lf 10478164998020239958042)) (node (lf 4362575925) (lf 9298023803242437673012) (lf 4362575925) (lf 4362575925)) (node (lf 122610245099679) (lf 120958292590684) (lf 122610245099679) (lf 122610245099679)) (node (lf 9372081034554964132026) (lf 122059750096976) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12953329821) (lf 1008923977362178134) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 130307766132901) (lf 1044909887320309768) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211529) (lf 6936714450018637217824) (lf 3211529) (lf 3211529))) (node (node (lf 8560118005452542083208) (lf 8265006119719660945432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906611405) (lf 10737836064) (lf 15906611405) (lf 15906611405)) (node (lf 8255299691) (lf 8191075022739054264334) (lf 8255299691) (lf 8255299691)) (node (lf 3309885) (lf 1071946878649974820) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 548883) (lf 3473729) (lf 8707709969688055742500) (lf 548883)) (node (lf 10994736881380318601250) (lf 1026930676404617240) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6375989319) (lf 16577232932) (lf 6375989319) (lf 6375989319)) (node (lf 15906726115) (lf 6936714440123032567822) (lf 15906726115) (lf 15906726115))) (node (node (lf 1712271) (lf 3539321) (lf 1071984262045827114) (lf 1712271)) (node (lf 1515671) (lf 9298167905236374257692) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 936847139790258212) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 130852219371546) (lf 2056371) (lf 2056371))) (node (node (lf 103364831715482) (lf 1026916381881040942) (lf 8707908152260916215888) (lf 103364831715482)) (node (lf 68723839311901) (lf 9150593965840568942644) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144037465621479582) (lf 1062977062656868403) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889361469) (lf 122060555403356) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15101075617) (lf 1026943869671735392) (lf 15101075617) (lf 15101075617)) (node (lf 178126521409602) (lf 9371972933313251541088) (lf 178126521409602) (lf 178126521409602)) (node (lf 134706081079461) (lf 8560136001704948105224) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195149) (lf 8191093047033168429088) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3195211) (lf 8707800041680603316260) (lf 1597603)) (node (lf 11142112669538808283150) (lf 1116976278525575192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 16577593424) (lf 5839167571) (lf 5839167571)) (node (lf 138554371817676) (lf 1062927584633110542) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 14429659287) (lf 109964250251288) (lf 8191246189211708604484) (lf 14429659287)) (node (lf 8120639541) (lf 9150593953745941037086) (lf 8120639541) (lf 8120639541)) (node (lf 51133398294557) (lf 120952453488682) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980582645) (lf 107763145932836) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550798358) (lf 109963646165050) (lf 1044957167931424862) (lf 86441664369572614550798358)) (node (lf 1135012671898730676) (lf 109964048597056) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6510321697) (lf 87970057289736) (lf 6510321697) (lf 6510321697)) (node (lf 2089087) (lf 6936696432321592819738) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436579) (lf 1117018061242564708) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 9372081032898448162936) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643271) (lf 8781587002582412951560) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391773) (lf 7305757417884556427296) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3244381) (lf 1062952873400696874) (lf 10134610055)) (node (lf 1466419) (lf 9150341751067296202780) (lf 1466419) (lf 1466419)) (node (lf 120960574963908) (lf 1466496) (lf 120960574963908) (lf 120960574963908)) (node (lf 140203773485231) (lf 8117459183229922230286) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 828750302635278472) (lf 878304192388087836) (lf 8707863109667572662340) (lf 828750302635278472)) (node (lf 16711622809) (lf 8486529186987256873000) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 1112497972765573188) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089207) (lf 15838576682) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104910) (lf 1035935129564659776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 116561655234644) (lf 12953575583) (lf 12953575583)) (node (lf 123709957996704) (lf 8707556831907562078216) (lf 123709957996704) (lf 123709957996704)) (node (lf 70927023808609) (lf 999883785980166170) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 936847137911209992) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243881) (lf 84671925010446) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195179) (lf 8560226086891635212320) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1171595) (lf 3195245) (lf 108860241657898) (lf 1171595)) (node (lf 1098981675520925874) (lf 9371783744745506291740) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553853078) (lf 1112479278651703328) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084153425) (lf 8781695092272004923406) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 8043618171440365453450) (lf 878307491057238046) (lf 990900778263347270) (lf 8043618171440365453450)) (node (lf 1548349) (lf 7084387492795500675124) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 1044949469739221043) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833435) (lf 127556503011396) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625756967207516225564) (lf 136352864755832) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806492703664571351072) (lf 1117018065336205412) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 59930162274341) (lf 8117306057544056471560) (lf 59930162274341) (lf 59930162274341)) (node (lf 116061638510497148122693696) (lf 8191345245313766752282) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 128104447402149) (lf 9150341748868272947224) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 98415820488718) (lf 1794243) (lf 1794243)) (node (lf 136904835899593) (lf 6936669404126758780942) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 8781713116566119088160) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 8117450188125295378468) (lf 1204357)) (node (lf 499755) (lf 1135017067461705752) (lf 499755) (lf 499755)) (node (lf 6375989263) (lf 2023466) (lf 6375989263) (lf 6375989263)) (node (lf 1126030764565946594) (lf 8117306060842591354894) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 114359947870344) (lf 3416479) (lf 130850474541098) (lf 114359947870344)) (node (lf 1466519) (lf 1035913683719208988) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 1044933530847346724) (lf 14967087323) (lf 14967087323)) (node (lf 9224480056518695862450) (lf 103364830920736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120958896832669) (lf 1144021519413788718) (lf 1062963869859545168) (lf 120958896832669)) (node (lf 95509714830349899919687708) (lf 1135006070466281524) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 6510338141) (lf 127551939608627) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180253) (lf 14764998748) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15235063971) (lf 123152819290179) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 1135030259722092640) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041039229092) (lf 8191237149027105013768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326221) (lf 738678308409212960) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 8781641061171104284708) (lf 13221798021)) (node (lf 16040452263) (lf 900806797361922076) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 16577691740) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574827) (lf 7305757407988951777294) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 8117504248913009967172) (lf 14429642887)) (node (lf 3825541145) (lf 9150422822457658785832) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861204) (lf 127550328561706) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549861) (lf 122056797306916) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326811) (lf 1116994971498381370) (lf 1062977063999078504) (lf 122606352326811)) (node (lf 1135012671898681500) (lf 8412724209487914467392) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 8657838161) (lf 107761266884616) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824415) (lf 8560009910810986151962) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229436549) (lf 1144039662764933220) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 135805256138803) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407143526599) (lf 8707854069482969071624) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490079) (lf 7674728328156437577760) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3211615) (lf 990899676335603754) (lf 13356032135)) (node (lf 417811) (lf 7084360458003596869660) (lf 417811) (lf 417811)) (node (lf 134155184283844) (lf 846761396367941658) (lf 134155184283844) (lf 134155184283844)) (node (lf 139654017663150) (lf 891790800135438350) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 32437673631771) (lf 954848892238331932) (lf 1044942874280263748) (lf 32437673631771)) (node (lf 94902964506261946789871642) (lf 9150620980841263448104) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053717661) (lf 1112516664463523908) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034793) (lf 108864268189756) (lf 8658034793) (lf 8658034793))) (node (node (lf 18144022470681) (lf 1116999922857476160) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 1035945575461994582) (lf 17114325179) (lf 17114325179)) (node (lf 7181492323) (lf 7305631303900850290696) (lf 7181492323) (lf 7181492323)) (node (lf 70927023611969) (lf 8117414153830718210074) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1384489) (lf 7084252369413516525592) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 1112516660436992008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500738601) (lf 103363622961166) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440941) (lf 8191345248612301635616) (lf 3440941) (lf 3440941)))) (node (node (node (lf 25840603750407) (lf 3375473) (lf 1062963868517138474) (lf 25840603750407)) (node (lf 516153) (lf 9150449837458353291292) (lf 516153) (lf 516153)) (node (lf 5839167513) (lf 882793492458659872) (lf 5839167513) (lf 5839167513)) (node (lf 679987) (lf 1071934785230585870) (lf 679987) (lf 679987))) (node (node (lf 33537319477275) (lf 1135014319085289502) (lf 8781695123058330501190) (lf 33537319477275)) (node (lf 68723839311931) (lf 837768494254080052) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424395685918) (lf 1112519963803762768) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980599003) (lf 114362497499206) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910173) (lf 139651400097918) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 136352864600176) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474425541) (lf 738665114269679624) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227907) (lf 8560289133987883630618) (lf 3227907) (lf 3227907))) (node (node (lf 15637749925) (lf 8486285983811285401624) (lf 15637749925) (lf 15637749925)) (node (lf 1925259) (lf 990890333842407438) (lf 1925259) (lf 1925259)) (node (lf 1117020816129425608) (lf 6051252710184853962766) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522871) (lf 882795691481841700) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 7674737337554715590692) (lf 1204359)) (node (lf 892989) (lf 9150539907251877609496) (lf 892989) (lf 892989)) (node (lf 1513271053890756686) (lf 13153894451) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584194661) (lf 738668412804562958) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 3277185) (lf 8707746011679214305340) (lf 14161240211)) (node (lf 1368215) (lf 1144000075715706908) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 1071946879254511652) (lf 14967070931) (lf 14967070931)) (node (lf 8121131093) (lf 120957017227296) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022421519) (lf 1008913530995081268) (lf 8781650099156684619868) (lf 18144022421519)) (node (lf 103916399665309) (lf 1008916280176803898) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338129) (lf 6051171642093026263048) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527037) (lf 14899216478) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6778298403) (lf 1117015865977405536) (lf 6778298403) (lf 6778298403)) (node (lf 8412634141899923931268) (lf 9372081019704308629600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 882780302345797640) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260687) (lf 936836688792338464) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543577607) (lf 3342673) (lf 999889285820432420) (lf 1543577607)) (node (lf 131403384938639) (lf 6641584557038233780252) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 16577790056) (lf 1744981) (lf 1744981)) (node (lf 61030076833839) (lf 7305793436785970806798) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214797321) (lf 1116999920173121560) (lf 8781587035567761784900) (lf 2214797321)) (node (lf 12953526453) (lf 1035937876733116456) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 130849870561322) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443547829) (lf 11006902308) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 109964048818240) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 123710025212113) (lf 122054918258696) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148555360443678910) (lf 7231862351899992031258) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8412526037914533249156) (lf 1144040762276560998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614661) (lf 12013600776) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076843046387410583718) (lf 8707863076682223829000) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277089) (lf 8707745996286051516448) (lf 3277089) (lf 3277089)))) (node (node (node (lf 145137145552902) (lf 3375461) (lf 1071964470836232234) (lf 145137145552902)) (node (lf 1466515) (lf 9150395794262824747036) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 990876586591281178) (lf 5839052823) (lf 5839052823)) (node (lf 70926084202605) (lf 8560280120191559106574) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10404369013426501156891) (lf 1008892087766876188) (lf 8191291226307494019142) (lf 10404369013426501156891)) (node (lf 138001528627387) (lf 900825490267832366) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811278492) (lf 936857582130823238) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1121531563521933496) (lf 127555966140476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528793625) (lf 116561655914580) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 1026943873765376096) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 8560009900915381501960) (lf 15504007331) (lf 15504007331)) (node (lf 70926889525345) (lf 8191237158922709663770) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 57728185999397) (lf 9150287705672744402968) (lf 57728185999397) (lf 57728185999397)) (node (lf 745551) (lf 1112519958971924488) (lf 745551) (lf 745551)) (node (lf 13282196226605860044840) (lf 120955809267726) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440943) (lf 990879887542419488) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10671480967) (lf 3539313) (lf 1044956066809085994) (lf 10671480967)) (node (lf 417815) (lf 1135017067730141212) (lf 417815) (lf 417815)) (node (lf 8120967253) (lf 936836691409895456) (lf 8120967253) (lf 8120967253)) (node (lf 2007267) (lf 103364428267546) (lf 2007267) (lf 2007267))) (node (node (lf 6241394717) (lf 109964250382376) (lf 8191345275000580702288) (lf 6241394717)) (node (lf 4094124061) (lf 8265006135112823734324) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162911) (lf 1071977664975962163) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 130855172161606) (lf 17114816699) (lf 17114816699))) (node (node (lf 15100813471) (lf 116561319690324) (lf 15100813471) (lf 15100813471)) (node (lf 565315) (lf 1144052857240010876) (lf 565315) (lf 565315)) (node (lf 125909316706469) (lf 936823494652805128) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 1044919784536080410) (lf 3547567) (lf 3547567))) (node (node (lf 12416524425) (lf 8264952076524132401176) (lf 12416524425) (lf 12416524425)) (node (lf 15906513101) (lf 135799216537614) (lf 15906513101) (lf 15906513101)) (node (lf 1117020815994978472) (lf 7305631307199385174030) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391803) (lf 999889283538305060) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3260743) (lf 8781541981979301953572) (lf 1335435)) (node (lf 34637770743823) (lf 1008889886931681304) (lf 34637770743823) (lf 34637770743823)) (node (lf 1513271053890756686) (lf 13289021510) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104127590605) (lf 936826793187688462) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 711652313336627224) (lf 8781641074365243818044) (lf 5838725143)) (node (lf 1515577) (lf 8265006123018195828766) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 135802302988330) (lf 16846119067) (lf 16846119067)) (node (lf 8389566517) (lf 130852622024736) (lf 8389566517) (lf 8389566517))) (node (node (lf 52231030448159) (lf 1116999922052169780) (lf 1044956068419797084) (lf 52231030448159)) (node (lf 139101174472885) (lf 9371954898024021098554) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332689952801) (lf 8707502788712033533960) (lf 53332689952801) (lf 53332689952801)) (node (lf 1139548161054703804) (lf 130857722298476) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6778429477) (lf 1144037463741677664) (lf 6778429477) (lf 6778429477)) (node (lf 12027736550504854511682) (lf 1117019159479058534) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273252903) (lf 8707754990291166740488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424531) (lf 1062937480237760544) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4764852231) (lf 3227993) (lf 882808885621522474) (lf 4764852231)) (node (lf 1433769) (lf 8264898035527627112476) (lf 1433769) (lf 1433769)) (node (lf 12544308438262509879364) (lf 16577822828) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 110620845065368920025317422) (lf 8560172033800502018062) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828750302635278472) (lf 756690508633669660) (lf 8707854102468317904964) (lf 828750302635278472)) (node (lf 12953526425) (lf 1008898683024703528) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 882808889044140092) (lf 121510733455517) (lf 121510733455517)) (node (lf 1040503) (lf 13959299114) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 1008911878976176192) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 9298276011418640646208) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 9127854088) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023841401) (lf 882790193923702810) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6912548903) (lf 139651063988336) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614601) (lf 846775145363636232) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243941) (lf 8781695088973470040072) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408169) (lf 8707755003485306273824) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11342651529) (lf 3408231) (lf 999907975236206634) (lf 11342651529)) (node (lf 11363716797751741530148) (lf 8264979100320919928860) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976533143) (lf 1062947928685772826) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084202577) (lf 8560289127390813863950) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 102815008776339) (lf 1116999920441557020) (lf 8191345269503022563398) (lf 102815008776339)) (node (lf 1126004373065261234) (lf 1008901981559586862) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690001951) (lf 1062958371697426502) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056315) (lf 108864805060676) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293661) (lf 126457260105830) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806492703664705601592) (lf 1135030264822464608) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 59930430971973) (lf 738665108498317320) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926621089857) (lf 8707755000186771390490) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 89464347826474012186542088) (lf 900812294651707416) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1679555) (lf 16577052686) (lf 1679555) (lf 1679555)) (node (lf 128108608659625) (lf 130851414065166) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391797) (lf 999887086797176864) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171593) (lf 3252619) (lf 1044957166320730154) (lf 1171593)) (node (lf 93696104730989123072213014) (lf 8412724189696705167388) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549291054145634328) (lf 90163376373796) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023635) (lf 120956614574106) (lf 2023635) (lf 2023635))) (node (node (lf 103914654638235) (lf 1116999921246863400) (lf 990906275821486160) (lf 103914654638235)) (node (lf 35738221977629) (lf 1008916279774150708) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612319) (lf 1062971569863491678) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 127557308317776) (lf 2072701) (lf 2072701))) (node (node (lf 15100813469) (lf 1026938372113596502) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 1144030862041284692) (lf 1728707) (lf 1728707)) (node (lf 134705812644037) (lf 1062924286098227208) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227913) (lf 7231862355198526914592) (lf 3227913) (lf 3227913))) (node (node (lf 3154468899) (lf 864774698855563288) (lf 3154468899) (lf 3154468899)) (node (lf 5436465223) (lf 12013797408) (lf 5436465223) (lf 5436465223)) (node (lf 7449960491) (lf 8560009904213916385294) (lf 7449960491) (lf 7449960491)) (node (lf 3350935) (lf 90168543756324) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d605b8164a4e70f5c21d842124e312c4937c845105d49b621b84d8a4c30fe4930526b85260312934c3f307861092933c43b23f549861bd926109a14996221844124b5498e3c587b702d54986221844124b9497e444880c9077220c41d42df84a60b7a907c48f241d1ee63ff87b8a4bb496c1f851f98d9647e292dc60d0c161a3a92cd0eb21b6103486b50eb880610048755257804a0fc292ac6f105bd494e1c0868ea4a3144c259524f8ffe1e3a3dbc86b0f6d2116445884488cb1b2c232524d905e14c4210524ba39e06c2924c48f0a0d491e29a8420a48b1ac438f52438a5e1082920c82f084148fe36586c70a1548f636586c70a0548ee146868b0b6948e62d4864c8f4701ac3c287871112222c3d1877d01aa000402c5237859a3e4a91ac5230a623ec2919c02d00c948c602283bb076148be508847d16e948b61ef83e52457095c12a8028a453148c2988fcea44f16a41dc83b0a44b14bc861413382661412911c837109610641eb84b0a43f487c91085170a464462910d21f21fe143c882521f8a3214bc29290f6a26b06fc89a521d8a561082434c85310d1486e0178398a4330b0c063521787d6141290ac0ab08c546de363834f236d1ce63638738a427094415d8266a423015c3c8c79111121dea0a5c2870506052a907c53909ad48361bb8419070e482e407882ea2ff10648aec78f0ffe20da36cc6c50db1270e362917e8eff21fc3bf48679116219a475c74d11d524fe362915c91d71d7c4e148e5a3720972450c2c722b9227e44f893f11d622b244fc8e5113e2282472c16111c90b4e12580cf05a5482612582d2a40f01a40339205850e0a0c0a052038d8a0b1436b5201891a048406a51ff8f26203e445880ea3fb453c3c251fb86ee47de8fb806aa2ff17b48bf51f9885611928fbc38723eb1e3c3ff8816a3e7207443f8794a3e32134444882c9013202440588908feb224c3fa489f82b2227a475c15502c223aa8f7c1ab064947b60798e78a3d701a418c91969007070c2db435d90060d728f4c293017d479e74880ed1cf147960768e86a3c715b434751b38d8a0b148d945e98d8a17a436b51d38d8a46ca4c6c6850e4125361a9864c929325344c689b90ec225224a6c94d23a61d7449f51d38ebe1d844c64a1b84023fb24a9c953143545660ee827f22b21ef28c1c12704fe460c3d64953a3a6254a8ecc0fb1dad1f961a791d88eef1ddc3f2425d849209728eec6c70dd61cd2740c06923ba478c0768e80a3c701a4033811d022a371a8f0c251063e0adc3598266a3bf17444b151dd80d2019c6e48e9923b7048473847c390ea1f0a8ecc06904a61bdc172499b8952033c73f495392a61d844cd4805900a22064418880a3af01a480180f31e694756357872091cb055c472426b84a209aa8e9c7470e9224fa8e8c7c310ea22128e7c251056e099a8e6c0ed1ced472e7be820f1ef547260348e71028f03c4747414382860a4c0a351c782ca1e1c44587b2a38b39dc0798ed2a3871acc39051c18eee20227b4cf6901da3f428dfc5510b1946f636286a923760a1436b48798d8a1ab415e86d68ef31de443c8670a37715442db51b990061f7e44787dea36f1bdc39c47e78ef21f9c13f47c1900a220c3e0485d912621728dacead0a523aaa8d9c6a70dad21ce43a8872a36303dc73851af8d0e0a728d6c6eb0d1d46ae2d5829ca3531adc13451a790020d724c9c6c706a61ce439d8687045e0a724a6c94d0ec6264a3d0c0f301da3a5a3bac7750f4145261299148a34b094c36386f70d1d468e0cd819912310996128826484d3094413451a186760804168c6e504960b428a4c6f72291467e3758736a33b0b0c8cdc0a7018907360c681cca33310ac2254725892a038a391c7250cea1c8a8cbc2530de20b8a8cac6cb014e10ac23151938d06163a16ec25305b91b6e36286daa3231b240e385570b69165e33a8685089116462c886770b2d032621d8dd68183032414380c0a31f2cdc5c8875f17294636141829103f9462e59c8ba10e862e8a431c3490e711dc63b88862902321fc40846dd85821b728c4c80f111620f28c3c22b230b09fc3eb918391061faa1d8c37d07614606362917f858a1b7250dc9c313261d3c4a6444f94360a4c39d4447888e19e4227517d8cea1a142224895912a1f6643a87d8a2f7095c054914a94371b1c23186850e6928660e185b8942f286450b8a1b08d628828bcc2c70db91b6e16386da9433284c50c846d1429284e2388477142545de0e485510b6945d635486d4a2e702b4280835508c61a1439c517186ee157c1c4516f856e0dd28b6c86b109145ae357868ea2d3076402c47cb8ee21f2a40ac60507e11eee40a88530f75459e24b868ea2cb1c5434751638c0a18923e3c88b0f8d458624d83f0a2bf00ec02c515d8d4e1b6240cc8891031456e13f87dd22b3224c3f35157807e01ca8aac3550dd645328a9c78522a322243c8514f91121e8a8a6c6c709f21ce28a5c6c903860a72167c24b04020bac1675149869e0b928a3c34f0dee0b828a2c1a5035a00a21b2c33702b20d928a1c6c70c922e7e0e485ba95a318cc0e08228959f2b445cf85cd159d2b462df85c315a145062df8b6ea27f070c2da45e5838617941d385b6a27b16fc2a58568a2770a84124819f05fa096a89cc1f903d20a7289bc2a105d20d7a89ac54b0b41) (ReplayFast.packedGroup 6 0x1e5a9a4c77b22a24d0a9a3c02b03da01929a2c04f05394d0e207811d00e14d061a682dea67f0e0497b533d807e102c08980ed267701c48a9806aa67318148b0c06922c14cde1a68854a66b16248b1533383b2457a998c0b7226d4cbe2af91f5a3ea01aa996c5a90be54c1e3569306a6570fec2bd921aa64f11549934b4f8b3a2d3a994c43b23ed4c9e204859d073d47d68fa8388a64b1824991c6070d1d4c8635c8264a63f06c40da858704cd4c761d1821b0b32193298dc455074145961fe83f109ae18248b253199f521a3c30483f0a5fb019c302857d25f94c5e2ff87eca62b156c1c4531386f60fec1f85311a3761932987c1cf00b14c361fd9302a473181491c52f3881e4bca985c18f0b4e1562984c57d07fa07bc31585f700221c54983c2bd0db14c1601181b4a60716249475301857a099a97fc3a323e6455a971d2e300ad4bf650992f6a547076496b92a300b14bee1fd85730b0a0e2c7d484d90c3a0fc297cc49d0d1d4bde1fe862125231c543878fa925221a3a97ac34b10a94bce0908070a5e30fec1dd858924354bbe017858907354bb62cc83a2a5d70d3c37b873ca3c715e48f152e98aa216d23f9c56910a61fca973c41104422262972c42b08c54b8e9518386a5c3122425852df88be02c295fc489257d06560ca876ca5bb205c96dd24f00d54b6640c880ca5af15941c452d5a2be066c1c452d38afa18922ebc5d70336174a968c78700d54b3e3588720a59b20643bd52cb87f615ec31252c9885e0262963d15100e14b1609680e705be2154342867508961362961c6b508994b062d483aca57f143c25852bd8d6a163a95dc04500514ae68ca83aea56f4a8c1c452b58ef620641d04a13831e284a959c5cd00b14ac62cc92af88a20e92956c21b00f94aae21d8386a553063401452a78916035a939c5af0ab1162e2bb858b0d1d49562ce83a2a40318fc8a0c86d104144de01a8056a26b115444150eb82620a72795c03500e1284e2b885a50ab1226601a8072912f012c03e489380c20eba447c6f7069e0b7a446c12124020004038488b8b520ec2444c04b244d220e01f83a090ff0fe490d487d8a4649ca43dc3ff0f1d21d61ff841a90d71b0489a444f8d8e113a432c47d1425168e36085a28b431b042d0438786ee0e1a1c2c37707090e261bb838888b31b0c22c46d38d7a1b4a396c6bf0e590e961bc83a4873f0de41cf43a386f20e8a42dc5c12281096e124825a84bf092412f43a186f20e8242cc333226d0b3e19d82ce90ab094c92a48399e560ffc8754671910619c23cfc8830f3d024644180908fff220c41c47e98ffe1fa2004c7ff00111e6e3ff879a8fdb222c3f647a990aa1ea2429c87510b51f4643a87d08c07223c3014773911e1dca426c88f1119210644788588fef223c3fb47a7911e1e9a3e9c8930fa51eae44987aa856b214c15a483f90a622623fec8530ff920ae4358896905321ac420476f90fe1dba413c87f107d207643f881c8fd722243f5476d91121db2412c889109919c643d86708fe721f4338460390ca180a1eec82b07b91fc641483dc8fdb209c1ee47eb904a0f7215ac7f105691fa63f982b484ff1fb413f479f8fd609fa3cec7e904fd02463cf80908ee71e7404840098ee600223b7c76f00111db63b68008a54301a40338142a2af102c8ab521b805a0e5a450c6c51141200e3648802a42b10cc90a519f8d8e467a2f4c2c50bd146f61bd921a8bb7176c8de51bb8d9246ea431c6c710c51c960348724a2e71b1c8b951798d8a45e28bac6c522e91b7636286dca2ef1b248bb4a198d922862072c06901c9038603480e081cf01a407340e980d203a21dac37d07690eb61be83ac80fb019c03e47358d8e1cd2172c25305c90b8e12982e28e7b1b1c39e47378d8e1cda071c06901c510d61bf84348daf1b1436b46d58d8a1b521cac37b07291cee363873a8133095c04c426784a2099a2dbc6c90b6d2e7e3648b9e8b771b242dd45b38d9216ca89dc6a3227544fe364913e8b6b1b242da45b98d9216e21d9c37d07650ebe1be83ae8ab30e042ac439386f60e4a1cdc37b07350e661bd8398872f0dec1cb419184aa06422f2c6cb0bc91186365846088d31b2c23444638d96118a233c6cb08cd48ee1bd92a08d031a0491d52a5886e134a428c86b10a14a8e407877ca54300bc1fc84430b160e6a7d4c4931f514a7e11681cc90db214c436457f8ade15fc347529d87f20dec1e983968c831ca43204133891e14e4099529b846a193204ec03f06f21df43c9881b00ae016403880730742027419f8043837a4562020c04100860a728acc05900ae0abc8ac5299891e14e428247838ffe1e0a3c7c06b0f1e1ffc41b841aa52f084475c5295842a08447f652938d5e1c7a0ddc03b250d06ce0f9829c802306ec00881b2a4b304dc14e4fa989221a3a795d259080e1024881480b81ea03c479547ef84fe202c3f747a591161e927a7c37b07e60e52793cf2701da03dc7a74f279f5203cc793478791161e1a948c37f07e14a3e1bd802f072d451e1299146909321244358812a51b123c269525f8dea1ce23e2d25f0f890b86129834d05c14a2e3c3888b25131df4943c0b700ad3cb607a80fb01e23cb2942c52d09654a0e12982e0a5030b347cf527f81f63bea93ec42b0d1d49ee00c81b48f5f21543d752798a4e12c293bc0b700b9)) (q (ReplayFast.packedGroup 6 0x61c29c8ed91e023c4c20089cc93e70df41f849cd883220bc3c3806b06120c0c57a8afb08f627ca4e5c4cb29063a7476c8d3b06b202dc4e689cf0486272c00881991d65520ea418e9ca91b51f46ee5211a4223caaa45c0ed00d5522602583aea1431a9c38c86af0e2a519c85081850181521e15f8374a90b029c232547f85260a0c06350a1830a3a74030805f01661434a41947f0bee2ad4850548381ea3b62a40c06b080a45faa3fc35925a305ac96887b2a4af495c073547d806a10149e9d3d300ad4d460059350a3d30afc8f48374a8f70fe41cd547987464ea420d5477822201f29a0c0e72682038aa3ac3ff28e714c420c54718a3e1062a37c40b110551b62028418a8d70484795546987f20e4aa33c7151e41519638d87190b19518e26186b10e39518627c83550e75517e1d884648d7b1af4159809b0f3d51762318864a8b7162ca2cc02f0735515e181830905ee2b9aa26c217289950dea1b8abb0b8a2ada963c035258e0162a2ad455210a085c82254558422083c8505453a52e3b62a28c401289f145c20c544d841e084c7fd40a5a56e015a050c0a5014200a2a25d20b083151262028072a88f00d49088072a88b20b420d488da29e4544207888ca88715b47d45441807e500aa1fc0ab00512d4e35c82689407280c5a98a0508e228325a9c47508e62d72501cb4d140611f45a9543d880a01d2a1dc5172873100420f538b880a106a448d20b083522065288a5f05ea2a1a34cc69927151dde3bb889090e322044384a8f8b922a3aa1bc5d10b8e2db2a1ac3eb17071b24363864a96fb00d402c4b7b809a0ec25bcc0352805285e1f383ed051e01449154865942e21945bc847308de2df25bccb7b08f22e0a432c47b10ca11d45bc54338b4a3ea255acab528662d942e78b6ea86717342e88b66956b2ae455d85cb156913be088845109dd4ee69dc841ca863044428240d581e6122c06a542f905e50aaa16c48908021fb226dc03f0745135626a83e109b550ae2918418a8530b0c0fe5427893604bc28244b5909212d2a12c387109212c2a11d15d08394b1696280e2808700d444c807100b2015c19f809b0085508601d83a0a83f148c21d920ca83b482c1c3541b81e601aa315c73b0e6a0a0c33a86d88c47188c1f1862aa83307242da54178dd613d44315415893603920e2c0292456071414e54138dda1bbc1f85411858e031a396c3410e59503e0058019037150361e080451115502e1bd83f907e14a0e375871c86c30d0c941418183020c741ba433986720d82a04c3f32435501e191921285c3036c17054058802105c8f884e8a807101420d93bb00e550063028626a7ff1bac39c53fd87ee1092928c48924a14fee24783f0a53b00bc94e53f98806197420d53b386f24eca9fbc03b27eb495432e93f3a75221d29f8c5290cbe105a9f7c6ff09a14fb62fc86ff0c4d4fae90b850306aa1cda99fc605267e0fc29f4c7c30fc121060ee88410ad14f9e1f58624a7cb086c8ab484190821efa9f1c3eb09a538be7178d2ca7c34eec20c53df8a624f4c94353d9a7ba45749da4e2f9da24f6471753dd81ee01aa9edc77f03754f6676793d787fe4f5629881bb27a74ebc20c52c7a58e1dea9e8c6c50be14c8e31586250dda4c8a717ce2f1a594f3e8f08010a79b1dbc3c453c38af6458a717cecf07a63b4471793c287bb4afc24483dca797135c9e4c3eb0c414f1e344860ea7873ae47688e8f0b7a020c9e184190a5e3b729e1c03b105a20641d186c118224f0a9e2c7af024d4f0e6e7803b105a20c48a888190efe226403883a10416087410f809f22b14ef63c393bd105e10629e0c6090c0e110c220868ea77f454c97353bd80761e143c488190efe015c23983a0a76f10149db8418a7771e6c41b53b98fd620b29dbc82d22a23caa9dac52b08314ec633193b0a76749542fd9278a7634ccc43a93af8f0620da911c52b24451dce3b9879ca7434e841d153a39d72082c752487b87fe4e8c43d53ad8b12004294ec58925394eae42a80e89c5f101471753a9903a20c29d3d15d00d54e9693784b6a74700ec03587850f1220643bf83a30b8e457a7d3c48b0fd938be1ff8fa7010638ba9d0c5c322bd4e7e1089048a73b15441d847bb8f760e229cdc49b02914e16302864ea3ff47fc1c447b5816e05943d987b50f4a1dfc9c280d4a733115427548478876211a98bc409262d4e5e24c849726fd4e4e01f9392a72b10440385393881601c293cc81d0fe1211e93c884710220e1a9c8c79b26854dee05b937aa6570f1c995538f89d611441d7533781ce4cdc071538d8e0614b425b538b854e1b4a9c4c22122ad1f163e28388a70f135c26986b10dda1a3a9c2c00100ad4e0e2158448a703127c24e937f8ae6161434743dda2da0f729bec1131e554dee01a934aa6f3160c0db5279887649e29bbc1c70aae06429bac0ad08cd46261c3918908fd4dce357858ea6e310343f5536f886a1a3a9b6c46f02c94dae09e813f05394da62198464a5c314549705367a6c606ea95ac1bb0076101c22a92b4a6cb123c2685363a5a21df29b0c45b08694d7e0d38028a6bb045424680d4a6b7011c024829ca66b0fec99a5255881249529acc13924b14d5e99283f0a6ab223c0745353806a4a2a994c37926514d4600c81b6a69f496c8b0534d86fa20529a5c11d0a364d0c3cbc1650f6e) (q (ReplayFast.packedGroup 6 0x518c23689748f870fbc1f2801f001a4c1c0dc89a30c4a1f0c4d4952f0d4e24fc4a182c511f2468c48c874d0ec626b44c387e50dd64a0c38f84cb0649246681d82111ffd1f0e1f283ef0c4a268c30c95370f8623e4121823f0bc6250c48389a10c9a1d6431991328f8754dc2de89a30c324c1c48c869f06160f941f78625003e00340dc82a32346096c81d87e10eb21f0c4a181dd048206f44835537934618641f283ef0c4a007c00693070372460436e88f91286468c3ac903a86bb1f7c1ae5039841640e2a9ac6930ba21b4aa99c1bd03b954c615b86b304c954be160893eaa5b132c2a4552b842a54a61058f9eaa4f08447bd552580ce3772a91c21504223fcaa90c1ed0369547e35386d4a9fb01a4a7e52098dca4822a8ec3530e75546e1a5864eaa33007c0069307230206daa8bc01f001a06e2a8ad20b0839544e2ad84370709544614b823aa6c700d49b18058aa1f1ae48cc550d85721adc0d58268aa17156c8fa55098b9a47d2445c3bd1115541e1a38374a5430534950889ea63b102c98e550587de0f9431355038e72192aa80c79f0fae08a29dfd3bf00d553fe35c91cea9fb0d2c16e54fb8e36189aa7cc00500e51fc640887f0a9ef0df41bf94848db71aac36d539989124e62a7ac02b04c207c40d854f383ce16b40e647198e321a3aa76c48f29d953c624b8502a9df012c01454ed8a6e141aa75c5b1053951ae207946aa9d314ac20e54e78efe49daa72c1910051530e0258835298621b41ed863ca9c700fc92a54e1a4de12ca08bc3e9005100f601e811700e1537e01a841b105e20b4418878722a21dfc035807100ae03aca6ec1110166062284bd055041e425a93dc00b24f5536e00c9191076148062049201010153663948b94a9af00fc92a88230f36104403954d5877e01141d854d38aa216ca02dd2cd00b553462028035299f106c9d78058a99b21d49d7915ea30f0cd48c354cb8076457c9669254a993024c09480e2a98f07940c681b0a98b161c2ba868ea98720d4416886d104a13b4274811108a201f41da821b0b32190aa60c51128714f9e201840121911f461f093e6859f080416782190fa21fe21ccc02d0731168e2a585a2a74320bc4168831101e20643bf93a1071152fe20186590839495e034849f05b2495a441c40b110552f629880b728f94a3e1f9928ea977100c20d4891912245c298ec03f22a2206498e8072a95f06d4008818f04c61a3a9c8d135007e4e4441154318a5e10629c7c3c724354c0e1f983b7072528ae244882522a214549a1811d00664e3a441c81922a200fc441807108a250c2272c0350086066c02c4085806a4a8a040c03b0745000ea5780031e0602141fa808109ca34f41e284250a6e4c0a272c0031e06021451580811d3e000c781808507ea139403587890efe10941db81bb1ded529e2b985851f521342272ce9f00063c0c04283f501d603b407a8e871db6125426b871b294d020674f80031e0602141fa8eeb09ca3bdc2038f15091e14dc0408d3d00764a1c3be94b18f0e203c8c4c06b070e03ac952408189ca3bdc2058ddf0006020478144e59d3e52c469e8eeb01820df40018f03010a0fd427283bd084a28ae29b8f15081e28aa272c0b700063c0c04283f5294a3c7c8c480ed1d0e01a424a83f10c1213928c4c0031e0601ac3c4877f250e00d4515c0871bbd139678d80031e0602141fa80eb01ea3b6c38d862309b2135c35a84370a1a14dc36a91891e2a1cd479184e50d9e28aa981c0811e2a103c6ef408580063c0c78693031dee102c6ef8081010a34f474f94b981ee4d9a424c387109212baa5ac0ad08c54c0e98194b51e2952de2be8622a96b103c6ef8003010e3c0aa59c3f3076e0e52981d303294d52c6001808b1e0552b625992dba5b6212aa51c2151d694c0e9818eeb00063c0c78684470876528c1df83bd1e360e1c4098829295a52be001808d1e0552b669e8e9f0a4e02dc24286cf1e45528e21d80031e064ff429d808b1d3e34f406080b71401526e24d845b2933025c21a53039d92000c78183f7076e4c0c8fec20b1d691056358844887b347f403540039d9210146ef841300fe020ca4d8e9f082a0ffc77b84051bbe012c209840129320f642988421105e20c43c387c70efe01ac9ee928701d603b478680031d0e123c09d80e500fa0b2c10d8206882b10542028ddf082601fc041949b29463c6c3338f22a9473a7c06080b729463ad41058ec8a95744e414e94a986da0912a51d4a31db6083c76454a383de104ca5194a79e3e52961088ec8a9473a7c2be862300221c6c1918f0d0a9203dc4ea54a180fe34f2a4fc3b9251d527627b8a04a93734cc2018d3ca9333bf42018f14a68b01349a25497827603a2a4ac6670841107e297841ea9271b3c5a454678306018406049cd891e140a4e5d4670d661c5435886af0e321a9c4e58ed9011a3c042978213010602247598ddd1a760044202947d048602cc4e65491841e3b1aa47c08d1e01521e0418ddc93971c54a3389cb0a663a724e5c7150e323b6435386af0e2a1acca3389cb290e084c759801103de090c78c8b33165e172c598548786b23a72850c349290d2bee419841895eb0d1c0a2828706e9272e38a87190a1a272c57a8e9d1db2022c03f8f011bba03d4a404af58112272e35886b321421434a3387150d5e1c6435389cb0a7a) (ReplayFast.packedGroup 6 0x1b249e847fd97522eb45d88bab1766197ca6647cb8106299c3e58c6d041e31a23e5ca670106021c1238cc10afa07bc3e88623002233b465383fd25a617e497e830f24f601f2187c6ff04960934124821b04622154a55806b0f1a1f2c3fe8207193232e41ac830ea95703ac5fc80f501ca313a97ec08300f60914681c2b72a0d329eac48ca7196933b62be862303de004435982350c0a2e0c97e864f0dd61c82660ca67190355ac64c820b1901034e088824f04965624acb806b0f0a1e1c8a7882f01a633b4653c40327b2329c1078cc098971c946274a6794ce312c2be81ef0c4633ee008831f0489312e0418c4b18c9315e2d4929a9897299c6258c5707fa1c6ca7d862307d6156c03e80332aed315e1bb8c5198524f34019807c98973144043811118ae0ff438d94fb0c460fac2ad8cf7049e092c075810300d61e148a780d31896082c6264cf789ae13642868437070a20444188c951946100c20c4c5798a2021c088824f0496315c03587850f0e453c41780d319f633b66768cf718c204ecaa58d0298af03dc653820b19113146533824706ee181494d8b830c9e16a42d594fb18a201f400b8033008e4f34a5580eb2b2a0d3c0704c51810e091c0888355189204dca554c49849e092caca806b0f0a1e1c8a7882f01a6315c629953518a1299e1738083010e16f410d8231046a01ec120823f2b32064c2be87d10c46004438d919f06460c6407287c118521e8462447c184da09d4139824b14c2299c51c8a5b03ba1d343e0835eab333194acc959b0bf20fac64a824b049a343c38d86230ab61f246518207080632e432f957098cb31a41058c64ab37566431395938e36564aaccc3fd2b273254687cc2919f7328c201806b0f0e20bc20d93b50cbe33ea651cc850416328a614c0f71851294e2b2956c946f093c12580ed00d61e148a7947701a50b8612486250c460ff4378940700fa565c1708a5314aa28dc646c5cd033632320d0d57b039e090c0fe82b9058a295c2ad81a094af0924312862307fa0c6caca8a532b26295c52785cb0ebe343aacbc0f501ee33020d0c1a118ca312c07691f4ab2b03dc0768c568343093412481a0ab270c6c18c8a548f770ff438d8105241d06863dd81a08c8310343205591841e3b42ac7c6af0b255636125824d19461f163e28206ab1703d48fa55899da2083c65155878cba197c6874cb5998a083c65a5585984621d25edc76f17b5560e1c49581a416552aabfd56d04163232abcd579196955f637f8622aaf71dbc03f8bda92574774495539188164e42167c2eb059d54d61ff93b4a7e3100c9f85519a2ea5462a98c7512a6944d62059134a52b085c94a4a17851a285a0c0c2b703014b7e02692de8123093c04854c78056531a26dc40b09b521ae2e1886aa80f0c7ca984b5385762d4a936c6b3280d284e3058a12a42b1b2c90a45e98d5217a23e4c7c90f9620443c6838500d603ac9365579995e55b4651557786ee093c126876d279a2034075926d070955c6611841aa9f70ff4a7d556f84ce0042ab5c20f042631fa62ecc532ada3172611d20b07112ed61fe81fb005615f40089163036a06340c78623184600645da4c23878216ec98385f0976b2ed40324bf981da03c46364bb5914217da3b7c76f176a2fe40458c2297f355c45fe956b185255bc5fc9575905e3046298946c97f30ff43c3880f00d60e1c07a80ed086e30445fc95738e365562ab8c76f01122ed2ab6c38924164fe23b7c377049e093401a876f0f2a55ac614956d2adf30e41088c08aadb0ff4ab68c412802302438d820f182155b69738c08aad70ddc127824d255620343b68035176a499c07b808917f913ae24484eaaad347c427653cd849e09349e6806a929b2534325552180565482ab3c5510bbe44faab2c48f0a72134aab1c405283d22463318890992b32541058cb4a37b160c8de4009880a0ddc127824d006a106c0048836aac30eec90d5409878a5022aafc49326fd557601d8056aab70ffc0405559892a040c26c5557825e126c07f80e2a55f16649578504aaab0b1c36c5553880a50aa9cac0352729554604d9158aa9f0ff4269554d89760fc2aa5c4010a221062a38c40128e1120e2288482aa934c1c2fb5547891212caaa2c0f724cd494e1bf9252a9cf539c3c45349806a4d24943554387ae1062aa0c6ab0da954fe98e877aa4bb0dec22084b924b954f62018659083554ee1e18583251d54e6326865106aa18348a655378efe20c4a15542f807625faa0bc3c327f92bee1fd83c30af60e5a258c4b1080245b457d531b880a03cc977c06b0f0e50ba954c3fb25dd4a0e01683bb072947ae0ec94d0a34710149da4f27881e01c24d6d3150c4926a62158460934f12249b849a38cc621d24d0c37d009e4aa24bfc407263525d62c983fb0b1d250e05380c292571cec8db83490655246632383f08d371a6c37286150e15241e03488f99e5a3c9a3f2c6950b9e0ac436947c387de0f9400f800d0f86269c4ba88f9048608fc4a189a30c4a241c3af897f0402082c49589190fca06e44d6864f23d618d44d48619226525fe3e189a712ea23e4121894313461d7c765497587de0f944ba897f0c4a261e1058215211925fe4ba800d003e073c0da83ef07ca189448c497587de0f9431289a30f86269c3af87510eba1d144a189a9130e26b4a0b86eb12fe)))) (q (q (ReplayFast.packedGroup 6 0x1f20d9c1e7036533ee04980e899ef16ac0e6479d8fee1e72679d38707e133b608180e498af181462b4ce781ea3a523d0c7a1236239fa669c1af26bd331600793049987094412a81b8998300cc987927a994f27c465380e6997303d48e64cb581d2095c653c0972649328e07a80fb1f85325610782131fe5323624580f30965321609d8c8180fa005c0744c6d9b02083c6c44c6586e20cba631c3e107d6189a630c6c90d96012c1da4c5d9d2e03ec747441f8806197c20f4c4d989a40241078ffc98b7100c200911698a7197432f911e98a314442948dba989f0dc476e4c4d8426082c8244c4b8e36188a624c5231d2d1ff61fe871b0ffa53ea614cfeb0a3a3f72611c5110a523f7a5fec6c907692fe61fe931897b703dc9704bc587fa18841f584d097671024a104bb187fe2ebe01d93a0975b308ca384bab9f122ea61058f9c95e34094576c20b20d92bae7558ae984163afa56ac401091a1faa569c4890bfe4dc2556c03b24a9298e0f5824694c3122c2448f6294af123408a80d69493550c2594a3784a2094c19649f184ae094c07349e98806000a442cf8501e63c9243ec51f0a6a4462426c84d0fa920ee24f92f88ffb0fac26b47cb8a3e50e23e4c3870f8b482c21047c18802507a3b7c3e1279119be9ee80f70f0e20bc43e94e888b320bca60430f8d9e121203bc07717b50b86a0782998d66099a13ad42300d509ce1ea83b084db004c01381b0848f098400841a98d6e09920d1c32701fe0b920d0c6750d06164a069c3b507a101de0418bfd0342021c3e581a300ee034c0d4855b0b0e091c136821b048a01f40058019249509b6abc824b049a32d42ff87c4848f06a42ad80d300ee0ddc11f883b00fa005c01993cd01d603d40768c4a8353034c03b81a30106021c1bb87d10c46329c1fe86250bf20c3c03e801700664f3407580f501da09ca069c0770346021c3e5824b049a034c2ad957903520ff438d94fb0bf20facabb87c900664ab410341a98ab61dba069c1a905ce01dc0d181a103261f2c12586230022034c388871b06460c6418f8879046230a45308a6314721cdc2e887c0835301dc0d08377047e090c06981ab00fa00cc9e680eb065e1c6c61440d386ee188c38d8c5080ef068c0d080870f9606a403b82750ab647d407a8cc5198655b47684077aaf6068c04381a901a601ec3e58077146e06840f581e3048e156c1368139026e19ba123c1cf07fa1894303913f048e313c1078c4c848f091c09c813705c106a603d87cb0346021c03b8a370342020cabd82470352156c2c3857504da04e409d813708b209141b6866f05321dbc1fe81031f521c6c2a384d68edf30a48fa466f848e4ba4161829d076a2ea45d78bb1175a4fdc5d54459848e073c0f581e32ace0b86161829d076a1ff2136cc5d18c106a603d81a10c4633ec311871b00f61f2c0d1808700ee28dc0d080832af607ac0f18243236606a41aa82e08353073c311871b048e09b416181a9076a181c2da42e1827204fc6308c5318c6316c2a285350e52463a0d4c62507be188c8d981cf0e36019c123826d05860ed48c8914b22f600a409b81a914ae042419242c38d9602b414e426d8222091c62487fd24b1068e3e58377046a181494d81a300fa225c0198049279a46ec8b183fd1851068e30282350c9e2e0c0d0808700ce55ec123824b06aa09b40d182750ab6161c2ba91f52b2e03d41fe8fa928024d341f88e2f10aa24a213ad2fd0021068e30282350c9e0d5403b929b00ce091c125824903d6090c8a5917b026e028c16e81a3035624448a241a38c46458c33783df034606a4014426d8c0a08d4327835517064a6c04180870f9655eca7d826d048a0db422c87390a8a4ffc34286750c461b5c2ad8275026e56548fa4275848e0e0c14e85b1079e11a405f8a0284db1814a7d82350c9e0d5403b811117064a6c0d0808700ce091c0f5914b22f6116409b93ff1892188c1be91448343020c63280870f9655ec63681a11902325413a8bb30ab655e444b957f04da2f1467381d9190909d63e581a1192a3204636808700ee28dcac986230ab6317468783fd0206125467b426daafe2f1467394cb19a5068663680830f960ddc302929b034209b403e80170066012402593cd237603ac5fc80f50fa209ce0718c4e84db06843028c6d0c9e4a6c31687cb0ede09b413a8273049609241c1807706aa0b0c12282e10aa2164c33a86af0d521adc16f8af115a62bbc5798aad2a6208ac3ec888485c3092c124862305c2501c5768aef191a2ab2161d57b0486070c0fe82b9058619bc31194010ab60ff441dd59723e919be1aa824b049221548aa8ae713e2058457541a18c0a31b41bb94fb18a21814a7d8c6d0c9e2e0c94d80870f960d540d0824506da11649ff87390c46500433a868312e911660888247027604f4a758c4883431814636864f06aa4a6c04187cb2af6090c0e181fd050e0ae40d0814527fe09de19380db065d06863b7862d04e609d43e58087010631b4302929b038627a411587d7107655ec0fe82b9022253ec327866f04ee092c12484dd027614040d08c4915d20e7422c49e9aaf607f416182b90486092c1248ad515a627a40d0815b01b62922636c0870f96086c11a8c81192a2ecc2ad95790bfe55fcac64bb38c461c6c614806b0f0e20bc65193f90806561ca748cf294cf) (ReplayFast.packedGroup 6 0x84c1078ff8aca320bca39564fa6a601aab26c5bb0be1592e2079210aa1703aca85528d8a6e4a327b5c0ed1ed5411e0cd9276a00f401c1059046ac933f4c0798f30ac8f082c71056458ab62eb2b21c20b20ed1ff6625855b07122044418946d0a1a1ff2b20c0ed2c7958fe20291a328da01d429a81131ed958f6aba806aac7741e4105902ca03b418c105901ca417482ca365529aa523e2a3e2c7c5071158e68fa806b26c61e1c0cd8c14aafb55f45245637880a57bc20c815d82a605749084d718ab61e2c3c3862322da20bc37f8a489ac335841058d70ac6b381cb19c20b1c3156ae89b840528da01c4059850d2b5558c61058d7cac5f082c842562d8e360ff4314562b84163e5ab14c20b1aed589e1058df0ac4b082c8345623841635e2b10c8992c3f586c5be561d8f1645b4646561b843658660e78244ac2f4544b0ac82d2861584e07a8edaabe757cc94b56118692193ab07c46b28dd583607a8dce99cf339c7685607845e581aabac7872ae9582e1728326ac13094412a81b0abe745c403f95f2ac0b084475155f3a2e2022caf395f3042256c475f82112c0a03ac07680f7181e302c7608e752c120e2440888311821582624a917103da00ac2ad861714c606d466295cd27160634073834d058620bc16c880f295e0e1c21b8434ac0f08cc14e560580d647d43c38617105e4e2ab01d1a322bb45749ee55fda2ae18cc26d55f181ee34d28b8d551014b0294af8808722e2205c3c182112bfa57cab00c93f0db21aac26c55ff81ee3ab2ac4c2512b1157c61088ec5014a579c04395f3042e0844af8806b0f121dfcafed3311b9957c607580ed01ee373475c8e751d8200d4af8855b071257ee40b95f98f064a1aaf8c3f5092a07bc0088cc501ce0c6426b84232a914cbe3c19136a5174a2c03540a5ab720294aa84891a6d6168e02581e30b624a7a052c5a304222244af894bd1b9a47fc2af866322e24cbc5d6881101da20c4210815d014a00cc03e8e7502763b0a8ffc2111d89224610d91ff1b9a08d4762855f112255b400155ebabde4e2aae6c103198a1c922d1c5a32b71568e40c87848b47168caa84f958422352267bc04919ed168e10885a31f2a4f5c75e4f95842200247ca95a31f454e1e9af88748b47579caf58383009657ccae688970b4616a49c395f7a2e619422d1c5bd00da08441ce95cd112e04442d18ec8ab9b084411a8ec903de1964a9e882f106a203c43683890482156cae695f5a60e0042af9c2112be3002474645a3842a1964a9e882f106a20c441b880f10da1dfc3dc8389250e00e405b92770a6205a415481dd0f7a21743e985a32aee0cd411355ef880a20bc41688310f0e45443bf806b1e56053c89b55ed8cca491aaf5c08f0013020c00455e981f603c47b055e3890e03a2884d5e30cc244225d8cbb110e953a6a7492aaabcf084410a8ea2ab474d7cad155e58b524b045bd864b129a118c34287388fd7103c3f555e38caa195c88555e18d6e484aaefc6850e390026ad88009011a08442af8389102220c4aec8ebe801308440048ec4abbb456403555dba68a117c1da55d98cc64e2aaebc5fb0cae186aaeac5fb0caa186a8ecd1d91e11484601a9210aba71b1c32855d1891212baae7c5291919002600495b0ab9b09142f8821b0b3255daae5c82d106257268a8877f008556b618c80e689cb203c4168831071245443bf84e4982b1df43c9804280130224ae4800906e256b4aa84009880a085c2de8edd0cca4e2c417882d1062203c8a8877f071234b40048c1509c9572604695b8ab8f09441298324a52f085c94b55c581f63c3a996c3bd2659570e21d8ef0ab83123c44155bfa7fe193aadec0fb1bad4b6696c84daab770e9c43255b984223afa8acc411006a1e143c491510efe01c4039915900ad55461088d2a843f023477f421d913201c402b821d043e5542a8ac5232a2a4aaaadbc83b01d15076a0e841aab6b1e5440e9134ab670a1411d55b184223732ad7c43b20d116062c086b3002156b601a91ff043609140e794d100b2185c95b51ff806a1014a0188990c2e47faad5c1110311456604d833f04464562a74d4e910194a163819284ab5310ec74b55a78d7e1b0431e55a5892a040c26b536587ea14dc9b255a38cca490a9b6c46b26d956860768164aa8f1454aa3559f88023c4a642c49b190956761a1831510a94d769ac889687b303b41ec935cab370e040c78028ab33173c5455597892a03a29aec0ed26b956563578594ab2709841645577880655daac6c6490a05562615b829cab0f1004894557fa86a48faabdc0ed1d3912d621d84b5255555e632485f0aaef17ec31f556b8806507aaa1c451022213aa4bfd3a912fd54c636586c70a1153ae417954aa87720c4a1d54e9903250baa55c2d5053951de2ee83b4a873169432554238bf610243f653d186921cea9e6c72916e54e8637c82e2a70f0ebc1da85a907a94dc62d883b48f9310ec29187c8a6bf20bc407838710621dfc416881907fe5084237955ca6330ffca0f530fa6c21a3a982c03328ed4bf62918420a5f314446aa52e18b520ed2956c72f0df9496632483b49f1311d44c045678ace157c7c451d1a3a21b4a925c25104aa06da8e6d20b25ad46c614b917b850a030a8a5c291028944660f881e50539409601181b09e4b08e444b4d81a42a00a2687c239027e)) (q (ReplayFast.packedGroup 6 0x4acc20d563786b214cc0b3561da3123312aeec0f71e155136a71908aa00f513480347c9843e1f24b3195dd2c3a01ac3c3882f2be658e4af9938b0cce3c82b0ed5f3290657ccabd80eb1d3a3a1407b8f0b2c3a3accb1b963981163c02b1bd5f3187630fc20281ed005612546088531105e483440784370712156cae6952114c633140c680e705b20d34a5782c308695876af98d70abbb02243e4520b9d6635c61058ec68f93087caf98d712cc6482c3e48d3b00d61e243bf95f3006a523e9438e9c8f93087c6b89663241657cc69d87c9291d56b60088cc52b59523e01a957b1e023a7474280f72cd23c2a3e4d5f3043e35c4b31920b1a761f2474e520babe634ec905806b23ea1e1c41787890efe00d4959938b291d482eaf98d3b2416599aad5c6671db9482e905948fabe6523a905c0eb2be6482cab18f0aa4170dc4ad583890ab6101401a95f31e42199ca68938b039e20b441891510efe01c489b8111016657340c48e850a720484789518983d6078c14e4d71843e57cc6ee8d3b010a3aca3fec53729611f26af5963723ea17349b14601a4164b5a10fc7fd0c021f242a6821e994f0c4c07444e58416084c822421f9e12087caa28e9a843f087c78496031d3601dc04484e4986b082c76244e59e12580c74d8c35080a34e42729639083203ac8ec84a906e24622300cd710a9a18040458efe8c031f243fe854d0c02329a8fbd0a30cbe3b726b8c54d0f921ff469c8ca707fa1c6c62594010ab63c6c1c48ec5101a45449734ca79dae083c76244e59a7230d42724c15808a0efc1d747fd8a9a376a3f9c3890ab6188a3e4c54d2be63c622a6c54d0116153460a87c9194e1ff41bb87f31df63a5407b8c49acfa47da3f9c1fb1ae215f4a5b8011198a1f448f08245043631243f996032ce93126191831901ce1e8403587850f0e4544417946d2c7e31226b8cd712c06542e756820b1d8135c6ab18e968ffb30542a68bb50f924e8c30087fc994f02242a64c95992a3b42602c3ff08312cb629580f727ba35c48fa462b8c562dca2a6d50b2bba30545968c051a6a15342be96808a9b2eec1fb96652be61f4431191630c4a34ac38b8d3d041610441108d290a9a07bc0088793011a0c8c18c80751a4e329c0898d24980b542caee8c15165a30142ad857d23ea0234b0e820b2bfe3a2ab3bc0f71da558760468ec101ee3a32602cc1507ee188c8b1961d041630149d181ef0b0259da602c3f70c4a458c31187d100ee1c5c0468c0503de0044533832323c20c641228ca704361e84035878522a222649738002980b3ab46028e8b1d6a45649ee561d87ee458c03b8c0d1d823b24208963901ee0234746550b982a2cb41fb961d0afa542cb40cd292cff082c695550b982a2cb41fb961d0ab60e2440b8783101a4544aee950b07ee58742be93a2aa1700d41fb950b0e3650049438e9f25ce3a32b0ecc4b0c46458c38a967727474e8c10782131d45577660a8b2d2bba58742be932cac3b188c37f83f70c4a1f445ef8dcd1bae083c1058dcf1b961c5c0f780111bc2023419183191b92329c9ee852d2c3a371ab1ad635041e084c702567d88763beab3dd5631a6935866b0820f0426357ab3ccedd041e360ab3bc1ef002247846168266acbf083c70f550b86e20ff438d8c4b020a52dca00857918ca54341348c2d848a2ee6142965e965b1f2460a8b2d011d1ff638d94b715d51fce747820f1d191806625950b0ff915365dc807706ee1e1c407806b07120e1c25386a108721fb42a68d2b041618043f94b2d965a30b4b3b8ed11df603ec9335677aac659d6769820f1d8130b65968c2d1a663bec9559267102e03ac07987831cfa2df40e78aeb0afa52dcb38c011198a1f44ad65189ab560e1a616c40500ee558c69a8c2d09ca50c478744e589ca20ba596cb2d23123b441078ebea31310148c494312ce159ce1fe862318c6542c26b56719d9659be1078edca3130ff4417882d10621e1c40791510efe0e242ad87d12312599444c966d96fa59ae10d81cf2cb9599669695bd841e34aa596c71b020a52dc3fe8aea8f9330546ea95dd1bae1f24aa28dc88f933054aee8dd70706111c06492ab24ce507c29187c9102656f407983d7080227a41ff916d1b9e371c6ec86051ba612bc1b895571bc216a43ac80170c962cb427a83b4abbb5774b0bcdcf041e3732aeec71b296e4cb66e58c3d8416373260acc1501163054b318c3d2be63a7478084052c063c2c60881fb2be620bc4168787101e4544035838901ea03b42ad8ed91d0a3b1c105932d1d663c7cae6940d02224e4c77a532d84160884759966500e930f60448c15abe634ecb0b9663182a023a61cc0b71d393056af98e9d182a03dcb358f0a982b30f461c91f526c601ac2ad819b039e1e1caee8c151e3e102c9968ef4acd700d4af980ed1d0a59a624a928707ea1df43bd8787101e45448c493430a6e3c4ab0bc08d2cc6585cb33d5f32923524476c5617abe6585c78055ab806a203440b881122a21e0c41895aaac2f57cc69d840506e257cc763820b1d6607bc122821b1132585c790566582225732b31d5f31bb959864f983d0ab8314dcae0565f850608eab2ec187048931466288dab0a3a36cab2dc6230e2e4c8a928c70724a1596662582df10aa182431053bd87fe4ef2b2bc3eb09b139862018e60acab2d6c3ac8b24aca7) (q (ReplayFast.packedGroup 6 0x147c0038bd4adb301fc5ea805b17855b36b668c2b2daf4574aa556d580fe2edab69c2350c0a1932b66d6a901d6147c200917fa2fe01aa95dc25504ae0df495d56cb893603a2b5dc4c52d5312544f84a378e3628daafcc1ef0afa52dc1918010abab0ff499187150c455396025837d00ce52241d892150b5a5392adcc71b296d15e62bc8bf8ab471b5c4324d8180960df40338d80ab23076402e4d81a912536c6c0557781da3d32aa4c78527b952760258c6103c607ac9b596bea887044493a543b86da1b62052c0a500b64f1e1088ebc88ff0ee442640a5814a11fa952d3c7281511fe03f9550814b56e4052847f288527761ab824488ff11fc29892a488ff01fc02580c10cb2100c23f8531016e10644178835106220dc3c3886d0efe209c3dc806b24ee2774088813b2876120ca4e957688ff0fe40258659077252241d885990a6252fc417883510621e1c436882700d655dc075821b112e02dc23f5443ab72029429894bf105e1e1c9ee82111d8214c4a5f882f106a21b43c3806b106e1ee4418877f00961964a2183b50b3255dc10d8897022202dca4ec21b02d201741ab9618a88701fc060944308c602b405b89dca8870fe4075843108564f562a384d2a54b52fc417878727ba5b1a624cc49013111fe247845109ee4a9423f49ffa93a5222241c5990b92120c1da49dd912e09044ee815113fd4f1e2318685278d4ece97284d8a40315542da4f558b1e51a2624c6850c1d286635b868e909b160c9ea40a580fe0294af98d2e814b5b2403f80a49057082c6b9478f8af2510a386ca1929a61b9e8c881b48d27299c992463d81da3d522eac76b105620ca22cd42d08b1174e360808086834784122405b8f1e01fc02d8d32838b04ec03e405b838a1e3c03f805b014a3bfc7808aad10361e1c1a0806b2d0e1c6c67343419d2a46bc035405b807607143c7805b00fe01b462483411dfe2ab4afc88228683128c204839d1f5e3f1c2ce8aad10362084433886d0ee24a747e485fb0caa4ecc900863d06821b9caa4855b2baa174c2ea86930e7e074c10882170e1a2134113554987a64f52624c1c50f1e3a5477f8efb155a568c9ee41c58f1e5aa40e2805b0f1e01fc0528f010afa3a5475f8c49189656429eac02f07f20e5a0e2c05b0f1e0e743168c271dc230940e291719d7e08447804b9f893604ec282478f973e01fc8b893d52a925b443c78d392ada59942ad8c4a8f1f54d420495f10f1e36b2aa4d6bb27ab10249ea9548ad5b1c6cb435549a7ee3a6a8b8cb9f00fe45c402d95492d7654d469d8d350afa312cb32554988124f540f7807f22e20e0c1ce8e9d0afa00441e69548a7df0fe491d802f28f6156c2bb861b1f524fba5cfc05b00fe2e7cb5696cb1a5e5b34b68d5511a755b3e32c865d1b795b361ce9288ad970e74316807f177634bc5db8d2b038a084469d41c58b0600bc1bd81ef00fe4aa49d694b7259606d493d8cc50d7247840608607264a063412285bb085601ec0e256c984223aeab63c2111d812e7eb5d8b9f2d8b3a74b61c2111d195ade1088f92973f4fdc02d839d00fe2e7c7da928987a64c325cfc39d0c5a01fc03381ef0afa52dc008858124f63314533825123c2091403d8e9106f600bc95483fb2b364c8c0608b9f085607162f880b1057a071202dc05b2d6d1e3e32e878e80b7016c1c1928900fe5b04b56967eaccf0ff4b334197832e1db202dc05b2d6f3aac03f8d2908124f54745405bad6e5b0c02d555f8922557ab61d6ad2d83082c746405b80b63a52b5fc23f00f9016eb5b805b03761df477d96a58f0e4f7202dd6b7016e016cb5296bf04125ac457856bf842a3c02b5ec2c503f95aee03f8d26ad73197469c56b780fe59fab28d65100d55ad62bd8392ad6315ec62556a59d4e5a94b589288ad6714d432f8420ad635ab4b57c20b1f255ab620493d4903f102422a942f0e52207c42884e8ad57145408a84eca5133b849448e9518930de48d78c48aa8f126c09d80e2a5133b84aa396a91e02082474a871b00765a1c94442099d7e082476856a980fe34ca9d9c03b08124ecaa65c1d929955a9e1bc848924f250baaebc7032bad016e01d81d900b64952aa3c0872a45210e56988432a8d5a9603f8d2ead4757cc74856a1a64a58b2b4fc20b20c95a761058fa0a0e3082c838569b86f600b49154ad58416412a317c20b1e81001e246811501da10341ec806b000e1e143c3882515aa20bc276862f0f95536636794d8ad3320bc9fc543b80d603b474153278cba4c9c40e943aad2f0fe426b5693842a5a4ab4ac6850e3d5a4e1088feead23151c5c8568dad1a084cb47c20f1fdd5a36800820b207d59463c39650838b019c11881c4ad1730fc61d829cab1f0e041ef83e90c4e563c31251c58056582220bc535082d401608780e29ff3189c31186070b253dae07b8f6a910b03dc4424277865e09dc08444e589ca3fe41079004931b19e44c64e7fa38a03c407d8e7ead1303b47425687901e1fcaa9ad15d2a695a1607b8f06ad071974333903c99632d1c505847b16dd323e658820b191d59d607480e301fe0b7ab34c20b1d61599e38d95a4acc713dc23147198e261c6280ed01d042a08447f8487d8a5621f28d7c0f71df5401e33e91ae9a974a548034d499a96083c6a4563fa86e2dbc5b585c9157158e63c9879522a2203c3bf882d0712) (ReplayFast.packedGroup 6 0xbc5ea558f829a016a94fc37b2b1d33de0f1929e83cf079c67b51098cca4422611c52b18452de63318b78a62f0de498b54c38aea5c829b4c6a52db54976055936898eb001c63a409d88160272260c4c124b94cfe1fe933ea5f70dec97d54af881a530a925d24b295d49e62ff927915595cb63bf881125660e22b95c6f307e15956b2a8b5ea6a74d4c9ee4a2b94561e140355729a38e01aab93c6b508915c969de806aac1f2064b0752ff8c9e192c10d859925fd5bfe20296fe92ff101c01d851712fd454e8a993dcae470eec02281f50b0648cc95cd2b907311f162b287c48af315b42bc5721831e4b262d792c8ae3f1eb4093513788364ebc89b571da44e002c5f353d387fe4f4ab8dc6890b1d5c66325894d24bd5c5e344867708915c560268093075e02b43925713875a5c465bd92e4a3070cfc8c1570fae0e5c245955141a9c6450432a859d0bf6102431f570d86a61cda8f6d1ed1dc55c2e03f87c8ae132e948c58ba7974a2e9ab83d70923162e94b8357098e8a1d343a08b3e974f1d645d34ba58ebe1d245d257078e8a1cfc59d4ba58eaa2e92b82c28f0d1a118a96ed2dd0709191632281c924015c0e5ed884b9096493c9ee5701aac20eec022939d2dd125fe4bf8418adff145c20c93a922695bf6304804525065b34b7dc42b075d5be6041805aadef043ca0a56f5893601a44f956f383421882b78d3c128155bb63c9881b105e5bb2b77c00b009e4ba41cb56edabfa4e2ab75c787283557ee09d8506a7f74aac01a95faa4cb49949fd47fd891e1ff2a21d443112d5ba6ab092bd25055b9e27d9258adcb100ca154557838e155c2db56e382264e4ab70c07f043d5b7e35593828d33174434c56dd85821aa436c56db854a097aa2bc0f11b8d296e54b8a930e8e2a0a527d45714b629341758a4e94b70bf41788a5aadab5b5452856d9adb25b6c599874d17295b6e3a5876316815b663af875d0e8a2cdab6ac2f10612297a964c6070ab1036605480d925915b369bf9560a3ef3b7433391f6a7f70dec1fc93faad6b3a6c07b8f0889e713cc1f856a98b1200bc0da44e196b62a842708b72a7e7044c9084099886602ac04c4f27806a3c9a9cdc6ab0db14de63029056a5ab4fccaad4cfd86920d0c37e49ff805e07bc4ff4c0b840a08446054c3b80960ec2102cc3b040a306267ac405113130ee61d8cf51826083c6054cf5ad52001c9bc80eb00d61e1c417878b22da094c1288371064e1bfc96a96b519fa33d4333938b01064e6ab5ac06b0f0e20bc3c5916d149214a462356a98a9a001aa77c083043d15362de80830a994de6129825126f1323e0f7857d0021307e9dd938897cb019c12a825706fa53ba4f8c60507fa4fea102cc3b17ca01b44f8837b051a0a3c94596b513e2307c0c98c8f13e22f949458c1f03262edc01a840522d21dec8a8807304365aa410256b597ce014491583ef25954a2e044800697cf0fecb5a4be5a51627c45f98be717aa2f925f3c20b17cd5ad62bd95cf87720e5a9cdc00704a609449cd49f1a51627c45ee539b86e24b54193832517de1bfc07f8bf52b9e2f829bcc371064927c69bc89f1005e00b41fd939b0436302c11096a90af6458c62156a9851a0a040fe80072d170dc4122539b805a1014003825304a20dc419280eb00d61e148a88899176d4de6017820518054b5612982510e360414196528b8106001a8e2c3fb0af618824e7c3d72849055e4e78157029e29aa4e7c9fd02a6273a67fc30105de2bba678c41300a6023a62fc25304ae565a5e8c25304ae317cb658cfe93e30a341458281051e5a2a003cbff000e2f444f84c9b8826023a5e8d64117b927c65ff800717a10386145828f04a6095c070939b13e1322e3ac816697a32f446058bfb2d52040c1078c12983f300c5eac25504a216240dc4bd197ba580c6154bbd84a6095c62c96cb19e128de239841893ff0954128937893cf021410f49e583da471205fc80f0f064b52003cbff00fe001c51b8bb706f6019c12a8257177a012c014802f18062794295807f051e0a041bd806704aa095c5de804b005202fc3468251016e279c1dc948908c627fc4fa96bf0332277a4f3c9e718652f261fd83b92d69279603f828f05020dec033825504ae2ef40258029017e00bc1288c31016e279460189e70a622f2461983b9140e27fc4fa96bf033a277a5e4c3fb06f6095412b8029051a15ec1c78cf50762123c9a692e893cf00bc33d828d050216f436b81fd13c707644f1838f13bd27961bd806704aa095c5de804b005202dc03f828f050202fc017868b0cf60a345e486d703fa163c5e88c0313c707644f389e30b9627925e8cc33179330c403f828f05020dec033825504ae2ef40258029017e00bc345868704a2489c1dc94890a6202dc50289ff13ea13c4b5f89df0c1e502c0cc8c8a977b307c9eb96d4946f001c03f8a371832307c9eb95f32a6a2f445de8bc8946f28dc60c95f318762cb46154a379862306451b8bbfabe630ea51bc48f00ce2f0c60589e90a62083c8bf8c1301d628da5dec07f08265b645de860529f6083c5df4bc387fa4d3252bc0ed2ca1081610582131935001eb66828b051e13740a2807f17f60f6400380ed091a045428f840100fe08d444b8bbd17860de45ea864f0e4e13b442787a50fda081452b4bd58c0a08445e843d987b203b4000928a800f))))) (q (q (q (ReplayFast.packedGroup 6 0x30ac9bd8c5f01da2fea070c3c307e619ec140828f14ca109428680c70db203845ff868117de52e45f54681816e13743408cdb0816484408881131779038633d82810db22ffc286825304ae02dc0708bef17ea03dc9ee92630f161edc8b6816502221a2c64694ad2bc62f82345c7590eaa289a070c0b70a1a1a0434580eb01da038462c468b816e143426e868b022213dc0b292c10f6233e48a893948d172ef408989d88d0300d426e80f727ba1e243c5877f0f6e01540b281cf0222044c2fb857b042a2f422c7c25304ae126ca4b42558a4652b20fec9e3178e001c61283f30b7a1a2c33d828d0d1a2f942db83b703fa005400683af2966302cb8241fd8d1616f41468be50b6e0fcc1db84250d0219ec14086d706f609541d7922b2e0a13c4017934d03fa163c55a42558d1616f41468be50b6e0fcc1db84250d0219ec346800b29660e5c12a858f269a12e422442558b7a2f5412a868b0b7a0a345f285b7001652cc1db86870516090c63a873907e6109433d82810b7a1b5cbb9825304a2131426195c7149e5c3c76e4c758cf60fcc3468c0b94ca11225f2c67b050216f436b83f306f61a2c343828d17ca0edcb1f83ad0762109411f81fd2e0a00542788bd509ea0fc4328860e97cb19ec14085bd0dae2f941478bc7018e0dec146868d04a21194028922b18ea07f4a8b8c0b12c6259c643c5c512bd31d633d82810b7a1b5c14780c7158e58fc605c38b084621925f2c5bd051a0a04017976d03fa58fa5e3c08d1413302c61249e38cf60a042de86d70d160a3414780870106001c63a80c7178e02dc4f18be50b6e0f4c5068a0b0b8a28224f1cbc70b7a0a34140802f03fa278c643576d878a0f0c1468281005e0e3c0fe976caee71a3433d8448aee31df41fa87fcaecb00d4bb24b43adb65c245a1576f87ea2992bb6c5bd0d1619ec1468281076e1b5c2db8ac68b1b0f0c2bd85f284ab1a2c33d825504a206c4008802f0b195da697387930f2a203c3bf9769071109ce0258272aed71f2477445158a2a13aabb4c5c316f95d9e1028c24aecb4544a2457638a020d5405687390d0a11a29abd22700160ee496083e30c1a0e541cb842b0afd3fe619f809b0fcd3db62c2935696cf03b47b64a7d94f629f42368a8495330e2c2234a3d94ea28f42e88a72952b2a545428b6715052a5654a8a990eae2a4a54ac75d152916467fc8590ad8b5b14bb0cec104223c2ab62c0f72d895d7eabd82111e6155ee73a80ed1d193cc6abd96891e615d7610a962eaeb72e74a7d49758b2625d41ca5071a0e240a2bacc6f522cd19fe33f844883cb00ac0f256499dc603dc7484f6b9ed65922a93d529042a549a89bc405226d3da61088ff4822f0fbc08b41e583ca3eaa797cf692eb203dc797575981e63da231ec63d1f6146be8d78e94aeaf3a243678e82aeab03cc787575387be0fa431453c987f60e6a19ed74f2792141a169c33d05a51a5e53d869715095d4652f82f9150d2b2e24a84d090b7216c56552298a2e48a2ba7c3e10a0d5d3676e8ed50a3a3b42b2bd65711b94dc60279370953b2a743a8873f152d2a563a98a9496cf1d445b3574b843e3912b2bc8cf08ee235aacbc07f2dc238fa794c0f501e23ca27d5c18d03692b3e5678ecc9a9f016c6a74f59843e42525cec3e32cad2e6e18682f71641060e15d818301852db67ac80f121292dae2be85f6953b2a5454c874515392d9e54c875d150d2a46107821720a92a3e7ce820f1f55290e5488a8f148617145224a8f8ba22a3a548ca471526171c5484b6587e6516242dc85b16da172c5b54b63821e565c0834acf81f63b8a565cb6716c617145b24ac7958e2b3c5ce8acb173512ae25684ab12e50d863788360ae9321d49d4946ea39b4734a2857478a5603dc4e74a2b881e28aab25c11d2c95583e01f92550cba583aba2d5c10ef55d0e24a89f2a5ff00fc20592feae831b548ba86a70c41498e9ee80f724c5137e202880d1022454440c8831272651bc26f8418ae7f4c7476e882d0cce21d2369c4c3088d1a5634a85cb0da55cf63798734939f10ec4e7941ead4f0ddc56953b58b16516c34786b9037146168c28226902b019c40a53a58a564e949da53e387c64f8ab00c2c12c0145061109140859b414c1668f588ac315847da51938cea464a9bac4f726e94a063448683094148de91b8f289edf3b649408f308acf0e0c2b385611fc12e6620396a6959b17743284acb8b8e2b2a564c11d02263dba563cac717322b242e08acc9733173c2e48b9886cf0d9c3694ac78ba217142e58ac68ac315847c585651f6d15862af85611efd5cee2f18802a113485401483ab015e119a7bbcedd1eee0b348445739833a3ac29abc37b272e4d5ab9bd3970fa121c68fd878710e220bc60257358c0a4c4aa75c78729d55cce1fd9282a38f045407691c72915583e9d4938aa7a700ec9e94af387d64c72532c53708492396358919890e3583c3c24809847201f234dc303061a0c2457e436790e219aa1b1c75905de0d7c404869a85a30cf4168426f86ce09bc1b143398542239419c4a598e9a2e5a526ca4d05e20c2c1848a64949b2964526830d15e5296617c82f714b12b9e18582f915cd5cc6175830505fa2bca8c5d6d9174b5b6c8c58ba516795cbea3893bb26855c869a193bb0f955b361fd96ccae0f00b41dd804500c95b6e393970697ab) (ReplayFast.packedGroup 6 0x5ad407991d92aae3a0a917cf0923a33b9c1c495811e21332636486c52c7d2d1e006861d0c3e27cca1a8b4696ab2d4c30e91b90c952d1e006861d0c3e2d544f986ef29892ac62be861d0c3e5d045584ab3acfa3b82558c58901a6111c0d6861f2c7e16643648425168e2ac46648ab2a3731b248cec013001a187430f83f12826125ca62513d96960eba559c4471dc62acc2918b5b0ba22d72664c02b0c220814069800d0c3e156c1c4880d10222064418843b1a6a4fe4aad94511e1a3bc47838b55269a2d2624c94c4968f111c5a48ee095632d1c5584b49956659f45a3cb470ba22d225b4c21f1dcd034e0698013001a187430f8b69098e10925b4c57d22ea034c0d68013001a15d42c4861d0c3e1abc1f88b691f521b24b1f8c3696d318445b440d38d5e187c30e857d0b12003401589e3001615d4b308b4b1f521b240694bbf843e38fa5a9c5890d1a1bac36381af002600342ba857d0c3a187c35794c516a60fc45a5849d085a497c5ea8fa9236e0a0c39091d3064a04240bf8b7782f221925b4c20504a633225aac00d00160ebc218934c96a71b1cbac83f096971b2c377943e95775cd41fd839695672aec5588477156516e62db85b90aaa2cae399864e96371f0c4b185cb12cd2c0e02281cb0b6d2b76a17932f10452af61dc92c095474814a8348058dd61a9c38f4695855a1a54402924894f30a8489d91b9249128267f482111f450bb617682ff15dd25b61fc844109a610d49419374910f3e5c1088fc890b359dc62e41e1a3a207823f2c0872df11a6624d95fa86cb026c19b87e683bf0abc0ef93e926d10d7e34f819904b64fa4a99431784b6282489e4171815a598a0afc69916ea0d945818171110e47045958b610ec20ab43f28edd02be29e418b8b1b06660d7a3f2c30506062ddc9368a788d3348bc5b0417196c25e6c5958b610ec211dc5a586b912de25b415d8b530d322af43f28b69034e06bc23880a116aa05c40bc842b232a2efcba7920f08911a66238885916a90d965ba8b6116561d841b2847116aa11f45088699157a216602f919c8d332dd434c8b7286cb2dd45958b612f321d8444391c106ca29e40afc15f04dd0d9644391c116ea11f450897990ec20ab4924836504de0d7c42c8add154605341988b1b0146036c03d8140af330bfc1808a7916ee11dc5a58471099e1ac4bcc579b88fa2842bccc44908562d52924c33506bd2efe1ab850d031249245aa8471177e2dd2924c6b1232a10ac9248448af2f17a43115795891e135abc9d34507694d6e9ad807cad2f1a1433a85972d2e112a152c2a504b95e4632581c90c9d5e3e1fd85890c492dc65938b7105de2c62bc6c5570b6e0e0401441cd853a46240e681c703615e2e302864aaeef00b47a757578c0a0ff45c192531f522052739d777102920a61078f42870b0e14af98e84870b0e14409c08d0f410e16692808d07ee03ac7388cb9189653ec38d975b0ab60fac21b838509ae55ec10588130a1a39cc414857d016e5d5c242578988762122bc3c49328261362bc2cb8d171e1d545985783869e0b929cec3f9250611042219561008a0eec01683ed09265dfc95d939d0d1d51ee8ba954128f55e062208cf2940703145014cf39f5233cabbfc6cb0d920eb2aafd55f0edd15661de93fc80330fe424884930afe0e4c22183eb1f52169c2ac801907615376a6e8070aefb3ea4220925b28155dee143828302915de630e861f07e15d6e38d975aaeef12441f68578ae6b4e5cb9a5775893a5312bb9c6cf0ed15da6a5a8626aea75d4ca5ac7110e2e494a922d413248913f627e94b4868f0d1c0a4572d87e60e4ab87c60507ee5d02b74c49b01c5401601d80590b8e556a258c511091212c2579c80d15e655323cac49b200918fe973879910da1e5401a85ff04421044bb4972d0c7d58de02283c100c958769c993bb1345578e154835eaa9b2034408888310621434602551793424802a4bc45b0769525624b83f0a87f10c4a625425a84a2a6c3a78a84a84b1d243b08a88a72b5a1c4175301876e4c32945c3f722c5456e95b8b7c9a07013c2d883b099f310b422440a18142030a66dc3c7109931d633191ea897f131425f84cf24c1316630294fa8983110c2604c4787e650242a896e8986314a4a4a4c2b8b8e21d2612c48b0a460de420c882f108a1fb43098c8c982703cc245942498170f54a444c038e221a3a5ffc0932c392fee124833722b62f1a5f7c343062a0dd2263c4c72a992fae1a986eb27fe467c39089f10e3d2f9616086d697c30b049cd4bd58692497a5e8c3752a0e0d0c0724bc78d3e0c0412d4bbf8d5655525dec32323852ede18e8d0296c71ab49804a658d5a0af413440af815e50fa513c0a10305282642987e093ff5cf48ee8626877f0efc212481f8a32207a4f1c0e10d1b094c60c46818dfe52b2129c9ff04a62ffcaa28c2a84a7278c04384a313fe278c5df83f701c219ec346844b04a6095c3408537091e4d9494694b10e3603ac3d98b6318262ffc62381112c6d1a064ff81fd051e0a2c0a48bb70d022ffa4ffc08d13c757ccbb349d983de00423d8c0350442500a345c5bd043d038607081fd81164a2c61240e183fa038461989ff180503865db8a09011a28240fe8c33010e03845ff80b70d1603dc9ee85270f161edc0b28bdd023a30c2345c28f05160524340cbdd1862)) (q (ReplayFast.packedGroup 6 0x6061f483df0012172490686270de20df41c085b319420f9c1bd8025265e31f44d9890b138a24d43ae85c5133e425486682f705e20b3431988e3124603a448783510301242e1bd8745267e24c411e92d9121526ce4d98745136d4cfe1bd87450c6223fc2e390cca65f00242e4920d07d20f7c31386f1253e0df41c085b306f626ec4d889bf125a1d244a592d9121208f48f0826ca5b3080431d9056a4db24244858751121919ee140867b0dad48361be85c91942278c1f48b831e2248348dc8ab0a41b0f7c1f48624a3730fa41ef838100424a4437591d49943172400483e906f6328466791b9170633428dcc37b06fa331c3648c838b3a196c4d845c987d20f7c96985c9190632864f182b099070dec6508c82a25f31f44df89bb0e92252a650c37b041632827e0c8fd033a2472788c3e907be189a67ec3e907ce0b0467e8374983330644de89bb0eaa252a741cd6f132e26643a889909adf35bc4de875d138135be3ab8753137534464ad896b0eae259263ecc7d0e9a1d7c4e245c987d20f7c96985c8997732ec3a68759138d32ee4df8743137931f64aa8745129d306660c89510ea2253a60cc75f0eb227024bcc75f132d17261bd968c801330647418f2107d20f7c312855b0c4e34442de89790012094c63e841323ea0e2410f880d00b620642e48fc1296a49b263ec2531a220fa41ef86250afa16f463e821f225e3c4465d8d6ea25f00240438fcc9e230fa41ef86250ab60e2440b8783037625e2688cc7d1d0625e40048f111a22443c6e193d71fd134461298f111a224b6463e896512f20fa41ef86250ab60e244068819225e2ab432e8da8a25f4a7c1f483df0c4e18941bf837d24193446741897900120fa41ef83810042442c7f28d11225e54d43139291223d3c4678891b8a5b30df463e837b079e46e41bd837d18fa0f3c788cf1124ab021c3e44f1192f2094c788803b06fa0fa41ef837f0c4a189c94f855b0712203440c9255241b172415894c51dba1bac1078ab1211d3c467418c7d17b2370c15896789d070decaf98f1098fb0df477c808b1e0a0ffc60c80090116507c003837b07ce00841be807f043e1f242de83cb25b225a49068c7d1fae372401f8e8327ea0e247f5855b267d48361ff94750a6220bc416920d101e206423683890b820e7a96cc013003645e48c08064a4db03d476e522f8e3255628e8d151103257f28dcc087043d467605b9446a27b087c8674fc180120df47e083e900fe016c6ae8feb2ab6166494d50678d7209aa741c00906fa3f041f384df2a9a3f7a689c2eb05e2244a5fbc4751279258698e882c8b930fa4689400998320df4004806d13c61f242e48ce520ce083c1588edc8b933a0c1bd808d06fa0224004806d1832087c2de83cf0f9200fc9fa89610b7a172494f496186f602341be8089001201b460c821f0b7a0f3c1f4838111ee200c11f896112ca19342df915b1b8917262de80270026073c13681b510f2156c4b483890b924b62438c87100d5002660c808d07be0dec1be8089010600244f18d231ca65d2c7278bf71c5639b49fb8e6f041e5004a5a8edc9edb59bc82c4f1184224162158c3e907be5da20f0c2b103c132ee1f483df0426082c3138edd197652d2741c08d1e09344e5c18d1298bb0df41bd83ca92f30df477c497192e625e4454c37f06fa11f423888a9290a25c2619c37b088d30be21d8c1298330dec77648ab88da11ec4554c018b7a0f425aac8cb124a0bec4a84b5387f63db205dc09b02aa02ea062c28f050203125a5c069092a2f0a409c6792d291a3622384348c3b03fc09794148a77095c9a043858e624e1212bc257012e5312094c12919f5034e1c280d30afa14ec784857d1866004c006861d0c3e03cc61b8e8318320fc229dc57d0b120e142ad91f51dcd0e16069861f002600345a9855b0c3a14ec12983f123ea0e144098c2f18310e16006861d0026187c1f8855b23ea094c01580f30d1a30641c2468d811a300229dc589183a004c00685890c3a187c1f8853b0d1a306229dc58901a647b430f8013001a18741f8848716a614ec62e8b4b0dfe3b8ca5685130a5a02347d94b4b81a606b4009800d0b12187430f83f109362d2c8f68b5513c646725aac6c90d8a54c4521816d02112d2e006861d0026187c1f8802b0016156c129838923722d548ce8b4b101a0ed440c8bbb18422ab462248498912144c4244c5d96a6034c2c4855b1dda0e2440b924f1e1e4f740468ea098331bbcbba4b479e1e1474783453b8a7600ac2c4857d07aa034c5a3808d0a85300607b8c0096a714ec01585890afa0f525a3c53b0056004c006800b0b1215f430e861f0d1a46e41f883d109e20ed242ccc5d01ea216229dc589168e30640d6853b16a615d42be861d0c3e44f455885b31e212d1e29d8b53035a15f430e861f04a63c445a385750afa44f42d94f11ae8258fa5a3cb4715635e448dd864a8a772ac428680d30b1215f42ad853b1e22474485e911307121004a254f1181a6003c2c4857d0ab649b229dcab101a6004c006857d0c3a187c37f8f11245e3bfc286853b07e25ad424394aca45f034c2be8f089e232ac4069857d0dfe3bfc7888f08a27b0034005861d0c3e44f44f94f118a1a3c4424494ad011a5ad2558c57d0c3e2ac491784251dfd48be55880d3001e16242be855b245e49b67848ee723ea) (q (ReplayFast.packedGroup 6 0x17340da819b1d6217844b5417b87020df4b9d4173801205cc0bd8e82833b01841e6417b84be0dec1be817b08460f320bdc00902f61d440ce88b300c2097a0cec17b0012077c0b9819d0d6e1d447c4417b801205cc17c926d1376077c0ce825f02f60fa41ef84230486189c47f8619056206f417382cd12620cec8d082010ff241bc3ec865f04510be6120817a84bf05cc12f8968859b0d2437b82e50626320a158c88f1db20be4498425f80121d444b2419d938a1d444df417382f60b04362817303be0e041be825f19fa0dd4145829106920d0c84b9253260e248c49a85bb0d221aa417a896f1386067212fc25902f60b040ef83e905ce097c4ab89c30bc2179c98386d90d2219d40ce834919421cda151c91b11f6067c478419d937e240c4db89af12461854151819d062d097e0ef896f0d8a060412982b104be021c3e4818084bf05ec17386c50302094c1588243059a05cc0bd825906ca0f9c1ef801b0482023c03e84f90652151433a84d917ca2edc2de890511ee097c48a42cdae16060212fc2a306bd09660048d11030205ec160800903be0c1c12983490d8a0fa41f3837f06fa096436e94850db2178433a88630e6e141432680a32c0d09660bd82c127360024013801304b2097c43c85ed0bce06d4532425f922e1d5c48e425984b205cc0bd82c10012077c18386c506920dd40c0825305620f9c1ef84d104be26442138703059a4cbc759819f1315109e78586150cc2262c2f38f0884bf1d5c8dc417b83ba002412f934103ba05ec489869f129624e44ab89c30bce16f42f088f3128a251c151819d037e18542f4417ba60e4d020b9c1dd02f600240b9825f92821d5c4a5417382f607740b9836503be255435b893d030a24ec23788a282f7097c0bd4307937e1d5c4cf425f82e64c1c166425b86e2352a0bdc37107d20f7c3138d4a82e70024471800904b61d4c0ee894102ee077412d80090ea625040b988a3060e077c0ee8955236e13d45fb41738012096c3a981dd1282077c4aa814d02e605ec641914904bd0c1e0a6817f04bf077447389250dca0dec4658b5505a6033c3fd87a901fa128c25684471275096e0ee894f11c60022124c47b1171077e0ef80090e4e4a7c3a287411381077e004802700260c1c1b28249260e096c49086a50dba5b742de81df12d5096e004836504921a743a08307004e004c36e96dd0b7a25940efc9c30bc206dc0ef424992f61d044bb41df8012077c4d589bd124224044da82a3033a18c4435885f0fbe097a0efc72707d2192c35f87410dc224744d288fd13620924151819d0a9606fc0ef94f71302109c3bc87dd10ae096c382856883bf247415182490d7e22cc9b481df1d6a1f7439580b50fcd0c1e0ee800912a21d044a541dd801207743938cba83bb0d5c0048c19060e00240ee942f12d6179c4ab41dd860e00244d5942f137a0d944bd86a112d6255c4e185bd0bc2240498389b5055206fc490854b033a0774420885d0f790d961bd837f08950c1e004942f06ca0c1c25584450cf600243ac838106fa32ec4bb89a50d6e450c34e8965130226c44e186c3084e18cc2a588fd260e2474124819d05ee1f743f0877910a61c042b4467b80121d643549555197625dc45986b725b10d96255800906ca19ec65d80090eb251844b289570bc254e233dd42f00110d960048365285d11161bd837f0d5619ec46f84448bd3152c4204365895600243ac838106fe32ec48488ed0d6e0cd44c086c3013e229c4d285e90d5223f4aaa91a5055206f4459892d02aa092c1778365234d229e004875912ca270c47e9307055206f448e819d17f519ee1bd837f098a4cfa2afc7af0fb512ae004835718310ca61aa914c860f00241ab8c1901d600243ac8027002650fc6199307060e0ca42f385ed134a06dc4bb891d11fa06742568eac865300243ac8964860f03aca1f8c33060e255c45343078cf64c1c075943f18660c1c004875b06ae12ac7698f090abe0ca24abc37b06fa108c1e5455f8d8a0604004838106fe2f1c8d286a91316157cba98f0a914f00243ad895b12ae25bc8bc86b7114e11bc4ac490b92fa242aa3acecd01e239e2a25c97d128150fe1f383df06f60dfc22584d8a85f50bc4de8763133150be3ac875b1321320e1f3802501ce320c071418183020dec9f4d6c91dd14d0660c800892fb4d043b1874d133d0b360138013059a06e24bcc97d12f226424bec7630ec226ea4b9c973132e11ec23688af29ee25f29a0c9bf0e9e2642485c9550e96252a35bc37f06fa242a2cac38106f606640cd892113561adc2ca485d90ba195c435533f8d561112997c38106f61aa42ca48df80120f9c1ef837b06fe238426c875511be112e355844aa5b311bc4c0529f937626fc39f89bca41b1d1c4dd51b992ee11e4459519f830e135a8b7c31f22dd425e1f4903f868a5842668c2410c9d3286120864c990713e48db4c7dad263ba2548d09704222a4481f491f923a247c3a28922923706640cd891a978f2f1c4e3874f13312f1e3ad8743133d26ce236897c921f0d548cf490b89ea1182471c1871d0518ce2df85c311f9172636386eb24a50bde1508bc68303278c1f483df0c4a0fa41ef80090b924834313929f05ee32841bf94c52372060217bc37d070216cc1bd8cc7199e320c66841818b924a7c0c08027002621e4166c5e90361) (ReplayFast.packedGroup 6 0x19c1fe8e7325ed0e8e32e91ea843b00d4202882d106245443bf821c8703104c1bfc05b1d250df603f8d4f1ab5093e0da8011031e1ae4347424d849a093c3b6437b85ce0b8c52743638386177c8dd4361a782189a19dc2212879056633392468243048420780f32675055e0ab815902aa05444ea43398d6a49f217fcc1529aa50241af9567232a5c1a176c65d043d0b4e9d396b285731254aa741a9857206ac0d442a5ad2e13520e5c75f0d29071e00481c7039600a2151c2911a061cf2136d63f22ee2ad212ec00924be5cac39c425987fe51e2124cab5237658fa0f0c14526b5046e205803d2726455c08d950083bf30ac26d41b78cc65874ba49441013e06da0eec3f3076e0ebcb7783ac836f0cfca80419da57a0e5a0c0c663243905ce32e90ca817708fc326402587fe220ca22400980120602010c3ff180a4ea41d1401b901e0e22009c5d103c1002600981dd02e60024009801b17c2270200dc013003626641bf837d004a2614a428020804b006c00984711331008623e88b88037004c004833b02e600845f089c1117211d44c286b703bd00260048013003605cc05d401b80120cec00d802188460672004c01300421b1c00485bd02e6094c01281b728ce0cea0dbc3711e22090c4808595048224344bd83e707be22e415795330f7e1f7c9b489210d5a0c7492984d90d3a2382012c02502f502ee05d89c082f70d24160837480130084009800902e625ec0b986dd00260cec4e086b708460674455400980420d2400980091d062f940bd8362804b05f41f3802502ea038c8a3818704b20f9c01280e307be13444bd88e1126626644cd88ee817709244bd4027983e554a010c01303bd006e1bf837d08ee25c423c899708d652144c1401380264954009801b08460cea00dc5c90012186401080088027006c00980270bb60022013c01300360024a978618804354bc2ed401380264c1c00d801323c217b2009c6cd067606741bd837d04da0d8400986f10da6234446288cb113a1a9417f82a1054a1f8c3ba87a900a602ec23788bd26ea2352009c00906760d8437886df0d0e19f4136801b004e0dec36983e907be0e04010837d002644bc332865f12ae17841e6864b1e3e02249488548804f0a8c1928ed08027009c00989bf125a24744a582ed116625dc35282a104ba056c19c87dd225e1fd44e189570bce0b4c3bb81b711da05dc745436184a60d84136801b0bdb44bc00443618d8a1a9c929426d87ce0094136959d01cd09b60c3825300360cec13683610e3615221b0c1870e5a0f7c00483e907ce0e04010891f06c215242a3923f25210d861b083e907be0e04010837d1546541c03f82891c5e4a4479682f1118d09b619d837b06fa1f2403f83cc8037006c34f85bd04da45542f6824100fa087a2f6c26d22aa172436386eb0dd200942f682e705461c8c8a384cb0e4917b613686eb0d8e1ba42f6861519061ef230ac6cd04d917b613680090b921baca3186b71db23b443328977100a199430a42a39a26249417e891084db0cec34f826d0bda090c372800884db1cac3bc80090d8e1bac37485c904da1fe4151838106fe094c34887e68ef31de435885c9100a0f9c1ef80090e461b94269817d214211e23fcc38106f656523f3c719236a25ca3ded78306490bfe17f82e9118d0bb6176894a8b930fa41ef82530b9218923d4c37d06f60f320cec37b06fa06723bbcfc113491c2e41f87668d3f317419d42f78d3e0bdc3bb870a8e5b00941f386c50d4e0e041bf868f0de2039c01083e907be4a44a5a83650482090c96988f9118a230446188c703320bc450d469d87d20f7c3d0925710b1186634e89c50c3226fa382c23d0c9d1ba61c0837f0e090d761ae913a8d9b05fca9645c98d5e172219dc6cd12b60cec49c89650ec6002219dc7a90d9a256c120824304a6259448288f7037a5674494820106761ef44b7874b0c6a1ba4396889504511ef62e480090d4e1d744b446cd92ca1b343de896900121d7c12189388f7b1b341628173127e25aa366c6cd0f5305cc4b546cd8d9a25a44b283e900121cac4b7874d1272061c160824117de193c48289290c6a080476446cd91ee259401380130d9a17443d485f712ba05cc4b580090ebe1d1449c896f030e0d248b78915036e5ce23d4c965001205cc3a2896b12de1abc3bcc2530b911cae35385c9050224fa382c2510d661a3a380c6eb0d4e1c82372c9791282253c3ae894a8bb7176ca25447788f225c4a7b847713651a7634e874b0e8a265a34ed20d13211a4635885c88cf70bc476a4633841e3fd230cc7450eba267a30ac9bb08da26022b8c819010111e64b8857108f611e44cb4571915e15c445b41dd83ba05cc4a841df82e6077c4e343638cea1cda199c33306c50d1e05183468b2b064c2ca45e987d64faa183c28f060d176e286890a8ae311dc454456986fe525227ec045075d13e61828ae685f30d5c17c44ad8e9a2e9a255c5712615112e2c1949e82df05bc5db444587ea4a32213c3fb278508de0248cf683cf08dc0f3404f809e53ca1b2c6a717c90d7e1e29776865310c427e41738dfe05ca18bc3e32df90c1e14395da85f35b6cb8440a5829a0292166c3fd2cb10ac6251888484bf0de4a11419b87d632d20bdc17303ba2544120800902e626646b789bd07d2009c009837d0c9a176c4d5817b1202)))) (q (q (ReplayFast.packedGroup 6 0x50d491e42d19a3e016c6e042a98b0a33e20dbcb8322ce0fc2010c0211d25032e01681ed0ff1008601086910b4200b403f86a503da3a6c35693351b9220143fa8211134620d441f803f0cc609642cf961d2e92027c361845128060cfc088862d045231a42a781b70faa1f6cb7f848f0da21fdc3d785050a163e8ca3d81270a1a1c9c39787330196085c3b2876905ca0b441548aae8feb1a4401085a10d4a01fc0f68e9b0d5a4cd46e483ff0fea50c47f44815841e3b623fad335100a5bfc7ed848f106a20b441f91511032220c8ab939328de143410d811108a23fa428586670d9e1c9c3fa4805807e18b440286632c3a500cba48259013e167c74b8211067e0ffc11487db2dfe30949e2480588263f4cb7f95531fb620b48a88819272651bc0888451263a152490b46ad8d5a3a6a3fcc3f92552162422093c10c521c3c12747f593ba1da2352d52700421684352807f0c0a1fbc3fa94fb0ff21fee10582131f211fe630283ff263a58547c747f58b4201fc01086a50fde18143fa820b0bbe3e623fac5df1f091fbeb138dee8fcf1c44a0046a580fe1a943f396268d4b1a9475847e784162eacb078fa08043008434885a1078e01fc3f38583109a4e3c1f18dc9263a20b4aa98e968fcf1a443f385a08bbf2584aa9454b86da11dc8db437d8a92220a010c6910a960084209837d2d860f1c99584131c021f9c4268f9f1fa618542ef47e7a656549a2fac6c90d8a17d2004c0092ef11f8e00497868fbf002467947dd80124912263c009098d1efe0048a26815f002405747bd80122faa050c00901411eb600488148f530024844478380124ce2279c00909e51de600489f08af300242bc47778012334a3bac00917f11cb600489188e57002491547238012504a374c00922c91b96004934e8dbf00248b046b7801245121f8c00907e100a600480288d235a8c01086b70d223eda35bc6b71d211b4e24d8ca72dd11b3638d86a08d6f1684b70807f0d6e372430c86671d411af66118fd68d6f1684b70807f0d5b3a7cb078dc88d4b3e34b078dee8d435a1c4178c050a1a59ca34fc09529891a767d28695841e3e4a348d70b1ab1006e00d881a8d0f15f4a5b8cc50cfb1f4499b46378c0a4c7230cc60512c221d230ad151105a554a2f6c52324e2554a2d2c88d105916860108d26897f002491d83f900ce0e5c1ca8577097e1304bc0454fadfe3e6a112c03b06f220b4126882d0a9e2064360955a84471b24ae940218042064ca9382230449165633391ea84470084111952a817f206c05f8822844716f41118021000e165430294fb0702087c21383df84263e921c0c6052da62e0c2d283de844700840c982232a4e08960298413011e089401081931d2600ecb6985992ab6208c3c19169175508960108e932d3a532c5d44223804254ac11184270b29088e749822300a6104c047860500760ffc11a96d3270a2e0c2cc85ab2ab6206c411881d0f0e203c3c1883100b210640e78245044a188c2ad8389246908961a48235000e1bac39c847706da2164035422380a6104c0478e9307fe0e047ea941f1f7107561ff8379105e20b48a8881923a2455c9c9955b284253341118637044a027c0ea87ed134e17b22a7c03b07fe0de4417882d1062454440c877f22ae4e4caad942100b2070419f809f03aa1e7c3f787ad10c216842a787ed285a122c09345ed8f3e122cb8f45df9fce016c9c48e0080435b0c010447184223e72010ce8b08e2008402984130bbe4a7474e45df9d1611c40108e9307fe014c20985df0c2a17b499a8fd30bb650aa2f6ce930076104c029802108e23a2c2f68615a5123f822efce8b08e2008474985df266a3f84b62887a8bbf11c4749803b0bbe17b69fa8e9e8bbf21d4418877f105a454496a86c107fe104c63d8fe300b6010c6ff45db905a20c440c877f200917265bc961d067e4b542cf803b27ea21d4418877f106a1dc436081b70452076c3eb805d0d7a1762238c02100a6104c2388595011e4cd474981e7046a17242ed86651411176e2c181ef25aa1664afa85f08b93160c0f78a67000e25fc7ed89d924f6091403e82b726d51656029854b8826023c1c08e9e88e333c401083811f1a109ca9340219d2600ec23880211f6a21ec9fa8fb91f2608441078fb71f4a1814a7d9648804311c474980210a9657cc7f086671fd1152eaf981be804311c474984130c2206fc2a5802100b60bb2010c053000e104c01083fd0b2a458ca0085870aea1c3cbab808e8b2b3f8c3338fea804300ec74f80210b325b4c10f85c70b7e4adc02c40218076556c010881b10461e1c407878300d60e241c392b309523f422a5ce930c2206fc2388eb10cce3e3a238c4710a965adc7db454b88e23a4c7bf80530826152c7dc805b011d11c6238847dabe63a7223bd36b26b511c623e8e9308ee014c209847088ef16f402984130a9611dc02d821e8a97023c1a0cc8f296e07bc11a834088fb16f4749803b000e319caf9821f1f160e047c696d30b321694aad802107be206c7c28787101e01ac254838688f3272c38f447787fe507c7ea4471879a4c220dfc3ff2ae2507443a8bb125aa53342a586a1106206fc3bf8841055e5572237c491088252621f4ca372841078600483fb22c6500403382352da62054b9a941323764dfc14b8285052212740f043e7a75e552a1efc0090c0a) (ReplayFast.packedGroup 6 0x242c7104197873a4fdc0ec94cd0cce4f5c2428020823707544538e270266420201ec3ff03aa00f49ec811b073a0ffc01e93d90042020c61e411bac1e082caa996ff105e20b43c391511032506c8ab939309b651bc04f833f0b3e0246114855f024d00f60ea839d09a60b4401e80910c0a046cb11808900422584608411b8122085410285bd073a082c4868e2100fe2f2c0f040918122583c479409190be082c3f28e20807b134c16883fb03aa085410285bd08260e7401e8605023602440108531121650048b186670d9e5d04357870f0ae626e45c681b70a8d046e30294fb04265cfa048c03d0c0a53ec109820b0106386201ec3ff06f20e740cb8021087e00fcb078c41267a082c608882f105a20dc3c39151103201ac8ab9393007a136ca37833f029e0544360859f08a608a408d87d703ae1b443f48091032910fe1ce819700420ffc1058531083220d43b8843f294238a221fc4130b3a197402d85d70d9e38aa0cbc5bd032e1974333843f2dfe084c8fb87bb225510fe0cb8667042610fa242c0831cdd065e0a6837910ea20bc41a882d0426082c3c3877122a220640358485007e583c62094412e924e4c26d96ff067e1b0c04f859f04521f5c3ed879f0f5e075c36881270bb203340cb448590ea20d43b8843f0d9e175c2ce80890106348221fcedd0f7610fc03f8dc5264e36ea21fce63264e39ba168c1d505a2199c4c342d189a60e0c0ea821506f20e7443a882f106a20b4418883704161e1c3b891511032209c03582d10c5a217401f94412e924e4c26d8d7f049a0cfc361809f0b3e08a43eb87ff0f3e075c044802102a6053c0a884530da212143f485d90d4610fa42ec21511d90b460ea8875042a20b440c88350ee2082ca2682d110ba1b3c2eb859d1b8201fc73542d1882622cc168485d810639b2269c1d509a6217433389090416242c83e490d81063882485c2131209242632e86330426082c83d85bd0d9a47da42ec4d303aa21d4417882d0416203c96b885d0c0a35cc03f931d1c35217643a882f101e4b5c105905710ea20bc40792d70416583c42e44d3842a082c2698c7c920b1814a7d8edc91e7082c83d485f90be396a319c20b20ad134e3e4807f1afd11ae3b08af88703125499b84c3001e0e6a0eac38127ae0754479821e874303ec319438187423ac40ea821f2be65b841298413073a35ac482802100b654d46b683811acd0e860ea83ff09a600ec05f935f07423014239846b25c5134e0ea83ff283e087caf996e104a6104c482805b0426134a482d4ef03a9134e1058d7d1af235fc1c086cd1b11075626993d703aa3ac475388d503aa5812481cd5f00fe381247dce1100fe35a23face0f00fe359a269c1d51d620ffc1bc839d0042278c3fa88fb007e240c2698ead285620b44189151103209343bf80810d82010a269d3bd00d603acb7f83f92c0a3abc247853909a63acc60393c1259517b6079848b0bd9235646a8d2892070e7401080891a5123fe01f83790f0a1e1c40c824d01021b0404e44a5894a106247dc39d00420754473c0831b951fd675381d5986a1fd447d88e703aa580ca5e890283ab0e7401088ff120a0754aa94905811259fa47fc39d00420854109820b11fe35e44828427208641ec1b8907d0cbe0892482c2152c75240e10582151af223fe995963a91cf23ec3fa83ff11c2239ca5e81d52855239e3fa88fb11c2580c105839d11ce00822e9d2af0c9908961ff841b299a20b40e7915127ca09120eac03f07fe0de44168225103209342e981d491f71fd447d8c3d11fe24061ce953511dd23fe10a963b084e082c3f2907a91fb022401041e983d207e423b48fb8fea0ffc47d85310832082c417878727ba413a47dc39d11ef00840418dd091e70e74477c08300412386105904e90bb386c03f8d728feb30d4470839d0042085410587f5297a3aec4778ec68feb23841058215000e0e74010885d0fea109c9eb88ed916635fa3fac8f327ae1fd242ec8e10416084c10a839d0042104c47688f726564f5c42e8ec891ef0e74010841311664f5c16848f38702386a476c8ed1c36016c9bc94fb213123b6868805b1c81238647088ed041623cc4bf907f0f761392479c0891af923c6734865f1ccd23b6bae88e193c6104c1ce88e111da5ac4995857b0426082c9658c9f1c5e4f04a3448efa6565ac46b048ed91c20ff4209839d11da014c10583cd2d1a231ca7d87bb26f25cf482890590cbe4f32476c20b11cf02246b948e3842658ca470c2151ae1237e393938491ab4cac75946658a5603dc13a44178cca105a468c03f22a2206403993930436044432692b12531232e07d9250918f1c6ca0048c5892a4b12461c4bf0b920f4a460c4c3238922f604b80e89173122428894e1298122de44780e4916701fc6ee45c9a476284c2c1977d0735170e2e185c8915f14ac01045a58b4a552a455cd3723d63aba3fbc7f71a5122a63028af31359229e83c8ff5276235e2451c3e10e6604d4285489d89320fc244ac35527092216036808e90d701fc6eb4861893218341f8485f80fe36c214dc29b052a050491f47f58fea364a42ec05b1a29215e24783f0909b5ab441748418a6a147c895481d8a6a147c81b480587b64a123fbc07f1b951fd603f8e408ed301fc70946ada7ae0082352c23504451a4636086c3073d168602d8dca8a9f)) (q (ReplayFast.packedGroup 6 0x1f9468c41978d421c543878611040a0ff401380250c0a458c969855b0aea5614bab8d230cce347200dc197037e105c00d81df044b42fc108904e83bf009420b8197037e006c0c983ff209e077c85e88ff03de52dc2be806b041e1f4407590932b5a47b20efc197037e105c00d904f073a52f4010820f21260dc411286672185006e03683ff270e087c5d7801b22be456c3bd85bf0ae1006e0ef85cd0035105e20b931927d1105e0cb81bf2e4a4c641ff80250326306c60b8ebb082e3bacb0796ed043a129498b4417832e4c641ff8637105a10642948eec837f065c01f806d004e06fc6c687c9043e4fd46d886190cce36ca0dfc027263234ba0cbc1bf032e105c0418e3a837f06fc21fc39d0d59105e0cb89011ba10f1e9fb8eea84b34f6447741bf807a065eaf98197004a064c0df9319019a087c3338e5c819b0e740664197a632009c69a403d9a5e009e01e8025004e065c26f8cdb011210fa0cbc39d11fa009401e802707fe137c66d83c70b060e6421b855f1d823b2c20b926f271900f6044803d252e009a01ec39d0042009c10884df0b363b140138211004e268c41a883f105e219c422803f0cc609642cc944104365d24228961d0226044441697212c1e07f401281ed1d923b0c73a8c0f007a126c44184570e4e143476581971d81166e03f95b1004d137e26f855f8422009a26fc0272be63aea21fc39d004203dcb634027804a009c1ce84df0b36336c2af84df0b360f1c0128583073210dc66d8027087e0e744598f0b1d8e4e24044879b244600822cdc07f004e10fc6ee960f1e31137e013807f2ed509be85e80fb2129009e1ce8025087e18b426f807f004e0814209859b0b3e09bc5ef960f186d167e6e8960f1dcd166e03f86cd2dc2583cb0b4027887e18b4012839d0b36137c03f839d004e583c6eb808901ee00822cdc43f0c5a00941ce84db00fe137c013cf091bb6009c76244df80fe07b4015857d191e52dc0da81e50b0247840c782450b7608ec2f882830db1136e9d393f8887f10fc78f839d11fa081421f859b004a01fc3e484df1dd20fe491d80eb03da0534b448ddd290630fc26d84950dca115c04b896c8b370e7421f84df0abf577447e44df873a23f421f807f2c7a377221fc02503da10fc0159335073a4cac38693ad0b1221e45638f1a887f157c21f84df1dd60e74366961311f9157e21f84df073a134c47e44df89be00941fe91630ab61814a7d8bb5073a022401080f5120a3b5c76686672b09137e1ce8089004203dc43596492dc218643338f0e887f10fc03f8ddf10e23baa21fc02509be2ed430294fb07fa458c2ad855f10e20e7404480211dce21c401f8413073a5cbc7768ee50cce10fa2afc07f23ea386c1078e2c89bf137c04488711dc60e74010860512c2468a26fc39d0112008403f95351bad136eb7f8f1289a703dc78644b381f63b32242c4df071111ce1fe957283cf08d40f381ef048a0db41b4822308ed115e24a83f9005e040cae6872501ca15dc011809705b24ed2229c06707f200bc461443f8ef20f2c4b1439f8d7e1b0ca02437d8a225742168c0ff05b2039215ac441255109be065929c83ab123cb7841c78c1222720cbc7030eca1d9c2e08151100a186a099c1c72f19027e3339242807b142c1f58652804b075404f8133004a21ec079953500760ffc1bc897f0a4650ac9e9882d0bb602e405a9151049a533496a94412726074c3609182804b04cc01e83ff004a065c302931d105a50c475b41d7841e3b520cbc39d013e075401e93f7004a4f5c010897f205e40d40cac7bb18990096099839d03aa027c01e93d712fe00840ca8025191240b43318211299a170c96a4025826600f40ea848f0a72009433186672075065602990330cc622aa099c03d073a04cca9a88e7004104ce04f81d5073a4fdc01e813327ae00840ca86050106383ca7d8e07041e38120cac39d013e00f49eb8021010638141088e1282670e7470a80cda7ae23ba04fc09f032a181409985df0199027e0cb81d502660334aa9882d1032136c2cf859b22a2455c9c9833f105e2114291960f07fe0de411487d50fb61ebc04f8c251f4e32343718602813f04cc0669553105a45448ab9393067e2064a37809f105e2114291826f03ae128c01e83ff08260de4093814d01ee0df4243849b0fda12cc3098f3a84df0ad40ebd6ff026506560ea8195026700f43fb40cd807a0ffc09981d704de1814066931d2c2a40c2066c1d704de181409980cd03aa53ec107973e856b00f4757426f826607540cad60f0329075e0668197807a08447594133807a1fd40eb82b511f6123c108826f07fa04cc0cb87ad0c0a53ec1078e06856b075c01e81d507fe514422a9327105a065c40c8211073e083c2cc826f07fa231cb698e0684df1da46b54133807a07541ff84130b3a4fe44168819073e11442d081331b95075e01e8902832f35b403f8e14832b00f475a411b81e23b52066cea3007b07541ff803d26661dfc418942b03aa00f40ec94cd07fe4ccc3bd8819010217142cf86c10efe20c420c94210cce00ec1bc824d22a21e0443d821304164f5c4bf845708e6046c9639157067e2b443eb87db0fa61e7c3d78801024e09bc06681950569046e1ce803d03aa08541ff81d904164ccc3bd94cd0cce014c40c9421010216649eb802112fe114408d81972da6) (q (ReplayFast.packedGroup 6 0x2fc1e3834103fe0ff48b194010ab615d42c3870f2eae38e4ac58df886834cd42de83410b3d0f1e05f801b1da2020cb2f40bf80363b4404e933508160f1c05f81ff07fa458c3c1855b101612168fa83fe878f181400d8ed1266a0f1c0ff83fd0b82458c406820f0ab60e2482640bf80363b4404e9335017e0ffa205c01b1da2027499a8605081612140ff83fd22c6339c2ad91f5094a3eba242c01b25a60ff4651806b0f0a1e248a888110909102e00d8ed1266a0f1c0ff83fd22c650042ad870f08161254080853b041e3292205c01b09da0e248fa880d01e2206489a8f62878f4cd41ce86050afa4b4ca5b81ef07fa02241e692ff0e0217da1d2c3c701d1093601f801b017e3d4c09090b0817f01b4345409d8c0a16fca7d81ff0b7a109c4f1801b013a09342d087850f12454440c88110816167c11a96d300fe088c9c285ab017e3214399854a817f006c05f92ab0749102e30294fb03fe109c205803f2726455c088821b0a92121424d85d2890b00fc00d85c9255612122a5c54b03d209122d0c59b1f064f74810459bac564f74b12424d8b7e1814a7d81ff084e16f400d80830bae1814a7d81ff084e006c126854d84164132126c60529f615340ff409d8c0a16fca7d81ff0b7a109c4f1801b0b4209342cf82352da601fc11193850b56180c30294fb049a07fc213801b017e02741d2cfaf1b164ad4858424d83fe278c302840b007e177c20f878522a220649c99157049a044410d957f0a9219342cc83a508a214141f683e1092e166a301c73303d252a423b409d8e4e006c20f87850f1220943bf8811013a457c0e78389048a156c1a485dba7fe188a04eca611a86354404e8da4817f006c85790211b4602fc2ed424da726157c00d824d1f89177e00d8fc3267a3d822d0c6050b7e53ec0ff85bd084e006c04185d90b8e18dc3c2941b0b41105e11a813b082d176e00d90f71b463944203803b25da5b4a2ecc5bd0b3d175e10f900c882f126c20b93848b933f0c9a190f68b8f087c85745c3892a0e5c1c9800f099e4cda2e0c40b11a116fe00d8c948b431a2c7a9459f843e38e22cdc86123c6458a2b8c75d14dd157e08e91da89db006c8588f53085300fc21444df97aa193a252c01b272242c2242cfaf268642c20dbc861036d10fe088807b11be13b20ffc01b03fe3bea214d5b525e5107ea0d93dd1ce107fe0ff933500362baa20bc10f116d0ffe107904c849b00fc00d93432dc63d8a0ffc1ff00da006c126827f843e42ca126c27f03fe0e741e7801b1dc200fc00d8d33049a18dc3bd880d00b20e240e7855b07d3004443c8ab484ff07fc044827e878f223c9c2427f8c0a006c8d7806b263a1e12126ceab010a34ca0ffc1ff01c2006c1ce80271ba907fe00d8dd51dc2020c8d7932883c303dc7c141df95b22b6c3b08ad6837f4a041f840d1971a108c5b740cd80d24e041f8409d880e5aaa040ca451482172c5234027ada6020c36481e0804b0a448dd894c8037006c0668027004a0ffc04e81df0b0606fc04080d10422106ca9e86170f86093476441df819a009c0df808101a20844aec8ec4837f06fc013821104fd06fe21f80cc813b009c0df96c6804f009c1ff80cd013a020406894311e41009e1ce801b004e00942098197004a006c95480cd013a02042c483ff01a2188c358978f0c12181420c850d0826112421585e9243d02760ef809d1e3e1f946ee41df804a006c04e81bf004e104c1ce81971e1a1f946eb409d837e009400d8027266a5494102802f08260e747858ddd187e02720dfc0cd07fe07fc1ff83c703be03ec07980eb073a0ffc9ec80210036009c0128413037e521c0f78583261a020c96594b71c5e371c1f595ac837f06fc1ce801b004e00942099289019a3c7c9fb8f18837f03341ff81ff07fe06fc1e3c211073a4f64010827f810637320dfc0cd07fe06fc0ffc08101a250aa0efd725019906fe1ce83ff27b2008400d8025266a521a066c1ff073a104c01280270036077c13f882d22a203340df80271a7a4e2469541bf83fe009400d9335037d09fe06680272aa634d2126c3f901c200bc0f7858314ce1722101c05b1a79033606681ff804e55420efcd3b032f48ec0708589253a0ad40f78693259503360138d3b004a006c01393351a2a1f9469e409d87f2230a01ec5891895006e06696c9019a00f40ef808100363ba2040c03b004a064c1ff83790f0a1e243c38819049a1dfc41786910102016420d85c70139006e00d81df040a033401e802507fe01ac068841b032e07fc101827f03de03ac343947484ff433c20f90cc840703ac1fe860522c6500496985870aea1c3c6678b6d1f5214ea0ffc0cd0cce3db2068c06b007600940c983ff06f220bc416883122a22064126877f22ae4e4c348942100b2015c0de809b067e010c157827f27ee1f64114820303fe1fb43b6842901a21dca0efc03d277a01ac0ef80cd073a23dc06680f51d99077e0cb80cd1dd1065e00d802507fa56e446380cd007a0f1c77340cdabe600f41ff8197019a524401e880f0712156c00d83fd0fa252c4286935f1809065e3be881b105e0fa4aae40cd80361b3401e80cd0f9100f601e819700da1f240cb806d0036009c1fe821f2c1e34f4036821f004e458c30c88a90ab6199c2428dba832f065caf981bf804e34ea0cbc01b004e1b340cb8c6d2b7a) (ReplayFast.packedGroup 6 0x315c0419385112e36d46ab84ff0a564f7407b93130f161e1c6c8916d105e13a221fc02707ce10fa28ac501076910fe62b8083087e14ac2948fe4887f08d49c288970222020c62b80670c0a10fc27f813b26263cbc20f878b0f0e1edc8b6882f083210841eb94ad09d23ed464590ce89d3185c8fa443f9fb24f7407b878b0f6e49d220bc0f309161e8a1f3c02700ce181411a9385112e0d541f3931309fe497a1f3c235270a225c2de805f07aa45cca4443df846a10fc44b42a988a213a212ac4890a22100411a8897087e2144419945083ef0764202953716f900ce33386cf2e8214fc5c64027804e0274778402780be07dc1548033004e020caa28020804f181411a864f04465b4c0338611040a027401380830b56008429593dd01ee1e2c8b68255214e1ccc85681e908ee52a484884170e0e32347a84255a62647142438680804f1844102809d004e42a2019c2a904aa08d404e85bd07be2b54951820b0b8200cc0e2905e87bf184410280268553100412c4255813a34c20fbc05f013a07dc6cc8e4707ce4384213821f214907de02f83df043e017c04e83df03ee18141548e371c9637ac8e280f309161bfc12a42a9a6360aa21efc1f707be02746e981d926c603cc31743df813a350498d8d1a85533d442138f5c83ef07dc04e82a9013a087c96b8811106230c46d080851c9d0aa66cc89e71c8d07de0fb809d07be0aa41fd8ad485531e0c6cd8e4923d6199c87641f7813a07dc6cc8e47214a0aa41f3d1eb0cce439a0fbc09d03ee0f7e56a82a98416109c83041f7813a552c10588310efe35d470e803522d1051e1f3916880bf01fc02f814718b2325202fc05f028e16fca06808903ee408487c92d7102e493c2cd41f780be55141ef405f828e16fca06805f1d6233a485986cd0411017e0a382a91dc2017c0fe86cc80bf16fc1fd92830776503404488f9021607dc36d805f147907de0a38ed10b7e0eecbbf8045075e0fecab08573250600b4b8381f7048607f4a008a4f0de20ce2154c1470c0a16fc1548ee0894b1e2c8b687b70f0a209407b811d081e14545ed42a980d201141fd969b05524c4a1efc14701123a52154d56107765dfc9c041478b7e0224154814707be3164a068b4b094a174c75882131c65174e2e98de30426379a2e9c0ed291647d43c38565105e056470b44a59bde084c62c8df287bf0aa462c8147011237241ef8600828f16fc1548b4b281a02243028147094a53ec27244a598b2174c25296411e6a083c79944a58ba6472a0a3c2a90c2208140a384a50d273164b4644a58b7e2d2c04484a4828f16fc154814707be2d2c3688c590d251b468088f3728e203b49d34693969655d4109957700d50f7e04485bf05522d2c30882050d9a32e41ef44a5891e0a6c1fe92832ac2110c22085730d1e1c3ca0043df96964e742528bc2828f0f7c2df82a9169602247388c59028e1de45a5869d094b0eec08388cc87bf16fc044940d1d3616fc1548b4b011239c41ef80f118b23a3a1efc06b0f0a1e1c446882f013e3f7a154c3df05521294ba38637ac8e383a252c3df01121fba154c3df0c2208142df80890552129431b8e3b0d9a1b9231bc3df0c22081431b86cd1c121a461058e1a8c6f129429585bf05520f7c308820501121b8c300ce09042638b2252c5bf05520f7c3088205011218145f18df51bf618dc01683bb0d9a129408588cd15750aa61ef8089055237d471d96d71c790aa630882050b7e022436682a887bf0f7c34895632dc2180475646918c22081434986cd0d222384807469387be16fc04486d10d221a4c372c611040a14c4371c60507f600b41dd96f52efe23e40858abb0a92235a368c6910b7e02241548693a126084c80742a98552241c34946ada74e554a348d60307bf10142df940d01120f7cab18f851fa21594ab886671fad0f7e308820501120f7c3668653ad5e3dfa1efc5bf0d5a184410280890c0a0f7c7d88c7907f655841dd86372e6a23e432943df811216fc30882050c0a0f7c6338f7d1efe18dc07d83fb2ac20eec08588cd2e690f7e1ef8611040a18141fd802d07765bd4bbf8abb11f21a42356c0890b7e503435686d11f0a3f448e68fce8da3558c356c611040a1ab436680890da23dfa366c6cd0b7d1b4635680890b7e184410296af0d9b01141fd92832ac20eec2b983af2efe1f9c19c46ad81121ab47c28f871efa03eca75806a855318141fd92832ac20aa498946ad81121fea350d58125ad1a4e022802d077648c41d793770f521a461dd8611040a18145c186370ca7042c466463787f60334ab0461baef6541a30cc5350a3e43b230bc55b2af9184e2b295708b7f0274754809d0b7d180629886008a2b4db428a454b8a963aa2301c13125bd177e9b8829c8baf03ec13a45d3880a159410995ab2ae117263028b83060e04c422f85af0c924b7c285801d07c2318c38b81b68b83159410591f520ba03cc7a045bf84163af22cfd1bb0ca1152e105821320810d0612b834086fb20bc422837c8347068c63244ed8d9e2832252c0fb01e6379a205c2330b7225320fbc1f703524c849e440418082025401443c7a8ae373a1a0c3fd020223120ffc6230fa24eaa05fc749152d027604e801b0c0a02fca7d81ff0682027430280bf29f607fc0f794b7191e0c7c122857d260e55e497f40bf813a4cd44f1801b1da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1504ad143df948a020451c8a3b148e1d7c7bb42b18a564be202fc35527fd009e02f80271d55017e013809d1dde017c013971d0b7a0f7c2a6420990764d3202fc05f18b2009c104414793c6051a02fc02700be58a401382b115da07643028b8313c6084c1058ed1082e13fc82683fb22c61f9cb9a939726fe007400a845b075e0e2c21a44ff8c0a2e0c4f1904d07f6458c0668f4320d2387c83580350241105e11a8897270a04442df860109fe0fec20b90ae8b7f0d549ff940107f6413227fc235112e180409d83fb1ea50ac601382b118b20822158c2b100be009cb1442b1804e0ac427f85a1810a082c70f44ff804e087c158c08305624b5c40b924f0b410ac604190f92a8a3f1a013c09d05623aa401384ff05625c742de8c5907be5a3c80044ff8562017c694802705620ff4308820500be181462c8b830ba650048b187150e1e5a3427f857326fe16fc7d48441003a00344ba8435074e2534a8145d380be1844102814718b22d2c1fe8605070650048b187150ab6164c1c491f50aa220343269151043633d46f180f11c0d16fe1fe8605269a4bdc2cdc5851f5113fe62c86050ef2123c27f859b003a00542c2857329fa16fa158c0270562017c62c8d608b7f13a438792ac85630ac4013809d18b2152a158c0270c22081402f8c59028e0ac42df971d2d1916fe62c84e512161654471459b89fe1de400a801d091e18145c183fd270a193439785af09d21c542c286b507aa134427a83ae89ff1de400f8015003a18145c183fd0c421c5438792c909d3123c347845b075e10d422083d48563087c96b8811121620c404f41478c0a2e0c5a583fd00ce5b4c11a8c570c021eb404185af112e4e14248877525ee0d542c28033828a02b4605402780be009c69480271d5a009c04e8ea9028e009c308820500be1814158803309ba552c417882d10621e1c8a8877f00d6506c07d84e919ea2df410d81cf270a0914047837117aa40048eb931289d318145c18e091bc610fe1fd859a8067009c0a382b100be10fc75880330a4613a4aa9882f106a20b44188787107e45443bf806b19ea2df407d821b039e4e14122808f0e4e0d5c1b88edd0cce5dca274c6051c12385c1fd8c310dbe20bcb758de28067009c0a382b1087e3ac4302901107f640dc2948032887f48e4b8e821b1c12185467a42b1846a225c9c281110e4e0ac4288848909fd0ac604182b127ba3a2a158cc571d6208d444b811101061e2c3c387b7105e30c4158860107f64052158cf870a5603dc93a4147804e051c3e0843e828f009c1589563028e385c333866f11ce37ba158c147046a020c44b813b083e0ac43c5878722da20bc6188f8f0a5613a221fc43f2ac6384221fc083165a3e1a0a3c3df1d61009e02f8147004e588a1efcc57043d009e0a383df004e47ac333820b20f9009e21f83df239a051c013964709ba181403382350106225c9c281110e4e23849898487245213fe200956908310f7e21f8147004e0f7c28b862e87bf10fc0a380270ba613fc03384010c0a16fc62b808326263f44243851f28e247c41ef45d3804e051c21f84dd043e08d462b8083112e4e147e88355175a156c2ed443f828e009c02f8605087e101401a86170b7a07648f5916926c64b1c333877b0efe03ac088821322a220c467a946d043614340a9864d0b62174c7eb46178c2e18bc31e971d244918f6297911e8c5f51b441688312bde084c8a8877f19ea2df410d81cf247209147e883712139185e036821e887f051c013805f087d13fe72b971d1c7510fe21f86170c5e591c3028067046a020c44b9385027613fc9898fb1218618f49d381588c5f395485d8067046a0fec44b938506aa097230bd2d70aca082c40891f51062027c83a8e21046a020c44b8fd702762d9a21fc43f0b7e0fecb8e8e572226180611a87ad112e13fc9c245bf9c76315c85e443f8706087c11a8c57112e4e1488983e78a02302a12ac2c52951051e1f3814700be095421f86a10c0a2e0c30882052a9620bc1058787283634946b983fb0b7d10fe21f86010a4651b44178787283634943c183fb1a5d18061058d7a887f10142b295710cce34fa12ac14704aa10fa2dfc0cd0c4910fe02f8d1487cf051c12a802700be087cb18971d1055051e1f382550c2208143028b83087e051c350954b006a20bc10587872836386c1fd9163019a379221fc3e703b216f412a802700be181431685bf080a47ac9b192c716fa4f6433380eb01f604443bd843f22a2143467a821b0c9a16c404785d3989e0624a1482448b7f0f9c12a80270b7e148c3028b8303b21844102805f0ba60fec300941b22c603346e3460187f618145c18611040a1e2c3c3916d105e30c4a0091630dfe03346468dec8ba716f41ea8d031c8a199c3678ab92d7a2dba2e0c1d929ce4f722dfc3e704aa4b5c1058811106230c471543e784aa009c1f3820b2e3a087c75d43e787ce09542df9451105a20c410591510efe389467a8b7d0436073c122837109c916fe1f382550c220814302821f17065b5c6ff8fb5006a0fec0908e710b3703348b143e78a46009c12a862d07ce05342cd971d043e10fc348459b829a18b46ed843f880a00d4a3e946d105e20b4418820b0f0e45443bf941b00e201cc5be809b067e074404843e784aa017c0474255804e0954013805f07ce10fc0338605046a) (ReplayFast.packedGroup 6 0x52e41d80e28217009c0198ed110b2042c2ad93350909042e4f180270c4613e400891970147090c5274033814604340858027006608cc1b586bd270a223c1334033814639fc0139335054e161c08580890066052c0d58b63239e091410d86db07bf0f5451e414b8146009c16e814b1cfe0a9c2c3810b011200cc3028b8313c64cd4133837317ca4d143b4876c84cf028c73f802700664cd45278f591b9e4e9c20295ab0835052e0518e7f004e4cd415385870216022401983df239e484c133814b031214341ea862f14ba0bac53443df8216028c0198e7f07be08cc1b59385111e16921efc0a302160a9c73f80270b0e022401986051706278c99a82dd0dbe0dcc5f293450eda06940d69189047a4e149ff950507bd1db699a876d0ee7187c06991d50e461dc600f81b08edb293476e8f59152a199c521965d1526192454e46df9cfe16965278ed51b9e3b4c2d28e7687bf02bc27f42a78146043415380a3004e188c8cb916307ca1f4408580330c0a4cd436f86b31cfe2d8c8e7829903d60204122913d0f7a1b94350817707bd1b7e15380a3004e188c8cb810b011218145c189e3266a503c00881eb1cfe474c36f836b0ed34624380c45f09fd1b7e5278edd07aa1b92153c0a3004e188c8cb810b011205340199335021a39fc3b486df066208cc1b59385149e1c0476e82a70cce3d62153ca9314aa2a2c53682a706b91da673f810d16c61acc8e7829903d60204122821b0db51b965398a690ebe29d236fc0270c461b7c00846e38d1e117427f46df847e4ffc9c242dbadb2463c5c687491661020616d80808c032a143a28a8887bf0f7c16d913d284a5b6453642db85b61744acc42db95261734546414194be0bac535410b814600cc4f18027266a530c30288f902160c1416e81410b0e0b6c300802b008a07b422386df263e06c49028b632bc2473c9a38245082e06dc3bb83e10132496435046df8c0a2e0c011801f036e0f8430f92ad261d1806019808e85b7009c0a080a300660c1499a82db16c657849148600882f226c46e88db117622fc46485d102aa2a3a16dc2dd021623e491484470a8229ecb6a8ecd08763b4a0a0c0330146009c20b814105b6009c8b183e50fa2188c302927b002247843599213048a023c9a387bd0d43192c1d3850a8b7f2724518847b146905060138623060a278c99a920502820a6414b80110b7e07b41ea4417804e188c99a82db021623e40088b630d66484c91484168cfb2374469847511350c1601385d305b707b404740a38c0a2e0c4f180272986028c3c1849b05b604bc09485870c3e07fc1c2825716c6473c39784ad0c961bf42858edd01ba0e9cae2830483ff04bc24d8b8301c656dc447817f2e9d04a63028b830c460e9435e81ff0252331216dc027021e278c27c8033266a156c42c82db23ea083c70d963d1f2513e630a861707090b6e8fa90931c5a3e949d391a281bf5cc427c8afd05e22c52051c069006618145c189e3004e4cd4a6180a301120b6c5b186bd0d42003c0118093231206d498f855b0b0e0dcc41d82450012086c06f80eb02fe19f436897850cce1b6e69c806b177e5d943c246d1a3ea3bb2317d4811b9d037e01380a305b61af44f1860517061a840499189001e008c98f8373048a086c03494c3036a161c41d800904ae57845b18033266a14fc0c4811101be18bc37e86490d9a2a545cd866723b11b3689e95c514850c1653b830514d112b6b6d8b43174a12b43a88b408d7b0a0c2e982990356188a350cb6300d218145c19335298607fc2c395e10eee20ec02686bd02da05fcb3a86850d411af6026860517064cd429d80e30d0a05dc350d2c328b907fe30a816d03fd18f60f593450d6d0b6e01389e3070a0b6c31e802713c6028c1d28069298618145c18587107600242ad838505b603ac044933502fe1a82185c30b16120bf459a46a18d4219f635e867d23ea42ea350c3d50d410c2e185830515ed1a8657f830b16bd18f676a840101d63b7428e917e874b0e143028b830c461f440088129046604b41d24129a312215409443858c0a2e0c00780230126025c0d881b9298a07ac8c4960707090b6e051802700d200cc3028b8313c64cd4a6186150ab6161c41d80090a76532407380e3111e0b6c08897910c9e401c10d837302ee18bc34d863d0d421af628e851123ea430a350c67d041e41d233ec5291e2d18f6543830b14a118be76a8edd080214746e793e12879028e01986051706278c01394c3021e028c5b186170b0e578441d8267011e14ec1438045268e1a1454c854128b9185e3118615053207ac66246158cfa188a051c10f006618145c189e3004e530c047802b03da531c0d885d30022008c2c3883b01c65dec2df82c302922a6405145d38466174a300c10f10b2105e223854114f62a1423d89d48147028c20b45d3a70a0d2412245bf8c0a2e0c1f3823311290f9e161817ba68a0eba019c027266a01fc0418235112e4e141aa817b0066009c11a9385112e01fc99a83e682f7009c11a9385111e225c1aa85a3010618145c189e302764d640f5824502f615149ff85d310b2043c2df97510bb721f435e45d3846a225c9c2835502764ffc0418edd0b7f21640878a94881f0cb419582b7235101ce01a840f16fa1e4403945098df60b7a1bec37d2a9504d609a87330a1113fe1ea83ae882f)) (q (ReplayFast.packedGroup 6 0xcbc06e810882bf05ec013803300de057c2c386d70056011491683df048a581c0d380a704cd069e02283df00560114916861f07ca4bc422381df034e02bc43241df8dbe0c9c1978277021202c416c94c482f70224037415f80de02242a08033004e01bc30f8261064e07c417386050c2246dc325815f09fa01848ba82c882bf01140c983a7268e45e490f82f702be1b845af41798c0a2e0c3118717180504d624b8b48815721e48c0801081531d5c324406f80de00cc01394c30c0a4cd44f18b830156009c03789e3015218145c193350066530c09a862314c61c5c388868f08b6152445183d502f504d603780a90066187c2a489e3004e04d49c2965d03561dca09ac3710c0a2e0c119817f030a0cbc2e482612c0d02a6019806f0c0a2e0c4f18027266a530c05480ab8fce458ca62858708b606dc00a84fe8153009c019806f13c602ac27c860517064cd4a6180a90c46298c38b8711268a1a3c22d84fe8153009c019806f13c602ac3028b8301520db44f18241011e224444b40a9804e278c05584f907c20f943028b83054e0b3c0d681a5231202a4057850481570f843028b83298602ac3118a630e2e1c44347845b26e2141409a90ea815718145c194c30b0e187c055861d2aae0b6412b40ab86e20f845c180ab06e21ccc39782e50d1e0cac22d816d0a0902ae1f083e52e9e140c325816d01320eac0bc406f815600cc03786050fce218c66841798eee0cba055c53f0155048609081df1df9048629a8c230a3a3f3a055c027298618145c189e300de458c2c38209006602ac09083e70c0a009c8b1940101d605e4a618b8313c6161c104825105b505e69ff91b723de174a090c02700de458c2ad93350da202ac0bc81210dc50b3e3028b8313c6009c27c863d054d05e601389e30c0a2e0c037916300661f9ca6280ab12924d34a618587041205e408441df8a263bea0bcc42d08622dda055c02700de458c2c386d480df009c019860501561c4430f806f063e218c382801080df14fc90f806e82430484549876114d904863b18570819f42bc28990b080df009c01980ab065a4ffc27c83530c0a18bc0858331236e1c5c30f869f07f60f8403780cf01ca0f9c5428a8314fe172c89e40cf829a0b9c075832302f21b441ae913d0b962cc45828a7915bd01be013803301560cb49ff83530e2e1814a61862f021625348db861f0d3e0fec1f081930c22077c19180e50dc647b410f806f16622c745528adf019e0b3a037c6670bca04845538ae100de3752090cdd51dfa39f40908efa8dc72a14541875f14d5077e12282e7281e077c27f45e58ebe172c597435d94422e145998b0705560d720efc5e503be2d745ad8b2503962d5a34fc87924060042196c6050156193cbc88b830066187c388871707f6009ca618a630466278c9a286e30539094691083e70a522d1a055c3fb07c20f9401380330c0a2e0c311832d04a209840d381af0eda0c4481f934500521a7c5c1903f268a218c34284ff0156118a34fc60517065e4437e869f05391db601380330c460cb40d781a703560984128860517060fec1f2876d04891bde36883e7aeaa3a2217bcb2516be2bfcb2a82f6870b2e445c7874316610cb601380330c4618145c183e513c60f9c3c084f90c7a46241c2809502125314196832f0dee1c123c0c02707ce07ac0198623034a06b44f1860517060fec1f287730c9e1db61ea876c8ee70dc4193834f0dee068a3b6c2332c0e4d1405783ae83470dc40d143e787f60f5401380330dbe174c4f186230b0e18145c183fb29861db4153854106da0f9c90f831302961e84538431382120c4cadb476d8c46156c1b88c6501d605fc90f91750b4a1b422edc5db1e091da65268a951db91d0622396568e7f2374467847b11351c0602283df00d24aec10440b188ba02c236fc00f20491b6e39f8b90841301a410446bdab8a3b721f3cd0307cd19ee04c80288c931d743b18b3e8c5f042c7924617911e546c16e45a5af0a16945c9875f166911ae586846b160916963ac87570ea22cca270c7410eae2cda242c49925590ffe09c880887bf1b2c5fe43a589c22c0433d8b1886a30bc458942fd85fa0bac57741ff99fe2c3c1748b20825357a4768410d82161ccc350410b86aa0d4432740a38d6246b2019c0a3004e042c04480330c0a2e0c4f1933529862d8c0ff810d00d204a42c381ab239e20ec0bf824500123bfc782918b0c920c2e1ea963e82531f4409441ff80663b4493f80a316c6009c0858089266a07fc0d583df1dfd07fe5b18ed10c46185c14c8e7f03d60204107906c8147042c0198ed10c0a2e0c4f180272986028c119836b270a0d544478a4f021a0e141d285872b6d028e013810b006618145c189e3266a530c242855b0b0e028c0868069070a20ec9a6800903fe03ac768817d02fe0c2c8fa90af2162144c85c40a3804e156c76889e3266a0ffc2d2885501461dca2d2cc63149a0b741c280e287ff3b440ba8a4f10aa1a6c1ff820f2b5e4b72242c027021602240198ed10c0a2e0c4f193350c461f44094940f002221540869189149e08f49c2870127fd042e0878485021513e61198305112a225a242c8590066009c99a84850ab647d47704485804e12140f68b6301023bfa242c027090a188c2c381ab239e0a9a242c29923c207ac153c245046a023a133c06109f9) (q (ReplayFast.packedGroup 6 0x748d98589079e057c14984671405057e009836327fe057a0d9c01301760d8c308809d008200748d980270b12020c05e83cf18b214fc90f8b5d16b217145ad415f847e194205dc09d0026009c2c48083079e0792020c20519a90076a008623004e0f9400e801302be1ccc36381b30e5e531402080bb0aea0fec0158605048219342ab8b0303621efc1e593468367500431181b30026007405d815f0e661b1c1fe86dd013a020c11a96d30a9246ec142935b0276042477c87a1152906ce0138013003a02ec0d9815f0e5e1b1c1fe83e107a64c3436e809d017a023c1b8817d0a7639fc51e41b38c0a08f40f193110c4502ee3118013004e16241e581b300fe02ea0f2c245045e077e8ba81c9849202f20d9c6230366004c04196d306c60a9a0d9c01307a6188c05dc6050366004c1b180ba8367188c8ba8027261a004c04e80bd048a08bc1244183ab364dba0bdc29106920d142cf4041805607c40d28041223105e61b196d3011d05de59d8a6d05f62c4a0afc605156100ce2308864803b004c013809d0c0a4cd4a00862307fa156c2ba8587156246dc0af802b03da02242a2810d003a00cc120864d0aae16dc58181b1052e0f2c0c193468067169486e90e7215a560c876401d90f22f94019801c82bf009c00986050c462ac401287390d0a50041fe9335079e14fc8ba917d243e11845a28b5d08da2d3200ec3270039051e06f8b71035650dc12281c9049102f610f90a8806721e45f280de803b3b4484d8ed52b064242009c0270c22004c00e97670b525e2c3758605129a2e0c2be94c300660c1c0d985f1260e1a9c9a894970d1d00ce30285a9129a4ffcbc5401d802652dc0134013806607f400980bd0ef200cc01381472a321c6c5a591970e1e1c5400e8067091e01141ef94c30d1e116c9b084cf098614140af920515460a644a48a4f1db9057e0448032828f004c1fe9400826b05f48cf4121aa1e134205ec033008a0f7c013802b00262d2c1fe94c30c0a316403f81ed13ca0224a0080bd060a050c94893ff0a8e5d0400f8953120a4c7c015801f03620aec08392a1082e03c47384033802600cc3bc801507be00741fe80272986458ca0089e30b0e1c3c27440bd87fa181462c9163170640fc2c3837503d602f2019c0330026051c04740338066004c037c3fd22c500ce0378032817b530c14082b71f522f0c0068770806700cc013858900260ff4302836b06e650044f193450e1e4ffc1ea94c52f220ebc22e829c806700cc01385870b12004c5a594c3017a0a4c14a828b1f522f0c00a83d5075e118c34282e3004e16241ea83fd0f5a161c14186d70ba650040d581210996293c76889051eb2199c4b1412187aa2524482892705d624da05ec0270b12004c5a5803300de0f548ba83fd29861814a0089e30c2e1c3c94893ff298a00541d7845d2312258c4938967126e23d447585d11eed01be3028b8280673164009c027006601bc978802b008a0f7c009817b024202f40f68605002233148f08311088e1dbc2429361249502f601385490056330c02283df298604d439980bd02be1a3c22d94f082bf098c38b8327069a0cf209ac0270a9204d40f8802b1986079402283df25e2530c14e86230e2e1c44347849704a104d60138247004e00ac66187d103bd048603781350ba601bc090813583da009a090c027006601bc00981e5008a0f7c0158cc3048e0a7409080a711250486013806f25e2004c019802b1986111c0f2804507be091c14e812102f615144328013004e00cc037802b1986530c22e81788243009c00980aa817b181438882d70909019613187170d75004e037804507be009c01592f10066530c2c380650e0205ec00991750a9207b43029609026a27cc00f81b10f4202f418e87408027009c03781ed0025043609085da8163025471e8fb302263d5a04ac55f1bea04546f44013804e00cc032806f0056487c2c3809517ca05ec2a294c30e024bc402981930fce50044318321088e1e8451f8a830d2e2a24542874500250256013806f03da0252050c71105ae0c9a04ac03300ca05ec03791750ba6009ca61858700561c040509609008a0f7c30294010e224ffca629791053a11741d78095008a01fc0a1806101610286022802b050653d4130801f059202849a68711094210c444940bd8c0a582409a89f3003e06c4223862712920c8c1f39656814306c4193801f05ca1bec9a64065804e01bc022802b00660f941f0861f245a02840af85490b0e530c3029175017a061c03281ab02fe0cba032c04507be00ac0bf818502ee0cbc19580650d421ddc8d2810d09ea02542ef40bd83e209841b780bd0591057e302806f0142009c044815f041240fc0158045245a0f841ef92f1048219349c285b10e5e0a74a62825188be02543464209804e00ac022922d07c2077e02283df004e07b412284f92c0e117cac6830682bf009c019806f0142022430f858725e2530c130836d065e0c9c223827702125d3ca4d91a4814314fc013803300de077c0af921f00fe05ec2c386d70056011491683e107ca0f7c97894c3088e08241a380a10186008c053831301c61e8453e4209804e01bc97881df088e057c0f685870dae1814015804500ca0904add864c83bf057c1b68032834f2e3436d8b8e82bf14fc013803300de011430f83e502f6057c0d586b7064e) (ReplayFast.packedGroup 6 0x39c1f38080849319747914177a0e644448858e5302ee42e20bac55b227a05d4ab68eec848f36cc6cb8dbb2d4e360a0bad12b224a560c8694129815e09240948243279d04a6057824906ca0dc4ace801323ba156c8ea86ef048e061c0ba817d01ca04a452d82578c021d743a58a9a848f567429f837102ea05f40728135048e39fc5414251848a50645634249815e004c8ee823f03fd091e2948c5b2ae206ba11fd1b3185a474a11ed4c9047a0c6407380e5002e04b41ef829c847b503c19283df295507fe90f853f05b506be294851d217502fe54980bf14d904d6333865f043e4332057d4b7015d02f62c48622815f02bc05e83fd18c604d20bbc63f1b51051e0ff8176815f02f41fe80af0026022431189ff0c4e16242c381af079e08f476e86d5047e051c89e423f8c12162416f93a1052a0d0211ec0ab095906be05e83fd0c4e188c2c4801313fe318c04480af015612b476e83d5035e09140f8913c835f559c0d483ad16f6037c9d981012741069611f81f0817b004c0d281af0c4616242c394d317ca090c04483cf2c7e02f400d827e835f02243118589035e0f54bbf41af8c46162400980af034a1b74a82837306d64d141ea83b1075e536c3d49215035e0dac31185870aea05d40c3817d029639fc16e87688477142416e806907e107ae39d8735050619d436b41adaa824aa20d5c6bd0da1069631185870b1202bc00981a5240606a40d584ad25d6037cba6853f0b4906ae311855b1dba1a6c36841a58112188c2c385750b12004c122951d2832069414186d7095a0c2c89e41a58026188c2ba8245283254742c385890ab602bc0f584ad1dba1b3407586d0815f02bc00981a507fa53ec0828b9d13fe55041b886230b120f2c00994d3065e12b40d5963f21e2449c88596ff1cd1069605786230026534c2c385890ab60dc404483cf035a1cec11d9203035612b40d2832e84771cec1b8823b095a58fc89e423b86e209140f5d5b30dad02be3118589015e5dfc1ef804507a902be3118587015e53ec0828b9d264a10bc08294fb07de2e7431185890026022463283d5035e545cb8940af83d618243118587264a0fbc2ba858900260dc40d680af034609140d78261283208ec9a283b5086626820f5c62707ca188c2c385750b12004c1b88089035a1cec05782450daa0f54a0c84ad2c7e3c720d6c3710c46156c14186d7035a0914a868773064e12b416a86f6835b0a0c14983710696264c19584ad034b03fc37b40af834a07ac89f9189035a02bcbc9423984722caa119cc6126b908be9d0861684130fac26f41f384260e82065c9e5019507c62de826c836710240d941e5908230a2032c58700c902ae8ba80aa83bf1d6427040a38d8e028a0e5c6cb06710076b87801c8393125c9b041c3805e4ed20d9c37924f100661dc8018831b311ca6a40bb8ace158204ec523139d009e1dd8316802702ec00e809d0026009c2de96e11dbd05ee983893f03e60042013c027003a004c64781ef079a4c1c5b54131843e42b2037ced509623b42020c0fb29590076013933500de184404e801300820074013813100ce18140418235207e45bc327824327fe004430285750b0e187c0db413180de184404e8013008200740138605207e04c401581ed011209048b7864d0aae06c2098c1310c2202740098041003a01bc1b28027079e02f40bd8243156905ee30285750b0e187c0db896712c6477c2e288f506c6257a0bcc683238504c60378611013a004c020801d004e181409881ed011205e4008903f22dd05e601381ed005601bc308809d0026010400e817b27fe45bc0d8855704821942098c02700de184404e80130082007430283cf017a04c41f4903f047a56fa098c06f0c2202740098041003a05ec9ff813106c608f432841318026184404e8041003a01bc01380d3017a0f3c1b2808f04920dc41b9818d263d01be03780bba66a009a037c0bb00de04c2099c6770d061c82098c0bb013a004c013813100fe07b4a9080110aae21e456380bc826304cc3028b83004e184404e8013008204c404182352da60a9c0e185b903d611da098c013013a3be4009802701760f3c04e80bd07d21844020801d2366216c40186770d12113409986051706078c20591890fa204c4047817f0dca53248f695c3292504c60f5808f026214148cd817919621d8c3ae8b2882f32d6c2f28b5c82bf437487688b921cd04ce013815f0266004c98680632511057e05d806f0c2202740098041003a04cc8d980bb004e18140f683cf02be020c11a8545021a2b643278b5b16ba2d5c59291b703960bac58b415f802604cc01381ed079e02ec308809d008200748d980bd0a7e487c5ad8b5d0b962d5a099c0bb0c2202740098041003a009c302933522c609140088cc524f60f94119823510f24ffc0af864b054e00ac09940bb8c2202740098041003a009c30285750b12161c30f80bb036e019c0bc91b306c607b41e78967017a321c4b14179804e184404e801300820074302861f0aea161c05d81b700ce1624122822f0796077a0afc013013a0914044822f079e072205dc09d0026009c2c480bb03da091411783cb03da01fc2c481de8177004c05d8179054e02ee01380130c220274020801d017606ac0d981e50a7e1c3c26584bb02be0a5429d837b1d9d079601380bb002607ac308809d0082)))) (q (q (ReplayFast.packedGroup 6 0x69411e872907fa147411f41ff883a09d441780eb101e07fa11fc01313fe5a4211ec0131dd6100428e801303e307c420e8275105e03ac407961303ff312ca89975a83e310740f1c82f101e1fcc38d8fad041e3e820d7c5472ccd06960d281ab8cbe02860098eea812b147405f80130a8a06ac394865f1722051c39d92eb27a21cd48ee951d05260a441988355163a16943428683171e2b7c552824b03d60bbc04a8897004211a42dd835b023204545c08b8924121b0c0e0879c812b16f428e865f0e522e441aa8aa50dea52dc050821f0129028633a828301ca043c13480a0835702fc0098e9f2dae3c320d4d15d29810696333821e82eb012c32f851d081a1ca441a882d295e21b441285990c820ed41ed82a8817f020c05f414797224f4459840bf817e1a2c0ba8ae9028d068e0098f02828f278c03980bf02ea0224009814682eb05d42de821f017f004c05f81a113c601ccb4641758112004c4f18073017e05d41fe81a3034204d40d28ed5042635a481a8e111d6218fc7fb41a58026313439483d516e505d6044817483475cf439a91dd2de505d60ba81351b1e38f486291eb2021068638d94fb020a0dc4632973d260e12b20bac13502ea068439481a30426361471691eb2129068e200851d2002106c13a8835061a0c0c38541a19b2a390c80991eb219905d61fe871b29f6312c1b8973d0b221aa4256416d8a52175a05fc08902da1a2c05f416d82da278c03981a482db02fc2de821f13c601ccb46801313c601cc0d793e702da10744169151035209d4075820b125606bc82b90510e5214fc5c8416d8026278c039865f019f18cc80940bf93c601cc009816d017e0d5c0678013026a068c0ba823d084220bc41a8787101e20fc03583890ab6188c37f8767034203ec8158729205d068676a8729201105d60d193e703e209d205fc9e302da01cc00980bf019f3b44b2980cf03c6083c6bb40cfa15e033c85880418e0e12240204147a05235940d58eb0817f05d44f180730346004c09a816d017e1cec975873523ba0a44141918d0cea1a0c0d085a50b6a09940bf8ac7028e3d6205fc17513c601cc0d18013026a05b4069817f017e07c40ff823d8f8a087a0ffceb11ac231340f98fed0c7e381a0f8c1a327ce10744178831108a1dfc0f8821303fe36145be8e2c83ff09bc10981d91b0907c680090111196403a0bac01303d6278c03981a3026a547c0ba41e38b4240a40d5ce0d0c7e3fca0d2c54d201905b60b681a506e2004c8ee81fe83533fbc8098e0925ce358a0d2c37102da004c11f41a398a206bc28e85291caa40ac042911282db004c0b6817787f60dc431189ff0c4e161425686090dae21e414181a282db01cc0b641758a7e0e120b6c01306e2188c0d0873522ea12b2098d2a92f1e1bb496741298d4e05ec34f410197222a942738b8081a75b6416d80d30ec21d3c5d140d385b65b6459e8747167102be07f80e480e702bc0098073191e034c8f0857d0e3607bc2c0817481a701cc2be81ef015e004c069802f07f64aa42258fab02f65c5cb2640d3815e01cc0f78c8f002647841228bb9053202bc039857d191e478408081ef198a299c2c087d10b7a1c44afc95ad01a604c40bd85f116d6169c1d3868d0d1d034e00d80d2820301cc2be8013015e47740bd81fe81a716f42ec824d0b8d01ce05780730e3605e409480d3048e0ff431286070e2a1a7c0bc871b0026022489e8175227e0692069c0af01a601cc0bc81290e36004c0808365011244f41ea824306e658fc8c8931e820302bc03981010e3605e40948edd00264774044823f02ee44f40d581a9149e132c0b683d51dba0e9432e81b9841e423a0d5c08902f2004c12283d503e105e638d85892552110404495d5253a057e14482e107bd04a605780730e3604a412380af02520d9403987150e361c3c00991dd011205e4121827f07aa3b442ba801302be33240c3817d0cb6095c7d4853b01e23d920bcc365002604d41ea815f96de2dcc0c3874716b504a6057807307fa004c8ee8089047e04a4312860702be05e489f827f034b0f5442d417984a209fa0afc0890026057a0bac245177255ba094c013047e022438d91dd020205d47688179048a06a452784cb2db204a20bcc013047e0f540d2827e82bf04d40af41018e361c3c8cb88550202125414a853a82eb004c0448135047e47740afc3d5164e2dbc3a48b72825311ac17e835080e7004c05791dd0252162495481ad2f1e1bb430392cf06e202240ff815f20e644448858e53220a36a41288221039e01ca0afc013015e477409492a9035a14fc2c4978f0dda181c9678371011207fc53184370fa21bfc00d8175039e078c89f81790356057c629865d06fa449a0afd2cf00361ac437f815f177a06e46d094d11c9d06e611e921f07ce2a0a0afc325281e03ac0af9383076906ae5318371005e0c6c18c940f0372008c0d580e3031249ac17241ab83c60d3416182e5076a5324672918882f344ac1be912482eb004c1288f1c825305d409480af035605e4123c37304860044359956e82f3004c044823f02ee44f412481ab048e00440bc8250848f073c35e8267274e52ea0d5c55b035505d60948371011202bc009823f02ee44f40ba824904c6073c13394bb105a20c4123877f16fa3782133ce6f29a23712131c7d10e2200446628319177a) (ReplayFast.packedGroup 6 0x162415a932281b7004c06d872902ee196c0aa417781b61ca400980bf23ba1bfc04a80e1004e43e428981771f8e020c0398af082ef267407b884320d9036e01381a2817f004c06d8729017e04ce28c8146817f02fc06d809501c2009c1fd865b19d604ca05fc0db0e52004c05f8155a43e051a05fc0db0e52009c04a80130cb643e428983fb13fe188c05f8b970b0a1d445f28b9482670d841fd8119a94e2f1206dc027012a004c311858920e1006600c96f11791010620a8bc8804f14743088205012a004c013804101b64cac2bd81150a8e04645c887290036188c0aa808f03c6575415a8c4c8233025402080db0a8e004c08a802702f2197c08c80d3048605dc62641198af605ec62640db80821474009817d01b61ca42a3814681b705f40208027012a004c08c91dd0a8e147406d8133171a034c1218abf02ee501c58281990d9e3ac20bbc589255253fc00841338e2a1b5206dc51d0dfe184410280db01a6090c0988abf280e2c140cc9009205e0c2445c40db8266263437f86c510f21a9c8e983650d1e2c141638b310de2287c58e82e91f5a036c84f411980260254020817d0a3a151c0a381770e4e069c160811882fb004c32f86671e35046e2c286208083009c28e809507f6004c02087290cbe046c995857b022a2e440bc853f0e2a132c2618a9707024aa45e48393232e09ac7178b2305e62c420bcc09502df15ec311411b80821ca428e811a828f2e449e891dd02dd046e32f8013028e046c8ee8185145214fc38a84c30daa2dfc23d8ba28237004c32f8147012a0fec0bc817d13fe046a0bed5412e8205fc5ce4179802614fc0a3411b830e12b2020c11b0b7a01020bbc38502df07ac2d2411b812a009c30882050026046c0b78179189905be0098095004e046c0aac1311899046e311858918990456b9e91dd238902fe0ef8a591669010600d8095004e004c020853f017e15ec31184c3022902fe00990a3041e421a020c09507f6004c4ff80270c22081402080bf259615ec08d80d302fa090c9f18a672781046e00d8611040a1b149e0811597923bda05fc0130c2208148518083042601cc758404180360104965857b0c12188c96781311792152a020c51d2146010488e40278a3a004c01380bf022a1ca42a38146822b02fc013809507f6004c4ff851d022a151c08d4115803602fc013809507f6004c4ff851d0a8a263c08a92cb0bf2116487283b916b5045628e811506da09041218adf157e04640d3831f062a2c149d68b1d033208047fe411997ca474c2c28622822b14745c88b31070a0b6c3a18717035a46cc43c86d7157e2c141638199143e3e3481780db82b622e205fc51d01b6004c0d0809507f627fc29f857b017e188a06dc095002606841fd89ff0a3a05dc29f80bf86e2036c16d4027812a004c32f8667004e5ac478d402782de151432f809507f6004c4ff851d004e0d5c3ac874d05b62e5c74f893f11420b14512824502aa02fc03d8aa8804f05bc2a2809507f6004c4ff80270cce197c28e8e9f1e364b2c2bd862309a60454190952f04ad045638b82db14d602fc36286d906360b140cd807b0489009e0b785450cbe0254009811907f627fc00d8115004e15ec31183212a5e1e8412b40278cce197c308820507f63cbc36e8d0d1eea43bc12b83d9064236fc0138626822b197c1fd89ff0a3a0b6c0ef8b350e2e1b5449f93070af60a1c1418a6315ee2cbc0a2819f153e045479e416f8cbe004c0a681a10233004c74f809507f6004c4ff81190eb21d3429f83710a3a0b6c06d8b968233147429f8371012a0fec00989ff05b6077c59a80db810602fe49f8bb904a9025604a8efd01b6025405f811902de06bc76a80f5012a05bc00982d31e2905be04a80bf1d31046606d8095017e004c08c816f1daa06940f8c0f505a50696107908282df004c04a80db1dca312c2ad8f150cbe100cab8411b8e36318c1fe84d1034e2f841c241199fba3ecc73884030cbe14bc0ff811b04e9036e04a8efd012a046400980db2d0a0b4a08cc0bf012a004c7ee8fc51f9e3ecc201865f2a29036e8649747222d025611f80bf012a07c411e81a50492004c78183fd00261ca41238ed106b2148403b80f50232151c4ff8b3715122aa406d816f023f2c7c1788b0a82333b441fe805b0e520d64290811f0232151c088801313fe01fc0368ed1166e083c8f48a25048609045628ae5112e06f41578cd72309092612380131da23c0c394835907fa14842a3801313fe3b4459b8af51552045441441a5802602540f8823f047a02fc1238ed11e061ca41ac821f0cb63b441fe801313fe069408e965e848f004c29081a30e52151c1fe89ff0e36318c625814709a22e5c35a875103be50ec5ca4147828e2e441ab91dd2a3a1694bcb8244847f08f40f88095034608fcaa29068847f3becb539548847b025477041f1817e025474a41e398c2338a0d5d73d0e6a1bd41f841a59556186c59e4095817e02540d281ab047a100428e801303e2016c0f182d3083a07fc07a8ecf02eb012c39484010a3a05d20f8c40103e108f60d580950a3a02fc0098eeb0e520ff411f41e38e52100428e8021009610740bac82d02ea52bc412821b0b32225c27783b48357025405f81ab0cbe100428e801303c608f4200851d00263b6c07a917e847b591462541e383c610620d2c095017e)) (q (ReplayFast.packedGroup 6 0x16612c805884df17fc5cc42598806096202cc2c500b103feaa993bb04d1016600d841301fe0f4c0cc930d00b1074699280cc81ff006c0e880ff283601ac07d8e7b1d9e3af40f3821d84163aa20e8c5bd0036393466e8cdf0592554c0c9821d20c501666e98ea907463bca000c0590106000406ace9f27ba1e1c41789e92855000605080590106000406a823503a20626295818883a308d444b888903a209bc20f8787105e0a9c74d426f82763a620e8c4130026128ca7581a1ad8a01aa06ac05901060742000c2350106074444b841300260684a75826f0a46104c00984a31ed608d40d0878b0f6e1e243bf8785229e225c088812301aa0004a47426f8826004c11a81a10f161edc3c4877f04dd048e0918e7084df04ec7ed852b01ee048a0e8c021115e08d40c4d3dd01ee04963c4878b0efe1edc091c0b7250e4c140b240918802144427540598142326c1378189188201640a6812303a23c6c01a84052bb2198c5bc8091105a533c89b82110a2212248a881d303b602d41cf8071024a54020e8c1930946278c2de81d10497112c1f184ab0b0607bc1dc85f5237a276493d8597075e1ae493e41f7842e4e7a0e8c01b19c2092c832412380b2048c0e84059806a10144f181f71e3e4aa42c49553105e20b4418878722a21dfca0d806b00e201640758111039e4eb4b548cc50d72063c622814b1d0d07de0e881f71d69074601a84050a46554ca3e882d106202d405c91510efe22640388059067e074464b804283a3082c0e882290fae32dc3cf402788263b740138ed48313104c4f1801303120aa41648179059e00d4aa988310efe45a475942cf8826004cb178eb08593006c80e42a98312104c009801b1936278c09182a920390aee0e794d0855305e410a8eb082f30aec0bc4123806a10140a695d918ea198c5bc8091105a53441088511091245440e981db073e01c4091833f04521f5c63f879e8313326c4f182a903110b0e6848d07049642120c4c413002600d420284a30826148caa9947d105e20b4059878722a2506c035807101d603ec0888ed906e2062474282b70a7d0aa664d814d058647fc15482c580364f1a161c035080a57643318b79012220b4a6882110a2212248a881d303b60e7c0388125024608a43eb8c090f3d024601a84052bb2198c5bc882f105a44dca6882110f0e45440e9941b00e20cfc04d809082f30ee4bbf817885770ee455e85a92efe117c22d93570c96253439791390afe17ca15bc12f0936555c91f82d1012e162c057c49b015e2ffcaab426fab6209ba0bcc3b902f10aa61dc85a90b0607bc2f942a78cc64bf2146c41304ff004c74e426f9bbe104c0098ddc80ab586c02a426d84360912135d3f9275e5642134c03504425122131c2631f71099eb749415012e1b7c66282d91431092e10e9552841b16a428a865081ff1e1c41796e48143028407f968c814303fc050882b1ac5028607f80a1041a100c9ec824b2d5e0dc434896e5105a20c48a8877f2c3e33d2125ce0904965b92132c3a320a5092e416915125ce3fba106c0ff0826083463e40a181fe092c12480a08497092c0418f928497082c0418f7e8143104c050820d8026033a050c0a127ba1e2c3db80f70a56006c1328235041a510c855420d8036092c805820d2095092e11a80a127ba1e2c3db80f70495099680990d1041a415a050c4130142020c7bf82151f6d098ea5e8e42849b1e143c39151105e093212bc0fb0d59090e07d92ee81ff03fc1218256849b4fe4126905284af12cc0358787105e554c6e8424381fe090a128c1ef16d62d8c64742438486100c25992ee848734bc12184b300364f743c587b71dd608d476f824b8a56510a0c0ce1b0422390207fc0ff13c60604124c40327b106060c08dd1297a34ba0c0c01b034e060476f8eeb0096168c11a807d07fe4d6409b91892951079eafc82508303104c7758d2f1cf2004c9ee83d91dd21e1c772882f03ce0604773424381063a4207fd3e90946092412180ff2c92092a07fc0ff010609446e88d2f1d763b9c12ad2e727764fe2128d4b70afa07bcb38424da5ce4fe471f4249894647b4121824b04923aea125c06b0f0e20bc9f88fba8493020c6e893bf1a5d091e37d83f08487104c05041e18802078211fd39527f108f600d8ef0840314bc36785d5013d07fe1d794db0cf507d600d8ef682ab0fec1dd92832ac216140aa844883d7534c2d997170735078e039901483c3101473041df8d920eca0d3cc61198d06967948fa4834707d4b1b4051851e0a34028872a83434f7474e419f819250720cdc01b1dbd066600d8ef4830b144428f8fd282ff19cc33f417d80363af20bcd3572bc905dea449543112d05be23a8b5082ab10ac27e412d8cf25c6a057c12d05aa02ba085c64d021646aa099c0c1143d04c61dc85a92e222af208fc59703950456070923b02a902fe28c8131012a009c05f816f2d623b4400981150af616f41c1861103461ca45c3813301a656748f0811e8263487c01380bf012a15ec00981150c46068c3948131192a15ec5c38b910b7a0e0c308813301a60c8418f837104ae2c2c0cf81e1204104cea979307166e2c2c89d86a3033e1f84429856a826315ec647813102f60c7c06940db8e5204ca05fc0bf004e036c0d187290a321c6c76887150026025407081470cb633acb29815587f6) (q (ReplayFast.packedGroup 6 0x9249e0412f825e0b5c76c412f832204ba134d02b041641d20c8c3fb032104be0f081d9025e48a420c882d2bde45447cc82691fa904be209921f025d076672d865d1cad04be0f08413083220bc3c3806b00e604ba0d6c2d503b206b41648257987252320ecc1ad03b204141b8817703c209dc6ee41d9a242396483c820b04aa40b4125911a835b06b4209808f2d621c6c1fd81e1020a0764286841d105a20c48a8877f04ae0ad491d858919820b4a12bd32d19ea095c11091fc84af0b3c76441d987f6095c9e541ad85520784209841b105e20b43c3915100d603ac04781e108260dc4495921f0a7e076412381ad1cb6395472b94d91cb907661b881d885ab0b54a4842d7841e41e216ac41305aa023a0dfc413037e084cba642d5882601cc9d142d38c520f7c99242d187be3ea2164c5170a623f6a158ce851e2651ac6ee4277883a20b48a880352892091cb3594d084af0fec26b84d52abe09261c5977e83b30784209853f048e383c72d8e551cae39740ec86cf0e522e545b089c31589091e01a94dd28f9090e2af8f2683e7061488a41bf903a3e3c28e8f86825f07cc09741778a2e3c4a097ce31213e400c1d1909c81cf080475b40a1ad66197c0ba4059a42a118c24e80e28003000402c801b1a6101be110864080b30284000812f0826016400988891a7606fc041806f0a465a94920406f8826004c7ca8d5880b30284000812f13c6020c03780e71a7a148c25187a100b1039eb3284a3055234f429184031a721974123405980b234ea037c41313c60284000812f0106318403384a300de05dc09d88970462095c0738d3c82ef04bc4f18d3d010605dc073c41301ce34ea0bbc4a30552100c04182432d7205da121c4a3028357c4693406f9a7a020c251814100de04ec44b96f7046208ec1fd8d3a8283104c073c0a51a4d01be69d80830946043c42c82b10946104c2a080e7027201ec525824300dd039e1fd8897150608c4120865d0476039c0a08d86837f198c69c412f825e5b4420980131a7901c69548845086e01c425b412f93c6104c0479665025e128c15496d0825f06fcb32812f04925b3c2918403048d092609785231a2a092495484370bda3492124c4031a52091c32e9630825f01a424d9557025e48fc04b96d107f62d4cb2d41bfacca128c29182490a4634dc68a84031a72197420e81bf1a550926154824b0492347c10a8d168493100c13b8211297e09246bd42779afe082c6b54249905a064c6af82151afd091e20e882f0f0e506c69241bf905a064e8a8822129f22b4a0c8c44b274505de69b851104e9016632c840304e90016bbf81d080030284000800500b206fa0a2c6f9048d0166002808300b2024620980a52d8501664f18059000a024412480830c5a128c2098e9d028a04ecb728e712dd620ba0a2cc6100ce225c11882568123104c0028083094648a42a080910bf61964052898f08b208447cd409193c6016400280830182020c0488c390826128c2a09229143e197478c83b91409024604184a307f60aa404887a10212051444b82410325024625182a90106104c2a092290096318403384030c5a052c088807b2dca20bc4168787104a06440bb809108a20ed48c882770052025c164427789460e3443286dd10f2547c13b4191a7ba3a620a5c04b18c2019c44b822d05921a24a0c8c3b076a1a2433c92150856052cadb92a906360644311838f00510b261fd965b03a30fec2c281d0837f020c20181bf28550a461dc9489015a30ec2d68c6117920b0c21581f926d6118a0dfc4a310b24e9a0a2c04b00ce18b420992290a8201ec52582c9028a0a441aa8a890c7606fc54042c9852e02b41da81bf8b6a48040df42c387722f242bd826dadbe17da12bd7370a920fec0e387370a0d039e5f3857b001e1852037cc6100ce128c1fd823b01ce4c4c00780970c124c949bf839b086e1ae420a888100dd090e46c81390276100c3168487093e1cf454486350c724ee211dc2df0df208ea0c9c4a3082648a42a08a331506055c32e8e9a81ff4aa421b80fe82db3f8412a8f9e81ff4e94038c6ff01790016002807104221964201852304da09d2038c00500b2100c0b680710486373a038c0ff04ae064c01a8403193a326482285232aa61974a3e882d29a2086405c915103a61f3444c8ff900e1064e0c983a309c90ade10582551d6105b60b68dcd07722054986963482db03fc16183b908060b240b682b685930ee432f82b68587064c9d142b79ffe4c34846416d82da3ae2136c0fb1d7100162098005011d096610a8f7a808702dc1354005800a010c1088dcd0cb20dc420180351d8a2de4b0d94ce8087001402c82110946278c1258043042a3812021c5bd042a3ffc32c85fb08064fc441a882d106221b48a8877f2b4e31fc02140058592001412c8dcd06e2100c20d94d1105a073c8a8826d11310966201865d1c4a0dc4aa9882d106245443bf9620800b17fc164840313c6096416187b11bb6106c417820b0f0e506c6e58589035a00146ec82b71b8d0016251841309ba144422c853f000a26244ca85cf299d0b0e316865d01fe23c212cc40304b2064c161865d083620b48a892e71bb90b0e1618e64859f3a8c1d18ec4859301644f184a304960aa412c89e309463b1c154c3b907f62f245f3857b02fe0a9e00596fb2cb5096607f820b1c25) (ReplayFast.packedGroup 6 0x93403580eb28ea559490788e5284d046610582648087060402194bb105a4544a6881cf19ea086cb458a90808719640b9402793c600040018eeb0032009c20980290086017604a81e280871eecb4681ef191e52dc8f08c2d053100a61058eba804f060420185bd004e00a42868419105a20c460d8c172b9100a62de8ee9080619640bb84032a7a085c4168831197e32f4ae440278416085482a40199c76430400c90bd04aa413a00cd0c1044a16f46658ccd1c762384807915900d647b40f38ace800700040138003047a020c01080190826065c00d80291dee006c75480431de500a600d96b10a950066010801b1dee104c0528ef48007009c00089e3029600a400c813f00ba020c08c800303ca05b208cc06718c204540ca840302da14340df83f90e3604620b6c41300ce31840ca816d0a8e0b5415c416d98c2019c11b8c3b28d205b49748897052e452a0cac3f9088611049e08775281615cc25e862082db30ec8bb946880bb020c0b683f918c2012c03382c9083220bc41887870efe01ac0758c392416520c02e802f039e3604baf849508ae502c09b81f7076a46442aa81b50c1e0e2c3f1416d8806561a09fc01907f23184033848f281605b40e386072782065409f817d0e6e52244e6850d13d208de9548419105e1e1c03580eb25f607fe62593a282db3c7c0b68c610806482ca4e853103fe3c6409d865d2d1209d20ffc4030a623b1c78c820f0cba3b6413a84572d1105b60418c611fce3f847cf816d27f25274417820f0f0e3b64035975f0276115a0bec48f02f90656033848f2816318402588970c8a0ed422d8b532ba905f622d84f70eea1c54268416d9f163f8461c826a827b28444f58635141500660338c6107720064041847f01823c7c61c8a0b0133197c048c987207500a60a589e302fa00a4a5286110106104c0528659042254f47cd8175141100a6308804b00ce123ca05816d005e024409e813b03fe02641da91910aaa31240144099827648ec017848f01060fe4630804b00ce116c27b83a70132065411b959b07164dac3ef8a63020d02460b68091293a019c247940b01061844630804b112e08b411882410c8a0c1c1da829d048e030412484572c2601ac3c3882f2bda3c8a124d23b005e123ca0583f90132566c30787230de61b54ac984ad020e32e45219130848f08447d04091810602420b6c08302d907de19492a4832b0fe4a2d872309a105f6041847f02db528c3088413014a549a0a5cc6113c65b1c0b68c5b010605f47859229032a10640178589105e1e1c03587a110b2052c5318139026e4d648c48faa832b316c9148419105e1e1c0358195041607dc83d4195abfe3e120bec17d1e1505b6630804b00ce0654a4e824b1e1600bc1fd81c702d906560ca824711e640ba123c083043b3ab40fbc1d9016e09acb2141d984163e620cad63b02fb012c1dc948905860a44b5f416da5521624b54824f2322525a013c001004e05b4162801b082605f40cb8ef482fb006c0bdc21d1d7905b600d90e51c8e4174105821104aa406487190e1005e16240f7804187f652dc9698fab02f6181cb264027804e00040be80411bae104c6ee932d03ee023a020c001004e05f44f1804102da065478f81d903ef123c29c923d022906560ca94bd03bf5a747c64195832a40e4845416d891e077c0fb824702da52f412482551d3509260178c6b1f3a1fe432e82ba82db52f40b64247891e14e491e81151d8e095478c41f7856e0b3a0efc3b92efe057c23f920a839b082c759404193c60104786824b1e1206b612a8ec080833c340be8041056e41dc1d18ff480830ee4b1d8be70af6002c1d7845b0082188a0bed5b10826278cb63817d011e11fc2028539035a085c10890872092198c0bb41ad891e14e491e923b005e196401a840529be5344a01913706e20dac1b991cf039e086c0599345039a1b7c301417d82fa06b20ecd4bd1d3d06b610894bd04b105f6a5185390cb2101494a817786e2537a0afc3f917ce2f240068147a7820fc2013c001004e0b1400d81470826057c72681971c16082c70e415f828e057c00d841321d2065c80d820b20bd057e00d81470826145c0af90f3032e5a7c80f415f828e104c0af865f035a065c32e801b02fa5ac40bb41ad803643d20bec01b0a9505de15b906082bf078420e882d22a24b9c0be41478036437c00d8e4721ca5144416915125ce4172013c00113c6009cad896c703c2051c78a815f2a7a57bc74c415f842e3b541b8865902bd051e209808f03c2051c0fb8371020a145c0ec41478cb2051c1b8815e828f051c23f9294828f104c32c8035299e500c10b81cf04365d3476e965d0e52051a0afc03529a2500cb3594de804f06b4013817702bd064636581de82ef104c0c881e1025e05dc12b8371020a076620c882d106245443bf8cf52cda091a0c8d4fb18960644bad8105011d057e0af91210cbe448a0afc2a903b207842098249083257bc0af8c5300e63f52124c413243d057e0ec803510621dfc629827722d24472097ce6b0cbe39b2013c1ad025e0fe40f080271db2057c2de844b02ee1064109882d1062384c6498c912b91057e76c9455041e197484540278492009c2c4811502be02f2013c027042609da16bc8f10cba199c73742d581d645fa13bd6831d6109261dc8bc90af61104bbf95d48323))))) (q (q (q (ReplayFast.packedGroup 6 0x20c05d8413002606243e08fda8177104c03b800100261f240138083046a03ec20989e3000201dc01380130f92020c09282352be60e0c630889704e6044409d85b11ed6107c9b591f50f0a1e243c58787053e453c3bf87b722da20bc05d852b0cde4f640b38a4907ae0ccc06b81228177156c73880bb254e298c7b741258826004c3e4823501aa03ee0c48020804f104c00987c92be6020c013812508024452013d5f30826004c3e4801b21c6020c7e98235112e04ec7b5802681ab08d4025820d112d01de03b81170002278c07d956b0106035207dcf0b1e1a006c7788083024e03ec0988f0701423c3a098cfd11f9e4fe432e81751fad03ee09380830706104c1398131043a52740088cc501f61e840358787105e4fe478440fb82765ba4311832301f504c62ad91772ada47d444b813b1e5d049e2018083026204fc0f78403245210644178787101e01ac1c380eb2b52049c0f38686827f104c1c18095245210644178831101e1dfc1c48fd7208e40c2098d50b0afa3a5c09381e701f5049ea5b8c8f03de100c1c18413024e57e418f84470f4203041228549260e055c03d85be824f23e4b2841259fa607cc20c8119905e1e1caee806a81f704ecb7b889725ea188a03bc00100ee3c34ab18dde80ef100c08b800106ee1f2410f807727f2294c32e956d0aba158c4178835283a1e1c436806b02324f64a0d80fb087212a425387ed0bfa17fc10c87cf0f9a19c43d587d30d7e1b0413c827b04fa0e7c0938643276e089a08cc21f08061974a0e81ad0191045eaf9800080070fe49138abd0772002c00a86cb072a499409840018002000c69740d984e60f548c880d9291104160218c4a8137080c698400193c6000c0008d35013634ec6958bbb041634a4107923b0b120ad4b508d2c80df17fc037409b80065542048c4431396136202ec1130f2e4df201cca0f05ea27e200ccb6f02de282a001c0190006104c0098ee92d920066001801900b9009e298812500d5006620989e30002000c0138083046a004c44b80190072567c2098013046a225c01c82c918c2019c20c882f0f0e01ac0758f31013657741fc849528160244905409b81d6318403380131fa60fe424a940b2a4e0246305923b2efa4f5201cc1110826004c09d828d2d1202dc2989728804751cc41787872d1201aa00cc003004e0004041809100460064200803784223b0a00cc3f9046a225c0888c611112012c03680670c5a104c4f1809b092a502c060860d0c1647fc3318215083608444178831106e219c3bf88270f7204147518c0d181214c405b928724ee00bc91d801902d200e401b81db090612fcbbe8183230e0e9c4f74105892a502c30585f91ef648ecbbe854727dd026e44484130026041404d40238826004c91480230cc6108441787870341008e4448022812308d444b813b0122198c1088e8d1cea03b4035878724990416331841b105e1e1c07ed75f00d5024611a889702760444444809b07ae3a6c1088f4901da024204dc4710422295c7a440918a621ed2013c003004e104c00993e8804f000c000802700bb006c2098013058a3bd2013c413011e104c4f18013004e01746ee8413002605e40488f1901361014209801301fa083c76c8f1328a220b441891510efe3cac5be8c3f056204440e7845681fb104c0098ec68137104c00981cd0826004c84685951ff502460bc841300263c646ee841300260244a48923b091e14e491e83f9020a5594907844124ca1c4c38c925b0b16007c93940918a72104c00981170cce024202ec9e3004e017408c95b10cc60534316840516f2576489b94d1105e20b410b8211055e074c3c3915100d63cac19f809b04521f5c3ea87a701fa32a4655879e81fb51ac07e411993c605e410a81190422389208cc211080a32bc65995cb28a241fa02ec53900ba56c4331840529be085c10883711d71045e202825b29bd01760bc91fe804f104c00997608047084483b4019802e008c04b83df0385000e00089e300060064771805d03363bac041801b034e104c1ea8c3b2912536c01383fd01b2046438d813f022e12540819715276504fe2018fb51f66197420d81751f75046620983d507fa30ec033869d022e12541f880c1016e18243229201054604f208bc40328e620bc3c391e700d503661fe804b00ce123c22d81c707e2181c3229325227e225c38a84f702fa048437480d90396045c008803080bb066c7758ee30106009c1fe804b0826046404a8fbb00ba312cadc871b29f6318c2b68609006253942ee83b50396151c268405d88065a342be87d100b90466201801b034e123c0218c4b0d3a0176a39882f2d1a1e1c31181ef00d6331407580ed01ea4cdc7a640438096019c2bc845b28ee5222013c0831dd2104c05296b68033000c000801904c6009c6e894bd04c63ed412a8f92804f37440218027297a3ec4adc8652804f00d420185bd004e085432c84032a7a57ac416883118e231bcae440438806010c6fa8e2d01ea5942021c0350806010c9ef8fa4808700d420180430cbe4f7c7dd4043abd61a52013d3df1f6d00660018eeb004e104c000800300320f540218bbf27f220bc3c3806b01d6391429786cf0d2238240558b5d0a72061c71e8b290e520c0c5ba892b1c59010e20989e30086046409f87bb00b904fe02181190826017402183fd0a72) (ReplayFast.packedGroup 6 0x53d44a1407787f25c0201bc0070002336c02980371ae2235201bc00119b6579a003c007047a01dc0008089000e008401b800108064cac07b80990cca100c000932b0cba03fc75840998036100c10586650cba418201bc007006e03640104037806e01de00381f4806f001c05d86590331001e00080d9006e02640038fd325e20492003c0990002001c06c803708260464978812f024e01da097c00100fe18da093c00125e24cac134811d024e1f2c32e966920ed049e416915106763b0208cc099000201fc00381e101b200dc89081f3024e446c32e81190839049e00097232c750266003800101b200dc04c8127000201fc097973325e210dcb819083041640d2097c0f7077639ac51591288133000403f800703c2036404c812f26564bc46e481310cba2eaa098c00125e204c4a60882d03263a32098cf8704163e6a097c099000201fc00381e101b200dc7008fdb030a04bc7f0865d083a20b40c98f9e825f0004b9195288133000403f800703c202640009733086e4bc499597030cca1974758820b20fd0266000807f000e078406c80372c0604bc33240078002036401b8413000e026489092f100ef40bc10580768133001c00080d9006e0264093cfe725e2077a04cc00102aa000403f80d9006e001cb018e6a800f001c04c412583b23e12003c0d9000d026604c800101b200dc0aa963a8133036400380990002036401b81551d3902662018001077601141d7845f24620364332865d024e559c91981250806199432e81270af6036401b8098824f000406c80370776486c1fd8f1907760e6402283af03f609b2092d17b25d103660448000806f5b1c06c8037048e528c00097230422420c8438663035100de06c96c30cb206a401b4105808a0eec95c40d9800e528c06c8215000e3da206cc0d90c22001ca9340d98cb202ee2018664800f00041dd8045075e117c918800703da4d1c04f85510b0645ec2da409f877601141d7845b032200b41cc8597049d027603f8000809f126c1f84027adce1cb2011c0b71d3d0006011801b1a62013c092802300020274013809f0209028611f821e813f1c6c04f841300265a1c41794711b725acc6dd409f8e3635542009687105e513a013c0010046013c04e8027013e02ecba38000804f104c0478413002603640138dab1b6202846d94027a7b203dc201802681b3354cab58d5a813b013c09280230002278c04e80d9020b57cc69d40d98706104c06c871b0826004c10f9687105e4fe46ad81591b8903660098c61020a036204ec0010046013c0a0809d1a69013e09280230002049c02780830262020cb3d8d1482631c6c3dd81e1043e4e549fc84191b7214746e241278106104c00987c8824b04940118d2c824b008cade41178062539205dd5f31b5d027eaf98d5880e7087ca589698809f020c3e4404389b6087a013c09d1b61008e03980270002104c4f180230026010c05d801b013e20e430c804e813f02ec02184130026027c08b884113d2104c0098419105e048eb4387870e36584c0354117822e02840f896b3109a3b5208bc117105e51c49fc9126822f1e1c407806b071203d42ad8c4b1db9027e6308383082602542098013013e05341fe854728e620bca5883eb0f1e189205dc043017503567f28a531f1d02ee2098383012a020c750409f880610048954043813e010c00d8413002614c44f4804f883220bc3c3968700d61c6c07a8ece8087104c009838318c20364021804f03fd027e477841300260e0c630808301b2010c625804f1d1e084c745404f98c2010c1fe8067091e0fc40e3949d296e5754662845b0392130c2f440238002006c09389e30002009c0398023017657cc0278f1307b22eb4a38855b105e1e1c03580f51db23a1478c85651d66298c04f8f1f046a168c119409f81423c82027cc611e262eb4a38855b105e1e1c03580f51db25a24763820b1d6607bc53195cd26b208b402740238002006c0938125024601cc013800113c6045c011838308260354139949d029a030461c83d513be027c09d8897046a45dc505912d0b9a281a04fc0d508260e0c1ea814d1872030463096890262274404f81068047100c4f1949d004604eca398ec7041e20bc76c880f262a5732011c403004504c67bc912d291603b429887890f0e47d43bf882f24ee17342104127abe63bd2092c1172415035606a8f1e824701cc00080bb810611f204fc04b046a168c06a8d0f112e11dc139813b14c609841b691bf0aa2519433a960a80e7009c000841313c6027c04784130f92004c0f0821f0b7a01cc16b841b105e20d43c39687107e01ac6ec87c90e361bfc10f85bd0826004c16b80bb1cde38d407dc303040102ee20987c900261bfc10f85bd05ae145c05d8de080e7087c07d84130f92004c0f080352c723cac67a80850b7a0e0c1ea812300e63ad2091c5bd0826004c1bb956d27f21974417882d29a25a1c2e791dd2a3e2dd427186390fd503ee10f87c90b7a104c009838307aa3c542de956d27f219742ad882f29a25a1c0e7951f156902ee36787290ec9027e013800108261f2410f80bb011e0ff42098013091e14e4a58882f27f2027c73740bb8826023c10f84050b7a1f241fe84130026123c1c185390f7652c441793f9083604d40dc91f680ef41e4009907a804f00042098077002657cc3e48235004e)) (q (ReplayFast.packedGroup 6 0x64a123d53b048d09a610f8fb684cf3ec40428d5284cb49749aa4263843e067a0cdc21f0335098610f8e9084b7195c39481aa84af095c12c808d2d810966105819284af3a2c046807684ab087c7da424f8f923a42126c3f70025092e05b806e849302dc68a413f827e05b405b93f2848f00bc0ee83b72966116cb93928e847f0ec4b89800b296508f6299830e846f0edc947802f03ba52cc2bb842b08c608a614b85b516f5089e94984ad01be3b72112c3c30af65cb20d5c8b1035628a210ec53707ea0edc21242198a6e5e52106d4e323e64e22103c4452f2a1ac48cc802980521412000c001156508160008886840700048b84201800246ba0ffc00106cd07ee0008c9483ef0004a9141f5800244320f9c00118a907c60008ed083cf00047e541e5800231ca0f1c00118ed07860008efe83bf000467741db800219aa0ecc0010cd9074e0008668839b000488341cb8002409a0e4c00121b1070e000906e837f000488041b98002443a0dac0011f9106c60008f00835b000487d41a9800243e20d3c00121fd068e0008fc48343000485a419f800242ba0cdc001216506660008fae832b0004770419380023afa0c8c0011df9062e0008f028313000478241878002309a0c2c001216d060e0009102830300046d3417d800243f20bdc001222105de0008fcc82eb00047e14173800232920b7c0011cf905b60008f4282d300047b2416780023ce20acc0011ec1052e0008f5a82830004675413f800235da09ac00120d104c6000905a825f00048264127800241aa092c00120d9048e0009072823f00047cb41198002387a082c00121b503fe00090d681f7000477740e78002405a06cc00121a9033e0008cd88187000486e40bb80024032050c001204502760008ff281330004810407780023aaa039c0011ba901be0008d3280875c5c08f4029921e140a00dc0011df5001e74a8001800201fc014868b013a001c20980990026006c6ef40078806006c003800100fe01bc02195970cba067a037c09900de010c000801b000e01fcacb865d080614c405082750e365832037c001003601fc06c8dc88087000403f8029800e374400dc01b0826026400980432c063c340218029182220bc00d84130132004c09140438036104c04c801301b23a7a014c0990036039a010c45b0a8d006e03680430b7a087c0148021000202640218bb500e607b464794b700360534015806d0826004c00391e1048a01dc5dc93a701865acc0d190ac8087010c036821f00860264014800103da104c009956d0ab65484008919110f22b1a021c021008601cc9d3806e80e70534003964880df30440104043817600840148099008615d46088099005200040f680210c220814003882d22a2307475d833b0222044c08e820f1cf23b9408c8ecc8087008432e8029000207b40039521198a062c9c5882f106a20b43e3886d22a23aec77685ff04420cec03782070222044c77282cb2d9639e2010c10500da087c08280d9080a1974a0e95a9005200040f6809900560414ab6855b036a063c03693f9105e036401080450c22081420983fd0086028438a854705a252c2021c0d90042000402283df091e02641fe802903da04140368611040a55b405080730ab6130c66281c92ba900a60678029008601b420980990026087c333903d0416423a067c4130132004c00380cf0053010c32e806d043e00a2073c413002603fa06ac1131e8d010e01484050086199406a84130132004c0738125205d039e06a80290086101409284130132004c298957104ea156c07a8c4b2011035601481250086035420286651d59035601481250052010c202806d0a6209d410f809901421bfc38d80e6808701b4093868b00da036402180d508260264009969d00da036402180d50cba2ea206ac4130132004c0038f7f05da3e32021c127024a049c036868b01b2049c202806d008654547c24043882602640098f8d1d62010cab6855b0142312c37f80d501f63df2093c0d9000e194a092c40500da184c10f40e79d4a0c0c0734029800e00a40038ea681330004b8580988233040c13340998132001c774409980025c2c1088098820b001c06c8e9081ff001c77540bb800e3b9a04cc0071d7501de1499510803f15245cf40078826001c0098105003e580c20980d9000e02ec13f401f800e02ec209801301fe3c2c000807703da5c1c06c81fd000e007c04c40778176104c0038013000203fca0680772c75041605d88b3000103fe00384130026066405dc21100020b14003940d1d8a0844000807f1b9a084407f80bb080a198c33240ff8002022474640bb842202ea04fc09f020902ee00082c5008a0eec00380892bce4d1c94b81fd003e3b02053c1132b41007e02283bb075e029c91885af03220fe491d928301865df400f94f48133001c000940d008a0eec20981fd002601dc0449347008a0eec1d780a7246216bc0c883f9273a21fc91d92830186072cbbe91950506481c306872f0476141c26186fc806f0fe4ab097070aee0262003c01b000200dc05d800701fe308406540ff806e05ec05dc611040a000400383f907760114941819127821104b66870f0c4d02661dd84fd12860a142da9230806f00dc77a93c7006f000400383f92ac202241dd8045005a00dc03b81ed268e536c04c95e10361026602283af29b6) (q (ReplayFast.packedGroup 6 0x2f0202ec09f00ba00d401080110c5a091c1614071806a0044aa8405d806a0084008825700ba027ca9d83b71b5a367407b85271afa08449c48dbd00e21e4a02ec021006a004498682032a7636f402ac2111af900d612b8411016e05fc12b80b700220104208806d006a0154998964b24221df4089808f07ea017479f87fd1e8d017601a806d0082095c00880b700aa017420892110222023c1fa93310ef62064556877d0f0e592c0108069092a317c060809d1d8614dc91f94ed296214141f8904b20aa116c37980a1a98a575202ec0b700da087c829812f2662592c3bd90512b825dbc1de904a80ab00d412b80b700420044020841100ba4cc4908877d0ef6044c3c38819155a01540b68f41076e4c34060809d1e95015620892110222592c02a80e10c5a01a424a80c1032602740508537247e53b4282940b0de6035408a906281ab0edc22d82b0814308dc82f409d88221954035815d04f501760108ec500ab54ec0c9403584ae4d4c760402184ae0b4405b8035024e0154b25802126623fdc7f797710139008612b82d1016e01b4010803500aa0b5c0428eba80ab049c1688257016e00d402a805d2662592c3bd8ff72b825dbc1db8ff080bb015409382d104ae02dc01080350822017405094cb2c9648440898f41043a3d1a050c0b727e63d2202ec0552bce049c1fc82d104ae02dc01a8411092a592c908811100ba040c39280e5012e0b6405085372cce3b1a050c0e1195a420404cd37f2cb5017624a8ec30a6e0874a7682650a090156af3812707f203841688257016e008401a80110822070c0b9809d024a532cb25813f02620284b7a93c108e6084a01ac41102fd008603685bd043e048c02a813505a2095c020805d07865dbc01a809901aa5ac401040d599724dec0eb409987865dbcabd937b1d8500d6168803504ae010420882112af64dec06a933a80bb01540fb812880ab04d412b82d1016e104402a817f016e4fcc799405580aa02641e183f3026a095c16880b70822082c212850d26a63d14076805c826b01b42de821f026a048e75d820b1d4d015603682d10b7a087c12b841100aa082c091900e80ab02dc01a8055209d04d616882570082579c0938129026a5ac4905413587865dbc032857b04ee188a094c1fb2d62070c10581ca824f095c16880b70822049c091817f1fe9049e1058ec10247095c16880b7006a104402ad3dd01961e143c4835722a21dfc02a889881330b4412b819304164b9c8a980988143049c10580a0819702dc2939262813f0044020888480435a240104065a90600869bd8f128023014c168808b03da004416a8021078206c4015c57d296e04a45b5402180da004401082d50b7a07b4015862d034215f4a5b95211f56063c2dd81290be100de10781f080434cac10140118022008412b9545032900860088041006e00840f04037894607f40f6862d2e0e027c8d892e92461008607d820d0325004603680110b7a00841318011004216f40368bb505aa0682010d32b19b606b41088134802301b401b819b006e01043168021033e07b40158011040247d2010c06d01960b740fe81ed0082048c07d8195015605040f8871b2d0e1e4c41e802104ae03b42088193031205bc110847300ea10dc0a7823c80431c6c1fe91f523f6156c21b8cc52c5a1dbc03284d1030e4c9401084348283083c0c9412380da032c16e81ed0056095c316839d0b3a538ca6b83cb0e1a083455b881b1042208c1368787101e5a1c41f879b00d60e2437f93930246054c0a885cd0b9e1daa065c06d0c221f24108812e806f00dc0d48141024a032c10881cc806f00dc09a822129ae03649788211035900de0f680410c5a00dc13582e10442535c0e480cf01950b860b980cb038509ae13582110261068610f81a085bb1f240d042db843e34ba16bc21f20a50b56108819285a30b3c0459680859f096403b42cbaede022c1e842c9876e5dfc1fd8393072e4f0425c800d13e50b0e698820d1a55084e10981f0857316f41c897172dbe44fc55a4043876e0fcca598043072d09d632d8a0a802316f42ad86e70021095e12b806d0082098415c825700823a34020863f1d21095e12b82752a760104161930d076e3a6c749820d1d190b161ba80d285870ae40208e8d082208841088c39288d0aee7ed8c3915ba3efa15cc2750082022c69342b7893a127ca6287d08563162c94742af818209ea154c447140109ee5058423143d00462ad827b10f2004213ac041000d091ea9d8247046d022696d92be808302340368041011209d2020c14d0081064603687c881b718b406d404180820642085c223021502461fc8090854730e469d4299880e4e6211fc3b7047d02fe26e80be852f0facb8c424d849a5002148c24d26990a360438012850b4a2c009427fa7fa004a13ec24d0f0509ee2ad8ac684f3110cbbe40cd87f6033213bc3f90b8509d610f806f0c7e064a136c221025d064604681948083023402040afaa8245d4a2c404184ae00bc02080af04062f9c07d40af93c6095c1018089015e09b20bfc221288d02be25192a90b1205fc03781e1032608842ff92e70f261e64107878710da07c4a0d816f031202bc32d8641032109b600d81870229010612b802f0c5a0e74136858303de0104101426d873a095c136930d01120f4a136c1e104d608340e1426ba282) (ReplayFast.packedGroup 6 0x1442df4071818201b400281430066111c3d0810900ca18142f385dd00e216fc32683d70226047410d919d1a8901c603680050286111c2f385bf0226047405888471ecd0146089811d01463d9a019c0650c0a004c002805100665dbca7d8107088a0e2c142403380ca014403880d5018200ca038c0130c0a089446094168067181400e824d006600340388285004b2ac401293fe80e3004c1db94b3098609fa019c6052816131c0478491097a00ca028c0d5018201940098605000a01b4028848f0ef214dca7d8107088a01c4282920515464e6c4a4867d1dba03bc744405180ca181400980d518b2027407a806d07ee4b4c01880a10e2a014414280650e1e0014083806d028600fc30285eb0bba174ca81405197060fc40289433052d028606a80650c0a027400983f725a600c40028c59020e03d403681430c42046c1f680a109ad046e302801317060fdc1f880510f1d03d61de95e4813b019406a860501ea0f4413f824d0e1e027426340f580ca035400e80c1009e1c3c047809d813a019400280d518b2041c03681430182004c95080a1884600fa04ec86304824e12047c01307ee18141f884c7052e12f4add827e809f0934032403f919a3a044744005811e00fc24d80a1023603d40328131000a02740088db120f643940dd877b1106082c81784232619001605080f5023600fc04781310022008c03283fb076e5dfc0028afb0ab215ec007800b075e038422d81712cb61e52002c06907f6013c00881dd08b6310c0ee8451076e5dfc00884d30c0e010c002932500164c0c35583b1086e44fc097852727ba1e243c588270f6e45b4240816b096e1d54791412f956a4472047c03f09360044050811b00ca03d4034806d026214dca0b96672ede0edc03a8d0b2eda014203ac537247a04fc626403f8142046c0478011004604d400884d3025e00fc9a58074826b046c05080f5011e04d403283b70a864ff2047c06d0292028407a811b00220194011808f002204bc0a38bd7256a34120a4c28f0516052462f4147825e00fc24a801100d2502c9e084732c264d2c78a413f87f6051c954408f892a028407a811b026a01941db977f011e156411296bb02bd023e03280f50142046c09a83b7261a0fec047977f00220774b8293c108e6313209ac01103024d240c1413181420102097c0111ded03d6050811b01ea0044269812881eb0044050811b00ca03d409185372cce584c094c01100d61e243bf93311a79048e0088d3d00224d2478a40f580ca00440c2818127f64cc4b27817d0efa03d4b43871b03e1046e05080f981160102066c41502361122050c0650142048c06681250c0a2e0c13e9353179a10fa066c60500260fdc03483f1092a127407240a1819a0194302801307ee01a41f8848704fa048c07c812501aa211c05041278ab60a12092c4a527b9048e032827d0c0a004c1fb806907e2125406682e710b20354783937b1a690396a04835f0b0a1122066c0d500ca181400983f700d20fc424a827d019a3b5442c937b1a590336032860500260fdc03483f1092a12745c1827d01ca0384066965a81cb03040328013088e150c14b828527fa17741e8801d2b75035603280bd8116004a059c5271e19027e0598161013d02be089811d1ee502869a98d8e813f276c54f815b1465023e034974280e30fd422288e50431019603687c90406022c04f8065014234ea032c0af013e080c03880bd00ca364c1e880b72c965dbc86340658406027c06a80e100ca351c5e98d9f00d212549c8940b1b6e183429b808f08f24982032c3f526621dec03295c11ebe418c047881480cb4cc43bd8819016e592c8748d011ee24c74a3780690c16114413c846f245e019206ac0111b8243cc05b964b26625d1489440bd80e202bc04f8ee904060fd404f80e1076e0304151977f017a5dbc212823f0b5e34ec072806909820e5401780d500c90396b44937b1ee103560348495020613040488f54817b00446e091330a66592c5028537225101c6057809f040601c405e8d9321564ad40dd9745218d02f61e1976f1a763bd495a8f1280e3027c05e80711dd102f60088f1e815f080c045809f1e16027c9a98d3a813f0644101808b013d029ea06818c813f027c05380a12aa1029e692964f042255ea051d3531a8900f678680110a4e00f474340a181da593a04fc09f0116080a04fc09f2d925544101935301c202dcb63964b0422085ca29808f1d85027e00894a4813b00449a98d3c811f01a40818537088a153c932407580223c52011c0231a7901c6070817880bb085c0f840558da60912020c011031500f6b5287b3014d00d61e493fc804310dc22240118c5a01b40088021006a017401e808f013e01542de809d0f9201c40368257002200d402e809d0f9210446958221041e34b438d96870f26010403a409d802200f401a8d2e80e3123c29b82cb247a59cc387802908b6028202ac03d006a004403682da8083047469b403d80ba00d40108011008203841fc809f2a7601542c492a9056a00f4bc780bd2baa181c26180a3015e2f641448295058901560208011006a027c02a8071018235fc151820d1b3e0edc13a8dc280ab008404f953b00ba00d40088bcf00aa04546de40558042027ca9d80350022015202ec035002234d4008803500ba095caa28d2e805707bc015408f84a6)))) (q (q (ReplayFast.packedGroup 6 0x2fd200dc003003501a6033848f07e2142c32380690e6d026e001811880e7000c039409182d2016c0a5408f8362021607d801300b6062a040c0a5020901d60d180a5030501c60018ddc80db000c6eb40638c0a0fdc310827f0716018a034c4990de60fc2032c5bd03ba116c1db80e10086002c22f945f001a5dfc5a982b92605018e1fa84d080c3041c44d405180063992020c1f1042e070a00dc0730003000400d403383ea016c0e4400180020184010c1b1014a062a000c083008201fc037807f00c2092c07b852701060304025803300ce4f74065878b0f6e05940888337112e5afc028823100c60b9c03280010a92019c1fd81c70e6e1a62000d267088e00040c9802113a6082cafc80ba80cb18442a08a1f13c2019498986090e7a28943a695e3100e21cc0e981d90c6216f43228a1c80cb111c0008a1480c705040f840618106001a028c4870d02318a027c3770fe24aaa020c031006a01fc04d4035a7ba1e249ed80fa8067020c3d0810900fe01bc03f80c1000e149c05b854913a900c61bf81e6804f068c0c1958f01fd00861ea8a00800b53ec8fd81070041000e00280410006001400940258cf2577a001c005000606c2011c5a9047d0046aa091752605000e001808d05a900160468003802200940138003084e013a001c02300ca009c302802500060014018953f266500c64f193350c0a2e0c7c2931d0f0a10fc20f402380620014b6080050046009c01283b7261a3a2a018c0051d25009e0028e9d042200147464025800a0094329806d0d16009c3028033004a008c001800500da095401a843b070e203440b924f00a200c498e8f8080a3001404280510dfe0932018c3f70c0a107c034827d050a09344f98031052d00d61338f84804f00940029526804b00144f1806d004e00d40128605049a0a145c186ff00c239c4245800501e612d47dd85252959018603482b70011014621d8d5d0a4a21246098d5504fa39c201ac003000a3a5a013c611004d00963e48fb6802300140088e9e800700440028e9f004a00140318003006a5dbc1e18e9a806b00140098204800700940318051000a278c01a80031d3501464f1803300c20142031c0710026009403680632ede3164308848f00ea0a6c4f183f9020e1114048844107164c8a038c07500c60094011976f076e01c407e407580c6009424789e300d2008c29b976f247a0edc932844501d601ac038c0050f0a57047494065800a00cc6934063800a278c012803300da01440308143000e018c62c80350c0a2e0c1fc83b7020e109401f823f059227cc2d7859a80c7018c01ac005006a39c2031c005000e01b40a183b71d3a08447cd855f1d4219845504061804a0fe40028023007a181403096c3057501861fc803d0c0a182c03483b72efe09e4a59802f2a4d01460028d26809f001474d4025804a00140368255043e06641fa8f93042209a430292d30d25009601280050b7a01440138779003a3164117804f1f763e943679237125d013e012806d000a00cc0278537091e009c3bc8c5900a20fd403094b10efa2df48e481072a12236a030cd4d00c21f22028c02504fa009a012c025000a01b42de8260804b0014036804f00a2018c73880251fb210a47de4025806601441e880270c0a09fc00e824d004a2c6c263406387ea00f4302802680a300cc0028051004e39c462c806100c63ecc76a80f1024e47d2031ce710abe123412187930f4a203c03181a51f4a48dc06b4063824e0e22030cc591a9101465a58026809f004c3e48198807b01a424a83f0806b001474c84291d2500ce0458022804f0014036824e8047001c002c0270046001407581288047009c07c4005804e001400891e5006a00cc011803c80670014013801123ca00d4019806502aa3a1c99e8ef6806b0044013804f0046030401a806500660fec002889b01c2014424782190e3601d2028c06d028602bc4e4404f806a00cc013800500220f14bb791e5004e0014008806d028602bc5174035804e0102019c02700ca00440208033006a02cc0328027000a0104019803500223c347438c2f1dd500d61fb848f0a6e081a019c0270082022c09140318d5e15442c9402780ca001401981090f42009c2138031006a030400e8051003a013a028c01307ee1814066842b0cfa15a2027c0e10c0a004c5c183f70e7e5cdc1f8403580260fdc30280e5078a23342b4403180da00140a180330f42042403280bd018201444e480b71a6a049469b4027800a00cc3d0810900ca004c1fb860500da00d401380bd018200c4126893f2a5e1a9c1409205009e055c4e4809f1459013e21188cd09e650e40db403180ca00cc00281090f42111c01a8027017a030400983f70c0a013c018827f10ca01842ee828480c3192c32684fb0a02090444f83f08063181400983f725a600c40368423050a2334357856d07e206dc27892c1142d009e03280350066111c00983f70c0a007406a80c100c209fc43283d1074e0ea4325864d0a02090444f802680c3013c0328005006a00cc3d0810900260fdc3028423119a1c8c2798285270a192c35791d504821544ae381b6806b00cc22380650026150c13f804f00c200d4038828480c30194019854304fe01b400281430f42042400983f70c0a007404783bf00c2018c01285bf01022b22047c06d000a050c3d081090182) (ReplayFast.packedGroup 6 0x29c037840f064e03ac1ab8061017a08540b24061816e4b4202bc3750476089a028c18b00e5013e04680728077000c039800500760bfc0e5805100e200140ab807300760fd400180050396026c17f806f016e0304097825b02b900ee0e5815300ca01bc0a78005256a055a001c09b026a00140ab814d00e6146c032806f00064ad48e3814f02aa1f245a5804e800b001409a80a1013601cc29b848f0396028c1e2806f018202dc01d877904fa018c38d817900c100ee04d807301460f1403780b70396030429b9269007622c4456818f116a1d740ae403b80e201cc0508537091e48f40709265088a03ac04d80a3078a01bc05b83b700d61e243bf805700764f1a051d76f00e50286039808b0051026e0e58152800b072c0a9800501330194037400580e614dc24781cb07ea014c01494b10efa02dcaae814f0f9218145a58c5902e60012044c0c902690196045807280a30224027806f005204bc0288065029604540514065a99601940508115017902261e182250882110c2bd80e107ee4ff40c684c30c421b24992405181ea03f495a80cc809f00a4097806f009e0edc07081d701820b2411f857b0ae645dc8ba81dd0452113c9728cb10262196c0d0813c809f013c2de821f0269013e037812f0052013c0ab8b69016e0fdc0ae87290cb602648bc81aa809f041413085bd02861ca428c86cf0cb6036c211862b01a100a6014802b00d900a6014808900e60144097806f0136072c29b848f247a013c032816a813701bc09781cb00a201cc29b848f247a0224014804f0136045403280a38166082c08c409b80e65dbc02880291801013e1fa816501e22ab4a65881b009e52c408a8140805302240398537039600a40b2976f02360edc0a096730e36083c092402980e60144044976f025e01bc1db976b02c20edc1fa85bd0a6e123c91e818f0132048c07294b12ce6082c3be870f005202ec93b83a708b6073ca628ac68133196c0ec408981120144097806f039602640a7806502a5026610e8072811357cc09a4065955a4b340dd405180e60194015809900da14dc2478089247a014408a966902390266032802b013204fca9d82150161026629b813101130e0c1e1818a80cb00ac097806f011257cc10a814904220192044cb690112087c0574089839614dc13083f5084a0ef410f816901f205440dd80f90a6e1dec40c8bb308a2083c09394fb0c1217a2015c1cb02a6128c00d812f011202640e5802b0caa01bc29380b7055d0266251801b0132035c04c80bb005654ecaf98122813304bc015821101324f7407b878d0f1621a48b695d7271a10dc2ad84a32be6006c04d80d516ca3ac204dc06502920f0cb9640998396046a044c2150055019604d8150809f072c05e402b80e2060c1fb812f00ca1034244802b009e05442878098809f00ac0978065081a12242ff804f026900ae037812f00ca12240c1802b0262028c0c88088814706cc40f80e48113060c037812f00ca044c051814d27ba1e1456980c1016e2292015c4a3003601c4032802b044a10dc04480f7014702340a9402b825e01c403283f7081a1224287802b0133013c9f6978880570194037812f00e2028c07c83bd00560262051c26f29d20542032c07100ca01bc0e594b902a50196032814f0946006c1de802b02fe0ef4bbf83f7014603842bd8afb054e2f22051c3bd00561a2c04cc14904160542032c12f00de026403281cb014652e406640a383962ab440d878727ba054a032c10700ca03d204cc4a300360e741fb806f01f6028c07f80e103ae0edc0ee977f011a07b403284f508b6033406b801101960d6417c81290e2202620f6c0fd0b82041207fc39d01462da4032820b01fd03ee251801b073a4c045b4806501f64aac40b924f27ba023408240a38146019475841e7827622f20ecc5330d9e0342077c14505c901be077806e83af0edc9fe40ef810e03ba0e9c72322d5019603281cb2a8a054a032c1350946053c032801a8317062c21241cb811a020c03941c983922ccc15989fc83930aac1568a20836f021c00d41a981be0c9c0f841a58d4e1c720d1c4ad0311068605b8ea0833f0de420383dc82c3021c1298160833702540c4419998c25bc20c8c3b7029d026e08e953b0135063eaa0951f26c906361e1857b044a16342f781f92735062e1f981348083083c020418784f20fe4305803c819f3184067418580ce215a0c1c4a300350606af981b08007000c124417f800658d20bec003230d05e6001960c82e7000c1e340c9800603220b8c00317e505be001822a82d7000c7264169800639020b2c0031c0105860018be882bb000c6f0415b80062f720abc0031bb105560018dc682a7000c6e441518006386a0a7c0031ba5052e0018bec8293000c70441478006372a0a1c0031c0505060018df4827f000c72b413580063742098c0031bb504be0018dde8253000c7194127800638b2092c0031be5048e0018e44823b000c712411b800637c208cc0031c39044e0018dcc820f000c7244105800637f207fc0031c4503f60018e5e81f7000c71e40f9800638da07ac0031c9503c60018df681df000c68a40e5800638aa06bc0031cd103560018e3e819b000c6ff40bd800637ba05dc0031c2d02ce0018e0a8163000c70740af800638ea051c0031c2102860018be2813f000c5f8409d8006)) (q (ReplayFast.packedGroup 6 0xfc01e860d10c619442d58495001a278c111801f005e04e49ac958906da0afc0f885470073000c0028495001a278c03f9261032a00ac12583cd007227d201fc003001600a411a8223004a12541f1864f236e218c017803f2ec60afc0218045099a2192022c4950549010e0068546805300342a38028805f320400140298b4a02a4014875b0ea62ce2014c0a916761d845d040258016000c00680250001005600a8002804b000c012800d13c6004c11a8223003e082401486510b5600bc4f1829d06d2043c5e8402f86da00ba014c003001a08d4111801310c600fc1b68028808306dc001403f80061bcc4f1929b0e6216ac00c403b814a06e2008c003001a00c406180bf0021005e001807f058e003400b89e3003e031a012c003001a04342a285bd13c601fc00d862d002608d4111801f004a4c1c01d803f282200ca01fc003001a006c0098235004a00ec03f8545021a278c111801f260e00fc316806f016e02d40f281e302ea05dc0da870315c62cd40be81bd03822b0c2f18b8a8067287c4f689fd13ee00cc511403b834a1bac01d4033866a0c043ac8032807f01bc14f80b9018e27f415089f6804b000c00689e3003608d4111801f002604342a285bd00fe01bc0128177016e010401f829f018e0722020c00300fe04ca012c5a501a600949ff86eb08c651fc38e86b110c900fe001800d003608d4009862d021a151403f806f034e05dc78b81b903b6122405b886f0fa600fc0ff8709087a212c257403f800601fc5108b3315c2486419a8ac1037a05ba01dc60d0c9d00ce0ed886f10ee1f4c8e0816f04e24922008c00301020042015c013005500be0068028805b000c03a81be805757cc0da401f80060a1c149813726b50076001813719f50066001935926b5005e00180cf00b61a940ef4015819e016c0ef40118066000a007c31b25e9002e001849b0276072c03f800f002a005c005804b008e03a40068001046a007c23291f90d0a00741e9801100560d3c00c402b8c9e19441f185dd07350076001800f002a011c02581cb001a000400f84650d1247e413e80172a8e03ac024800b005616dc0018001046a00740ca839507c61932015c003001e0054023804b03960034000801f08ca1a1411a91f9002e002c015839507c608e400c402b8006003c0068001002a09f400b954701d6065400ed5f323f610ec0d64019800604ec24d80e9247e163c0f4805505bd003e001808700060014007807f093604ec91f858f039600ac03e8897002e002c00c83d301d2061400e8145072e0e542a9926503aa183a015c0050006126c09d923f0b1e08c401583fd005a0754239823b03ce0744aea402d800608b4007823500fe072c01583fd030a48043088273011d00ae00181cb046a008a014c04103e1008e0018021000d003e0018005093604ec91f858f001a008c0e282310052038ca0a800f012e00ac0c0819507f201a40a2925d0afe573a015c003000a126c09d923f0b1e0ff40e391e3059900a6001800d004607141208231093604ec08181f1005206540c083fd047603a4002800301ba003401181c50462090408181f1005208d424d813b00d200ac01684cb0e465c3434c402d801a126c0d484d116c613d40d1402b898a133c09081a88053000c002849b027648fc2c783f9047601a40f380e919f6119400783b908fe0e5c1ca90670ade074c06f40238006003424d813b247e163c0e580170016012c023954701d2040c03c8019003a008c0028003028a0614081849b0276223c34c850b098a11941cd86890af6183a011c005030e223c1cd8acd0729007600181952be6023a00cc003002e551c081813b093603a444784c92e9d005600181c5046a06da008c00300fe012c04383cc801b021c001400580ce000e00681cb02a60264008813102ba14b4008800500a600a40e5800300e6030405b86cf04f61984038827d003a04243d089d6802302640e58153002252e40a74011800a072c02980c10052054c05b815b000601cc1de888b2582002c021808905510016002800d00ca00ac0ab84890a1e5e2437f824d0f910036001806c800b000c0368135000a003408993350416051a006c0710422044a002c157026a01cc01582ff06be26a401683c507e6000c002812f029e01c422a932b03d62d3c0984005825e143c244807300560d7c00194090d6a1124217842d05fe001407580f3029e055412f80e3109e044414c400580e617ec015835f086e0bfc0cf82110231000e01d807300060034934853d000a008c0ab814f02a64ad4008400d80e60034008c08b00dd003600680050396055c0a792b502a50036039803b00060fd41db977f0022181413f800d0522131c24884930c4203849bf400d800601cc1db803b002209fc00694b309860932008c015009a000c03983b7251e15dc01794b3000a00ec008977f00a209e4022809d02e2027c06297050cc2006200ac00300e6013401794b3076e001400a83af25ca02b4027853d098a00fa027c00300e60e0c0c5404d800601cc1db800500760fd4027804d076201442d7800d03390136005804d072e4b9495e85af07590146bbf83af07625c142d78278809f01cc1fa8003070600ec1db8005002251a40968f4f00160ebc1d885af26e60034231829304ba013c02882872352464c02b955901de1434039803b0006) (q (ReplayFast.packedGroup 5 0x2caf981950002033c4f18009001e0364229821501cd003e001800d00fe00d403740098006004411a88970222000c076807f00de01ac3c587b7016e058c1ab82350f121dfcb0c92768003000c00689e30016000403f806f073a57cc0ca800f03e639c400494b9042a05642298166801f0034003800300fe003c0374011801a0004005821102d9003e0769366801700340d8400980060244000c00d000206540c08001001a00240058094801300340c440018006020c0088003000200340424001800a000c0008495001a003c4f1800903324aa40fd4009800600140258013046a071400689e318c2007c0008187092a003c004807f0a8e030493088132a3e5172009c00d00450006001800d0022004c000401180220034007805c8023003400780370385003e007800d0026080a007c003001a003c095802300060034007812b0082002c0d7400f8006010408187250126002c24a8ced236e002400680830a8e0164b33800f005a004428c8100802344240fa865b0399002600180830006005c004800d006201fc037800b0a8e009c95a8010801f000c0068177007605ea004c003001a002c0049489077206540cd81808013000c0059215004a00241188019002a01ec24a80e9001e1c9200cc003242a12549728137003a1c9408184cd04750056006800b0a8e00a2004c003001600342a38017002a00944f1801f112e118c97281390d1244e400485ad074e08cc015801900532b2c01483f9032900ae0018025001a002c2a38017002a12544f1807f2cce057c128811680331a1433c94a90e3d00260028003001a005c00a89e3003e225c09c9139004a125461d83b9032a00640148009030100a6006800b0a8e2b2c1fe8180803319e42f886d90582091200bc003046a005c02585a9112e57dc97040178006001400689e3046a088c00f80250026125403f806f0016005c00c86510c9e16ac1f1802b006600bc9ac84670a8e00a4060836d0fba2192019c003005608d401284950016005c00c800d00fe01bcace80298a8e034c014402b800608d401284950016005c00c864f0c1a0f8c328800d00261a9c2f1871f020658041224019a36e017c01740178006002c00689e3046a088c00f80250c5a12542de807f007a006400b803907c60fe4327929b032a46dc2f0802f02160af4160802b0496151c4fd80330ec6282a01cc003046a00f400c80170016088c012800d00862b2c9cd82832b4a4c1c11d803903e100f6001800b001a01fc037802982ee3c5c95a80c28033000c0058235044600944f18029007e00f430688630ca216ac022834305be0db400c4045800608d40058029004a) (ReplayFast.packedGroup 2 0x6021c0008005059d0006001807f00de000414681cb003609640c9820f03e203040038077016e56e41ea81e1015613b40c44005800a000c000828d00360ff44f1807f032e4aa415a85892476012c0cc84bd05a500060e5800d00160004108811e80030004001800d00410006001800d00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35777 : (runProg 6 (evenMask 217) (s35777,get4 s35777 0) p35777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h85 h88 h103 h108 h120 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s35777 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z7512,(R u1 Z9 1)⟩,⟨(R u22 Z1044 22),(R Z5012 u36 36),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u37 Z1960 37),(R (R Z6176 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2720 37),Z7079,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u72 Z386 72),Z3860,(R Z7624 u85 85),(R u72 Z386 72)⟩,⟨(R u91 Z1378 91),Z5173,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2246 44),Z6357,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2938 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z701,Z4308,Z7809,Z701⟩,⟨Z1513,(R (R Z5613 u36 36) u120 120),Z1513,Z1513⟩,⟨Z2427,Z6680,Z2427,Z2427⟩,⟨Z3160,(R (R Z7269 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨Z819,(R Z4636 u120 120),Z819,Z819⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5819 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2582,(R Z6816 u85 85),Z2582,Z2582⟩,⟨Z3357,Z7402,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7540,(R u65 Z30 65)⟩,⟨Z1164,Z5039,Z1164,Z1164⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6200 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2800 u120 120),(R Z7101 u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4078,Z7727,(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),(R (R Z5273 u36 36) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,(R Z6412 u85 85),Z2325,Z2325⟩,⟨(R u57 Z2954 57),(R (R (R Z7201 u10 10) u74 74) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z739,Z4464,Z7840,Z739⟩,⟨Z1542,(R Z5703 u120 120),Z1542,Z1542⟩,⟨Z2445,Z6746,Z2445,Z2445⟩,⟨(R Z3207 u128 128),(R (R (R Z7291 u10 10) u74 74) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z907 u2 2),Z4674,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R Z1787 u36 36),(R Z5869 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2616,(R Z6855 u128 128),Z2616,Z2616⟩,⟨Z3437,(R Z7421 u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R Z7579 u85 85),(R u65 Z116 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5082,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2148,(R (R Z6225 u10 10) u74 74),Z2148,Z2148⟩,⟨Z2830,Z7134,Z2830,Z2830⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4128,Z7757,(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),Z5400,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2366,Z6509,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7221 u10 10) u74 74) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z771,Z4528,Z771,Z771⟩,⟨(R u27 Z1571 27),Z5751,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2483 u108 108),Z6770,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3266,(R Z7323 u85 85),Z3266,Z3266⟩⟩,⟨⟨(R u27 Z954 27),Z4724,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1854,Z5990,Z1854,Z1854⟩,⟨Z2649,Z6881,Z2649,Z2649⟩,⟨Z3510,(R Z7460 u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3792,(R Z7601 u85 85),(R u72 Z185 72)⟩,⟨Z1344,(R Z5134 u120 120),Z1344,Z1344⟩,⟨(R Z2217 u108 108),Z6285,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2870,Z7165,Z2870,Z2870⟩⟩,⟨⟨Z665,Z4184,Z7783,Z665⟩,⟨Z1496,Z5569,Z1496,Z1496⟩,⟨Z2392,Z6595,Z2392,Z2392⟩,⟨(R u57 Z3106 57),(R (R Z7249 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z796,(R Z4572 u36 36),Z796,Z796⟩,⟨Z1629,(R Z5773 u36 36),Z1629,Z1629⟩,⟨Z2554,Z6795,Z2554,Z2554⟩,⟨Z3283,Z7371,Z3283,Z3283⟩⟩,⟨⟨(R Z1015 u24 24),Z4945,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1891 101),Z6106,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2681,(R (R (R Z7052 u10 10) u74 74) u128 128),Z2681,Z2681⟩,⟨Z3568,Z7483,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3619,Z7520,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u22 Z1100 22),(R Z5016 u36 36),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u37 Z1970 37),(R (R (R Z6181 u10 10) u74 74) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2734 101),Z7085,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3866,(R (R Z7629 u85 85) u128 128),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u91 Z1382 91),Z5177,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),Z6377,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z4408 u120 120),Z7813,(R (R Z719 u70 70) u74 74)⟩,⟨(R u22 Z1517 22),Z5636,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2433 u103 103),Z6691,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3175,(R (R Z7279 u10 10) u74 74),Z3175,Z3175⟩⟩,⟨⟨Z826,Z4651,Z826,Z826⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z5843 u120 120),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2586,Z6837,Z2586,Z2586⟩,⟨Z3375,Z7407,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z7544,(R u65 Z34 65)⟩,⟨(R Z1170 u24 24),(R Z5053 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u57 Z2076 57),(R (R Z6209 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2804 u86 86),(R Z7105 u85 85),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u91 Z550 91),Z4088,Z7737,(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z5297,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2342,(R Z6429 u85 85),Z2342,Z2342⟩,⟨(R u121 Z2974 121),(R (R Z7206 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z751,(R Z4476 u36 36),Z7846,Z751⟩,⟨Z1549,(R Z5714 u36 36),Z1549,Z1549⟩,⟨Z2449,(R (R Z6750 u10 10) u74 74),Z2449,Z2449⟩,⟨Z3219,Z7297,Z3219,Z3219⟩⟩,⟨⟨Z923,Z4686,Z923,Z923⟩,⟨Z1800,Z5874,Z1800,Z1800⟩,⟨Z2626,(R Z6862 u128 128),Z2626,Z2626⟩,⟨Z3456,Z7438,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R Z7586 u85 85),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5102,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6233,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2850,Z7140,Z2850,Z2850⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4146,Z7761,(R (R Z617 u74 74) u108 108)⟩,⟨Z1446,(R Z5404 u120 120),Z1446,Z1446⟩,⟨Z2370,Z6538,Z2370,Z2370⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7225 u10 10) u74 74) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z775,(R Z4538 u120 120),Z775,Z775⟩,⟨(R u91 Z1586 91),(R Z5758 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2487 u108 108) u128 128),(R Z6780 u85 85),(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,⟨Z3271,(R Z7328 u85 85),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z980 91),Z4904,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1863,Z6006,Z1863,Z1863⟩,⟨Z2656,(R (R Z7038 u10 10) u74 74),Z2656,Z2656⟩,⟨Z3521,Z7465,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3816,(R Z7606 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1357 u74 74),(R Z5138 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2222,(R Z6297 u85 85),Z2222,Z2222⟩,⟨(R Z2883 u24 24),(R Z7169 u128 128),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z670,(R Z4214 u36 36),Z7788,Z670⟩,⟨Z1501,Z5590,Z1501,Z1501⟩,⟨Z2403,Z6614,Z2403,Z2403⟩,⟨(R u57 Z3118 57),(R (R Z7254 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4580 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u88 Z1634 88),(R Z5778 u36 36),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2563,Z6801,Z2563,Z2563⟩,⟨Z3289,Z7384,Z3289,Z3289⟩⟩,⟨⟨(R u88 Z1022 88),Z4966,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1899 101),Z6130,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2688,Z7058,Z2688,Z2688⟩,⟨Z3574,(R Z7487 u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7526,(R u65 Z22 65)⟩,⟨(R u22 (R u6 Z1105 6) 22),(R Z5020 u36 36),(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R u37 Z1974 37),(R (R Z6189 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2753,Z7090,Z2753,Z2753⟩⟩,⟨⟨(R Z429 u10 10),Z3879,Z7688,(R Z429 u10 10)⟩,⟨(R u91 Z1387 91),Z5184,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z6389,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2946,(R (R Z7192 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4424,(R Z7817 u128 128),Z724⟩,⟨Z1527,(R Z5649 u120 120),Z1527,Z1527⟩,⟨Z2437,(R Z6700 u128 128),Z2437,Z2437⟩,⟨Z3193,(R (R Z7283 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨(R Z878 u85 85),(R Z4660 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1758,(R Z5849 u120 120),Z1758,Z1758⟩,⟨Z2590,Z6844,Z2590,Z2590⟩,⟨Z3382,(R Z7412 u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3691,(R Z7556 u128 128),(R (R Z87 u70 70) u74 74)⟩,⟨(R u88 Z1182 88),Z5064,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u121 Z2102 121),(R (R Z6214 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2811,Z7122,Z2811,Z2811⟩⟩,⟨⟨Z560,(R Z4106 u120 120),Z7743,Z560⟩,⟨(R u27 Z1403 27),(R Z5373 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2351 u38 38),(R Z6434 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z7211 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z757,Z4504,(R Z7851 u128 128),Z757⟩,⟨Z1553,(R Z5734 u120 120),Z1553,Z1553⟩,⟨(R u44 Z2453 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3252,Z7304,Z3252,Z3252⟩⟩,⟨⟨(R Z930 u86 86),(R Z4696 u120 120),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1814 u103 103),Z5946,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,Z6872,Z2639,Z2639⟩,⟨Z3469,Z7447,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z139,Z3754,(R Z7592 u85 85),Z139⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5120,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z6257,Z2170,Z2170⟩,⟨(R (R Z2857 u103 103) u120 120),Z7146,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z622,Z4156,Z7766,Z622⟩,⟨Z1469,(R Z5412 u120 120),Z1469,Z1469⟩,⟨Z2376,Z6564,Z2376,Z2376⟩,⟨(R u44 Z3072 44),(R (R Z7240 u10 10) u74 74),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z780,Z4548,Z780,Z780⟩,⟨(R u91 Z1596 91),(R (R Z5764 u36 36) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z6785,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3275,Z7353,Z3275,Z3275⟩⟩,⟨⟨Z992,(R Z4911 u36 36),Z992,Z992⟩,⟨(R Z1868 u108 108),Z6018,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2665,(R (R Z7043 u10 10) u74 74),Z2665,Z2665⟩,⟨Z3531,Z7475,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3828,(R Z7610 u85 85),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1364 27),(R Z5150 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2229 44),Z6311,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2929 57),(R (R Z7173 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4264,(R Z7793 u128 128),(R u6 Z679 6)⟩,⟨(R u22 Z1505 22),Z5595,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2409,Z6654,Z2409,Z2409⟩,⟨(R u121 Z3138 121),(R (R Z7259 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4592,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u88 Z1646 88),(R (R Z5784 u36 36) u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2571,(R Z6807 u85 85),Z2571,Z2571⟩,⟨Z3326,Z7389,Z3326,Z3326⟩⟩,⟨⟨Z1029,Z4979,Z1029,Z1029⟩,⟨(R (R u101 Z1904 101) u103 103),Z6154,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2695 u120 120),(R Z7069 u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3586,(R Z7492 u85 85),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7533,(R u65 Z26 65)⟩,⟨(R (R u22 Z1117 22) u24 24),Z5029,(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6194 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u22 Z2768 22),(R Z7096 u85 85),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z455 u74 74),Z3891,Z7695,(R Z455 u74 74)⟩,⟨(R u91 Z1391 91),Z5190,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),(R Z6405 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2950 57),(R (R Z7197 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z731,Z4446,(R Z7836 u128 128),Z731⟩,⟨Z1533,(R (R Z5668 u36 36) u120 120),Z1533,Z1533⟩,⟨(R u44 Z2441 44),Z6737,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3203,(R (R Z7287 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u22 Z894 22),Z4668,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1762,(R Z5853 u120 120),Z1762,Z1762⟩,⟨Z2594,Z6850,Z2594,Z2594⟩,⟨Z3388,(R Z7417 u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7564,(R u1 Z91 1)⟩,⟨Z1194,Z5076,Z1194,Z1194⟩,⟨Z2122,(R (R Z6221 u10 10) u74 74),Z2122,Z2122⟩,⟨Z2821,Z7129,Z2821,Z2821⟩⟩,⟨⟨(R u44 Z585 44),Z4116,(R Z7747 u128 128),(R u44 Z585 44)⟩,⟨(R u91 Z1422 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,(R (R Z6445 u85 85) u128 128),Z2356,Z2356⟩,⟨(R u121 Z2982 121),(R (R (R Z7216 u10 10) u74 74) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z764,(R Z4516 u36 36),Z764,Z764⟩,⟨(R u27 Z1560 27),(R Z5747 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,(R (R Z6760 u10 10) u74 74),Z2465,Z2465⟩,⟨(R Z3260 u128 128),Z7312,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z934 u86 86),(R Z4710 u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1847,(R (R Z5963 u10 10) u74 74),Z1847,Z1847⟩,⟨Z2645,Z6876,Z2645,Z2645⟩,⟨Z3475,Z7451,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3776,(R (R Z7596 u85 85) u128 128),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1307,Z5125,Z1307,Z1307⟩,⟨Z2196,Z6270,Z2196,Z2196⟩,⟨Z2862,Z7160,Z2862,Z2862⟩⟩,⟨⟨Z645,Z4163,Z7773,Z645⟩,⟨Z1483,(R Z5544 u36 36),Z1483,Z1483⟩,⟨Z2380,Z6572,Z2380,Z2380⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7245 u10 10) u74 74),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z787,(R Z4560 u36 36),Z787,Z787⟩,⟨Z1622,(R Z5769 u36 36),Z1622,Z1622⟩,⟨Z2537,Z6790,Z2537,Z2537⟩,⟨Z3279,Z7358,Z3279,Z3279⟩⟩,⟨⟨Z1005,(R Z4927 u36 36),Z1005,Z1005⟩,⟨(R u37 Z1880 37),(R Z6028 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2673 u36 36),(R (R Z7048 u10 10) u74 74),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3540,Z7479,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3833,(R Z7620 u85 85),(R u72 Z332 72)⟩,⟨(R u27 Z1373 27),(R Z5156 u36 36),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u44 Z2236 44),Z6328,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2933 121),(R (R Z7178 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z687,Z4290,Z7804,Z687⟩,⟨(R u22 Z1509 22),(R Z5604 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2418,Z6666,Z2418,Z2418⟩,⟨(R u121 Z3149 121),(R (R (R Z7264 u10 10) u74 74) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u72 Z814 72),Z4612,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5789,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2578,(R Z6812 u85 85),Z2578,Z2578⟩,⟨Z3341,Z7395,Z3341,Z3341⟩⟩,⟨⟨(R u88 Z1033 88),(R Z4992 u36 36),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1936 101),(R (R Z6169 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2700,Z7074,Z2700,Z2700⟩,⟨Z3594,(R Z7497 u85 85),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3615,Z7516,(R u1 Z10 1)⟩,⟨(R u22 Z1046 22),(R Z5013 u36 36),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨(R u37 Z1961 37),(R (R Z6178 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2722,(R Z7081 u128 128),Z2722,Z2722⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3861,(R Z7625 u85 85),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u91 Z1379 91),(R Z5174 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6364,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2939 121),(R (R Z7184 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z707,Z4312,Z7810,Z707⟩,⟨(R u22 Z1514 22),(R Z5616 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2429 u103 103),Z6681,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3172,(R (R Z7270 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨(R u72 Z820 72),Z4640,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1712,Z5820,Z1712,Z1712⟩,⟨Z2583,(R (R Z6817 u85 85) u128 128),Z2583,Z2583⟩,⟨Z3359,Z7403,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7541,(R u65 Z31 65)⟩,⟨Z1167,Z5040,Z1167,Z1167⟩,⟨(R u72 Z2055 72),(R (R Z6201 u10 10) u74 74),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7102 u85 85),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4080,Z7728,(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),(R Z5276 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,(R Z6417 u85 85),Z2329,Z2329⟩,⟨(R u57 Z2955 57),(R (R (R Z7202 u10 10) u74 74) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z742,Z4468,(R Z7841 u128 128),Z742⟩,⟨Z1545,(R Z5704 u120 120),Z1545,Z1545⟩,⟨(R u44 Z2446 44),(R Z6747 u128 128),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3208 u128 128),(R (R (R Z7292 u10 10) u74 74) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z911,(R Z4678 u120 120),Z911,Z911⟩,⟨(R Z1788 u36 36),(R Z5870 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2618,Z6857,Z2618,Z2618⟩,⟨Z3441,(R (R Z7422 u85 85) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R Z7582 u85 85),(R u65 Z117 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5083,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2160,(R (R Z6226 u10 10) u74 74),Z2160,Z2160⟩,⟨Z2831,Z7135,Z2831,Z2831⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4136,(R Z7758 u128 128),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1428 91),Z5401,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,Z6517,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7222 u10 10) u74 74) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z772,Z4530,Z772,Z772⟩,⟨(R u91 Z1580 91),Z5752,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2484 u108 108) u128 128),Z6771,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3268,(R Z7324 u85 85),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z971 91),Z4726,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1856,Z5994,Z1856,Z1856⟩,⟨Z2651,(R Z6882 u128 128),Z2651,Z2651⟩,⟨Z3512,Z7462,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3799,(R Z7602 u85 85),(R u72 Z186 72)⟩,⟨Z1351,Z5135,Z1351,Z1351⟩,⟨(R Z2219 u108 108),(R Z6289 u128 128),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2871,(R Z7166 u128 128),Z2871,Z2871⟩⟩,⟨⟨Z666,Z4188,Z7784,Z666⟩,⟨(R Z1498 u85 85),Z5570,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2398,Z6596,Z2398,Z2398⟩,⟨(R u57 Z3110 57),(R (R Z7251 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4574 u36 36) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1630 u24 24),(R Z5774 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2555,Z6796,Z2555,Z2555⟩,⟨Z3284,Z7372,Z3284,Z3284⟩⟩,⟨⟨(R u88 Z1016 88),Z4946,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1892 101),Z6112,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2682,Z7054,Z2682,Z2682⟩,⟨Z3569,Z7484,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7522,(R u65 Z19 65)⟩,⟨(R u22 (R u6 Z1101 6) 22),(R (R Z5017 u36 36) u120 120),(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R u37 Z1971 37),(R (R (R Z6182 u10 10) u74 74) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2738 101),Z7086,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3868,(R Z7630 u85 85),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u91 Z1383 91),(R Z5179 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6378,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),(R (R Z7188 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4412,(R Z7814 u128 128),(R Z721 u70 70)⟩,⟨(R u22 Z1518 22),Z5637,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2434 u103 103),Z6694,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3180,(R (R Z7280 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z830,Z4652,Z830,Z830⟩,⟨Z1752,Z5845,Z1752,Z1752⟩,⟨Z2587,Z6840,Z2587,Z2587⟩,⟨Z3376,Z7408,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,Z7552,(R u65 Z64 65)⟩,⟨(R Z1173 u24 24),Z5055,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2093 121),(R (R Z6210 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7106 u85 85) u128 128),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4092,Z7738,(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),(R Z5309 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2345,(R Z6431 u85 85),Z2345,Z2345⟩,⟨(R u121 Z2975 121),(R (R Z7207 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z752,Z4490,(R Z7848 u128 128),Z752⟩,⟨(R Z1550 u86 86),(R Z5716 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2450,(R (R (R Z6751 u10 10) u74 74) u85 85),Z2450,Z2450⟩,⟨Z3220,Z7299,Z3220,Z3220⟩⟩,⟨⟨Z924,Z4688,Z924,Z924⟩,⟨Z1811,Z5918,Z1811,Z1811⟩,⟨Z2627,Z6869,Z2627,Z2627⟩,⟨Z3460,Z7440,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R Z7588 u85 85),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5108,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2167 u74 74) u108 108),Z6237,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7141,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z618,Z4148,Z7763,Z618⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨Z2371,Z6545,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R (R Z7226 u10 10) u74 74) u85 85) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z776,(R Z4540 u120 120),Z776,Z776⟩,⟨(R u91 Z1590 91),(R Z5760 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),Z6782,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3272,(R Z7329 u85 85),Z3272,Z3272⟩⟩,⟨⟨(R u91 Z982 91),Z4905,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1865 u108 108),Z6008,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2658,(R (R Z7039 u10 10) u74 74),Z2658,Z2658⟩,⟨Z3524,Z7466,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3823,(R Z7607 u85 85),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1358 u74 74),Z5141,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2224 44),(R Z6300 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2884 u24 24),Z7170,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z671,Z4226,Z7789,Z671⟩,⟨(R u22 Z1502 22),Z5591,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2404,Z6616,Z2404,Z2404⟩,⟨(R u121 Z3132 121),(R (R Z7255 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4584 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u88 Z1640 88),(R (R Z5779 u36 36) u120 120),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2567,Z6803,Z2567,Z2567⟩,⟨Z3290,Z7385,Z3290,Z3290⟩⟩,⟨⟨(R u88 Z1026 88),(R Z4969 u36 36),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1901 101),Z6134,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2689,Z7059,Z2689,Z2689⟩,⟨Z3575,(R Z7488 u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7529,(R u65 Z23 65)⟩,⟨(R u22 (R u6 Z1112 6) 22),Z5021,(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨Z2011,(R (R Z6190 u10 10) u74 74),Z2011,Z2011⟩,⟨(R u22 Z2762 22),Z7092,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z443 65),Z3881,Z7691,(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),(R Z5187 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z6391,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2947 57),(R (R Z7193 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,Z4428,Z7833,Z726⟩,⟨Z1529,(R Z5659 u120 120),Z1529,Z1529⟩,⟨Z2438,(R Z6712 u128 128),Z2438,Z2438⟩,⟨Z3194,(R (R Z7284 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨Z883,Z4662,Z883,Z883⟩,⟨Z1759,Z5850,Z1759,Z1759⟩,⟨Z2591,Z6845,Z2591,Z2591⟩,⟨Z3384,(R Z7413 u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z7558,Z88⟩,⟨(R u88 Z1183 88),Z5066,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u121 Z2106 121),(R (R Z6218 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2813,Z7124,Z2813,Z2813⟩⟩,⟨⟨Z565,(R Z4108 u120 120),Z7744,Z565⟩,⟨(R u27 Z1404 27),(R Z5375 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2353 u38 38),(R Z6435 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7212 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z759,Z4508,(R Z7852 u128 128),Z759⟩,⟨(R u27 Z1554 27),Z5735,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2454 44),(R (R Z6756 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3257,(R Z7307 u85 85),Z3257,Z3257⟩⟩,⟨⟨(R Z931 u86 86),Z4700,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1815,(R Z5950 u128 128),Z1815,Z1815⟩,⟨Z2641,(R Z6873 u128 128),Z2641,Z2641⟩,⟨Z3470,Z7448,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7593 u85 85),Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5121,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2172 44),Z6261,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2858 u103 103),(R Z7151 u128 128),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z639 u5 5),Z4158,(R Z7768 u128 128),(R Z639 u5 5)⟩,⟨Z1470,Z5509,Z1470,Z1470⟩,⟨Z2377,Z6569,Z2377,Z2377⟩,⟨Z3074,(R (R Z7242 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z781,Z4550,Z781,Z781⟩,⟨(R u91 Z1597 91),(R Z5765 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),Z6787,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3276,Z7354,Z3276,Z3276⟩⟩,⟨⟨Z999,Z4912,Z999,Z999⟩,⟨(R Z1869 u108 108),Z6020,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2668 u36 36),(R (R Z7044 u10 10) u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,Z7476,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3829,(R (R Z7611 u85 85) u128 128),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1367 27),(R (R Z5153 u36 36) u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u44 Z2230 44),Z6317,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2930 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4272,Z7794,(R u6 Z680 6)⟩,⟨Z1506,Z5596,Z1506,Z1506⟩,⟨Z2411,Z6657,Z2411,Z2411⟩,⟨(R u121 Z3142 121),(R (R Z7261 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z810,Z4596,Z810,Z810⟩,⟨(R u88 Z1649 88),(R (R Z5785 u36 36) u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2573,(R Z6808 u85 85),Z2573,Z2573⟩,⟨Z3327,Z7390,Z3327,Z3327⟩⟩,⟨⟨Z1030,Z4980,Z1030,Z1030⟩,⟨(R u101 Z1932 101),Z6158,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2696 u120 120),Z7071,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3587,(R Z7493 u85 85),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7534,(R u65 Z27 65)⟩,⟨Z1148,Z5033,Z1148,Z1148⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6195 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2774 u38 38),(R Z7097 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z4050,Z7699,(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z5191,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),(R Z6406 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2951 57),(R (R Z7198 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z732,Z4448,Z7837,Z732⟩,⟨Z1536,(R Z5671 u36 36),Z1536,Z1536⟩,⟨(R u44 Z2442 44),Z6739,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3204,(R (R Z7288 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨(R u22 Z896 22),Z4670,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1763,Z5854,Z1763,Z1763⟩,⟨Z2597,Z6851,Z2597,Z2597⟩,⟨Z3390,(R Z7418 u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7565 u128 128),(R u1 Z92 1)⟩,⟨(R Z1200 u85 85),Z5077,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2128 44),(R (R Z6222 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2824,Z7131,Z2824,Z2824⟩⟩,⟨⟨(R Z586 u10 10),Z4122,Z7754,(R Z586 u10 10)⟩,⟨(R u91 Z1423 91),(R Z5379 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2358,(R (R Z6448 u85 85) u128 128),Z2358,Z2358⟩,⟨Z2998,(R (R (R Z7217 u10 10) u74 74) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z765,Z4520,Z765,Z765⟩,⟨(R u27 Z1564 27),(R Z5748 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2470,(R (R Z6761 u10 10) u74 74),Z2470,Z2470⟩,⟨(R Z3262 u128 128),Z7317,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z935 u86 86),(R Z4712 u120 120),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1848,(R (R Z5964 u10 10) u74 74),Z1848,Z1848⟩,⟨Z2646,(R Z6877 u128 128),Z2646,Z2646⟩,⟨Z3495,(R Z7452 u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3780,(R Z7597 u85 85),(R (R Z165 u2 2) u36 36)⟩,⟨Z1329,Z5127,Z1329,Z1329⟩,⟨Z2207,Z6273,Z2207,Z2207⟩,⟨Z2864,Z7161,Z2864,Z2864⟩⟩,⟨⟨Z647,(R Z4174 u120 120),Z7774,Z647⟩,⟨Z1489,(R Z5548 u36 36),Z1489,Z1489⟩,⟨Z2381,Z6578,Z2381,Z2381⟩,⟨(R Z3102 u108 108),(R (R Z7246 u10 10) u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z789,(R Z4564 u36 36),Z789,Z789⟩,⟨Z1625,(R (R Z5770 u36 36) u120 120),Z1625,Z1625⟩,⟨Z2541,Z6791,Z2541,Z2541⟩,⟨Z3280,Z7362,Z3280,Z3280⟩⟩,⟨⟨Z1009,Z4930,Z1009,Z1009⟩,⟨(R u37 Z1885 37),(R (R Z6101 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2675,(R (R Z7049 u10 10) u74 74),Z2675,Z2675⟩,⟨Z3542,Z7480,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3837,(R Z7621 u85 85),(R u72 Z334 72)⟩,⟨(R u27 Z1375 27),Z5158,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u44 Z2239 44),Z6333,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2934 121),(R (R Z7179 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u6 Z691 6),Z4292,Z7805,(R u6 Z691 6)⟩,⟨Z1510,Z5605,Z1510,Z1510⟩,⟨Z2420,(R Z6669 u128 128),Z2420,Z2420⟩,⟨(R u121 Z3150 121),(R (R Z7266 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z816,Z4616,Z816,Z816⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5793,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2579,(R Z6813 u85 85),Z2579,Z2579⟩,⟨Z3351,(R Z7398 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u88 Z1034 88),(R Z5002 u36 36),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1937 101),(R (R Z6170 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2703 37),Z7076,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3595,(R Z7498 u85 85),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,Z7518,(R u1 Z11 1)⟩,⟨(R u22 Z1051 22),(R Z5014 u36 36),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u37 Z1962 37),(R (R Z6179 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2729 101),(R Z7082 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z388 72),Z3862,(R Z7627 u85 85),(R u72 Z388 72)⟩,⟨(R u91 Z1380 91),Z5175,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6369,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2940 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z713,(R Z4384 u36 36),(R Z7811 u128 128),Z713⟩,⟨(R u22 Z1515 22),(R Z5634 u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2430 u103 103),Z6684,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3173,(R (R (R Z7271 u10 10) u74 74) u128 128),Z3173,Z3173⟩⟩,⟨⟨(R u72 Z821 72),Z4644,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5840,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2584,Z6829,Z2584,Z2584⟩,⟨Z3372,Z7405,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z7542,(R u65 Z32 65)⟩,⟨Z1168,Z5041,Z1168,Z1168⟩,⟨(R (R Z2058 u103 103) u120 120),(R (R Z6202 u10 10) u74 74),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z7103 u85 85),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4083 u36 36),Z7735,(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),(R Z5294 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2333,(R Z6420 u85 85),Z2333,Z2333⟩,⟨(R u57 Z2956 57),(R (R Z7204 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z744,Z4472,(R Z7842 u128 128),Z744⟩,⟨(R Z1547 u86 86),(R Z5710 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u44 Z2447 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3210 u128 128),Z7293,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z913,(R Z4680 u120 120),Z913,Z913⟩,⟨Z1791,(R Z5871 u120 120),Z1791,Z1791⟩,⟨Z2621,Z6858,Z2621,Z2621⟩,⟨Z3443,Z7434,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R Z7584 u85 85),(R u65 Z118 65)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),(R Z5084 u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R Z2164 u108 108),(R (R Z6228 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2845,(R Z7136 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4140,Z7759,(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),Z5402,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,Z6525,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7223 u10 10) u74 74) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z773,Z4532,Z773,Z773⟩,⟨(R u91 Z1584 91),(R Z5754 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2485 u128 128),Z6774,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3269,(R Z7326 u85 85),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z973 91),Z4728,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1857,Z5997,Z1857,Z1857⟩,⟨Z2652,(R Z6883 u128 128),Z2652,Z2652⟩,⟨Z3517,Z7463,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z191,Z3803,(R Z7603 u85 85),Z191⟩,⟨Z1355,Z5136,Z1355,Z1355⟩,⟨(R Z2220 u108 108),Z6293,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2873,Z7167,Z2873,Z2873⟩⟩,⟨⟨Z668,Z4210,Z7785,Z668⟩,⟨(R Z1499 u85 85),Z5571,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2399,(R Z6600 u128 128),Z2399,Z2399⟩,⟨(R u57 Z3112 57),(R (R Z7252 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4576 u36 36) u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1631 u24 24),(R (R Z5775 u36 36) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2557,Z6798,Z2557,Z2557⟩,⟨Z3285,Z7375,Z3285,Z3285⟩⟩,⟨⟨Z1018,(R Z4948 u120 120),Z1018,Z1018⟩,⟨(R u101 Z1893 101),Z6114,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2683,(R Z7055 u85 85),Z2683,Z2683⟩,⟨Z3570,(R Z7485 u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7523,(R u65 Z20 65)⟩,⟨(R u22 Z1102 22),(R Z5018 u36 36),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u37 Z1972 37),(R (R (R Z6183 u10 10) u74 74) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2740 101),Z7087,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3874,(R (R Z7631 u85 85) u128 128),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u91 Z1384 91),Z5180,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6385,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2944 121),(R (R (R Z7189 u10 10) u74 74) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4416,Z7815,(R (R Z722 u70 70) u74 74)⟩,⟨(R u22 Z1520 22),(R Z5647 u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2435,Z6696,Z2435,Z2435⟩,⟨Z3181,(R (R Z7281 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z859 65),(R Z4658 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1753,(R Z5847 u120 120),Z1753,Z1753⟩,⟨Z2588,Z6842,Z2588,Z2588⟩,⟨Z3378,Z7409,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,Z7554,(R u65 Z65 65)⟩,⟨(R u88 Z1180 88),Z5062,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u121 Z2096 121),(R (R Z6211 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2806,Z7118,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z4094,(R Z7740 u128 128),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z5340,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2348,(R Z6432 u85 85),Z2348,Z2348⟩,⟨(R u121 Z2976 121),(R (R Z7209 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z753,(R Z4500 u120 120),Z7849,Z753⟩,⟨(R Z1551 u86 86),Z5718,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2451,(R (R Z6753 u10 10) u74 74),Z2451,Z2451⟩,⟨Z3233,Z7301,Z3233,Z3233⟩⟩,⟨⟨Z925,Z4690,Z925,Z925⟩,⟨(R Z1812 u103 103),Z5922,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2630,Z6870,Z2630,Z2630⟩,⟨Z3463,Z7442,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R Z7589 u85 85),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5115,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2168 u74 74),(R Z6241 u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7142,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z619,(R Z4150 u36 36),Z7764,Z619⟩,⟨Z1455,(R Z5408 u120 120),Z1455,Z1455⟩,⟨Z2373,Z6547,Z2373,Z2373⟩,⟨Z3052,(R (R Z7238 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z777,Z4542,Z777,Z777⟩,⟨(R u91 Z1591 91),(R Z5761 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),Z6783,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3273,Z7343,Z3273,Z3273⟩⟩,⟨⟨Z985,Z4908,Z985,Z985⟩,⟨(R Z1866 u108 108),Z6010,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2660,(R (R (R Z7040 u10 10) u74 74) u85 85),Z2660,Z2660⟩,⟨Z3527,(R Z7467 u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z300,Z3824,(R Z7608 u85 85),Z300⟩,⟨(R u27 Z1362 27),(R Z5144 u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u44 Z2226 44),Z6305,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2885 u24 24),(R Z7171 u128 128),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u6 Z673 6),(R Z4240 u120 120),(R Z7790 u128 128),(R u6 Z673 6)⟩,⟨Z1503,Z5592,Z1503,Z1503⟩,⟨Z2406,Z6621,Z2406,Z2406⟩,⟨(R u121 Z3136 121),(R (R (R Z7256 u10 10) u74 74) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u72 Z805 72),(R Z4586 u36 36),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u88 Z1643 88),(R Z5780 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2568,Z6804,Z2568,Z2568⟩,⟨Z3317,(R Z7387 u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u88 Z1027 88),Z4972,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1902 101),Z6136,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2693,(R Z7067 u128 128),Z2693,Z2693⟩,⟨Z3577,(R Z7490 u85 85),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7530 u128 128),(R u65 Z24 65)⟩,⟨(R u22 (R u6 Z1114 6) 22),Z5022,(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨Z2019,(R (R Z6191 u10 10) u74 74),Z2019,Z2019⟩,⟨Z2764,Z7093,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3884,Z7693,(R u65 Z447 65)⟩,⟨(R u91 Z1389 91),(R Z5188 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z6393,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2948 57),(R (R Z7194 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z728,(R Z4432 u36 36),Z7834,Z728⟩,⟨Z1530,Z5661,Z1530,Z1530⟩,⟨Z2439,(R (R Z6731 u10 10) u74 74),Z2439,Z2439⟩,⟨Z3201,(R (R Z7285 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u22 Z888 22),Z4663,(R u22 Z888 22),(R u22 Z888 22)⟩,⟨Z1760,Z5851,Z1760,Z1760⟩,⟨Z2592,Z6846,Z2592,Z2592⟩,⟨Z3385,(R Z7414 u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,Z7559,(R u1 Z89 1)⟩,⟨(R u88 Z1184 88),Z5070,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2112,(R (R Z6219 u10 10) u74 74),Z2112,Z2112⟩,⟨Z2815,Z7126,Z2815,Z2815⟩⟩,⟨⟨(R u44 Z574 44),Z4110,Z7745,(R u44 Z574 44)⟩,⟨Z1420,(R Z5376 u36 36),Z1420,Z1420⟩,⟨(R Z2354 u38 38),(R Z6441 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7213 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,Z4512,Z760,Z760⟩,⟨(R u27 Z1558 27),Z5736,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,(R (R Z6758 u10 10) u74 74),Z2455,Z2455⟩,⟨(R Z3258 u128 128),Z7309,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z932 u86 86),Z4704,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1817 u103 103),(R (R Z5961 u10 10) u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2642,Z6874,Z2642,Z2642⟩,⟨Z3471,Z7449,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3763,(R Z7594 u85 85),(R (R Z162 u2 2) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5123 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2175 44),Z6264,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2860,Z7158,Z2860,Z2860⟩⟩,⟨⟨(R Z640 u5 5),Z4160,Z7770,(R Z640 u5 5)⟩,⟨Z1476,Z5510,Z1476,Z1476⟩,⟨Z2378,Z6570,Z2378,Z2378⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7243 u10 10) u74 74),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z783,Z4552,Z783,Z783⟩,⟨(R u91 Z1598 91),(R Z5767 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z6788,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3277,Z7356,Z3277,Z3277⟩⟩,⟨⟨Z1003,Z4914,Z1003,Z1003⟩,⟨(R Z1870 u108 108),Z6022,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2670 u36 36),(R (R Z7045 u10 10) u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3538,Z7477,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3830,(R Z7618 u85 85),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1368 27),(R Z5154 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2233 44),Z6318,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2931 121),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u6 Z685 6),(R Z4274 u36 36),(R Z7795 u128 128),(R u6 Z685 6)⟩,⟨Z1507,Z5599,Z1507,Z1507⟩,⟨Z2414,Z6658,Z2414,Z2414⟩,⟨(R u121 Z3143 121),(R (R Z7262 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4598,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1655 u128 128),(R Z5787 u36 36),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2574,(R Z6809 u85 85),Z2574,Z2574⟩,⟨Z3337,Z7393,Z3337,Z3337⟩⟩,⟨⟨Z1031,(R Z4981 u36 36),Z1031,Z1031⟩,⟨(R u101 Z1933 101),(R Z6166 u128 128),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2697,Z7072,Z2697,Z2697⟩,⟨Z3589,(R Z7495 u85 85),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z7536,(R u65 Z28 65)⟩,⟨Z1160,Z5037,Z1160,Z1160⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6196 u10 10) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2784,(R Z7098 u85 85),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z522 27),Z4052,Z7719,(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z5192,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),(R Z6407 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2952 57),(R (R Z7199 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z733,(R Z4456 u120 120),Z7838,Z733⟩,⟨Z1538,(R Z5689 u120 120),Z1538,Z1538⟩,⟨Z2443,Z6744,Z2443,Z2443⟩,⟨(R Z3205 u128 128),(R (R (R Z7289 u10 10) u74 74) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z898,Z4671,Z898,Z898⟩,⟨Z1765,(R Z5857 u120 120),Z1765,Z1765⟩,⟨Z2600,Z6852,Z2600,Z2600⟩,⟨Z3403,(R Z7419 u85 85),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3726,(R Z7566 u128 128),(R u1 Z99 1)⟩,⟨(R u88 Z1232 88),(R Z5078 u36 36),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 Z2129 44),(R (R Z6223 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2827,Z7132,Z2827,Z2827⟩⟩,⟨⟨Z608,Z4124,Z7755,Z608⟩,⟨(R u91 Z1424 91),(R Z5381 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,Z6493,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7218 u10 10) u74 74) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,Z4524,Z768,Z768⟩,⟨(R u27 Z1565 27),(R Z5749 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2476,(R (R Z6762 u10 10) u74 74),Z2476,Z2476⟩,⟨Z3263,Z7318,Z3263,Z3263⟩⟩,⟨⟨(R u27 Z941 27),(R Z4716 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1850,(R Z5978 u85 85),Z1850,Z1850⟩,⟨Z2647,Z6878,Z2647,Z2647⟩,⟨Z3508,Z7457,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3784,(R Z7599 u85 85),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R Z1330 u10 10),(R Z5128 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2211,Z6277,Z2211,Z2211⟩,⟨Z2865,(R Z7162 u128 128),Z2865,Z2865⟩⟩,⟨⟨Z650,Z4178,(R Z7775 u128 128),Z650⟩,⟨(R Z1494 u85 85),(R Z5550 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2382,Z6589,Z2382,Z2382⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R (R Z7247 u10 10) u74 74) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z790,(R Z4568 u36 36),Z790,Z790⟩,⟨(R Z1627 u24 24),(R Z5771 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2544,(R Z6792 u128 128),Z2544,Z2544⟩,⟨Z3281,Z7366,Z3281,Z3281⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4933 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6102 u10 10) u74 74),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2676,(R (R Z7050 u10 10) u74 74),Z2676,Z2676⟩,⟨Z3563,Z7481,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z352 u103 103),Z3839,(R (R Z7622 u85 85) u128 128),(R Z352 u103 103)⟩,⟨(R u27 Z1376 27),Z5165,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u44 Z2242 44),(R Z6348 u128 128),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2935 121),(R (R Z7180 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4300 u120 120),Z7806,(R Z694 u10 10)⟩,⟨(R u22 Z1511 22),Z5606,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2421,(R Z6670 u128 128),Z2421,Z2421⟩,⟨Z3155,(R (R Z7267 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨(R u72 Z817 72),Z4624,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5799,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2580,(R Z6814 u85 85),Z2580,Z2580⟩,⟨Z3352,Z7400,Z3352,Z3352⟩⟩,⟨⟨Z1039,Z5005,Z1039,Z1039⟩,⟨(R u101 Z1939 101),(R (R Z6173 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2714 37),Z7077,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3603,(R Z7499 u85 85),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3617,Z7519,(R u1 Z16 1)⟩,⟨(R Z1068 u5 5),(R Z5015 u36 36),(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u37 Z1969 37),(R (R Z6180 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2732 101),Z7084,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3864,(R Z7628 u85 85),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1381 91),Z5176,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z6370,Z2276,Z2276⟩,⟨(R u121 Z2941 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4398,Z7812,(R (R Z718 u70 70) u74 74)⟩,⟨Z1516,Z5635,Z1516,Z1516⟩,⟨(R Z2432 u103 103),Z6689,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3174,(R (R Z7278 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨(R u72 Z823 72),Z4650,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5842,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2585,Z6835,Z2585,Z2585⟩,⟨Z3373,Z7406,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,Z7543,(R u65 Z33 65)⟩,⟨(R Z1169 u24 24),(R Z5051 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u57 Z2067 57),(R (R Z6204 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z7104 u85 85),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4084 u36 36),Z7736,(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z5295,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2336,(R Z6425 u85 85),Z2336,Z2336⟩,⟨(R u121 Z2973 121),(R (R Z7205 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z747,(R Z4474 u36 36),(R Z7845 u128 128),Z747⟩,⟨(R Z1548 u86 86),(R (R Z5713 u36 36) u120 120),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u44 Z2448 44),(R (R Z6749 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3211,Z7296,Z3211,Z3211⟩⟩,⟨⟨Z918,Z4682,Z918,Z918⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨Z2623,Z6861,Z2623,Z2623⟩,⟨Z3452,Z7435,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3745,(R Z7585 u85 85),(R u65 Z125 65)⟩,⟨Z1254,Z5085,Z1254,Z1254⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R (R Z6230 u10 10) u74 74) u128 128),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨Z2847,Z7139,Z2847,Z2847⟩⟩,⟨⟨(R Z616 u108 108),Z4144,Z7760,(R Z616 u108 108)⟩,⟨(R u91 Z1430 91),Z5403,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2369,Z6536,Z2369,Z2369⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7224 u10 10) u74 74) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z774,Z4536,Z774,Z774⟩,⟨(R u91 Z1585 91),(R (R Z5757 u36 36) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2486 u108 108) u128 128),Z6776,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨Z3270,(R Z7327 u85 85),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1860,Z5998,Z1860,Z1860⟩,⟨Z2654,(R (R Z7037 u10 10) u74 74),Z2654,Z2654⟩,⟨Z3519,Z7464,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3811,(R (R Z7604 u85 85) u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1356 u74 74),Z5137,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2221 u108 108),Z6296,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2876,Z7168,Z2876,Z2876⟩⟩,⟨⟨Z669,Z4212,(R Z7786 u128 128),Z669⟩,⟨Z1500,Z5587,Z1500,Z1500⟩,⟨Z2401,Z6613,Z2401,Z2401⟩,⟨(R u57 Z3117 57),(R (R Z7253 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4578 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1632 u24 24),(R Z5776 u36 36),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2560,Z6800,Z2560,Z2560⟩,⟨Z3288,Z7383,Z3288,Z3288⟩⟩,⟨⟨Z1019,Z4949,Z1019,Z1019⟩,⟨(R u101 Z1898 101),(R Z6118 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2687,Z7057,Z2687,Z2687⟩,⟨Z3572,Z7486,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7525,(R u65 Z21 65)⟩,⟨(R u22 (R u6 Z1103 6) 22),(R Z5019 u36 36),(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R u37 Z1973 37),(R (R (R Z6184 u10 10) u74 74) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2748 u85 85),Z7089,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z3875,(R (R Z7632 u85 85) u128 128),(R u72 (R Z401 u70 70) 72)⟩,⟨(R u91 Z1385 91),(R Z5183 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z6386,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2945 121),(R (R Z7191 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4420,(R Z7816 u128 128),(R (R Z723 u70 70) u74 74)⟩,⟨Z1523,(R Z5648 u120 120),Z1523,Z1523⟩,⟨(R u44 Z2436 44),(R Z6697 u128 128),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3192,(R (R (R Z7282 u10 10) u74 74) u128 128),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z866 65),(R Z4659 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1754,(R Z5848 u120 120),Z1754,Z1754⟩,⟨Z2589,Z6843,Z2589,Z2589⟩,⟨Z3380,(R Z7410 u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7555,(R u65 Z71 65)⟩,⟨(R u88 Z1181 88),(R Z5063 u36 36),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2100 121),(R (R Z6212 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2808,Z7119,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z558 91),Z4096,Z7742,(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),Z5360,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2350 u38 38),(R Z6433 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z7210 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z754,Z4502,(R Z7850 u128 128),Z754⟩,⟨(R Z1552 u86 86),Z5732,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u44 Z2452 44),(R (R Z6754 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3251,Z7303,Z3251,Z3251⟩⟩,⟨⟨Z929,Z4692,Z929,Z929⟩,⟨(R Z1813 u103 103),Z5938,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2632,Z6871,Z2632,Z2632⟩,⟨Z3465,Z7445,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3752,(R Z7591 u85 85),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5116,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6249,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7144 u128 128),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z621,Z4154,(R Z7765 u128 128),Z621⟩,⟨Z1468,Z5409,Z1468,Z1468⟩,⟨Z2374,Z6556,Z2374,Z2374⟩,⟨(R u44 Z3069 44),(R (R Z7239 u10 10) u74 74),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z778,Z4544,Z778,Z778⟩,⟨(R u91 Z1592 91),(R Z5763 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2499 57),Z6784,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3274,Z7347,Z3274,Z3274⟩⟩,⟨⟨Z989,Z4910,Z989,Z989⟩,⟨Z1867,Z6016,Z1867,Z1867⟩,⟨Z2662,(R (R Z7042 u10 10) u74 74),Z2662,Z2662⟩,⟨Z3530,Z7474,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z317,Z3826,(R Z7609 u85 85),Z317⟩,⟨(R u27 Z1363 27),Z5145,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2227 44),Z6309,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2928 57),(R Z7172 u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z674,Z4248,Z7792,Z674⟩,⟨Z1504,(R Z5594 u120 120),Z1504,Z1504⟩,⟨Z2407,Z6624,Z2407,Z2407⟩,⟨(R u121 Z3137 121),(R (R Z7257 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z806,(R Z4588 u36 36),Z806,Z806⟩,⟨Z1644,(R (R Z5783 u36 36) u120 120),Z1644,Z1644⟩,⟨Z2570,(R Z6805 u128 128),Z2570,Z2570⟩,⟨Z3321,Z7388,Z3321,Z3321⟩⟩,⟨⟨(R u88 Z1028 88),Z4974,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u101 Z1903 101),Z6146,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2694 u120 120),Z7068,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3579,(R Z7491 u85 85),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7531,(R u65 Z25 65)⟩,⟨(R u22 (R u6 Z1115 6) 22),Z5026,(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6193 u10 10) u74 74),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u22 Z2766 22),(R Z7094 u128 128),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3890,Z7694,(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),(R Z5189 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z6395,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2949 57),(R (R Z7196 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z729,Z4444,Z7835,Z729⟩,⟨Z1532,(R Z5665 u36 36),Z1532,Z1532⟩,⟨(R u44 Z2440 44),Z6734,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3202,(R (R (R Z7286 u10 10) u74 74) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u22 Z890 22),Z4664,(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z1761,Z5852,Z1761,Z1761⟩,⟨Z2593,(R Z6847 u128 128),Z2593,Z2593⟩,⟨Z3386,(R Z7415 u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R Z7560 u128 128),(R u1 Z90 1)⟩,⟨Z1193,Z5075,Z1193,Z1193⟩,⟨Z2117,(R (R Z6220 u10 10) u74 74),Z2117,Z2117⟩,⟨Z2819,Z7128,Z2819,Z2819⟩⟩,⟨⟨(R u44 Z583 44),Z4112,Z7746,(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),(R Z5377 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),(R Z6443 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2981 121),(R (R (R Z7214 u10 10) u74 74) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,(R Z4514 u36 36),Z761,Z761⟩,⟨(R u27 Z1559 27),Z5737,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2463,(R (R Z6759 u10 10) u74 74),Z2463,Z2463⟩,⟨(R Z3259 u128 128),Z7310,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z933,Z4708,Z933,Z933⟩,⟨Z1845,(R (R Z5962 u10 10) u74 74),Z1845,Z1845⟩,⟨Z2644,Z6875,Z2644,Z2644⟩,⟨Z3472,Z7450,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3775,(R Z7595 u85 85),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5124,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2179 44),Z6269,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2861,Z7159,Z2861,Z2861⟩⟩,⟨⟨(R Z642 u5 5),Z4162,Z7771,(R Z642 u5 5)⟩,⟨Z1477,(R Z5532 u36 36),Z1477,Z1477⟩,⟨Z2379,Z6571,Z2379,Z2379⟩,⟨(R Z3100 u128 128),(R (R Z7244 u10 10) u74 74),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z784,(R Z4556 u36 36),Z784,Z784⟩,⟨Z1606,(R Z5768 u36 36),Z1606,Z1606⟩,⟨(R u121 Z2529 121),Z6789,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3278,Z7357,Z3278,Z3278⟩⟩,⟨⟨Z1004,Z4918,Z1004,Z1004⟩,⟨(R u37 Z1879 37),Z6024,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2672 u36 36),(R (R Z7047 u10 10) u74 74),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3539,(R Z7478 u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3832,(R Z7619 u85 85),(R u72 Z331 72)⟩,⟨(R u27 Z1369 27),(R Z5155 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u44 Z2235 44),Z6319,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2932 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u6 Z686 6),(R Z4276 u36 36),Z7803,(R u6 Z686 6)⟩,⟨(R u22 Z1508 22),Z5601,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2415,Z6665,Z2415,Z2415⟩,⟨(R u121 Z3144 121),(R (R Z7263 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u72 Z812 72),(R Z4608 u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5788 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2577,(R Z6810 u85 85),Z2577,Z2577⟩,⟨Z3339,(R Z7394 u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u88 Z1032 88),Z4984,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1934 101),(R Z6168 u128 128),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2699 u120 120),Z7073,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3591,(R Z7496 u85 85),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3647,Z7537,(R u65 Z29 65)⟩,⟨Z1162,(R Z5038 u120 120),Z1162,Z1162⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z6198 u10 10) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2796,(R Z7099 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),Z4054,Z7721,(R u27 Z531 27)⟩,⟨Z1394,Z5261,Z1394,Z1394⟩,⟨(R u101 Z2322 101),(R Z6408 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2953 57),(R (R Z7200 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z734,Z4460,(R Z7839 u128 128),Z734⟩,⟨Z1539,Z5692,Z1539,Z1539⟩,⟨Z2444,Z6745,Z2444,Z2444⟩,⟨(R Z3206 u128 128),(R (R Z7290 u10 10) u74 74),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u22 Z901 22),Z4672,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1786 u36 36),(R Z5863 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2604,Z6853,Z2604,Z2604⟩,⟨Z3405,(R Z7420 u85 85),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3727,(R Z7578 u85 85),(R u1 Z101 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5081,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2142 u10 10),(R (R Z6224 u10 10) u74 74),(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨Z2829,Z7133,Z2829,Z2829⟩⟩,⟨⟨(R Z612 u74 74),Z4126,Z7756,(R Z612 u74 74)⟩,⟨(R u91 Z1426 91),(R Z5399 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2362,Z6495,Z2362,Z2362⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7219 u10 10) u74 74) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z4526,Z770,Z770⟩,⟨(R u27 Z1570 27),Z5750,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R (R Z6763 u10 10) u74 74) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3265,(R Z7322 u85 85),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z945 27),(R Z4720 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1851,Z5986,Z1851,Z1851⟩,⟨Z2648,Z6879,Z2648,Z2648⟩,⟨Z3509,Z7458,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3786,(R Z7600 u85 85),(R u72 Z184 72)⟩,⟨(R Z1331 u10 10),Z5131,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2214,Z6282,Z2214,Z2214⟩,⟨Z2867,Z7163,Z2867,Z2867⟩⟩,⟨⟨Z656,Z4180,Z7782,Z656⟩,⟨(R Z1495 u85 85),(R Z5568 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2389,Z6591,Z2389,Z2389⟩,⟨Z3105,(R (R Z7248 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z793,(R Z4570 u36 36),Z793,Z793⟩,⟨(R Z1628 u24 24),(R Z5772 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2553,(R Z6793 u85 85),Z2553,Z2553⟩,⟨Z3282,Z7367,Z3282,Z3282⟩⟩,⟨⟨Z1013,(R Z4942 u36 36),Z1013,Z1013⟩,⟨(R u101 Z1890 101),(R (R Z6104 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2677,(R (R Z7051 u10 10) u74 74),Z2677,Z2677⟩,⟨Z3564,(R Z7482 u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z3854,(R Z7623 u85 85),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u27 Z1377 27),Z5172,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6349 u85 85),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2937 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z700,Z4304,(R Z7807 u128 128),Z700⟩,⟨Z1512,(R Z5610 u36 36),Z1512,Z1512⟩,⟨Z2424,Z6678,Z2424,Z2424⟩,⟨Z3158,(R (R Z7268 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z818 72),Z4626,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5813 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2581,(R Z6815 u85 85),Z2581,Z2581⟩,⟨Z3353,Z7401,Z3353,Z3353⟩⟩,⟨⟨(R u22 Z1043 22),(R Z5008 u120 120),(R u22 Z1043 22),(R u22 Z1043 22)⟩,⟨(R u37 Z1959 37),(R (R Z6174 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2716 37),Z7078,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3613,(R (R Z7500 u85 85) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35777 ok35777)
