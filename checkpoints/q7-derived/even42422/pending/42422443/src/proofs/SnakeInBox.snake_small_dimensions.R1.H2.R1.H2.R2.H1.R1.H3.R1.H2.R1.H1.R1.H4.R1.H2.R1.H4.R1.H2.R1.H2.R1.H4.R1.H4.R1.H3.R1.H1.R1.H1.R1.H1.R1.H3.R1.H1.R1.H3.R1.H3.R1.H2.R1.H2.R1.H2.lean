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
private def s30782 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 892989) (lf 8264952085320225423400) (lf 892989) (lf 892989)) (node (lf 14295916691) (lf 936823494652805128) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 8707863089876363362336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14027071631) (lf 1144021518340046878) (lf 14027071631) (lf 14027071631)) (node (lf 2023591) (lf 9150621013826612281444) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 8117306060842591354894) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 1044956066809085994) (lf 8523849851) (lf 8523849851))) (node (node (lf 990895282853224602) (lf 138551888470140) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1135012671898730652) (lf 891797393312735258) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15504023779) (lf 108862657576996) (lf 15504023779) (lf 15504023779)) (node (lf 3162371) (lf 8707908158857985982556) (lf 3162371) (lf 3162371))) (node (node (lf 6778331173) (lf 8265006119719660945432) (lf 6778331173) (lf 6778331173)) (node (lf 1035945575462789314) (lf 1112518863486812228) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642281) (lf 990876586591207450) (lf 66528037642281) (lf 66528037642281)) (lf 3309881))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 1116985074618597416) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154714497220) (lf 8191246156226359771144) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007251) (lf 8117414159328276348964) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 109964250431534) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 1112516660436992008) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 8560136005003482988558) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 14020088513050675347516) (lf 8781541995173441486908) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282395) (lf 1117010368419266646) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 90163376373796) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 107764756545596) (lf 128108474425509) (lf 128108474425509)) (lf 3293453)) (node (node (lf 1026919682362613892) (lf 9150548914451132366872) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 936859236700815496) (lf 1071977664975962163) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1049465172316979368) (lf 8191345245313766752282) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661))) (node (node (node (lf 10134610055) (lf 1026904287253135384) (lf 10134610055) (lf 10134610055)) (node (lf 1466515) (lf 109963645943866) (lf 1466515) (lf 1466515)) (node (lf 8120885333) (lf 90169483231246) (lf 8120885333) (lf 8120885333)) (node (lf 8121131061) (lf 8560226089090658467876) (lf 8121131061) (lf 8121131061))) (node (node (lf 101165808427158) (lf 1135014320561684532) (lf 101165808427158) (lf 101165808427158)) (node (lf 1126004373065261234) (lf 417834) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862815) (lf 8707854072781503954958) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527069) (lf 8560280149878373056580) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1318945) (lf 1117018065000661092) (lf 1318945) (lf 1318945)) (node (lf 12953559225) (lf 103362079457322) (lf 12953559225) (lf 12953559225)) (node (lf 8707908163813707907236) (lf 120959567364166) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440927)) (node (node (lf 57727112224777) (lf 8264925057125391384604) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925259) (lf 90169080578056) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 882793492458586144) (lf 1941613) (lf 1941613)) (lf 3424597))) (node (node (node (lf 7379454317793297612932) (lf 954870333855924252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 974911) (lf 1117015866312949856) (lf 974911) (lf 974911)) (node (lf 8255168603) (lf 8191048001141289992206) (lf 8255168603) (lf 8255168603)) (node (lf 16443416757) (lf 990899676335603754) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618172539877081226) (lf 1035935129564659776) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389140541) (lf 14764703795) (lf 8389140541) (lf 8389140541)) (node (lf 6510321697) (lf 129752707727386) (lf 6510321697) (lf 6510321697)) (node (lf 9408965512754617893054) (lf 8781641079862801956934) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805829785) (lf 7822122132363240767512) (lf 10805829785) (lf 10805829785)) (node (lf 178126521409602) (lf 882808889044140092) (lf 178126521409602) (lf 178126521409602)) (node (lf 131407143297191) (lf 129757942218856) (lf 131407143297191) (lf 131407143297191)) (lf 3375405)) (node (node (lf 15637881001) (lf 8486511165991677591580) (lf 15637881001) (lf 15637881001)) (node (lf 6375989263) (lf 7231844327605877866504) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574827) (lf 8117450185926272122912) (lf 69826572574827) (lf 69826572574827)) (lf 3424615)))) (node (node (node (node (lf 1161964990027153414) (lf 3424633) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 34637770743823) (lf 1008916278968844328) (lf 34637770743823) (lf 34637770743823)) (node (lf 1744981) (lf 1062924286098227208) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 8781713116566119088160) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1712265) (lf 878307491728326696) (lf 1712265) (lf 1712265)) (node (lf 4362543157) (lf 12013600776) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 846754799298101262) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833403) (lf 1062971565098647594) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022454287) (lf 1026937272601968724) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 1044919782925033498) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 127554355527716) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 8781713156148537688168) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063587) (lf 963880281621315608) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575395639430) (lf 1112503470458011718) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835916005) (lf 7231970438291049119770) (lf 136904835916005) (lf 136904835916005)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 1433769) (lf 8412553066105004310580) (lf 1433769) (lf 1433769)) (node (lf 5839151175) (lf 8707800026287440527368) (lf 5839151175) (lf 5839151175)) (node (lf 2023603) (lf 7305793448880598712356) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 9529876494) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976408625308) (lf 8191237152325639897102) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980599021) (lf 7674737355146901635140) (lf 16980599021) (lf 16980599021))) (node (node (lf 122608365609119) (lf 1026943873429831776) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 1112496871106445348) (lf 17114325151) (lf 17114325151)) (node (lf 134706081112293) (lf 122058407919676) (lf 134706081112293) (lf 134706081112293)) (lf 3244303)) (node (node (lf 6912598055) (lf 9371954879332323426328) (lf 6912598055) (lf 6912598055)) (node (lf 1044949476249731208) (lf 1071978764487606323) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 8781650062872800903194) (lf 1925227) (lf 1925227)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 1116999920173121560) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966136882) (lf 8486511185782886891584) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120885273) (lf 108861181181966) (lf 8120885273) (lf 8120885273)) (node (lf 7852564565) (lf 8781641061171104284708) (lf 7852564565) (lf 7852564565))) (node (node (lf 17044376608787) (lf 954870335869190202) (lf 17044376608787) (lf 17044376608787)) (node (lf 1548349) (lf 12616958003) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479638) (lf 8781650056275731136526) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9335178535360133824700) (lf 8707863109667572662340) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 35736342749209) (lf 126456924340326) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526433) (lf 114354578415658) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 120960238452816) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 11342766245) (lf 8412526031313100505116) (lf 11342766245) (lf 11342766245)) (node (lf 15906513101) (lf 108860778528776) (lf 15906513101) (lf 15906513101)) (node (lf 8389533805) (lf 999887084515049504) (lf 8389533805) (lf 8389533805)) (lf 3277149))) (node (node (node (lf 1171471) (lf 1026906486276390940) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 126457259884646) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 7231844330904412749838) (lf 16846135515) (lf 16846135515)) (node (lf 974935) (lf 1071964470836232234) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 116561655914580) (lf 6241361947) (lf 6241361947)) (node (lf 8389107741) (lf 15570722920) (lf 8389107741) (lf 8389107741)) (node (lf 15101321437) (lf 103364830920736) (lf 15101321437) (lf 15101321437)) (node (lf 17114800353) (lf 8781695123058330501190) (lf 17114800353) (lf 17114800353))) (node (node (lf 12953329821) (lf 9297870665461944008728) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182341) (lf 1071960072789655603) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 6936696432321592819738) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440943)) (node (node (lf 3959808043) (lf 9371954881531346681884) (lf 3959808043) (lf 3959808043)) (node (lf 1513271053890756686) (lf 8707583853505326350344) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 61030076833839) (lf 8781532972581023940640) (lf 61030076833839) (lf 61030076833839)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 11142112669538808283150) (lf 1117002670025932840) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852499029) (lf 8781496930589865377800) (lf 7852499029) (lf 7852499029)) (node (lf 1657386792527921232) (lf 936838887815594020) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10403111059) (lf 1026913083346157608) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 135798813179912) (lf 4362543129) (lf 4362543129)) (node (lf 121510733455517) (lf 990869989521440782) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 1071986461069115434) (lf 16980598971) (lf 16980598971))) (node (node (lf 52229017165839) (lf 1117009268907638868) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228243487) (lf 87964353118240) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971941) (lf 13153894442) (lf 59930430971941) (lf 59930430971941)) (lf 3227913)) (node (node (lf 125906229469349) (lf 109961364242456) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 1044949469739221043) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 7674728324857902694426) (lf 136904835915945) (lf 136904835915945)) (lf 3473729))) (node (node (node (lf 1105927) (lf 878294296514854936) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 9298023803242437673012) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 8781641045777941495816) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 8707745998485074772004) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 109964250480692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 1112519959374577678) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 8117459183229922230286) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 8707755023276515573828) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218043535) (lf 1117015865977405536) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441187619047702560) (lf 990890335318802468) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 134705812644005) (lf 108864805060676) (lf 134705812644005) (lf 134705812644005)) (lf 3391763)) (node (node (lf 11745419399) (lf 8264852999531353325596) (lf 11745419399) (lf 11745419399)) (node (lf 1679555) (lf 1071984266676387944) (lf 1679555) (lf 1679555)) (node (lf 8255266859) (lf 7231862355198526914592) (lf 8255266859) (lf 8255266859)) (lf 3244363))) (node (node (node (lf 145137145552902) (lf 878288799225069596) (lf 145137145552902) (lf 145137145552902)) (node (lf 1098981675520925874) (lf 116561655234644) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120967193) (lf 127552879132686) (lf 8120967193) (lf 8120967193)) (node (lf 16712114405) (lf 882808885621522474) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404368998033204142098) (lf 1035935129162006586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094124085) (lf 13154803780) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 10335109146) (lf 1843297) (lf 1843297)) (node (lf 17114816751) (lf 8117504250012521594950) (lf 17114816751) (lf 17114816751))) (node (node (lf 53328528777241) (lf 136352529055856) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 122053777408042) (lf 565315) (lf 565315)) (node (lf 108203214782563847118798886) (lf 130855843250256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408169)) (node (node (lf 15637749927) (lf 900822190524940316) (lf 15637749927) (lf 15637749927)) (node (lf 5436465223) (lf 127552476479496) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590605) (lf 7231970441589584003104) (lf 139104127590605) (lf 139104127590605)) (lf 3277151))) (node (node (node (lf 1216014783430770703) (lf 878294296917508126) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023609) (lf 8265105231896812109908) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 8191075022739054264334) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 1044943972181000234) (lf 2023639) (lf 2023639))) (node (node (lf 6241624093) (lf 125357748936804) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021045) (lf 15839158380) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321377) (lf 120957017227296) (lf 15101321377) (lf 15101321377)) (node (lf 16980582593) (lf 8707854109065387671632) (lf 16980582593) (lf 16980582593))) (node (node (lf 15101075617) (lf 756688307798474776) (lf 15101075617) (lf 15101075617)) (node (lf 8412670170696942895236) (lf 990899676335603763) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 8560009910810986151962) (lf 66527500755045) (lf 66527500755045)) (lf 3424565)) (node (node (lf 4093992997) (lf 9150620974244193681436) (lf 4093992997) (lf 4093992997)) (node (lf 1513271053890756686) (lf 7231862342004387381256) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110620845065368920025317422) (lf 8560226086891635212320) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 16040452263) (lf 1026913081534218280) (lf 16040452263) (lf 16040452263)) (node (lf 134705007206597) (lf 8191237149027105013768) (lf 134705007206597) (lf 134705007206597)) (node (lf 111830139851395718072385586) (lf 1062939679261016100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 1116999921246863400) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 936847137911209992) (lf 8120639513) (lf 8120639513)) (node (lf 123709890863261) (lf 1071934784022069262) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846119099) (lf 8707746011679214305340) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882882575) (lf 1026938372113596502) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575599) (lf 882793495881351200) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280644) (lf 14898937898) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178765)) (node (node (lf 1026919682362613922) (lf 7896161310237346398232) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912455598217) (lf 1071971067906097203) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 8707755000186771390490) (lf 128108474212521) (lf 128108474212521)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 109964250251288) (lf 4764803079) (lf 4764803079)) (node (lf 417811) (lf 8486511179185817124916) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 8707908112678497615880) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 8191246171619522560036) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 1026927929504596020) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 12013797408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 8117504219226196017166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980549821) (lf 8560226106682844512324) (lf 16980549821) (lf 16980549821))) (node (node (lf 8191210140627843104918) (lf 1035953271707844708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575585) (lf 1071946878650048548) (lf 12953575585) (lf 12953575585)) (node (lf 130307497435301) (lf 127556503011396) (lf 130307497435301) (lf 130307497435301)) (lf 3195163)) (node (node (lf 22542605918217) (lf 8412471988117571960860) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794243) (lf 7305550239107557474312) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 8560027928508030550048) (lf 16846266603) (lf 16846266603)) (lf 3244369))) (node (node (node (lf 11342651529) (lf 864776899690758172) (lf 11342651529) (lf 11342651529)) (node (lf 516153) (lf 1035945575461994582) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 693632410759413774) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 1062952873400696874) (lf 16980549845) (lf 16980549845))) (node (node (lf 6862900449933387776138) (lf 954870336271843392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575925) (lf 16577511494) (lf 4362575925) (lf 4362575925)) (node (lf 6510338129) (lf 114359544709146) (lf 6510338129) (lf 6510338129)) (node (lf 17114587327) (lf 8781587036667273412678) (lf 17114587327) (lf 17114587327))) (node (node (lf 10625756967207516225564) (lf 1144050657881211000) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1728707) (lf 130849266098218) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 130856648556636) (lf 131407277777095) (lf 131407277777095)) (lf 3162411)) (node (node (lf 101716168319113) (lf 8265006121918684200988) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 8191047997842755108872) (lf 6375989319) (lf 6375989319)) (node (lf 138554371817676) (lf 8707709967489032486944) (lf 138554371817676) (lf 138554371817676)) (lf 3424613))) (node (node (node (lf 783713206178758790) (lf 963877533244899358) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564839) (lf 9150593984532266614870) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 6936714440123032567822) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 999913472794427434) (lf 16712114409) (lf 16712114409))) (node (node (lf 121508719730843) (lf 13422690371) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 16577839214) (lf 139101174472861) (lf 139101174472861)) (node (lf 1013431976714698912) (lf 130852622024736) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139654890193088) (lf 8707908152260916215888) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 1017911383462019235) (lf 6862999526919656341528) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027664488512300269574) (lf 999906881429028932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500754985) (lf 8707601877799440515098) (lf 66527500754985) (lf 66527500754985)) (lf 3408183)) (node (node (lf 7315365931) (lf 8486511167091189219358) (lf 7315365931) (lf 7315365931)) (node (lf 5839167571) (lf 8781388844198808289288) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663206) (lf 8560280130087163756576) (lf 139654017663206) (lf 139654017663206)) (lf 3539313))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 1351139265865924644) (lf 900825489865179176) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 14698602707) (lf 990866690986557448) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946257) (lf 8781650066171335786528) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1712271) (lf 878297596123529256) (lf 1712271) (lf 1712271)) (node (lf 2023575) (lf 1117018059967430756) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 8191093037137563779086) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615723) (lf 1062970465587003434) (lf 8389615723) (lf 8389615723))) (node (node (lf 120958896808090) (lf 139651400097918) (lf 120958896808090) (lf 120958896808090)) (node (lf 1135011022429913244) (lf 936833390257528858) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15772459235) (lf 114360215797796) (lf 15772459235) (lf 15772459235)) (node (lf 3227907) (lf 8781713149551467921500) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 864774698855563288) (lf 55528894308389) (lf 55528894308389)) (node (lf 963880284776317062) (lf 1112519962998456388) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282196226605860044900) (lf 999883785980166170) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326265))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 6862999539014284247086) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364932) (lf 8560181037701221892104) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007219) (lf 8560136017098110894116) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 1026916381881040942) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 1062947927477813256) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 7305793436785970806798) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020088513050675216444) (lf 8560280145480326545468) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 122606352326811) (lf 1135024766928781398) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325179) (lf 846766893926080548) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681093) (lf 108864268189756) (lf 130307497681093) (lf 130307497681093)) (lf 3326221)) (node (node (lf 1368103) (lf 8486511163792654336024) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 1112516666208354398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 8560280126788628873242) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 1026927927625547800) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 954873085050912832) (lf 1482805) (lf 1482805)) (node (lf 5839167513) (lf 9529802766) (lf 5839167513) (lf 5839167513)) (node (lf 8389566565) (lf 8707800041680603316260) (lf 8389566565) (lf 8389566565))) (node (node (lf 101165338640520) (lf 1144021519816441908) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150620029082) (lf 1466410) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 8781641049076476379150) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 8707854102468317904964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18144022470681) (lf 1135032459752079460) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559201) (lf 135802302988330) (lf 12953559201) (lf 12953559201)) (node (lf 9003056068993060733092) (lf 127556637229126) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490079)) (node (node (lf 57728185999369) (lf 6862999529118679597084) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173263921290) (lf 9127149576) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 8389501035) (lf 891800691847544864) (lf 8389501035) (lf 8389501035)) (lf 3227993))) (node (node (node (lf 1171595) (lf 963877533110681628) (lf 1171595) (lf 1171595)) (node (lf 974887) (lf 1035953272043389028) (lf 974887) (lf 974887)) (node (lf 6376087579) (lf 6051252710184853962766) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 999906875724562474) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 1116999922857476160) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 14765416540) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555735073) (lf 130852219371546) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114833145) (lf 8560289158177139441734) (lf 17114833145) (lf 17114833145))) (node (node (lf 12953329823) (lf 8264843990133075312664) (lf 12953329823) (lf 12953329823)) (node (lf 178127595151426) (lf 990895278289027123) (lf 178127595151426) (lf 178127595151426)) (node (lf 9076870068535266394310) (lf 130857453863016) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440941)) (node (node (lf 15637749897) (lf 1008892085954936860) (lf 15637749897) (lf 15637749897)) (node (lf 7449731087) (lf 7305631303900850290696) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574823) (lf 8191237162221244547104) (lf 69826572574823) (lf 69826572574823)) (lf 3539303)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 61026049810447) (lf 1026930677478359080) (lf 61026049810447) (lf 61026049810447)) (node (lf 5704933445) (lf 1071931485487185928) (lf 5704933445) (lf 5704933445)) (node (lf 1657386792662171752) (lf 846766893926006820) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1712289) (lf 109964250382376) (lf 1712289) (lf 1712289)) (node (lf 3825639449) (lf 9127780360) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 882783596853936142) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114833147) (lf 1071978764487606314) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165851) (lf 1026937276360065108) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 1071941381091909658) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 125905424130211) (lf 1008916277895102488) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912455614661) (lf 1062958370958917683) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608659657) (lf 7305757414586021543962) (lf 128108608659657) (lf 128108608659657)) (lf 3375425))) (node (node (node (lf 13221568645) (lf 702645114081869848) (lf 13221568645) (lf 13221568645)) (node (lf 1581231) (lf 837768494254080052) (lf 1581231) (lf 1581231)) (node (lf 6376054855) (lf 8781587002582412951560) (lf 6376054855) (lf 6376054855)) (node (lf 2056419) (lf 7674728330355460833316) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 1144021519413788718) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 12013649934) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 8560172033800502018062) (lf 1826911) (lf 1826911)) (node (lf 16980599005) (lf 8117459212916736180292) (lf 16980599005) (lf 16980599005))) (node (node (lf 87421577519247) (lf 1035951072684589152) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 936838887815667748) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 127555966140476) (lf 130307766132933) (lf 130307766132933)) (lf 3260687)) (node (node (lf 15503532199) (lf 1134990677303492632) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 1112519964743286878) (lf 745551) (lf 745551)) (node (lf 7449976939) (lf 8781713113267584204826) (lf 7449976939) (lf 7449976939)) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 1135014318682636312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447589) (lf 1008911877164236864) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967253) (lf 114358739402766) (lf 8120967253) (lf 8120967253)) (node (lf 7852564533) (lf 8707863092075386617892) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 963877535123947578) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026805) (lf 12617932860) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008928926708973726) (lf 8707908115977032499214) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 2089087) (lf 8781650085962545086532) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793625) (lf 1117019164512288870) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581241) (lf 135803645329450) (lf 1581241) (lf 1581241)) (node (lf 57731273482311) (lf 122059750096976) (lf 57731273482311) (lf 57731273482311)) (lf 3326241)) (node (node (lf 92919941079177) (lf 810733702350274588) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 114358336749576) (lf 14832738501) (lf 14832738501)) (node (lf 8389501029) (lf 1044923081459843104) (lf 8389501029) (lf 8389501029)) (lf 3342685))) (node (node (node (lf 1215997190170861574) (lf 85771236016156) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564857) (lf 1117019164847833190) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 7305631307199385174030) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 936857579513495594) (lf 2040055) (lf 2040055))) (node (node (lf 4093911069) (lf 117661167542358) (lf 4093911069) (lf 4093911069)) (node (lf 106115557187765) (lf 15570231400) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212065) (lf 107762877497376) (lf 123710025212065) (lf 123710025212065)) (node (lf 17114800321) (lf 8781713137456840015942) (lf 17114800321) (lf 17114800321))) (node (node (lf 15100813469) (lf 900812294651707416) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172896167502018) (lf 891820490371940420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 7231844337501482516506) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457327)) (node (node (lf 7181033515) (lf 1026906484464451612) (lf 7181033515) (lf 7181033515)) (node (lf 184724396580942) (lf 8781370829800298774536) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324271) (lf 8707755003485306273824) (lf 69826438324271) (lf 69826438324271)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852390) (lf 1008898683024703528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852433477) (lf 7305793433487435923464) (lf 7852433477) (lf 7852433477)) (node (lf 1007733) (lf 990882084149346340) (lf 1007733) (lf 1007733))) (node (node (lf 14161207443) (lf 1026927928699289640) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 846775145363636232) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928845) (lf 999877188910399502) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114816747) (lf 7305793462074738245692) (lf 17114816747) (lf 17114816747))) (node (node (lf 52228882915351) (lf 1135023667417153620) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341871) (lf 135800423792672) (lf 8523341871) (lf 8523341871)) (node (lf 64328477483077) (lf 13288128554) (lf 64328477483077) (lf 64328477483077)) (lf 3260681)) (node (node (lf 125905424130181) (lf 1117002668952191000) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614601) (lf 1044949474772582480) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 8191237158922709663770) (lf 128108608430249) (lf 128108608430249)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 878300893584719896) (lf 1006706695) (lf 1006706695)) (node (lf 434227) (lf 954873084245606452) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 8560289124092278980616) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 8781532974780047196196) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 954870335466537012) (lf 1253401) (lf 1253401)) (node (lf 33539064422427) (lf 10335182874) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825364418591) (lf 8191246159524894654478) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 8781541999571487998020) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592719) (lf 1135030264486920288) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441187619047669792) (lf 1044925280483172388) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 128108474179749) (lf 114362363281476) (lf 128108474179749) (lf 128108474179749)) (lf 3424531)) (node (node (lf 15503581351) (lf 9150296715071022415900) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 1112519965414375528) (lf 1794253) (lf 1794253)) (node (lf 109412288176133265261609002) (lf 7674584212968361459744) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3260747))) (node (node (node (lf 145138219294726) (lf 756690508633669660) (lf 145138219294726) (lf 145138219294726)) (node (lf 1098979476296319140) (lf 1117009269243183188) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549291054145634328) (lf 129751902421006) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712114389) (lf 891816085010481194) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426501156891) (lf 1116999922454822970) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860085) (lf 13154312260) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338141) (lf 103364428267546) (lf 6510338141) (lf 6510338141)) (node (lf 17114816735) (lf 8191291226307494019142) (lf 17114816735) (lf 17114816735))) (node (node (lf 53330676293657) (lf 138551552344176) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 135804584968234) (lf 581699) (lf 581699)) (node (lf 108203214755541699262988326) (lf 122060555403356) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424553)) (node (node (lf 12416524453) (lf 8264979100320919928860) (lf 12416524453) (lf 12416524453)) (node (lf 6376005711) (lf 129751499767816) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598604) (lf 7305757417884556427296) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3318163))) (node (node (node (lf 10671480967) (lf 878300893987373086) (lf 10671480967) (lf 10671480967)) (node (lf 1564851) (lf 9150548947436481200212) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 8560009904213916385294) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 1062958370958917674) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958042) (lf 126457260105830) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100906021021) (lf 15838666860) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101305041) (lf 122056528871456) (lf 15101305041) (lf 15101305041)) (node (lf 16980385985) (lf 8781641085360360095824) (lf 16980385985) (lf 16980385985))) (node (node (lf 8265006124671624773784) (lf 9150341748868272947224) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412670172895966150788) (lf 990899682174271556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 8707583863400931000346) (lf 57731273498665) (lf 57731273498665)) (lf 3506485)) (node (node (lf 352293) (lf 1116978477548830748) (lf 352293) (lf 352293)) (node (lf 184725470445649) (lf 8117306057544056471560) (lf 184725470445649) (lf 184725470445649)) (node (lf 110621361578709332299202606) (lf 8707800039481580060704) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 12819226767) (lf 9150611973642008690728) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653364932) (lf 8560172030501967134728) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023669) (lf 1071946878649974820) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 1135014319756378152) (lf 5838675991) (lf 5838675991)) (node (lf 94300641436780481642561560) (lf 990890333439754248) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103322218653) (lf 7231970431693979353102) (lf 139103322218653) (lf 139103322218653)) (node (lf 9372081034554964132026) (lf 8781532987974186729532) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52231030431759) (lf 1026938375871692886) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575583) (lf 936847139521822752) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304280612) (lf 15570108458) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195149)) (node (node (lf 1026913085091496068) (lf 8265096191712208519192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595131529) (lf 1044956071842349148) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 8117504225823265783834) (lf 136904835670185) (lf 136904835670185)) (lf 3227973))) (node (node (node (lf 1543626759) (lf 954870333587488792) (lf 1543626759) (lf 1543626759)) (node (lf 1482931) (lf 1008905280094470196) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 8781713103371979554824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389599349) (lf 8707755005684329529380) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428900450345598984) (lf 1035935128759353396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393243) (lf 12013830180) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025195735) (lf 8191291195521168441358) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980484317) (lf 8707800059272789360708) (lf 16980484317) (lf 16980484317))) (node (node (lf 8191210140627843104910) (lf 125353654616164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581247) (lf 1071946879254511652) (lf 1581247) (lf 1581247)) (node (lf 134705543946405) (lf 129755526299716) (lf 134705543946405) (lf 134705543946405)) (lf 3277083)) (node (node (lf 57727112241161) (lf 8486258964412544385052) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925315) (lf 8707502788712033533960) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 8707601881097975398432) (lf 16040943843) (lf 16040943843)) (lf 3260753))) (node (node (node (lf 13490135177) (lf 878307490923020316) (lf 13490135177) (lf 13490135177)) (node (lf 516147) (lf 1117010368754810966) (lf 516147) (lf 516147)) (node (lf 6376104027) (lf 6936669404126758780942) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 1071960072789655594) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043492070650799079562) (lf 963877535526600768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977629) (lf 13959299123) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338081) (lf 120956614574106) (lf 6510338081) (lf 6510338081)) (node (lf 140204578824415) (lf 8191345269503022563398) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756967207516225560) (lf 5829873772398985314328) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1859779) (lf 130849870561322) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 127558247841886) (lf 131407277777063) (lf 131407277777063)) (lf 3195179)) (node (node (lf 128105521160357) (lf 109961632677916) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731143) (lf 6051252706886319079432) (lf 7449731143) (lf 7449731143)) (node (lf 1135037413930598604) (lf 8781496943784004911136) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3457381))) (node (node (node (lf 1171593) (lf 1008913529518686238) (lf 1171593) (lf 1171593)) (node (lf 1564823) (lf 1035951067114553440) (lf 1564823) (lf 1564823)) (node (lf 53332555816989) (lf 7231862345302922264590) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712016057) (lf 1044949469739221034) (lf 16712016057) (lf 16712016057))) (node (node (lf 121508719763613) (lf 13423370352) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905971869) (lf 738675004706947098) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 11006197796) (lf 6913040483) (lf 6913040483)) (node (lf 139654889996480) (lf 8560289170271767347292) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 1351717) (lf 900818891721572376) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1112511166905303108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 882790193923702810) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 892971) (lf 1008893185466564638) (lf 892971) (lf 892971)) (node (lf 6107619411) (lf 846751500763217928) (lf 6107619411) (lf 6107619411)) (node (lf 131407344877742) (lf 8707854082677108604960) (lf 131407344877742) (lf 131407344877742)) (lf 3359091))))) (node (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 8265006128515753967656) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 999873890375516168) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8707908125872637149216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1319049) (lf 878300894658461736) (lf 1319049) (lf 1319049)) (node (lf 9076653869361316282518) (lf 1117019159479058534) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 8707601871202370748430) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 1071977664975962154) (lf 8389615675) (lf 8389615675))) (node (node (lf 120958896832669) (lf 963886881576763476) (lf 120958896832669) (lf 120958896832669)) (node (lf 1135012671898681500) (lf 1112503467505221658) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15772475619) (lf 120957285662756) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 8707908159957497610334) (lf 3318163) (lf 3318163))) (node (node (lf 6778429477) (lf 9298023787849274884120) (lf 6778429477) (lf 6778429477)) (node (lf 1035937878814244998) (lf 936857579513495603) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960349040680) (lf 1044919782924959770) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 1071961176664227982) (lf 7084387492795500675124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283844) (lf 8707754990291166740488) (lf 134155184283844) (lf 134155184283844)) (node (lf 2056439) (lf 8707709969688055742500) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 1035935128356700206) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 1071955126732570632) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 7674728318260832927758) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14020088513050138345532) (lf 8781641074365243818044) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 122606352326807) (lf 1144031966183538774) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819226783) (lf 1112492473059868708) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 114361826410556) (lf 130307497681061) (lf 130307497681061)) (lf 3162383)) (node (node (lf 3154452519) (lf 1008889886931681304) (lf 3154452519) (lf 3154452519)) (node (lf 1044945627757707400) (lf 1062971565098647603) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129196200) (lf 8707854079378573721626) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 1035935126880305176) (lf 13355835527) (lf 13355835527)) (node (lf 11363464596172608782372) (lf 1008916280579457088) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8120967255) (lf 103363622961166) (lf 8120967255) (lf 8120967255)) (node (lf 8389566549) (lf 8191345250811324891172) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635278472) (lf 878307492936286266) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126003273486450842) (lf 974890) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612319) (lf 8560289127390813863950) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664395965) (lf 8781641078763290329156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 35736342749213) (lf 1135032463510175844) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581245) (lf 107764152565802) (lf 1581245) (lf 1581245)) (node (lf 9003074083391570215076) (lf 129755660517446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211553)) (node (node (lf 10920940896786378440740) (lf 7084360458003596869660) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14027432133) (lf 103363220307976) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930661) (lf 936836688792338464) (lf 68727060930661) (lf 68727060930661)) (lf 3195229))) (node (node (node (lf 1269899) (lf 1008892084880957468) (lf 1269899) (lf 1269899)) (node (lf 974871) (lf 125357748256868) (lf 974871) (lf 974871)) (node (lf 14967087323) (lf 720654008523685902) (lf 14967087323) (lf 14967087323)) (node (lf 1040503) (lf 1044942872669356074) (lf 1040503) (lf 1040503))) (node (node (lf 2214830107) (lf 1135014321366990912) (lf 2214830107) (lf 2214830107)) (node (lf 4094074909) (lf 16577691740) (lf 4094074909) (lf 4094074909)) (node (lf 6510223393) (lf 90170691190816) (lf 6510223393) (lf 6510223393)) (node (lf 17114833121) (lf 8707863110767084290118) (lf 17114833121) (lf 17114833121))) (node (node (lf 15100813471) (lf 8264852997332330070040) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 990895284127760444) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 130857722298476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359023)) (node (node (lf 8560118005452542083208) (lf 9150593952646429409308) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1712209) (lf 8191075019440519381000) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 8560172043696106668064) (lf 62129856897071) (lf 62129856897071)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 1035937876733116456) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 8117414143935113560072) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657386792662171728) (lf 882795691481841700) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 114359947870344) (lf 954870334661230632) (lf 114359947870344) (lf 114359947870344)) (node (lf 8120639541) (lf 16577003528) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 891790796242894862) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599019) (lf 1062977062656868394) (lf 16980599019) (lf 16980599019))) (node (node (lf 18144022421519) (lf 1035944475614822484) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523358271) (lf 738678303241830432) (lf 8523358271) (lf 8523358271)) (node (lf 57731139264581) (lf 130852890460196) (lf 57731139264581) (lf 57731139264581)) (lf 3178761)) (node (node (lf 125906229436579) (lf 1026930676404617240) (lf 125906229436579) (lf 125906229436579)) (node (lf 128106595147973) (lf 1062958371697426502) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608659625) (lf 8117414153830718210074) (lf 128108608659625) (lf 128108608659625)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 878287699444989976) (lf 13221798021) (lf 13221798021)) (node (lf 1581225) (lf 9150422829054728552500) (lf 1581225) (lf 1581225)) (node (lf 5839052823) (lf 8191345235418162102280) (lf 5839052823) (lf 5839052823)) (node (lf 2056403) (lf 8117450188125295378468) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 878304193998700596) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 16577052686) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 8707745986390446866446) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598973) (lf 8191246189211708604484) (lf 16980598973) (lf 16980598973))) (node (node (lf 105014032031887) (lf 123152819290179) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441187619047702584) (lf 936847139790258212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307766132901) (lf 129754989428796) (lf 130307766132901) (lf 130307766132901)) (lf 3293455)) (node (node (lf 11745419427) (lf 900806797361922076) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 1062977062656868403) (lf 876623) (lf 876623)) (node (lf 8255299691) (lf 738678302637850656) (lf 8255299691) (lf 8255299691)) (lf 3162443))) (node (node (node (lf 1122313) (lf 1144021517937393688) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 1135012667536048192) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256153) (lf 120955809267726) (lf 6510256153) (lf 6510256153)) (node (lf 7852433461) (lf 8781650068370359042084) (lf 7852433461) (lf 7852433461))) (node (node (lf 50029859676187) (lf 1008913531397734458) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362575931) (lf 16577429564) (lf 4362575931) (lf 4362575931)) (node (lf 1144037465621479582) (lf 8781713106670514438158) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 14093884496544902529086) (lf 8707908145663846449220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53330676293663) (lf 1135033563021803622) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526433) (lf 120952453488682) (lf 12953526433) (lf 12953526433)) (node (lf 61029942616135) (lf 127557308317776) (lf 61029942616135) (lf 61029942616135)) (lf 3309861)) (node (node (lf 128104447402149) (lf 9297969746852769595420) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480325) (lf 120955406614536) (lf 15906480325) (lf 15906480325)) (node (lf 13429788193594314408036) (lf 1062937480237760544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162463))) (node (node (node (lf 1216014782356905990) (lf 1116978478823964700) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515687) (lf 136352864600176) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 7674566188674247294990) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 990900775847247914) (lf 2089207) (lf 2089207))) (node (node (lf 6241394717) (lf 123158725681248) (lf 6241394717) (lf 6241394717)) (node (lf 106115557187741) (lf 16577790056) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321425) (lf 108862389141536) (lf 15101321425) (lf 15101321425)) (node (lf 17114603713) (lf 8191345275000580702288) (lf 17114603713) (lf 17114603713))) (node (node (lf 12953329817) (lf 8264898033328603856920) (lf 12953329817) (lf 12953329817)) (node (lf 7822338331541218279556) (lf 1112497972765573188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 7674566195271317061658) (lf 1908841) (lf 1908841)) (lf 3506479)) (node (node (lf 7181131819) (lf 9150611967044938924060) (lf 7181131819) (lf 7181131819)) (node (lf 184725470322766) (lf 738665108498317320) (lf 184725470322766) (lf 184725470322766)) (node (lf 69826438291503) (lf 8117504229121800667168) (lf 69826438291503) (lf 69826438291503)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 9298167911833444024360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509879364) (lf 7674728314962298044424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958563) (lf 999889283538305060) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 1035935127954047016) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 891811141637423112) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218709) (lf 1044913185855193102) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816699) (lf 8117450201319434911804) (lf 17114816699) (lf 17114816699))) (node (node (lf 52228882915343) (lf 1144030866671910996) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 846764694902824992) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 13959299114) (lf 57731139018789) (lf 57731139018789)) (lf 3293449)) (node (node (lf 125906229436549) (lf 1135017067461705752) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 1112516665268830288) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 7674737332057157451802) (lf 136904835899593) (lf 136904835899593)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 878307490654584856) (lf 1543577607) (lf 1543577607)) (node (lf 483379) (lf 1008916279774150708) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 8707863076682223829000) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1728691) (lf 7674737337554715590692) (lf 1728691) (lf 1728691))) (node (node (lf 1677910025) (lf 963877534721294388) (lf 1677910025) (lf 1677910025)) (node (lf 94902964506261946789871642) (lf 12013748250) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 105785658228184424664186958) (lf 8560181040999756775438) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980549869) (lf 8117504248913009967172) (lf 16980549869) (lf 16980549869))) (node (node (lf 7010483411371519295630) (lf 1144037463741677664) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441187618913452064) (lf 1062939679261089828) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 134706081079493) (lf 120959433146436) (lf 134706081079493) (lf 134706081079493)) (lf 3490073)) (node (node (lf 8486285992611741450374) (lf 6641584557038233780252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 78074452492296) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 8117306070738196004896) (lf 16040960235) (lf 16040960235)) (lf 3178833))) (node (node (node (lf 1188972293469052934) (lf 878300893853155356) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1098981675319574692) (lf 1144030867007455316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248956272664) (lf 130851414065166) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114357) (lf 990895278289027114) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421711769747) (lf 1135014320964337722) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124061) (lf 16577495108) (lf 4094124061) (lf 4094124061)) (node (lf 53332690051153) (lf 107762474844186) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114718431) (lf 8560226107782356140102) (lf 17114718431) (lf 17114718431))) (node (node (lf 10625612834976808796184) (lf 139651063988336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1614019) (lf 127550328561706) (lf 1614019) (lf 1614019)) (node (lf 131407277777123) (lf 127558113624156) (lf 131407277777123) (lf 131407277777123)) (lf 3457321)) (node (node (lf 11342749833) (lf 9297996768450533867548) (lf 11342749833) (lf 11342749833)) (node (lf 7449747535) (lf 130851011411976) (lf 7449747535) (lf 7449747535)) (node (lf 138554371817700) (lf 8117414157129253093408) (lf 138554371817700) (lf 138554371817700)) (lf 3514795))) (node (node (node (lf 11745222791) (lf 837756401438113822) (lf 11745222791) (lf 11745222791)) (node (lf 1466535) (lf 8486511196778003169364) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 8707583856803861233678) (lf 16846119067) (lf 16846119067)) (node (lf 8121032761) (lf 1071965570347876394) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914654638235) (lf 126457260564582) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 16577822828) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101304993) (lf 127554087092256) (lf 15101304993) (lf 15101304993)) (node (lf 16711950529) (lf 8707863116264642429008) (lf 16711950529) (lf 16711950529))) (node (node (lf 11208532131) (lf 900815593186639896) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 990899678147739716) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 738675004102967322) (lf 66528037642343) (lf 66528037642343)) (lf 3522869)) (node (node (lf 7315218469) (lf 8264898036627138740254) (lf 7315218469) (lf 7315218469)) (node (lf 15101206729) (lf 8191093033839028895752) (lf 15101206729) (lf 15101206729)) (node (lf 131407411994799) (lf 8781587015776552484896) (lf 131407411994799) (lf 131407411994799)) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 16040583343) (lf 1035920280788975656) (lf 16040583343) (lf 16040583343)) (node (lf 120960574963908) (lf 8707745983091911983112) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056437) (lf 7231970443788607258660) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 1144021519011135528) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 1112510063367127048) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 7305757407988951777294) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 8117459208518689669180) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 1035945575126450262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114341567) (lf 1112510064977739808) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132963) (lf 15838576682) (lf 130307766132963) (lf 130307766132963)) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 9150539907251877609496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035209) (lf 1062970465587003443) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 8191291202118238208026) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260741))) (node (node (node (lf 4764852231) (lf 963877532842246168) (lf 4764852231) (lf 4764852231)) (node (lf 1532083) (lf 9298023806540972556346) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 84671925010446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 8117504231320823922724) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278472) (lf 107214464221236) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001528610971) (lf 11006828580) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862871) (lf 8707800029585975410702) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980484285) (lf 8781587035567761784900) (lf 16980484285) (lf 16980484285))) (node (node (lf 8191210140627843072142) (lf 125357412712548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575585) (lf 103358119960618) (lf 12953575585) (lf 12953575585)) (node (lf 9003074085041039229124) (lf 130855037943876) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391773)) (node (node (lf 31338833158153) (lf 756690506821730332) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925339) (lf 84671522357256) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 8781388857392947822624) (lf 16846282987) (lf 16846282987)) (lf 3293521))) (node (node (node (lf 13490266249) (lf 109961632899100) (lf 13490266249) (lf 13490266249)) (node (lf 417831) (lf 1035951073020133472) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 7231817309306648477710) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 891820483057057834) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618172539944263818) (lf 1008913531800387648) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311925) (lf 13960110160) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332689952801) (lf 122056126218266) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204578824383) (lf 8560280150977884684358) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10625756967207516209176) (lf 7084252369413516525592) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1613893) (lf 882808885621522483) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 129757271130206) (lf 128108608413863) (lf 128108608413863)) (lf 3244331)) (node (node (lf 128104447385737) (lf 1117002669220626460) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302181903) (lf 720650709988802568) (lf 5302181903) (lf 5302181903)) (node (lf 138554371768524) (lf 7305793446681575456800) (lf 138554371768524) (lf 138554371768524)) (lf 3359079))) (node (node (node (lf 14026924169) (lf 1026907585788018718) (lf 14026924169) (lf 14026924169)) (node (lf 2023615) (lf 9298194964217533874272) (lf 2023615) (lf 2023615)) (node (lf 51133398294557) (lf 7305649321597894688782) (lf 51133398294557) (lf 51133398294557)) (node (lf 1121531563521933496) (lf 1062963868517138474) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103364831715482) (lf 136352864755832) (lf 103364831715482) (lf 103364831715482)) (node (lf 864795044787683484) (lf 84665818234906) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7181475939) (lf 103365099356196) (lf 7181475939) (lf 7181475939)) (node (lf 139654621561024) (lf 8707863122861712195676) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 3557072931) (lf 810731503327019032) (lf 3557072931) (lf 3557072931)) (node (lf 98531217821735768159698950) (lf 1044942877702815812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 891797393312661530) (lf 62129454227497) (lf 62129454227497)) (lf 3473719)) (node (node (lf 499749) (lf 6862999535715749363752) (lf 499749) (lf 499749)) (node (lf 14430150867) (lf 882780298319052808) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663150) (lf 8781641058972081029152) (lf 139654017663150) (lf 139654017663150)) (lf 3391859))))) (node (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 25841409253391) (lf 954873083440300072) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 1044909887320309768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695761) (lf 8781695102167609573408) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027071625) (lf 878304193193394216) (lf 14027071625) (lf 14027071625)) (node (lf 1515577) (lf 9127223304) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 8781388847497343172622) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833435) (lf 1044957166320730154) (lf 8523833435) (lf 8523833435))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 990876586591281178) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 122056797306916) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 8781713150650979549278) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927599102173218) (lf 954873082366558232) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8486466154191170060422) (lf 936857586157355078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028456) (lf 1062934181702877210) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953444521) (lf 8264979113515059462196) (lf 12953444521) (lf 12953444521)) (node (lf 1761367) (lf 8117504215927661133832) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 8781496945983028166692) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 107214061568046) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 1112519958971924488) (lf 16711688377) (lf 16711688377)) (node (lf 9298154428528259072156) (lf 8117450176030667472910) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14020088509751603462204) (lf 8707908141265799938108) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 122606352326799) (lf 1026943869671735392) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 882803944261713956) (lf 17114325167) (lf 17114325167)) (node (lf 125909316706469) (lf 120958896275516) (lf 125909316706469) (lf 125909316706469)) (lf 3211535)) (node (node (lf 6912548903) (lf 9150593950447406153752) (lf 6912548903) (lf 6912548903)) (node (lf 1044949476249747592) (lf 1112518865231642718) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020815994978472) (lf 8707863086577828479002) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3227975))) (node (node (node (lf 13355901063) (lf 107212585173016) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 109964048597056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272537) (lf 107761669537806) (lf 6510272537) (lf 6510272537)) (node (lf 8389566517) (lf 8707854084876131860516) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165808427144) (lf 109964250529850) (lf 101165808427144) (lf 101165808427144)) (node (lf 1126004372998078618) (lf 2023466) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 8707863079980758712334) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104127525053) (lf 8560289157077627813956) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53328528793629) (lf 1144039659006836836) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953559201) (lf 135802839924778) (lf 12953559201) (lf 12953559201)) (node (lf 9003074085041038983332) (lf 130855172161606) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244321)) (node (node (lf 10920940896786378440712) (lf 8264952078723155656732) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832771277) (lf 107761266884616) (lf 14832771277) (lf 14832771277)) (node (lf 7584194661) (lf 990879885126090784) (lf 7584194661) (lf 7584194661)) (lf 3244381))) (node (node (node (lf 2195484) (lf 1008913529384468508) (lf 2195484) (lf 2195484)) (node (lf 93696104730989123072213014) (lf 1117018065336205412) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 6936696425724523053070) (lf 14832853203) (lf 14832853203)) (node (lf 974951) (lf 1062957271447273514) (lf 974951) (lf 974951))) (node (node (lf 4093878299) (lf 1144021520621748288) (lf 4093878299) (lf 4093878299)) (node (lf 8389107765) (lf 14899634270) (lf 8389107765) (lf 8389107765)) (node (lf 123710025212113) (lf 10737762336) (lf 123710025212113) (lf 123710025212113)) (node (lf 17114833089) (lf 8781650087062056714310) (lf 17114833089) (lf 17114833089))) (node (node (lf 10805813401) (lf 711652311524687896) (lf 10805813401) (lf 10805813401)) (node (lf 125907571875973) (lf 1044938474622779443) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 6051252716781923729434) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408175)) (node (node (lf 3154468899) (lf 9298167905236374257692) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192783) (lf 8560009900915381501960) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574767) (lf 8707745996286051516448) (lf 69826572574767) (lf 69826572574767)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 61027123585039) (lf 109962437984296) (lf 61027123585039) (lf 61027123585039)) (node (lf 6241820741) (lf 8560136001704948105224) (lf 6241820741) (lf 6241820741)) (node (lf 1657386792662138960) (lf 891802890870800420) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10109185075051814371347) (lf 963877533915988008) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4362543145) (lf 98415417835528) (lf 4362543145) (lf 4362543145)) (node (lf 123709890978005) (lf 936826793187688462) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 1071984262045827114) (lf 16980599003) (lf 16980599003))) (node (node (lf 34636831121423) (lf 116561319690324) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341807) (lf 1112479278651703328) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971973) (lf 12616957994) (lf 59930430971973) (lf 59930430971973)) (lf 3211529)) (node (node (lf 99517145063557) (lf 1035937875659374616) (lf 99517145063557) (lf 99517145063557)) (node (lf 110514274869385) (lf 1071965570952183878) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 7305793443383040573466) (lf 136904835915977) (lf 136904835915977)) (lf 3440961))) (node (node (node (lf 107763146489989) (lf 878288798956634136) (lf 107763146489989) (lf 107763146489989)) (node (lf 12886327464) (lf 9297996781644673400884) (lf 12886327464) (lf 12886327464)) (node (lf 122609976631495) (lf 8560280116893024223240) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 8191237164420267802660) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 9150449853405299277976) (lf 1112510063769780238) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690001951) (lf 8781532962685419290638) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 8560181070686570725444) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 123158389456992) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806208975238779568160) (lf 990882084149420068) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134705812644037) (lf 130854501072956) (lf 134705812644037) (lf 134705812644037)) (lf 3326223)) (node (node (lf 15503515811) (lf 7822131141761518780444) (lf 15503515811) (lf 15503515811)) (node (lf 1486246157188972610) (lf 1062977063395098728) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449960491) (lf 6936714450018637217824) (lf 7449960491) (lf 7449960491)) (lf 3195211))) (node (node (node (lf 1188972293469052934) (lf 711654512359882780) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 9002857885867424759972) (lf 1008922878186094676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120868889) (lf 122055320911886) (lf 8120868889) (lf 8120868889)) (node (lf 16980582645) (lf 8781713118765142343716) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404224882845128286226) (lf 1026922978950807610) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311931) (lf 13153894451) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144036915530088606) (lf 87971265249306) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14093884496544902398014) (lf 8781713136357328388164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 35736342732825) (lf 1144040762276560998) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581217) (lf 122052099334186) (lf 1581217) (lf 1581217)) (node (lf 57731273252903) (lf 129756331606096) (lf 57731273252903) (lf 57731273252903)) (lf 3375401)) (node (node (lf 11342766217) (lf 7084387479601361141788) (lf 11342766217) (lf 11342766217)) (node (lf 15906611405) (lf 122054918258696) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639781) (lf 1071944679626719264) (lf 139104127639781) (lf 139104127639781)) (lf 3211615))) (node (node (node (lf 1216014783430647814) (lf 1116999920441557020) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515671) (lf 138551887888496) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 8117288046444081840142) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 999907975236206634) (lf 2023655) (lf 2023655))) (node (node (lf 51131384602653) (lf 125357748478052) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472891) (lf 15838576691) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025113761) (lf 114359947362336) (lf 123710025113761) (lf 123710025113761)) (node (lf 16980582625) (lf 8560280156475442823248) (lf 16980582625) (lf 16980582625))) (node (node (lf 15100813465) (lf 8412471985918548705304) (lf 15100813465) (lf 15100813465)) (node (lf 8412634141899923931268) (lf 936856486645727300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 8117288053041151606810) (lf 62129454243941) (lf 62129454243941)) (lf 3391797)) (node (node (lf 10994736881380318601250) (lf 1035913683719208988) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1513271053890756686) (lf 6936714436824497684488) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110621361578709332567834702) (lf 8191291205416773091360) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 11745419407) (lf 8486529186987256873000) (lf 11745419407) (lf 11745419407)) (node (lf 121510330785989) (lf 8117450172732132589576) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007715) (lf 1044925280483098660) (lf 1007715) (lf 1007715))) (node (node (lf 945853788618670227) (lf 107213658914856) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639529) (lf 936823494652878856) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928797) (lf 1062927584633110542) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 8560172059089269456956) (lf 16846250171) (lf 16846250171))) (node (node (lf 52231030431771) (lf 1008923977362178134) (lf 52231030431771) (lf 52231030431771)) (node (lf 12953575611) (lf 882793492458659872) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 14764703786) (lf 59930162274341) (lf 59930162274341)) (lf 3326217)) (node (node (lf 810740302977712260) (lf 1144024266716463128) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128107132035269) (lf 1062963873282097232) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 8560181047596826542106) (lf 136904835899561) (lf 136904835899561)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 109961363873816) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 1035937877538422836) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 8781650052977196253192) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056518695862450) (lf 8117459195324550135844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797321) (lf 1026919680415924276) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550665770) (lf 10737836064) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 105784551419033653416149022) (lf 8707754993589701623822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980549853) (lf 8191291225207982391364) (lf 16980549853) (lf 16980549853))) (node (node (lf 8191075032088930599054) (lf 1035953267949748324) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575613) (lf 1062939679999754276) (lf 12953575613) (lf 12953575613)) (node (lf 134706081079461) (lf 122058944790596) (lf 134706081079461) (lf 134706081079461)) (lf 3162395)) (node (node (lf 1384489) (lf 900812294920142876) (lf 1384489) (lf 1384489)) (node (lf 1679499) (lf 6051171642093026263048) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 8191093047033168429088) (lf 15906726115) (lf 15906726115)) (lf 3211601))) (node (node (node (lf 145138219417609) (lf 878304192388087836) (lf 145138219417609) (lf 145138219417609)) (node (lf 466995) (lf 1008923977697722454) (lf 466995) (lf 466995)) (node (lf 1549304248956256280) (lf 6051225688587089690638) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980549861) (lf 1044938474622779434) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008792731) (lf 109964250579008) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107771) (lf 13289021510) (lf 8389107771) (lf 8389107771)) (node (lf 53332690051105) (lf 108861986488346) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114718399) (lf 8707800060372300988486) (lf 17114718399) (lf 17114718399))) (node (node (lf 10625756950164884652056) (lf 1135043458626453624) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1630403) (lf 127551335628842) (lf 1630403) (lf 1630403)) (node (lf 128108608643271) (lf 129757136912476) (lf 128108608643271) (lf 128108608643271)) (lf 3522857)) (node (node (lf 15637749925) (lf 900825489059872796) (lf 15637749925) (lf 15637749925)) (node (lf 5436465167) (lf 7305604282303086018568) (lf 5436465167) (lf 5436465167)) (node (lf 130307833233612) (lf 8560136014899087638560) (lf 130307833233612) (lf 130307833233612)) (lf 3391845))) (node (node (node (lf 11745353871) (lf 878307491057238046) (lf 11745353871) (lf 11745353871)) (node (lf 1466519) (lf 9150593983432754987092) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 738668407033200654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164280) (lf 990906273405468714) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506840682651) (lf 13422911600) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472885) (lf 15972810803) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101206689) (lf 129753110380576) (lf 15101206689) (lf 15101206689)) (node (lf 139654890193120) (lf 8781650092559614853200) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 15235063971) (lf 8486285983811285401624) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 1112510067393658948) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454243881) (lf 7674584209669826576410) (lf 62129454243881) (lf 62129454243881)) (lf 3359031)) (node (node (lf 499755) (lf 8265006123018195828766) (lf 499755) (lf 499755)) (node (lf 123159329734856) (lf 8707601867903835865096) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773452463) (lf 8191345248612301635616) (lf 140203773452463) (lf 140203773452463)) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 16040452239) (lf 9150620980841263448104) (lf 16040452239) (lf 16040452239)) (node (lf 134155184283858) (lf 8117459179931387346952) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007267) (lf 7305757420083579682852) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 878300895061114926) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 999897532694511624) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344076) (lf 8117414147233648443406) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 14020088513050675347548) (lf 8560181066288524214332) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357615255) (lf 117660831318102) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325103) (lf 1044923081459916832) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425541) (lf 15972810794) (lf 128108474425541) (lf 128108474425541)) (lf 3260685)) (node (node (lf 1026919682161262724) (lf 8265105198911463276568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044949476249747652) (lf 1062970470351863900) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425576) (lf 8781587012478017601562) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 1035937877941076026) (lf 1466531) (lf 1466531)) (node (lf 6510272597) (lf 87970459942926) (lf 6510272597) (lf 6510272597)) (node (lf 8121131093) (lf 8191291207615796346916) (lf 8121131093) (lf 8121131093))) (node (node (lf 87971199107208) (lf 1116999922052169780) (lf 87971199107208) (lf 87971199107208)) (node (lf 855787295844221082) (lf 16577232932) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025162911) (lf 8560280120191559106574) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980353213) (lf 8191345268403510935620) (lf 16980353213) (lf 16980353213))) (node (node (lf 8191210140077751713934) (lf 1117018061242564708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 103366105989162) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041039229092) (lf 114362497499206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359007)) (node (node (lf 57728185999397) (lf 9150341751067296202780) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794187) (lf 87970057289736) (lf 1794187) (lf 1794187)) (node (lf 1126030764565946594) (lf 846764694902751264) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342673))) (node (node (node (lf 110512261243017) (lf 109964250284060) (lf 110512261243017) (lf 110512261243017)) (node (lf 516135) (lf 123158725001312) (lf 516135) (lf 516135)) (node (lf 6376087635) (lf 7305604285601620901902) (lf 6376087635) (lf 6376087635)) (node (lf 16443547829) (lf 936856480001851434) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618171440365453450) (lf 1026926277485690944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575901) (lf 16577593424) (lf 4362575901) (lf 4362575901)) (node (lf 6510321745) (lf 127553684439066) (lf 6510321745) (lf 6510321745)) (node (lf 140203773386943) (lf 8707854103567829532742) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829789) (lf 900805697581842456) (lf 10805829789) (lf 10805829789)) (node (lf 1459221260487139394) (lf 882808893070671932) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407143526599) (lf 130856782774366) (lf 131407143526599) (lf 131407143526599)) (lf 3309867)) (node (node (lf 12416524425) (lf 8265096193911231774748) (lf 12416524425) (lf 12416524425)) (node (lf 7449862223) (lf 6936696422425988169736) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 7674728328156437577760) (lf 1957999) (lf 1957999)) (lf 3408231))) (node (node (node (lf 1319055) (lf 1144001176099864606) (lf 1319055) (lf 1319055)) (node (lf 1368215) (lf 1035953266137808996) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 7674584203072756809742) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 999920069864292394) (lf 2056315) (lf 2056315))) (node (node (lf 120957017759898) (lf 136352865214584) (lf 120957017759898) (lf 120957017759898)) (node (lf 1135012671898730676) (lf 846761396367941658) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7181492323) (lf 107763145932836) (lf 7181492323) (lf 7181492323)) (node (lf 138555109933248) (lf 8781650099156684619868) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 3557105701) (lf 9150395792063801491480) (lf 3557105701) (lf 3557105701)) (node (lf 127008023060679) (lf 1112516664463523908) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 936833390257455130) (lf 66527500738601) (lf 66527500738601)) (lf 3522871)) (node (node (lf 892965) (lf 900818892795314216) (lf 892965) (lf 892965)) (node (lf 14698586323) (lf 891787497708011528) (lf 14698586323) (lf 14698586323)) (node (lf 139654017630382) (lf 8560289137286418513952) (lf 139654017630382) (lf 139654017630382)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p30782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c421b443b8ce210ea7efc355208118a63148fde90eb0c2c43a4f558b2e3d523f6c40909411f463f687d0a0871e643875041805a0f2c20c853b06e53b662348ed8a07f085c0da47ef8fa61fba297c51f0a5e18da81ec3cb06aa0e9c1b7412788ca13ac093503b843e17ea04dc03d06a61c3c39387a500a2014c036806f06f2026c1889039834a3ca60298051052a3ca281bc46509d6132a38bc7890e2d40d603387238e461e243df83eca06707ec687503183fe07ec70541a18072408a0ccc1db050900460d08011033140be09582849db3119c31b4d6d9db20f641ed8ef68eff03ac0738d6c8e93099c3ca877e8e73204c39c47138e261d22816c6790dfd36361aa83c506d935a66b480e501da36326b4cdd501d235a238dc8130e3540ae1ac83c29e370d54016836e8f9308f478d479d8f921fb43ce4fff88ca12823accfff0eb140a636b82230bf90b0e11e83210585409e38d8813204b1c3c811c0b700a135be07580f101ce35ba810c2b31b991f8640587e0a03f03c46a4501d87fa18da80dc67b05091ff63fe86188fab00640cd47438faa1d0a389c7ed0e2540662708486a02f02dc02b50158216136c809c0b702ad40461d5840f07e6403e243900d8f8a1eda805c409094d40061e59000a0130f141cb83f6a00f103c7d3500186aa400424f50058832105c7fc50038e3e3fbc0ae50018832105c7fd4fa58ce23e927ffc8110f2d0b0611e82c09ffb0ab41424fbd88ca3ef23a5c7890e953fee7fc83c29f4719c47d14ff98b7a16ec31b433d867a0a1433d86fe9db33b9c76c83df1da53b9e1ea83d31dcd3f5e2788fd69fef1b542fe4ff58d220b027f9c35b0c6d3fc63c487229fdf1fb43a447c590261f1221cc67108713fb63db84e507e53fae7bf81969fcf119436a8fe69fd311947f3c4e909993f963db83f29fc719c433684ce9fc319c433684c89fbf09d431985649fbb15642fd473b8fda1cea7edc2b31b813f6626f84e51bc13f5e36a84cc9fab00ac03046b98d5a1ae431b434d807e0e3c1c2433d867a0d341424fd387620edc7e8c241047e009a7e7c4df09ca37da7e6c559071a0e12093c12709953f2e3df87cb07d60eac2434fc9834e3c2a7e3c4e307e51fae3e987ea9f8b00b41b84fc3815210da7e0c6810cca179c3664fbf84760a8412842bf80ca08f415f472580a21c94408870c827f09bc135813e9f7b13ac2524fbb86a20fac1b08fb98f321eda7dbc3eb1f6b1c8c3c487be857f0c8415f471190061c423f4c8130fd13ece0508faf01813ec67b882489343007c00e800d002a02944d042b9846a0ae27d7c06500c621fe137826b026921d6183830d10ea1dd443f481f9042207a7d6c463022a03427d5c7270f33204c3cc4fa98e6e1c627d3c3511f433e840334fa5815a3e8e1fe84389f430d847cfc7230f121e827cec7a710061ca27cdc7cd10221ed23c9c7930f2a20723b8c80b0ee11e1641087849f3303a466a4f9780ca0bc47ac4f958356159a7c9cceb01ca33527c8c0e519c53e3e28e86369f1b04ec1244f8b864e17ea794c1c504ce3ca43a74425823a099c21287409f0703c4695477586463e0a384c7090ee9092611982489f1308ec17b829d0cb609427c3c115199d1d563fb87549f0b019403184c1026d3e0e032823d0d2a0b1a404c80b1011095611d82549ecf019411e8f669f031d543fb880c9eff08ec14e82509efb0394669413b8ede201a09bc13704f604ea7bdc1570e36204c3a247fb86521fea7bcccd301d2349a7bbc7090f25368e6d180e51bf13dd6280853c9ecf0c5c15f47fb80ca018c0568f668e171c2c3fd86189ee714042b34f718f1a1dbe40c876e8eef1c2c3bb82669edf1e3c3a9c80b0ea51f7641087dc8feb1fdc3fa4f6d81da333a7b5c62f05093da634586368e6b03a40728cf08e0f1c1c39a4f67898e04fa7b2c23d0cda1a5431b4f63830205fc45b424f8476093a129c23b04a53d8618781e90d0a0ade11a82b69ebf0aa405280c2836b05d40da4f5d87fa10827adc46b01b53d6611e869105893d5e33880a507fa10da7aac66b0ca2269a7a9c23d057d3d4619982671e521e2a7a3c66b1e8d3d3e33781af0a0e15922a3c61d0c5a107a2a0c5410c3e151a063c40f189902fe063826f017d1f9632e853c86770d2c19d82848e0b1c143f2479b90061e6a7a6c21504ce1da4212c80b0ef50e161ab8384883b107431084249e97209c3b5c7f70ed53d2612080a71e393d160d58568934f0aac33e49a18142027c26583bf004d26767a2899d134210fc4d34f47855a19f27a2c999133e11044cd4999888a112c4cc4f43836614042b24f4186a2143c1b14f3f8fda1f2279ec3510a2e0d8a79dc6570c6d3ce60e080528ebf1c143af4f378b6a0f0a79ac79f0e9b1f4c3a64f3388da18da798c6c10c6d3cbe2da85d68eb7204c3ad4f2d88e20f0a795c03900a51e8e40887a29e5320843bb4f27807a01ba792c7191e472044392473790221cda790c47f0c8a1a8a78fc307046a07a416682b69e3b19bc0d58284856b08d40f482cd05693c6e191869505853c660c58193004d3c5e185814d06650a96152816d01893c5633685f7150b06cc2b54a218bca06a41094a1f94422a142be8a1e944315bc2b98a209e2715bc5364f1183561592787c1e103a20a12786c28905960cb2785c4fb0aa125fe144829112fd) (ReplayFast.packedGroup 6 0x1c0c3985145a28a0dea8aacd0f03e633f28a4c3d1229220028a9c6bb093d454629c8010a07b14e481e514f8fa603826e9c3d71ba545363d387b8a2973ed4033500da01a12328a4c03900ce1c6438e87a30e220dec2bb8f2aa28f11743be4dd387a2374c03f8c9ca28b15cc795514383f6396a8a0c501070944fe27484a49e6b3cd41b1513d88e204f289dc5b50bf93eae7d58362a27300048115125816e055c3a287470e721c4489280d0a26f10ac25b47c7881e1f1a85dc3db217544d62808636a26711bc236911ca26300f41ee806ca0331e9c3c047c7a0321f1c3cd8360a25f1cbc8755119816e446286ac39b21a944b625b84270705438606f90e101b544ae1468676a253082c79347598eb20d8a893c4a5094219643468636a24b000402851238f661a82890c3fd083d1c4e3898156a23f11d4239911d8a4614d431b43af9e7e0eba88dc1091e15446601990f2a033103c80c5117815a10ea88ac3df0ef5444e2038636a2230c7c160510f8886055a886c13102660a12885c4050871420626b9080a21341c40d051078c5a0b0282cc1a100720f642159058a0e341c43875105885e101a881c18d004d4406085846301a143fe02080430509437e1e690de9feb0f6c7fa502f825a40ba87ed0cd078543ee41080e0a1f300cc81350d386a6434a796cff91e5943de2188406a1eb0d5c79b50f38222136c875872b82ae3fbc39550f18e1a3c8c87550ef8052075403050ed80920a12875c3e1022201b2874c3210581439e01e83dd02120394872c06d1e4a019a871c5b51e5b019479650e186421f4a86fc5391e5d43760e08f2aa1b702dc78950d98a1e3e7e7cf8066a1af15642d050d5879a14ac82050cf8856433a52cc54d14b1434e2078fa0a1a313d425250cf87b615341bb4f9f9f3e0d8a866c5b9219716dc31b50c98cc2093a863c5d907861a7422c848aa18b065c0cd853704a1430e1bd82050a9217ea860c42b06f142fe38e87111e553cc61e783c3094a16e479850bd9db218dc2dc83c2a17716bc3be50b98a160d8a85bc355079a0f0a85ac1b700a542ce1e690a69fbb16d47ee509d87c24272858c1770aae1422857c52d215b0f3c855c6bb0bb942a6010819aa14f14e478d50a585460942851c37b1f3a3c9a842d08500a1410e0e090772086014a850c4730c6d40ae1e785d30d821abc76c902b0c6d427e18f87d2a13b0454036509b8d6a18da84cc3cf212f1aec2e95095879a0e3c29c9040a12700b429c8372a12315241bd508f8d161b82846c3230d2a1b827c7c5291f1d422e28085648f07146c3e68782a1130f8c1058d6ca10f0ff421b5085a0860d82841c6611f7d420622d8486a0ff10cc058506388b6418a0bec17d0e0141f63d0907b9fe2019a83cc3610f461e5a83bc51506c541d6795818106c541ce29685d6a0e31c6c033506f8f461c32836c3cd0a56175a835c401012d41a636a84c88157029c0558026a0cf3c8c036473b8e761cac03650658cba108a831c4d3090d418632e853ea0bf00fc013505d9eae0e0a82dd04306c5416638687a306f13b9e0bb8ee6a0af15f402950558a92414e213837ca0a3081403c504f881e0d82826c45d01a5412e2af85088a77149c29d8636a09311c47eb50478ca21624280853ea0231b5437d4ff58a9a0dea7e4c5f11f5b1fbc3d44f1380660142786c42b10213c2e019806c9dcf14842aa85089adb00cc0374999808a01e2410c69506460b0240cc1151f5a000403648178ab20e12409c0451f99073e0e781df0509204601e837890170f2c820480389be4042400c3d120691ffe1e883ec8ffb199c7e447f78cc210823f3c45113311f6e3338f0a8aa7199c2a945518cce15421b0c35106c10d7e1a8835e86c70d441b146778cc619da367c6650d9d1b3633286cc86fb0d4c1be437786a60dda1bdc35306f51f662b88f12848b08cc12242478466091a1bcc35306f11f5e1838f0c856b0c3c15a47d3847a3fd23cacd6d07a23b9a3abc7950ead186640586188e67202c399408f9016023a3e0c80b0fb11e2640587c08ef31e243bc472f8f121cba3bec8130ef91f363fb87da8f8720643fe45b3903216ca381c8190e051ece40c88168f6320643eb473d90321cf23b2c8210ec91cfe410873e85371f4c14d4009900600223d7c8030f851e9e40187a68ef720443bd470190221c023d6c8110f9918663ff86188f07200430c45b38fce16ca1d7c7b3075d1e063d883ae8efb1ebc1d7477b8f5a0eba14dc78105351de63c1829a84cf1df413347338ef6099a398c77904cd023e399808e8e071cc404740098e060022380c701001141160328063026d3c9e1ee8f26a08300ac1b74fc186263f027cac66f1f293f0e2028fc29f8b0d547e24f738cde3dca7adc0651eb5269e33589a69e8719bc7a14f458cde3d1206ec06501b9036603280d881bf019406f40e180ca03821c4c35707110e061ab838080f3018c03c497f852625fa163c23d058d0b1611e82c48dc319b437040db80ca036a203c359080d19f6335867c86db0d541b640978482025a128c23b04a1159e3378566950b19bc542456b8cde15aa2b1c66f0ac53c463378f108acb19bc2b245698cde15a21c3c357070d0e0e1ab83828a130d6c284436b86aa0daa1b9c35506e50dc61aa837086df0d541b74179847e05e221ac671086910f6338843c886f)) (q (ReplayFast.packedGroup 6 0xf489787aaa4b70e6c82051cf878a0e2c1b5512d88b61eb479184d721d60444018912c90231e8c791803d102201b421391cea4b300cc81c818100a5494e0199042a4a300e41bd407da4a201f2853c71b0f320f9e033836101c61fb203eccf924a62f5403e92411aca0f9c0728ce308d6429a1f3c3e71aa2019c38e8711204600cc0418c54a14f0f9c6a8807d078e038c0758d2f0d8e020627984a480fb0f9c6a88d59214e351c1ee8c5500fa02045ea8cf90f3b03b4884448586c21e742425255815a10da853d0a724aa357a92bc52d0ba949561f08c5507ce020c6a85243878a0e2c1b650a7a14e490a929c3e701123542927c48920f741ec3e5524d83fe3432853d0a71a7a0f9c6a88d59083a103c9268393249e49461f3808b1aa1493e5ea8cf9017e138405b84ed1335493620783e71aa2466c277808919f22f5405f80b7130d492e238842f248b02542035235879213b41fb50a79a3e0f9c6a883c90716429c919c1f31a193ea632c841e8eb73ea403343e79a3e0f5c62a83e500f601fc91a8cf907ce0f446a383d718aa01141f283d324660eb427283f30f6e1ee438d875b0e22019c8c1902301c603946ac800319c6119409780dd00f20ac410281ee87cf0f5c62a924500f601fc68f81f303f634346b290b307cd49161eb8c5507ca01ec9228d630c0e35949258d0d1a3e07dc69786bd0baa14e41d45245a48a3434925c1f31a3d49267878285248f0cfc1175245a48a34bc0fb8d1ea48b48fc921cd65248307ec68f523f8a5a48f635e85d4a2a71194274915287cf33e469e83e507a648cc1f39235017e02dc4c584e91ab210742078986a47701ec5ea5239871a3c6a91bc4bf131548d65e583d517a948ce6a583d51abd43b602390eca46304bc070522f80b602fa916c1f71a3948ae0458d4ea45301fc629522782fe38c2912c7bb07d5488e1ab83c2a433486467b5221a42a314a392c7251e15487e0728066a43b01141c1521b814a10e290cc0eb1a59485e03383d71f6d485601983d722f345e4028521387960dca908c37b229a0fb2907c10700f143a606f90e901b548361e8920b89ca0faa904c4dd07d5481e1ee8810a40b0f5c1f55203822a3c2a900c3cb06d547fe36386c50a7947f61c284388cc7198c14c80990e6547ee21b87e6a3f314ec8fbc02d06e5475616f82e505aa289270cc2011c3128368ea8a110aea2832833c03320ce014a753cea71d1a080472b4ea783f607dc75351f5a06634b28f9c3d323e313641f551ef886e0e22816c6b7205938660fb81fd1c31028e82d8050813f028c04f8026a3db3ee41f551eb87ae01ba8f4c0330e4a01ba8f3c0fb0d7e128a40cc7371e460f8440c51e58a3a3b628f1c03d233d4786054802694b719841294a578d6e1974251406b806601aa4c4c98914ae262c222899294af11242238a609313295c4c4845114b5477e1eb8070a3bb13641f8c3d307e1476e1eb83eca3b33ee41f649e7938e274c16989e6a257190489551d78e1220724f7c57913dd47562c0857714d5474e1de8a798cde19b42fc4a778066014a539c047070929c6019919e933b163c33e47e7933a1f9c5388447088629da538ca73089a29e23f3c44f0fce11245384a0b9416474c532857f14d9474e2be858114cd282e5078a110af6282a8e8d15f07dd473e08384caa39b03a422e80d0a3971edc8e351c988b60f4c3be44a9807a0dea251c4a3076612a28e3c4df07d5471615481e4a38711c409184ca89171e7424551c1881e46fe1b0879d090d46f67da83eea07300cc6b6806d00a601441888099207146ee01c8378a373137c2078fbaa36f3ee41b051b581d2019a199c28f066517762cd89a68bab17541da85dca36706cc2b24f6f88e203720d6c0271fa206b41424333838e3dbc199468d8d1a1a3c1e151b182c201dc09e51af86261b321cac395007e205a8d6c35507960f0a8d5c6fd0df6193c4d351a98d120ae28d3c6810d994696322829105ba09228d1c30b065d46861e290408587035c16144b5896a28445068571141512d625a857f0af2298a25aca6b0ae6299a1f4c3d307d23e6c25a519f87ae0fb48b0806ea33b16d42ec519b87920fda8ccc465078540f6016903ca32f0f5430283eca2b30d4c8ac5195a2c23c9a8c9c6d50bfd464601c918f9fea18148c6d14d0ffd462e2d4869d0bb11d460e287510a35462623284ca8f630ef42eb47518f621d426e9cdd31789461e2749068a30b13948bc9022a2ff460c7da915a9ba734948bf8dd2a30703b403351818e2206828bfcd2322fb0f448bdc4e5034245e67e583eaa0cf419c38651778cd6167a865c5dd0bae1a34865517583fe39626e9cdd3178945ce004871ca15714ac7974dd39a460e9c1d08d251ba642aa1d7d06308b60eba8b8c6bb09ea45be252916d877a174a8b4c6310b7d42ae6878d2519d207ec2b6807f22d20fac26f8d2d2156349a8b4c0390f6a1e8c1bd8667159245a2855c52b215545ae3a1811ca2d3311401c87b50f723c8c3d187111ada01b41bc81f3040e082404e8f28a2c71c6c8b187b707d5459e2dc85b70832105c31b51659e4a42228b1c0390e321c743d1871100a2111c1bc515d87ae45741f551618e5e1efa8afc77b0f6945763da8f231e15456e27183eaa2af181c8ab51599fea16ac80c5157a1ba1ffc7e5c7170f7d1cc62718fca8e07) (ReplayFast.packedGroup 6 0x359e23580f9094d296e091847101ea036a4d3c54920a6132a4d0c3d7238d267604c8f28928f0f4c26a83ea92870f4c9044455884e115249fc03321d5205607690068e171c2c40a86a292770d647f94937a5161c72493c03321e2408a48cc3ab07d52426861870c891f0d5420b848f1ff523be1ea860307d9237e1cb85331e35233e38887b9238d22de01c831e91470e5c8cd4891879a0e5c295836e890f121c1e98f3f244921f61eb80e910eb019c38d91ca90d30f34849484180560e3c1b64829838249d23fdc3d722b51e161f0806c8eeb0ff421a463d88b64452197c6070ffd04ee975813b22550c7e1ec90c0857f029406042b98c861a142e286a0856f35bc6b442b5835217943ed42b185c2172c35042458c7a15fc0b7c2970ced032e3fa860a80bf017c46780cb1ece237c95088a300ca3d644a182e1057e21d43ba894702de22dc144832d12761e2c40f8fc082df017c467806501960b1430e8f5304d63d9c00e800d02de066c12740cb80be233c3ba894700c60b241a288df061a032c7cb894302de2244147832d0f16207c8d385df048a0c7c49d82250bc606cc49b424581960d14117816f80be233c7cb89430eea251c97783c1045224ec2fe86f91146172432a92af0bce3a440eb816183e6393a065c05f119e1dd44a3834511be0c3416488b705120cb43c7878b0ee2207c06582291276228c2f391af0c260922065c8df0eea251c18688b705120cb43c7877100ca22447b182470c8e250c34882c7063e08ba02fc05f11be0d14977805f11be032c00e800d045a08ac0cd893b11464ba40f492e68197017c46f92ef068a382c11588a280bf4bbc18382cd00be22dc144816102de2104065814105620cba065c8b705120b3418380cb029221f44148f1e82df058400e800d00be067c977816f1f66032c43e806500c6091415a81fb1af2042464242b580ca018c63b81091ae90916032806303fe07cc64b81091b0d0586166805f124e058418388b705120504197878f0ee2092412286390c823d8c49f88910bba23ba158c78b0f0a1e3c3b88249048a184c0f982b682c3017c97780cb029a054c43e8fb31081032e970917480bf0b34183832b05624bbc0328063134e017c448828f065a1e2c3c68785103e1ecc15a8927019621f40b0904509564aec4a387fb0652246409a8447134221020b0c23b078200740b0815f108211442268447127e23bc48489190cd60a8c32a92ad133a0ff418085090d71032e49382cd060e0cac6b380cb10d2059c7908841255a114449f40cb820e249c07180cb02e646a415c82a1128e1a1452d894312121b8c96a4d67924e053416680651bb23c8443480cb1ae607fc6b34f21924e0b3419582fb12861a1479089090cc2094c15186fe856b0b341838065056a3c7c43e80cb10d205ac95c89430d0a24ec972847901fd3c7e0b28f85208a4b144a342b5a3524bd415c405f859a0c1c031805f124e23bc1fa805d011a08a40a0816b02ca228c198886910fa1e2c06587850569269e006801d03363d1c166830712760cb43c58785103e269c11488a3259a3c7c97ac9470d0a1b944a149a7924e017e477805f134e166c49f4f4785260a4449f88410caa075c7a352f38c76160433b52f18c8e0922977c3c1076e175a976c7930d414bae3208246a5d30a7496ec65b049d45d600e800d033e4b72705c8b7003a00340cf81e905a245d470552e79286172416b8e58a5cb17243524dd99bb24b8e0fd8dbea5c307fc96fc1f31b994b766dd92db83f636b296cc06318a54b5e0ff81fb1c214b56225893ea5a703ec95f52d1803a0034967c1d503354b362f38689235d4a8603292a09ebf0c7c16349a780be24fc32a89a680bf111422889191082017c7af52cb863e17f2964c01d001a067a963c81f0d9920a64148f7706594b1625592baa5873ee41f752c1894e142c204835ea57f1afc25252bd84fe089295dc6890d9d4ae603282fb0936040295bc08b075141c6019907100a53d763308f5ca56b0a7c32f819104a54ace2858f9ea5631954957c2a30cf94ab61518655049d430e1ee90c2a5571ccc3b48212a2cb459403352a98cc23dfa953c3c1076e4a9635e85d8a5471d4c0e252a1863e3d4a94fc6c70bb10016002806e8f031e6c3c0529d86ae0d6490d529b8ca63d1a094c6d90252133289bc45b226d4a66014824b03b2065a94bc1cd252b15740da46c58d8a18da948c46525214a4e0228026a523139c266520387c2480a947c6371ff20d6c8cc528d89c60fba945c711202d4a260bc8026a50f00f47fa410d8776009a01dc03b021a01b2942c6551f7d4a0e01983ed0f6e1ed43dc871b1e461c44033806d00a2038c940c107016605ca74cce6703ee3a6293fc7ab0e5e44a473347d580161f5293ec0191e9e0e127e4c3db1f92494293dc03d1fea1eac39783e300dd49e61c9803f070949de280856280ab41bc02a527587ae00cc939c3ed1f96014a938c7ff1f963caa7a6c3091e9949be01c8f2b20de3fd2936c091023e036a935c1cb02ea065a934c5370a4a18da933c4d507e11ec61d987b0a4cb00ac1b8455389f6154a8a2c7b70f6a1ee43cc87a30e2245141b1526387aa180c1f7481187ba2042930c4e5016e485278dc3c51e35497e1ea83eca4bb47647a050c3807a3c8c3d190c300dd09360cd801102ee093431b512f9e1a))) (q (q (ReplayFast.packedGroup 6 0x2adc004808305ee062403980cf03de142c29b823104ae08141178079001600647f54257a35208d411b8b590b5e1d62118c1ef0a16033c03983510452289c03c801700623ecc07180eb01ca2b820f7c0cf0312020c58185d4819f01cc0c4808305ee08d411b923d0a1646a406783cf0d8e43042d483bd23421c84018905103dd033e285825a80e7062404182f700e6033c856850b1f3e03ac5b48b6720a63492039c07705ee06240418073136a002491e850b0462095c5d0425b93963e7a12bc22d03222e62118cb091615085633880ad0509062617b8351043e16d481d818900f2266401880431f663dcc79783cf139506262da821f0bfa29e4004808300c648241188235065208540c4822f04ae142c29b85251f3e4b9c07583cf1db2467487a83c31ba61f4c46342578dce17520c4c5b5043e17f419480732076018c11882350466074c1168f1d1e9204ac0508f53031206444568f18831317547978979076206240c78026842b087c5d085b52182087c2fe832900e6041c81d80090106018c11881d31e3a3d2409586bd160217541ab8f18801301fc586808305ee482458a8009160e2ce412b923d0a1646a44cc925d042a2a5c5c881c11655095e5838b1517420bdc58a8009010601cc4da920916722c1c35e85d50a162c24095812f23520d740db822d1f0a2d8c32f85430c6247bc10ad25d152e2e449378b8480132c5403f82f706a216d481d8afb001201e400b8031008601147d98f7301c62acc07587b101b62bfa004cafb0b6a2c542fe903b0bbe0bdc004825704ba096c11a823306ba01cc19482a9045e0b0c28085430c3a195c328865f058228b45118a2b145e27f497982150ed62032161c235046617541618fc3145228ac59989fc8553482411681ab03ca0a7c15489790baa467428583cf144f4b9c7cf4979865208d411987d30dca28944bc8153144d2bee2da8b1506a2430457d8b1516462e861a2822e964716d458a85fd065240ec03f82f7241208b40d581e504de0a7c591813917331af45b1c2ff01ae0c12591c07f025e3cd258ac08305ee081410f8b07167248f428591a90b5e497495d4b118cde45da17bc07f05ee2c8c58a81f716212c8e17b8083164614b42ea8b4d16071aec9578b0316b12d3629685d503ae087c2da85fd16931b9c1174b2385ee2c1e8228b3d03e62c8a067c107047208d495792e700ce1c6438d87370f6e033c5cc8b0387aa45fc5a681f716c52b867ad8afe85ef2d24570852d03ae175400882f7045d2b8603f8ae116192bf62ac903a95c32d245708afd079e1b1c86085d5077a142c03c803123412bf61a88afb93963ecc018807895c32c1c041810716060f3c36390c10baa0ef42858ae1047208d407180f900ce1c6439b80cf15f607cc57e4ae1894a129c268840906be1e6c3dc8b3915c20f541f54b0380e62c1c5a486bd068a175411785990b2e07447c286f9070a19b45814b9997322e84585812f128e2ea2583cb4904620d442da903b14f217f42ac855b21822c0c03c8017006201047d9924901c64b9419180d89607020c118810706522c040959248960308e411a92e500ce1c6438d87370f6e033c5838b0323ce2c025a4c07f040a48fc11a8237161a2d2497485a9077a1af42ea850b1f3e272c39081ef15812c3658881f316194ba69528b49879e272c35e92b30ba92b8659581f31691272e0768ae09393145482949b5847208d407280670e321cdc90780ce858708cc2eb85d5079e1a447e1807925ce0b0c4e489cb136a2cce2be818116653cd60db923d0a163cd2973c0eb01da2d8a79acf35161a2bec0728f9ea5cb03b40728b069e6b08dc1198f34a5ab0cec11752cf879e1b1c07d8fbc9e6b3cd40c352cd83ee3492962c6570a854aee11a823716921d663ac81eea57303ac7cf52af9a4a07dc5a44b5996d207dc5ac52a195b61ffa94fc0ed1f3d2aa60048aa8a5170d8c935cfb9128d497682981f3166546a68d48b58a44b1a742ea5209801201ec55442b18c860ac2897c3dd225d479e1e8915aa2e30f3c8b8413b851a04ea094c4f102513c361ee8f0ca063080481851b1864a46c283fc04720fd023e11c808e856b15bc15a51cb805249aa254c3dd0951412627a91e6a017048c82447fd8ae61ff217ac2f525513f0e17b92e89dcf02947d1475f8b763b9a3aec6711f851c863ae875f0f361c841af806701c6402a8d4cb5520a62d228d0c351047208dc3808fb30f2e038c805835ea2eb2b6c1f650c1879e4a7a849c251002141160fb81fd16412c26581905316112b6e7dc8362956703940738b14950f1aec1e784a4801300245438ab301122b6a559d0c1156e41145709093156645ce3db8ac989ca4812559c3cf0e361e64033836101d603942048ac9156643c63638d66a18300240428a86a0a70d8c7dc919680130d4411c823700660024394904515c2414c849caef03f62b02829c3cf20a62bdc8ce8ac10d8e07dc5645053a1122b02822c351047208dc82787970e0200cc543900701da021455b44b788b612da7fdc5e709713fce7cd84b89f8b197c29e4fb3847208dc8b980669f173e2c2fc4f9780524b3a7c2c5010b1a3c427b3c46509d612827b1c3d723713d1e303925c96732ce40f98b589e4314cc7e24f1f871e4102727c3992341382e27983f69bb311a488e4d6f807201426b4c3d124a1) (ReplayFast.packedGroup 6 0x20286cc7171e25409e813806680d70eb403582089f5701140e48561207d01ae03581fb1f564cec9308c43252a143c3038f4121b22adc3cd80e50f720fcc0a880a3006201e4668812f1a314a560fd8d1a9f5708147d58c43043e346c2878f4720a601f28f7d33923b53f0e07c8eff1eb501ae03583ac9b871e8c38c406b80d60822526c1fb17b9154e0218fc280d74cdc0fd93350aa601ac8be8d1280d7075c10081fb00d629345d08dbe967f46a43ff4a4d80d6087c6e193331b9d154e99a81d7040207ec99b835d16ce011499e8a4d252a26642a9822f23de02b41a28b3f0675154e2b6806903f60dd45268999020e154c68f4a4d83f6087c68f837503ae07ec034856d0c0623bc2a987b70f7a1c6c3cc87ef00ce0d8c1158145028e142c2e59321149a1bbc525533d83f64cee0358ce68aa707fc30188ef0f6e1ef43dc87bf0f321fbc388874b06c6408c01b80b7202e13940ad828f038a1d3c3ee87650aa64bac1848210a6730f5c3db87b50f721c6c791871100ce3c2c0a18f12a66f0234035c07f00d52c0658087fea55f4abc827533583f607fc67d5333a35223ba998c65f1f7d4cbe19e8066a65b43b42198388a657181c8ed53298b5618042e64f839f063552392c0330e494c9e33685fea64308bc2cf82050a924baa98fc7b50f724c76791871120714c5617880dea5871e643da87b906c63c8c3889258a3b31c3c3939038a067080481950d78722435a824c40f1a813ca6232881080d70214035499d8cd619b437e43ad83f6345219ec3e300661c6438e8f230e2201b40378f2900a101ae045806a841307ec5e1406b867a08241d687eb0a1e0d8c3d087170f2e3c8c1a781fb00d613c4600803300a606dc117820500de0f8473c406b9802143c1b187a10e2e1e5c791803300a2436402980b301c606dc0b9806b045d1fae0458d4c875b08240fd808b191d08261d6833d07ae3d1c1a781fb262a301a103cd6d00da0144103820913390eb619e83ad0fd60eb427a833d069e07ec1008c9519123d1c35f83d30df61b5464947eb83f608048ec8f4106c23284241c40920910eb619e92c30f3e1e843cd87eb1fe21ee403381fb192a324428786071e8e0fcc1d684830b9947668ec8c98a5873d048278cbea36f1afc37d433d810a0cf2816c4df2586413a40bc559102e29cc9898f0e867b0cf498e81ff1781302e40180e0867b4c7498f932103f60804042808b067a2fec6008c0b20920f5c3018409152346dc1f6433d869e075c117808509ea40b43af8219043a2a445478bfb1db203ec35f86fb06020cf4368926d058d4c9639487a71e194c8e3e988210df54c8698f931d03f602140458c031ec6300298fd31d010a2ed298ec08b069e4c6c0fd93151a294c6e0fd8c42a633103c73b53178a62196c008531580663eac102822f036e49d402985c720b53eae01983d7233e35b42e38faa902f156440b85a514e6012433d82852627087436b85fe80d7041c102806aa623041c0b94f2981320c441068f28a55f4abc3cb530f8ce6115a061c26d01854c362078cf0a61711ac07c84a49c170f1c70551d98c060f548ec53098b320ea2887c43f221d4c1e07281569edb1afc7b6530587a63572177c31705de1f4a880d02f13311d6e072875b22014c0e1ad8177004d4c0607e84a293d715fc4f552ff88d60382880c0e522014bf632b8544a5d70f5497552fb8bee132297cc3d31e0d4bde8e98fe2a5eb039467b52ef8bee167a975c5ab0be14ba61ea91b8a5cf109c08384b6a5cb10e4267431fa29a0c7a95dc7b7128d47763dc91dca55f1e8c45b528f8b5618f292ec58b071149262d583db0ef9483e21588eaa4131aac35b928ea3df0e0c1c48559075146f62b08388a3531edc3cc83610f721c443da87a307a246ec2218d6ea3430f448dc5105a20a18da8bbc031241d451626f83f2a27f13545f2512788ca44fa88ac4e9093d36e636d869a8fbf17dc1c447c38f861f7c3fe45178a2e143c6dc5103847608fc0ce50bd9f7241da85ac27f215309b406050a183b2072c142505181420a12822c021032d40ee3ae80268267088c0998078833307340cc4feb812203827e1c55b03693df689383c29edb03e42514afd8b6a2bf27a4c0eb19dd1cd639a8f6d19b53cd60ca91029dff003c8544e41806242d43ea4e1b9396386c06f4e2781d63df270dc09521992ea607580f11bd92e660fb81fd1c212e4622e80e909112e161a1830496d30ecc1de85d896cf19bc338804507112d660758d26967333c40788ce89667376c0788dfc96570ff420d4b15962a389c0fb8e1a96470f541e98efe962b07f40f98e5a961b1b1c2ea4759879e1b1c3ac90c0961719bc1c44b09879e42f2583c0ed21012c0e1e785d3077a127a580c3d115ff00e48a24afb843e2b862da8ff6956f2b6c4a14ab39b722aa60f98dca952f39040f98e7a945b340c0f98d148ef70f4c231877a9453116c2d79114944f00e47fa41ef83a607ba511c4630216034a48cc919091127f611d823d0605272e120823d01bd26d61ea807c92f31ecc3b3480388ea42823acc3bd09490fc626e83f08e430f4c8dc42f7876645b2161d18301da1c6c3db880325190aa63db926680130024554425b8cb6094212bd1bd00cd093e1d483848463004c012819683df092c00841898cbe093a067c2ff00e703d4163400980fe)) (q (ReplayFast.packedGroup 6 0x34ac1e786c7161a46742858d6306c6346c3cb8f23211134ae69581f71a353ece5e88aeb25850e4e01f839307052fee1f38c5095170d8c28585d48f070f9c5638d6087cf0f9c0448fb326da2fec54583510f06352467780ed25674eac7d04783a56614b491e8783267e4e92959d2b3267e4e4668281f31a2d4ace7b18cf095173ecc857936d1516455270dccfd01d63392545c75915152fee04283e697332e646924abd87a20faa27ec4e301da460c5fd8f9e836306b40d8828487cf4acc9d68fb307ce2af45e684fd0a5a4eca27eca8d07924e5c56387b10baa3cbc2eb8bc30d862f540f983e304162f0427e81d700221c9c04582fb05e201c45df8e1b02122ef255ed2b3275a3ecc1f38abd0a1614b47cf808b272207cc99d8ce4a75f03b469353918116345c0768ce6957b3ecc1e485d51e5e4ebc0f98abd22aa075c98b9390957b0f242eb8f2f0baa1ec400486c301162af40eb801116220bec7c482f1045e386c102873500ce1c647918d6d211201f255ecd05157a3394686833d23054ebe1e48f2f00122b1468b8d1f07c64dac076808b19cd4ace7d983e707924ebc29692b327672f049d8c1f317854ace7d983e707924ebc28583630f421c5c3cb8f23275a4acc1e493af0a5a4552959c03307924acc363919d204633e48448ce6a75f2c342ea8f2f0d824e448aad15503ee07f467d53ad9f664eb4296932ea75b310c0fb923d18894d969b281f703fa31da9d5c40f1a914ea67b18bcca74f1aec27a8b0297df2fbc0fb81fd17d94e460eb80111f1233a412852b583ee323a959c343079e1b1c58680fb24ae46742948b85256a094c674c22f044b09b411243e7a6da3ecc1f3808c95171b1c92b8a2c8f0733a40fb8ce68eb32c34959875889fb2a2c00483510e361e64033836306c211f4324840d0efa13f45e181f30b621e0a1f3c3e727224e9c6928d4901e2401a9d3cf63274b349c0fb8d16a7230f9c9c88bcb1a92413c80387a101c603a438b8cd914ee06dc516852d24ae4e8e0088eff0f624c529d0d31106c14e461a18f63179a48f428583631f3e038c98852c3a5861eda1f3d39107ce34940fb8d1487cf0f5c1f39205273f13449cec6bb27370f3c2ea8b69256612921f3c3cf0f6e1ed43dc871b0f323c8c38883630a161ec41f393971ada4e6653b8171840a06dc0b85397978a4e560fb8bc2a7231b1c07d92570eb228b29b6cfb318964db46269391102a30fa9c8cfb326da313480391b901d20f4c4da8c3d2016313a9b6d36d271f31140fb8c42a6db1b1c92b932f9882435e0f98c429f673ecc0448fb3271a435c5638cf71a9e0f5c99f8d571592078c56387b70f6a1c6c3cc8f2300ce0d8c07580e50a1634b46708d1d03e64cbc6858d651f860e5408391311a894cbe0f9820b1a164e3c03850d7810a3ece5638bd31f664e3486b808ca3b302dc67b50d7958e33dc86b80ed26da355a86bcaf315de3e7c83880670a1606040db871b265e47646b283dd21ae35129b6c033158e0394670925988d6408c1e3870f0e1a1c6c3cc8f2307ce43ac2738d5c9f67022c9c68ac727222f4c6a78033158e0d441eb92591f3e019c8388fb30e36060457991d8a4b32b1c92c83431a5a03c46ab525981c64c441b1836107ae2bbc5798d5726da120492c8fcb24094e469c89393958e48b69168d2ca7232b1c9c88d4ea62300cc3cb87a10f363c8c38b87b926214e465638bd307ae2b1c5778af31a3a07cc8ec87990907120c1b0538f820e3f0a9c6cac718a54e2e91183a49e53139c794422584d608920b8c171045d4e262ea86c321954e1e07680f118cd4e1658682c10fa616e42e9516387a2458a9c1c3bd094d4e061ea8cc8a6ff1edc905537da1f2019a9bdc3e10e494ace07192b29fff139c7ff537981ca369272cc181202d389671281f31cb14dde6fd80e91ae54dd60f98c90a6e707cc7404759961a142c1b1879b0f7248142688758a6e303948b9d17300cd4dbe74181f31c8d38ee73981f31c753ee67dc9204a6db1c9c79187990f6a0d842409204a5bf4b7c6dd536b9f3e019c838871b03024762912d22512314da61eb933907d64d9e0a381510e492fee285871f0e36175479f87b70d3a24625f7cbef03e62fea9b2cc7903e63222988cf1307ae481403680b309a24c429b1c1f3180d4d860f98e8ca6bf1b1c1e785daa6bb07cc6e2535b83e630029acc1f318c94d5e0f98e76a6ab07cc60153539ada4d4653b934f840a4d360db822e9a5f03ac6974ac7958e40ca9a5c31d0bf94d2621f9206a68f03ac6224f499e9234929a1c219268545ce38d9172a36f1b541a291b68b4b19bc33585a4a68b0b1c17f5341847608fc0cb4ac7810201ec563533d83f633ea563c08101124cd499e81fb263634540fd934101c603940768ac71586345c668934506c61e6c3dc8ac8a68b11ac04081d50052142c2e381ef03363bfc7e191db02ea037c19082150f6e0aec3cc824d06c210242035343843a0a129a0c0671f3e1c6c2e387b723b54cfe3fd8fb59f6a460a99bcf270bca12a27a0c0ed17990206104806b80d602040418f410f421c5c0fd933726794cee0768d04810307ec68d806b266a020c99e820103f60204033871d0e224cde86d8c428103038c07280ed1886343c6688d1700660204285836326671e84990c717204502061e3846b03ae004477f80df05e2) (ReplayFast.packedGroup 6 0x405c4b38107025e477422a8e1b25d5114e1e580450c060e3490e83850a92139493187b70f7a1ee438d87ef0f5e019c97580e3040a266405b84528b9b0eb403584e524c61edc38d918303f6345c27292630f6e1fa43de87ef0e36019c0ff87bf0e961ee438880450c0616ac2e683890a924bac1028999020e02dc70dc20502b6015c195934c8b9b01ec05f85cd086e02b405b89668b9b0f2c071840307fa129c34e85cd0d7e142c8fb8e1a9e8b498c3db871b23064f3a3f6cf45012d114e2328427097e1fb42294983a46e487222ac5490af211541c44967933208ac4b381451305456621b862d22d140d684384a69f9314142b24f458c5a16fa6e1c65f0c6d2b7e2998ade92f308ac991406b80f601ac5638bc680d74f4403d806a8f531c7c79f84e109191a1e0f98bfc8bdf14a48f245859e8a49dc2c1cf4f03350c4e58890cc8553472415440818cce494202ac08100f601545e541ad825e01e202ac1ad010201ec02a806b1a9a353c51387a50e360c4c0338a8b0d8e3d22189ccef1ed6019a02ac039035a020402a807b00d2370c1898d4d144e4c843d5431388f20f6c1ba8ddf1be2153451387a50f521fa43f78705207a37cc2d5860122b23f242f783130d0e40d428593290b06161431d81bb03f608043518979042140d61d38ade9b8706b40408cef1a9a35245138dc3230506b604093a5035a0154040807b00d6353c2968cef1a2a4acc58692cc95bf00b41e5836e835b015404083750bbe2b7c6998add035a409668a81fb1a9d020681a807b010245ec9da93d9204a2f4482993970a162c32812d1e707b63d048128c2ea76b4f048bdc3db22f6464467a4081a06a01ec0408055276a4f048f38bd3179a14b45869396a76b0f6c8bd807b01020f6c67b925723721aec678503580aa01ec81a93b527a62f1c9ea93d984122f4a9ebc6030c0a30e29eac375262d4f4e1ba85df00f62a345e38a89178606b40fd8bd2835b14cc016835503ae01ec434915124ae41b40cd87d51dfe19847c480bf0b6e43340ba822f0ad60ff403b81aca7a307ec68853cf83f6345a81ad3c1206a4f3667b93c983f6339a9dec1fb1b8140d68c8805506ea01ec81a8de5262f0e9c859503586ea177c03d806303ae14b492b8011262e1f5477f8b1104763e24117807719d60d540168869079a4c0c86580bf150a0ff40d6c59f01620a8c0d6405580aa4ef2812c6052069015602a835d279240929e5c4e908392c0e35d8b02a79301ec9e393b527613e861e78fa080ab01549decd0300f62f041ed917b19c901569de93c900a937662338dd8a7934ed49e3c1f319cd4f0e295923c80ab0154677511588ca44529c3c22900f101569de805503421c3c6a48a978e36460a02ad3bd016e01549c393c3275a4ee454b53c59db20f2c274849f0df6105c3698636a78707fc6a753c180f62efa9dfc60517a14ef603d93b0a6d34da403353bb8a560daa9dcc52b16194e1e67f9387204a4ed49dbc1f31b814ed61ed917aa04b34cc8128cef25670d4c7b592b2a71b11c409780daa04b34cc9c693a51a9e4eb467786c700722a2c81253ad9a2a07c469253a580f62f2a8acc03907b64562937c1c124dd4e861a9845b2727406445b40558072070402a8ff4a71b020c96b538780f62f1a9bfcac719d54d7e866935ea6f307cc6e7536d86aa00ac7e8477b83e639722f0c1f31af9001e231810b01ca0f7c3ad8067000e1c6438d87ad0ef61edc25c85e107e1477603380e519bd433e30290cf0f4e47729b5c1ff03f6383270ece1d03fa07dc7064e1d9c3a07cc72853698e364dfa0d6c063043606b2962c35b07620eec2ec92c50bad4c5601493409c4703b49bc4e17860a2d8c07f4aeb95d6385c0fb8e229ef33de407380f119b54c460728ce095171e6454551e79f6a479a5acc0ed16b14c2e07080db01ea0b0289ec1f31a113e86363930a8d8b1acc3624e3b9c7607fc0fd8e0e9ed703b46a446258c4a3daa190d031064131be5ef81f717b929b69c38c6f01d6327a507ca0d14da29a42bc8a0e9c4b03b46ab4e19a27a037a241d2871d210c8670c8e24849b1d645638483271a4c44126922d00ce1c6c3db83511f422b1c67b8321236f103c6ab4321958e0c845639205232e250c2688d65236e3572126cac724322b1c97a80e319ee33840768d57262a342c12683218112353a126cac715e22bd41eb81d5005211ac56484e50f6e3eec3cc840906c6142c7e18f9703de3bfc0ba80df05760c841268215080d4c5656387eaa623021424152c39a161fae0f98d1c89071d64563938d09061fac5e980670e3a1c4456380332457408c67b47eb8eb24e342418ac717a61fac915525980223bfc98a522b80664bd46a78cf719c203b492c8d568fd72b1c3ac938d09062f4c3f58cf689072b1c5e9848300ce3e7c38d87b70e3a1c44019905723b648aa241cac717a64e4c241922b958e48aa241c0e3158e120c7b18d5689070d0c98884829f73074c0e4828497f7139c85347eba3de4da47cf857d20e11e0e7dc90768eb32fec3ac878307ce1faa7d9c2ed01c12bae0f981fd1cad1fae6aa87eb102a33d23f5c7eb1aaa4cfc67a8009010a2baa695c1f31a352bae6aa933f19ea2bac1eb8bd11f664dac1f580e31f0612041a193a08eb34b0c1f38759011235323acc78317f60f9c3ac8d2aa5870f9c3c18bfb17a2)))) (q (q (q (ReplayFast.packedGroup 6 0xe48bc49cd877a430a3c9c4e707ed0ba69a4871885cb088c03c42df85be0ba41728a308d4f0b3c196879305711a9635286130d4d270e333828f034e3d42198c327211d096619a825906610b5616a82d105ce0b944ea42d585aa270c1748a2e85ab0b5c16a89cc944b0b9c16b8a248c8319047c6912aa80f0b3417082d9145d4ca601e92f39286458487552c5a1d645841f851b1879a4ca28d1c02b071e00fc03050d1879e43424fec02d13f90a4614891a2a07f050402a455386aa4b120e4c1c9207d07360e6855294e3181c53850bb86a642ea06ac52501a9442e14b92f2a10f02848d84b97815a421a054c0a922152c6e0038b1a89272a3c5cb409b87ba026a247c493091d40662d79019144d5016388879b20ae0d8a87cd0f923050776015853303ba0dc400890831fa944b6896871900cd500e7bd8066a8031b442fc53ff8cba107a9fed16300cd4d263d19348a7f700f436a90a38bfa17e4102854921454f961eb93e4863f0f6401c84d9063d3c967929182a7f315bc1b153f7871e00fc0ee85331faa417682e9264a077147481d40d582ee157c06a53f58d762da486853f38e8204729f8c3ed1f963c4a40bc38d102d3f367e6800b173545e61e891788f53103c07687a92305187e318861f083d4fbe0238091070602b47ad442586221092843c4bf210d4fb67ce92069f5b4a1c7d686010a9a16ac1ed85f09f333e6469a53eb938a34829f4c07b04994f9e13b8635086d41f683e835e8beb17d40d98fc88f972c1c3e58ff12305418678f838f007e4504830431f863e0faa9f2c4d907d6453478650d18d7643429f1c3fd07054f8603f8054a7bf04147b753dd88e2019491153dba2ce46b29e9c7270f4a1edc9e953d580160124845836ea7a74cdc8ed53c18e3646d2999c12f099940462789010a26b11b423783bd0daa46742eb85f90d6a44d28ccd04f00664cca802d00523314eee35e919c97f711945fd46d98db22662830cf1f20c221029dac3d5238d454e1e791528a0f06bc2838566a74b0424898537180f61d628eac6532241468e0a491a28f87199c27d87c2a0d718d4311841a939f039c61e49c5a3aa273c4e182cd1389273e16c82d1139d271e4e382d105ca274a06ac5b70a11030e13f80c2814f029c06a906aa653447478f4fa588ca41a47d28fe6a3330d541e59198a64333d40768d54a62b14e4016819aa5ff0f3c35d919ca5d704243924097880a02a404b478580661e12959c5b51cd146368c68d6895872a3c0fd8ac295e301141c24acb87ae35b2547caf1151e2b2c0fb8ac2951f001c1a18a8ea52701fc3ac43e78ada01fc1f3523783ae14b400851e5a2c244a211fc063047e09041ab9292a0eb16d41e79198951f08f411d8a8ea04f02140034b9b879a14ac598c38d06dd2b5e1a1822e95771b8437b4aa5879a14ac2e94981875646fa4aec95d0296050c4ec495d9302051c4ae4a9b87ca01340464983847a090497f40079572001c54d898295470f940464a9ba6e22aaa4c1cab9000e260a547c6bd05fd260e4c18ac3156a479407c81f7159527f611f823b0a72067a4c1caab267e2b8a4bdc44707d525ce929875892e3075498a40bd8f321c5c83a4007957201ec00389fd15120d54031823f04822a3c0228027005a2aec4b884e300f609dc134835500c608fc1208a8f008a009c05e8635047602dc4b9838d243a10dc4c1897b270e05fc4b5497392e62ba254ac3cd071a4eea4b8c07b04ee09a41aa8063047e09045478045004e02f4016823b15ce02dc4b88abb12e6139454a8ae9071a26344c1897b270e060c4b54a95879a0d5411f8241004e09d4295836717360e1423290f5211525ce016862304ea09a42b6867d03ca25be0e0896f06ce25aa4b8c35500c608fc1208a8f008a009c05b807b04ee09a405e802d0c66188c13a8a950cfa079429f8a9b157625be0e0897312de15ec4b84a9b95d22a56573807b04ee09a41aa8063047e09045478045004e02f401686330c5e08ec7e6838d243a139405b898b130625ec25d938712d616fc8d6817f16612a3e56b917d256527f6003807b13fa2b4456b917d158e479c5518a8f153527f64fe8ad1158e2bc427e8ae293fb2b9c56889fd15272b1c57849fd88ca018c5118ac3136a13940fb8fb71596038c4fe4a8f80f60f949758a8f0b6a43040fb8a9294470f3c87a41ed81ca4da2003d23704e609dc255813900f62ad43ad800701ca118c08584dd07a601ec10f8999151e2a541a98aa50bfa1b2c25c87cf0e721df40f68a22954b16d40fd8aa28eb71d6c0728001204d001e26e800715494bae03d8aa500aa2a5291bd23715c64b367da8946a56701ec5445289843e16d42fd5237a3ca038c26e83d31f6f3edc033505f847e09041ab905ea3ef125c8f2c46b139527f636389fca3bb075c296925705f600428bdc3cf21961b042ea5169808a0d5c031921d070a1d742ae9288a2b31b1c92b503b8a522c227a2c67d0fcd259e022835700c6259a70dc1c100ad259e90e927d20751c4e38980568fd301145b381c903a644349c346d9820e404a33dc6ff0df619ec36c828480d701ac02a85cd83f6344a1d6c38d15bd01ae03583ac88a745648d643ad80f60822035c3ad00d6173422984e51e89114e03d8045017e180c1ea845309ca02dc1f587b70f7a1ee43df871b0fde1c443d7874b00ce) (ReplayFast.packedGroup 6 0x105c7beced91ef93766338866f07010bde6ec82f68a130e448cd40198796119c234852f06d610641de8ed90aae142400c8384a5034a04036543d9db2105c7fc91aca87709bc135813ca873173c2e883c294d71b1c535543788ce0efc81d5133a26645e2a16c46509d23e9424f540588e649a2a00c3bb06b60d64298858b280218da92ac6a90d6a24ea361c6b10d8624ea261c4c324a9291618d813c946b28d416c8a44a5a70f141b552c988ca4b4a8dfc3d700da45843fd49cd88e2036a396c03900a615dc6b4448789aa116c24347298f2e27348df45f1a1121cb43f78729006616bc10583e3285a50142f85231a2ce42628f0c6d51a510cbe8989161065d476e147832ca37f1e5c3cd88110f72134455e50a5885e0e22828ca8b0f6d409e27491daa0030e2c8594ff787923cba58dd05b14ed2b9e024856107092b761cd8ade95870d1437c4ab98c0e20a2248c497092212748004ab58b6a4302247c419091d2aae2bb87fe9533117426f835307d61edc3e2877d0b862e42549c0e908ba46fa544c3a9243927f62da8ff709f1264e1929050931f195485240d781ae01dc09b496f8caa0a8c12940af815e478247ec01511ef12ec5684793869e404231ac69d249d12ee47b84bb1572205457144bb8f26020c23c8a93002a188c31a842122a623dc29f827704e604f454484bb157123de045879291e7125420d4793958e50a2319c1d7002118be019820b233d18a62b68758802b005429fc089204e2b7200aca8912de022c4b7801515d2020c9bd8ab9016e14fc076918309c21c7c7f7815715560444573453f84ee09cc09e84bb95562b9c57191191306039455a423f847a0904238923083cb116c26a924e818b137c9274015847e263c0038add078a15b4319862304ea18d406285670716079400a800d0706490c31793e683cb18cc2b68275018a159c1e2838b07ee18a431182690cfa0d543c983831fa24f9c25d802d21ea079429f8a0a8f2718cc2b68275018a159c00592430716382ca1b462f8f26107a062c62304d215b433e83c506aa18cc3178275018a0e2c5078381070a0fdc11481e527ce005425d89fd097a0f0c2ff85be818b188c134856d0cfa264c13b898f018a0d5413a8635047610e40258fd1158607949648a9911ee23f42ba88f29587188c134856d0cfa09dc0628511141e2a661b283f50fcd264e2b6827504d200b4a1881e5141d263e045896f95862b7211fc62304d215b433e863304ea09dc041807f000e2c6c0628a99016e25bc11f8567074e264c4c88575131d25be54c856d04ea09a401681e512de2cb2a18c399072e09d4134802d06ce0794a1854378c6a188c20f54358e1e0f1c5fd50fd806643f2a19c3c70f2550c62b686330c4609d4134838b0cfa159c288542da1121c9c39487990e2250b41b1424f808a093aa17c24d1a75135e26b84b6a85b15cc53b542b8eae203c0b74641851a1902a14ca8f15b943f679191ea8eef0c4404c877693bb14d487e49db86ca10724dbc9dd136e16044ed4da3832a063432f823b1e6a04346d1869b12754f369e694279a2e07ec6ab53cd81da4f32a12d2f503f635ca97accd101ca339a6b9d2f5262235caa11c355076217642a2542183fe4d82535ca6b2181189e313841e839700a40e553779a6a03b46754e239c464dda96dd2df03fe4b6a9f8c3d727e1507e0fd8e12821b0f040864da3877e0ee401341cb83962f8a6b8cda3283e03b46b8541f81d2368a7b5cf6b19dd50761e68372a817179c8d753838b8a502c30553298b0205ba531c46b093d1f663ec8a629f9f13647e751bd87661332763c049237938666eb93711bca3ae476393291d5d375e03d9371195535ae07580e71ad52f8e0ba819a95070ec41dc84a094cb29946904a8180aa2f8a535c3b5270529a63bf8d2485430a840b680c094cf19ac33686f6943f14b42d349f183ee080473349ef9b9607dc6eb49bb93e227bc4dd8575137927be2c089ee93e326fc4f9857713e1036606c81348fb31f64535857b14d1285e2858a1f142d29960788d3494c7299c531857514c9036670c80d8943f15fc2bd8896942f22644a8857d128114462888a1f1506285c5404317862e0b02a0dc7ff28334534903528da17a47ca7fdc11108b60f5c27187270f6e1f3c0388ffb2519505e27180ed13014dee2769008a25b0f848964ff582224dea517c03d1fea181451754159e521c32a09c46b2445428e01e83dd2145400e8c180ed200550461eb87970f363c8c3d187b92262481c25783eaa81f0f449fd540d892a10724c0c40f130246e28edc3cf08ca1aec8a984a50812476a9d0c3c90bb1456e29d91f90c6e19840cf4f3780c63cda806c4e3201a456a891d123100d3eb61058fac8a1f143c6f25021897e445a315c6310c5611da7edcfdb1ad529fe69690211ae5145e1ae85170a1e381250ec3d92741286e2c585fe943318743158544942f15dc50d45118a22285c50c85711439285e2bf857914fd14462c085750af6285a287c50f1b7614546f3450f8a1e14446d845918b223e52307c5e30d9a183ca05c7f5104d50260c18d08a1fb0d5489990fca57744cc3d842e99f4e1c6c17492baa69344c48b08abca5771edc55e51db81c63e9a8bcc5b5216d423e2fe85f90366159a7c6c71b25753dee1e688409ea3042c0728f7b243d28be8a691da93ab)) (q (ReplayFast.packedGroup 6 0x48e627492c8a16300fc1c14a2585c22892290c521216142ae29992389ec30b5c7b04fff878e3ffa110c3cd2155072602181c8839b08840e6404980924a5a6c6c3991b19130e20184c28cf7267433d53fb87ba4fea89ac3b322694cb6137932c83bb0e6c0ee53f5879e4fd27d2c4e91f4901ae0a0806aa70b0f3c9c2524986a649222c8c35b06ae1642a3bc05b074122e62248846830b22e44498185110951ae1aa8359092e51aa9a5c35506b24d2aa3ac35506b21fdaa39c35506b23942a38c7430ed951be5638d56a8db0d541ac946b8cc2108aa34c35506b21082a33c65906aa0d6420d5465a7a234ea7e2c35b06aa3f1225ec35906ae12f29b5c65f0a894d2e329841a9f070d6c1aa86510a893a661aa89f09ca3194c210431986324d2a4f8d36b1a75254e74c81fb13e239422e5c93d0b96254a50bca171f05518e32c8420a8c301341d048b982fe060445c46c38d860d5456a4ad18882245a361c3550d863482479c65911e51b0e56886c296df2a3c5b7545f889220c225ec4bd08694ebe4a5857b1271436686c93af12a151762b78573112d516e336868b127551661aa835700ba0e8aa2bc35506ae2db42a68b82a80b255c17088e2a7d70d541ab8e930a9a3a6a9d7c579112d4eae1d883bb0bad4cde53c8b82a5ab225c0c188bca56f0eec1d885d8a3db020c126511191fe11144754867920e0fd4474485f90be219a43bc6c51acd217e1fa885e8297052c43d815310ed43d679187a3266d43a605b91e8a1b315d42bb8898a18f06ac2b542558cc20952169c8af05a623127c1c93d112616044a04d5b859a0b5c4724cdf859a0b44457414b8296052446e4b399672230416b88ac96730b4417388d495cb238c41a844911b52b8e86187b485d30ba40334acd86ae0d541cf4a9391ca230416588d494c323b421f844d14ab23ac94e883894a7241c4888a5186b20d5c22884451076486c4824a4f86aa1072521c6570a7928ce21584d3122d288e2078a9293bb1f6c490844310911f6e220844f10791f262b683a48dbb0f344ee41cf839e4b5205dc099029202ea347c06508d6288a30bc41d080d090612090e88c271b7489d424184820254934411f823e3faa2e7c43727ba10e2277c34f0119030e2968539005213bc06180830751030e309868f0d521af435d81950326004c00685390b9e17443ed8a07020a019c38f8f3f218e1024061822f22224faa061c4ef005202341fa86bb0d7a041450386170f92064c292852d0b9e1bc411589bb227613dc2b2837f01861f9a3edc4ef005214e429692b68c27142c7cf86bb09761a3c35e800f01c603c47bc8acd0c264382347c6a90d7a1aec00785390a162b945718d3524d228d47cf46178d7a1aec29c852d0a1634e47c18f9e8c271a3ca0244f78f9a158a277c19309de185c30986bb001e14e435e86a90dde28cc27b87db24d228d40b589b6946b038c7bc847321c128ce08289b7140f2ce407593ae8f9b51147b985f889df184c26886bb0a7214b428584ef140e1f347608efb06c60f4c8f64a078d76003c29c852d0a1628ca277c6130d76004c006852d0b9e174434e8a07146a353426884ef07864c8422c924e946b1aec2968d54940f184c35d852d0d3a35346aa84d11ab6116c927808b2641184e29685d10c26281c1fb8d4c940f184c35d800f0a7214b42858a071467355469c8f9f264203a47c18a5b19bd281e6aa87cd9a720d8c9358d5a8c2f19bc3358a0e8c271aec0ca85390ba2107430b86f10d7a184c1fb8d250f9a23de9d58d328f9b28cc16c8a428c27185c35e87c90de214e435d841d032a142c3e683630f421e6c7f887b90c26349c51a84d909ca019c8cb8d5319e23de48058d588c27103c5198a4f14aa290c26a830d05b2184a3e6cd351a42137c51a46178a721aec20e81930ba2283c2a4866f07ee281c47b87cd083a34d430b84df14be160453047cd8052170454786bb001a174428583630f2e1e6c3d187b9081e2f348cb8d6923e635646a08d530f9a43d4508c46f24d1281e20e8a111a6523de47b8a069423185c9d588f794a2160452948b78eb234e23edc5c10fb51f863ac8caa8f9314e447b868b0cda0654009800d0a72173c2e8850b24d20f0c23986bd0d761b9c08187c9138a34847bc8f9e8fb72a3c25d8b6e8f9b00340058383080643d23b8d133079a0dba30bca11140e112c504461385120cb43c7878b0ee2207c12486130d9d15a62b385690a0a15fe36f85fc8a3722dc86c87aa84bb13ec3f0861904ba1f6a158c1810b96190c2bf8245101a201c3e687b30a36185c15846c98d221b229f0c3cb082e1284203884120414ebe9d78b38a667020c9f051d788e24cca7d8cfb104b1091e35291d7048d515623f86a4a8a744ac4078f770fad5146184832ca89f1604a26c17f0275512e0d381c6a893119425252f1a1da0e2287fd0ff00f10a2e14592f0a88f0a2c12454458bf206cc2fe4a6f879a14e42eb4a5d94be28242bb8a5c9483291c53782cf148106d6283856706b6009a0d7c2851f7206d40d78196a88716d42fc54418d52174a6c6c02b1b1950de2da83cf14f224ec76c8f36a57f50dc79b4485881e1212234c4690d1a129a8b8c50b2479450627a92be8bdf17bc868505f8796210420b84191e3e00fc1c7802b077e11a46ec905f228218da808c347202117be2f79170a87f) (ReplayFast.packedGroup 6 0x2444464945311b11b261dd83b1097607a42eb468986ae0d541d0467386aa0d5ca3b4655a5aa24f2320cacd030118261dc86d30991165e2cb88e505ce22ba2cbc2e105b223022c8c5411f8a08c22b8c8e511c62224457817f05ce04ea258c3b906b20d5c97242498492255a187c1851a110c26184893528fe2202184c30910f612b443c4309896212cc48b42e3844e17f216ec8990c82221215ac3b90563523426442a18b4e29442ce429986b60d6494e42939ee24692146c35506b24192124c5c912a1091631d8293224619da0f4c65728b5060612281e911ae23ec0c086fb0dfa193c481830d133a0ec41fb835b06b212ec92a86b90c6e19fc34886ab118e1f5c458928515a106060f4824511da235c1dd83b106b60d6412489010dfe06042e085d30b2e19444458f65051e231c16794410f1a1ecca2a86a511d211e49a5418183d2091446b82490dfe24041ad835506b206042cb86510a7a3e0c4458f650ada16240bd828f118e23d4a2081a725461e3a0c0c24903d2091446b88fb0dfe24041ad802500260d641ab88f10b8a190c146888b051e15f40c088f51e2a228418486a7118e3d9432a86790d91060647888fb111615f427d81a703021d42146c249120223ec2e281e9048a1bfc2c888f50ade08a445082b50bca1f743f8860a849312ec0f488d7048a1b8c47f899d06b60d64a2d86b90cb615c44589453051907a6124822b045a23ec450888b034a0bbc46381e9061e1b9c48185e70d1246bc7a582128493240412486eb11f623fc115822d0532222c3c3880922150a6645083451ec20a3641088c6849309141dc948d099223ac12488f5120623b425683bb07620fdc47d85f90bc63bdc22384e5107205b47014249920623b4a4688eb095a0ee4264890107760ec412483f711f651f42c488f10ba6171477a844709ca20e40b68e00849344444764245848a092447f860905620a4c14c828d11ae20e44589475054223a4052844111d50ac615888ff11f6240c171835b06b20cac37c82dd101e3ddc33982c9059a231c11e869105b222c432d863704fa1f4a339c30d0659182647d8245049223fc17186e50dda240446b863b052619dc4078f7704522284170945085c70d6c1ab856d0aea3e5447a42b1845a235a124c2490dd2240a124c2490dde2402124c2450b2223ec47a85e309a21a7434085970dea23c446b85c50c8615bc18691a71046209c3d987f50d421a7c30482e31301091647d84d106ae222c12288ff0492240437a86e911ae240c1478681061a0ac4a3e81b511ea178c2bb81a70c1e469c7748abd104a209c3db87530fea1e640e28f3d0c150ac612288ff0492240437a88d70dd2240c1868681111623ec14782b1065a1e2c40f8fc10d9a22842f1938311e90ac61248901048a23fc37a82e111ad092612286ef11fd091644586730492169c47882b1048a2402364c8b1033a5022122c8fb0dca0914481947d100a1ff447a42b191e223ec2c083bb07621a742e285d30d921bb415888d68d9323ec481947d036a23d42f18f08849323ec445824911ae1bcc37689011206442c402881f1f8208ac45045a58b921842124c88b052e23ec2c0835b06b212ec12489010cae1b94481830d05ba203c7bb832d0b4a495431b86ab0592195c36482cd118d169647d83bb0cde29e42d28bb30bc623d216ec6770c7e23cc474424986560a5c33988fb06b60d6434e910b290a1be4403880f0ede3ddca3d88c70d2a3d94469865d116223a416e824894ab11042278a548ae315b41ad83570c46195c2b88f688b270d6c1ab8592a53b08ec32d863695a35234a338904950b236c21f88d8913f0d6c1ab940b0d9a227c2ef85e3150a22ea3ebc2cb0fae3494696878b0c064b1a225c90714a64a742258ad0a92f3de443048f386aa0d64479549583ee384aa49c17f11793da61ad83591526285c337947d0cae3da2a3ec35b06ae06d42b14955a85651f44aa542b8bce17b44a44579852e069c2bc942b038d1ff63ee85e30ff9524648985c5121d523e3d192509527436444a89490b02252a169c2d31525521ea438183117a171446054879136171444b41b58776004c00f801b00460d5ca2281b50bf115c67ca8570a6d70d6c1aa936a91a70d6c1ac823b1b850b4e46982d2a90b19ac33686f8a907254445cc8b9123d431e863857112a14ebe4a088430892246a2b8d0c7129215c449e50c7a75e15bc2ba89408b2f165ca414a5186b60d5c86345938356164c2b3490794a6241c227844d1261241e41f8a5110912416482883d290a20ea482c905290a111c4834905922e11344824451a91a11162229487122e11444904445907e2124222883ca91b0ee41ac8357086a10e405684cc887b0d641ab80ad0879522e1ac835708695226323863b117d521e224844712615216221843f107d520e1dd83b106b60d5432885d90a79172e2e594818b92171c4a24307860e1a9aa3fc4af12493e0614b8f80a8fb17944a748a58bc62292a3cc6790c6d234e16e82cf1159097e14794790f1e51ec12f88d31f03071c7c0910aa8f70a3ca20425f851e097c0d3832d059e2342a3cc8090ea6442c0e381a712954e0e2b6835b06ae2a142c485df11e24e0c3665441860e0b3c196532d927a15dc49c52c984ee4cb2528c44b14a14a5e2dc9440a28303ec8a042498c9a092206bc15f01ad))) (q (q (ReplayFast.packedGroup 6 0xc040718f9e838f244c2e4890e83470d6c05d813b05ea06042ca86f906b2035c32f8f6503460eec1d885d9290a234c36983570da21e5437f84bd093613442858d251a5a0fac12487b70f321f6c1af41a3827602ec6ad88c505c2235206bc0bb030204ec17a85950dfe1be424d858b0b320abc16981a301ae20820d1c0bb0276521417a81810b32165437f86f9093612f415782d306b60d647b28529064608f4011856d06aa006c1ab84e909820e84058804d050a520c0d18597065a071c8db891312223e04446432d8302164469240d786461a5405d84bd027652141dd86e10bf60cb406b8304865b08f40c0849b0036008c0589342838f0b241ad80bb02760bd40c085950df20d641698f650c720c8c11e86ff0936166415784bd290a15b41aa801b00460d5c26083a1016201341428ae5034625fc1248677101a203c3aa8f77038e0cb4185887085a702ec09d82d30a7a193417f8d248c9b0b4c05d813b03020bfc2c8c0bb02760bd42ca86ff09a21be42cc8d2d0c9a1edc3cc82310b2119361ab88ef07d62af41e991e11d41164679e8cfc8a7b0b4c05d818102760bd42ca86ff09a21be4a42850b06b20d5c2e0853d1a4a2a3c7c786d30da21e5456d83ea8a831e641b142d3827602ec169453d87760ec495244c982fe22ea17ac1810c820bd405d813b07760ee41d8835506b2007c1ab83f527161bfc02d86510cfa09bc21c890485eb0d6432e8355084105b632e83bb07620d6c1aa802500261764a1187e50b32065a09dc3b1077602ec0b6853d0cba174c09d82f509921bdc2e5822d04562e846968821167114f6a34816c899351cc0b644b186b20d5c263843485eb0ee41d882f5094a51b2145d45f111d04ee0b69475017605b437a818106aa0d5c1fa83a100ba126c25894890dda04ec46188bd1066221445f86812652112440288b5103e2e5c44f831510e504ee05d816d0dea060425886ed05ce522424d813b12a22564424868105161c2440e86a10d46171423c828d128104ee1aa835707ea0e7c2b683a100ba126c1ac912b0276201c3d98421083a197423c84e929164ebc32a85c50d4912c61aa835709361bd41ac89571096112449193cb0869112e49189570892212a187c8470b8a210a0b6c44b02da0c3c2258181058a126e1fa867288971bac0b6444586aa1642187c6ed120d0be61aa82310a820c3a0b6c35506ae05b40c083f505f20e7a21ed3211f3d0be60b681810ada4dc417c439da3ca26821a3c18105f30fd4344416d830205b417c868885fb16542e942f981760eec1d8807b0bb20932178d32d112505b605d83b90762127c0b6922f291a24120b6c3b9004605b41a3816902c6036c7bc9497105a113442f42ef86b60d5c8638f95142d0b161ac83570896294c4838931087e486c49042a586b60d545214289950a237206cc595030102ee05d91ed01760364140c3f50301036606c868b0cda0a641ad83590dce1ad47b2878f0d76036433686e30d7a4954a338b65081e294a06cc6a901b212ec3eb40d981760ec41fb86bb07720d6437e80d9073a5234a3384c90976495414182a523f5036605d86fd28fa036492a822d15262ba206cd47d0dfa0ee433882831fc208b45498ba30612058c0418a44817702ec36481810d12016c06c86bb15a103660c086c901760a2437e868900ba0a04009864f0562440c3eb86ab01b10ac61ad83550b2a14f2140c0bb0d920a2437e82db03021a2402e82b105021dbc956818501c61e3c16242db847a1a443eb42c586ae387c692807b05d231e2158c289017626743c3428989761b2405d83b905620d5c0c083550f1a1bc4177828102d202ec0c083b90046023402d828901c210f4222428980b61bc417c816902021aac35b828912750a0605d835506b20a04a318a82851319c4222428183020d541ab947701761b2456840d980b62b4205dc6ef030202ec06c80230ce623cc32d83b90502094413882990d221aac06f94971ef220b4227886e850302ec01180d9030208ec1dc835b06b20bc435f86b901be19bc404850b0ffa1cd47cf40d98176126c17d816b020902ee0c0835506ae0e8405d849b02d606041aa835700ba0e7c082835b06b21af4118876f1622061435c8007165902ee0c0867306aa0d5c37980d905021a44a06886110aa216c416864d05b60a24a2387730e0e1a2402680bb088621448108862850303643f886ad0d563de206cc4bb0fae0b1437986c903020eec06c8a79036a24ec2b686590d6e1b34344807b07760d5c06390a320910366162818106aa0d5c17e827f050209e449d86b707421b240c0802300f61ff406c84b109f10bf61ab818106aa0e841ad83570ad61f5c16286f310460bf40c086571276017416286f30f1e08c45a181f31649208e4048180858b1fc4162480986aa0d5c1cf83a100ba167a3fec35506ae02141d042c5847a0d6c1ac82c7058a09f435c47f18772272c011835b06b21fc435c90e08fe30ee401180db02ca272c06f86910fae060433787f1011a017454987588fe306041aa83570f191f5e335864f12751e3603d83a08d931e34336868b05320604364805d07620d5c11688211ba61e3e66f88c505b222b23c6c66d0f0f0d6c1ac84bb0d711b261ab835b0d921b8c320866d0d160a64118876f0b3e3c545a4476f86b60d5497e42db85b60b2c42b46cd9166) (ReplayFast.packedGroup 6 0x3d943c78b5e84bf02ec35e945727d6495411e822d0f1d08d62b680cb07760ee41d88355003e11140d1c05d2715052e1ac83570962486c0a5882f107e053441a416782ce129206bc955114e255445288aa8197035c47481a301ae23a453088fb0dea1ba437788d71206240418682351eaa222c12f88f50bc615dc8d388270b92032a12fc58928f908d605d86ef12021ba448186810dea235c18688fb07760ec41aa85d311e2171411a8ecd04be4e0c45085fd0bce3b3a12fc90311f602ec1dd835511ea17e412ec5e31d9d08d647d856d0ade51f447a41a394aa23fa0c0c35506b2196421186ab1275035e1ac835501ae108209dc30f1095035e32e865301ad045e758842b1d91044e2f18b8281af293c05d835501ae045c1778b7f0225045e06b8a4f0b3a19bc089c8f111f6171448086590d56036647e893a81af293c05d83bb21320d541ac83571d6223fc47888fb0af63b341508fa5086a483c76440bb81ae02ec02e818081770d1c06b80bb0276060437f859b04bd035e06b80bb02760d6c1ac835704be068c33c823501b21bec7b2811324360b4c144828f022e247c491891b060e232a08bc0bb0276097c0d18679290a0a3411a80d90302044c02d84bb127619fc1ab835924360b4c344828907ca0d6c37d8f650ada045c30887f30ff21ecc7bb825d087e103c209869f12650976489947b1191045e178890e822704ec05d80d90df6097c0d18679290a0d641ab84bb12761b4c21a82d312090366146825f0176068c33c83b10776035c2e9835506b20d5c26886e90226102420d84f309d213d40c0868900f6163c2fc87951f760d5c06c4113855e02ec0d186e9046a097c1dd80d70226211c41c884b109a210c41d858f0d02191420585f9065a2112089c0bb0276068c37484d102260a3412f856d07620eec06b85d306ae045c489890f11b22454340830d0302219c2c7868900f617e448685e30c1e33349a48eea822f110c08b423582260d5c43882352042223c169888d0302126c2218830846b02ec44d80d71126190c08988710276222444b825f034619e41ad835506b2060437d858f1eca12c444a8887111e199c27d82350d0a0b3c15c881b0c320fe418a411384be068c33c835506b2044c17a825d062b108444642f5822604ec16988d884bb0a3c18a809d05ea0d6c05d813b04be068c33c835904ba1bec7b281810b1e0a34a4284bb127619fc199823508960b3c1bd94410c864bb21bdc30b01ae24a41bd893888970c2c05d894d12660dee0a689c286670c2c04e83b10776035c05d85d3119a23440a684af174a270a18ac25f017604ec0d1835906ae0bd421a835b0cf2097437d8f6501ae247c46d8923111e246c465830b051e1a9a17ac13b0176097437d810704be068c33c948507720d641ab84cb05031b4c21c827712750976089828d04be02ec09d81a30cf215b41d883bb01ae174ca42835506b20d5c37481810b1e126c1fa86890926013449d82f50cfe0c5412e8435095613a4367841b104a223446c890d0ea60a3ca25425d8276068c374825f050206042c7849b07ea1a2402682f5062a15b446d888f123a097441e4281850202ec0d186e90772041c21384cf09a20a3412f83b10776035c2e9835703021a2403d858f093601342fc82f509663b947838ef5198e50ac8ca8abc85eb097c2b6813b11ce22744a7884d061609760d381490665044e17a8113022f02ec0d186e909a20a341d883bb01ae174c1ac8357081e045c21a84ed09d20604344807b1dbe3bc466094191579045e209840b081e0a340d1825f0ada035c05d891f1246246c49286650d02060434f858f103624742f1825c82270bd42048107051a097c05d813b034619e41d883bb01ae174ca4283b906b60d64011835703021bec24f858f1eca03842078b9f173a369449d86d3086a3bf446d888f123a044c085811713850bd620783f90812041c146825f017604ec0d1867907620eec06b85d3290a0bd437481810b1e126c1fa85f9092624ec33f84430826211c4188845109a210c196c5e315ee1f0a17ac427051a02ec1d883bb01ae174c1dc8357093e132c76f842b1df90bc621f892e85a7097c0d1867928d10abe24d8180851b035c05d85ca8347035c05d813b03021bfc37c849b097a4ebc05d813b0df2035c0c086ff097a126c14681a3061e171448f844912a1068e12f80d70b3e15240c080bb02761bfc37c84bd0936134415782d303462af43db879913ba0d820d1c181017604ec37f86f9097a126c0d183b10776035c2e98c2900f632f44ee907909510b861e88abd229a0dea169c181017604ec37f86f9097a126c26881a307620eec06b85d306ae3b5c612807b196e0f5c4ee8fba855f0d5c0c081a306aa5182146c0bb02761be40c086ff097a126c225428b85e251744a4857d1129097e320801f07760ee41d88355030202249c540d99be63bd476b912f1979035e17a80d7055e036405d813b03021bfc4a8849b097a22e206bc0d705ea0a3412f81a30b2a382a12fc35b01ae19741ac82af1eca0d5417a856d017604ec1ab81810ce60e842cc85950b16013437f84bd05a60b8412f828b11310b8609d8ae485a702ec22542af85ea02ec09d80d90df1035e17a80d701b2068e05d813b03020fd437f40d7817604ec17a81810b2a1be406b835b06b2197c7b2850b0346)) (q (ReplayFast.packedGroup 6 0x35c2e5401380ba035c00d80cb01760eec1d88355003e165433c85d3010e03640098025022e3b240c180d700460d541ac843f0fee52440bf411787620eec00d80cb003e035c2ca85d301760ee41aa8357022e10ac7588023088e134c26d813b1d56059c6ee41178176006c00f86790cd6032c2ca808701b2004c49d867f0b1e15b406b891f1246245c48d891d09a6171427d869f0a321f0440d401380ba02ec1aa801306ae08ec5b5910316f22c9c215818081b3021c00d866b0c120362043c01b0cd60d641ab84350502523200fc05d0036032c05d83bb07720ec41ad835506b2007c1ab839f2716021c08b8435291a10e436a86eb04de158c0a5867d1bca1944145411786aa006c0b783591ca2241202ec01b01960d541ab805d0b360e92012c0d7003619ac06580bb07760ec41aa802500260d5c2ca86790ba6067449d8609022e38c47148e2f0856060e48f89230b8a246a08bc01b0cd619e449d8609019616541aa83590302108408b4181916a246c0c1888e822f0ec41dd80d70ba602ec1aa835702fe521c08b417f925210fc48540d78036032c05d835500261bc4327816d0bba035c11d9103030a2c9a06bc01b019605fc2c786ef0dc6523415a82db0de219ac1ad83590fae1ae40c086ab120a068c06b9087061234a4942878e834702ec00d83bb0dc6032c0bf858f0bf21bbca4682b506aa0d5c7628eb314663b2a0bfc01b0dde1b8ca46864f0cd605bc33e890504d206020b7c0cb07760ee41d88355003e016c9c5416d8036193c16d866b01960ac4354825f05321e3a011c92f12661714494401b81960eec1d8835506ae008c0b7801b02da0fd42e9858b073d05b60b7816d0dfd006e0b7816d0dfe006c065849b108a252c0b6816f0df212f4224891c82df05b4011801b04be05bc470817f047608f445d82cb11a105fe00d816f02fe24ac01180bb0d6a0ee41aa925528b619c47f0894f123a12b45bd417f803605bc4a5802301761704065835507ea23cc5b7890d24aa19c4220891c82df008c05d86bb0b82032c1aa866f24aa2dbc1fa81c482db008c0b686f30d7605fc337816e82ff05b437380230d761bcc11580d7038a05fc92a416f838a49520b6d2b70047006c065802302da16642c989491272171c0b7416d8046006c0658025002605b42c581b5129222540d185c9129a1dbc0cb8f8902da06d400d80230196162c4a48895034617244a6802500261dbc0cb894b038e126c4798845089e24320d1c0cb0b1602ec1aa835717023ac40d194011d9e4ccc656927f0951068e05d835526d61324718416d802600940cd816c804702ec1ad835506ae068c2228a1703d2008c5bf82f90b96158ca3e86d10531008e00d894905de07a40119480838f08ec0e386fe83d302ec1aa82ef1d9907161aa81c4838f196ca2d86fc8347032c1dd83b907620d5400f81a2838b41ac162417f81760eec1aa9336822708a42fd401b80364eac08985cb02df0d5405d8d3a8227006c08993ab0a92008c2cf81d702db02ec74c41138a92431a011c0bb06b60d541ac8b7f16fa3b3435c82011d2d006e1dd83b10036176400d8113036e02ec1aa801306b21aa401190d9268214b45bf92688047097c05d86bd0d520eec1aa83590aa607c47c781e904e229e45c18b2925ba05fca4985e31185006e08981b701760d5422281b502da08c429881c502de07e4011801b1a75008e1ad83591eca0bac37c401b836e08c40da81f9046a007c00d80231b46032c1a286ff0602126c25e946b13ba071a11ac345290907e605d835b06aa0d6435c8b8103f62d1a0e2c1c5022606dc0da854901760eec1ad835506b225440fc81e90bf225642f18b830d723a6a0fcc0bb06aa092469d41c582da044c0db81b5088a032c05d8355059205bc4a881c5280a09245c0940104563b3c2f288a8838b0b240b78951022606dc0da854901760eec1aa81e90bf225642f181f91d9d05be08981b7088a05b4298823102f606d411a81a7052e07143a787570fba203c33b86150c7e18ec2a8816f03d2091448785e31229091684188f308a105be1aa83590842244a0b6c2350226032c1ad83550ede28642a2936b02da18e40b782c90b2e0c5c59c416f84ba05bc122425d81760d541249227117d05be0db80bb06aa0d5ca27829702de15e446088b3101a201c40785c90fea1ecc7bb8eb11a5a169430594550d4a00e41a293330ae232b44ea8291237e0cd2122c951289a22f20dac35b06aa004c31193410a89044e06580bb07760d6c1aa8013036a044c14482450c462df4a118599268109160898289019609142cc945907ea08b437f4245822606d444c825d048a4dac16e4245912e0a2444d85c904ba02ec1aa8b81088a032c118940111a63b3c33f85e5048a220c115888884bb02ec1aa88970512226c2e48b81088a032c1ad835905ce0b5c44288870cbe4dac7b2940104ba2272144c549019602ec1dd835b06aa004c1ac82a50ede16649a0889703d217e444e85e317063b3c35c8e9b03f307e47344113836a032c05d83bb07620d542ec81130b322df45bf925482270eec1d885d904be004c089934103e1044e44b854901760eec1aa81e924aa17e4089889c83e302ec1aa8b2703e22d1212fc0bb0d8506d611a856d01760eec1d8835b06aa0d6486c85d90aa6195c35e819104be29e40da92550dce) (ReplayFast.packedGroup 6 0x495c77f82af8f624382152cceb036a0a9467282af00f64dc4158824c854b06d415242b98b6a430a158c1fd13924bfc6ed42a5854a0ac403d93711392145483b8f9f14da2ccca088729056b07f469442b1836a0abe0fe8bde854b2f6c6d78db500f603c41748c62854316d457187fe853f122c1af429d9e461ed44d0429989be403c4d0429790321ed2147c5b527f50a3639d904c851706d45df428980263f7c1e5806306de0db42938491091e50fa11ed3e51b91083601c84651fce13a41069068835300e41a987b503121ed40d487a30cce35a2106c107084e01b47ce91ba83f319bc99341b583f205ec96d820d03f206d497040bd8f4a02f43d541b58ada06d40fc8007047a16d486081e90eb20884107c1fd1ba107a62da928914f215540f441b583f205ec0da92db041b01341f2808d041a07e40bd8ced00724a242a48d690f561c5c79c8ab2841b07e4676937924de2aa20dac1f925c206d4110823c836b33b40da804d07ca023401c83d1043e4a2489d85491ad21e943d587a70f321c5c3dc805307d606dc11786e70baa142c1b18fd8836b01341f2808d19da0f440da8dfd237237a20dec3d106a61edc3da8f230f4643d479391311ad246ec938820d0bd2083c04e81bd0efa18f414441a980720f441a987b70f6a1ee479187a30e223c9c8988d692376014c0d48311013a06f439987490e821f8c2a884ff0efa472422e811c85131ccc22e93f28503382402a912918e907e69e481f8846f07ec6e541f999ca08dc0fc804d07ca0a0481e8cf68503339411b81f919da0f4402683e505020a2c14490df1bf609c48e3428999da00e41f2804d03f208dc672828905174c5c702428199ca08dc0fc8ced0502437c70293cd22910a0611b8ced00720a04144d18f19f10a063ff87b90e221ed4791918d0cce0f441f28b1f1c0e015481c8c7284e31ed43dc87a30e221cb212fc6d5099d007e538832f062246342a78039231e1ffc3dc87110f7a1c14333801f0426070c3b480570cc6161a11bc1f9009a0f9411b823d011a437c67681cd043e097c0eb820117424b8a12fc53303ae2c44003831f1c0218cc3ea822f00f20a74886423d809a08e61f2808d036a33e211bca9b03f206d46de822125b507e66768039047207e46f29149231e37a46e081fb03ee379c6e885b521824dda0fcc23919da00e41e881f9046e2b1c1268e05036a08f410f8dcd03ee34b45d081b700a61c3c38687990f460d8c2b78d68846f2b1c11b41f9847233b41f285c1046e07e412f80550275097e026800707ca097c1e782711e5e467429b85250d5e50dc046427187a2381c57f8269a73e0faa12fc03919f2097c2a492890eb215dc2b7905b00a5097e01c8d6905c21e943d5871b0f321c5c033836306c2415c2408df883f333b42e08237047234243028dbd25fe07e2124c6d50f9908e611c8249277a379a124c23919da36c402683e5049237a402a808c847308e412ecac719ed091688690fe8473091467690af0ada01341f28249047201543ac4249969a0232122c56d19da00e40038b0f158e1d646dd81b51b7a4a242a485551ad20b840f487a51b6a1c6c3cc806709020d8211ece091e8e381a11cc3d1237237f211bc3d122ea2a443ff8b01231a49c427d86490f72069c3888751052a35ba11ac467082e4912118c465230d081e4bd91ba83f336d48d08db08177004c1e68f2f233a018c10f92891e6e44cc3468f73223a09fc136827908e602ea0f8cfcb128d07a600985b500c60f3c95f902a838f181441441c580660f5c3da87b91e461c4410341b587ca06c602a8cec834701ec5408bea833b066c00881770cc218da0c4c23704721c020c2c1ab0b1a3dca0c1c4d10b822a3c35d85230a6a299c1e78ed90303127c8b385d882ff082c8ef416f822a0f8407490e4829b25740a68149028a258a0b6c65d2039059e1c992791c9e36347c28f572345052e76884d31da504ee3028758822f0a7c0c88188821f004c19381b081b309e457386e081af0f4490840cb94163dcc50740bb827243fa043c3dd007644c4793810f2555017655584a8803f181c197941b23c6027400f4023878a0e2c1c193d50701007e18892aa8037181c7e3401381ae004c31c80cb0036007c2e082b106aa0d6421080130046251432489128047004c322805c803f02ec00d80230dd2007c06b83bb07620d5404385d91d91021e009863901b1008e00f80d7002618e400d866b019602ec1d8835506b20d5c01183f516de0e7c49d8595252e3b24274841b1d861044489805d8c86242a011c01f01ae004c31c801b019602ec1dd83b106aa1bec15a82a71d920bf433e401f81ae008c02e83bb0762174c1aa835701763ac4255801306b210d4215801f1245017606580130c72006c1dd82b12742006c378816c8047004c31c801b0cd60d5405d8b6f127612ac06583b106ae008c215839f1d62165494b40258c0a3b32011c0130036032c1aa835906ae035c21a839f1246165400fc6431235004e00d80cb01760eec1d8835506b20d5c06b801307ea1ba41cf85950b1e174c2fc8023095610d400f8eb11d9e10ac48f891d0bc62492011c0bb0036004c1dd86e901960d541ab83f5073e163c2fc83b101ae16542e984d1003e3ac47648ecf1d760f6c27484f107d63b0c7da8de6803f006c00980cb06aa0d5c1fa839f0b2a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104e2da94110825154e2da92ff182e01ec65393e527f63afa2a8c60507a20de483b879b0f720fac0f984d1273a3a121dcc1bd01021ffc3db87b503e61e6483b83b90b6a2ff403d90c319150ee63ff87b70f3241dc0f98e690ffe1edc3cc907703e628bc1dc41bd83fe07cc0de89f08a3313d47d044fba47a504485c44bb83e63a12141c283198510fe9528d2886f307cc73441bd849a01ec6044081837a45f404085190eb107a60789494834f0f4438c871d0f461c443cd92511e5635bc1b08363034e0a5427d86490ea106f60de8d0901021d64563937109760f941ba8bf70aa2068c02a91e717f207a45f941bd81020f440de8039017a46a41bc8abd088e10fc84241bd81020f448dc8759158e4dc425d83e50aa201540fe81bc8aa34a4c04041bd83e6301c6018c0903d20b746084081837a45f40408d0919fe12b4040933c8a832fb403d8c76897b320c03d8bf48943320403d8bf2837b020468483d106a60dd40d188fd037a12f401e8541094234148e387b50f723c8c3d181890e22494433390388943458c03380e327ca0f2c99e8d0708ca13ac2508d0b157e459c836429981d2117414c44ad895a2f022a0c375034602145e04531807a0d4c38c871b0f4606249288667013511ee23d83ea897b0dd40d1808106f701fc62041bd99fe0206695837b0a6206f4040933f24c212f2040c375034615042a880811341154604293b08a8307f40f985410a5648f472a454183fe4dba25ec1f303fe300c86a936e837b14c41bd83d1096a06f49308081238d06f61bd8531096a4cfc0f98375097a068a0d4c9a70bf5020601e83d106a61ed40d487a3031202040de453186f614c486b85410a8b0dd48f384fe8a8307fc9b7822103e64ccc742453d810a068a0e8c1d103c20912298c37b07a214c427283eb03e61edc38d91831cc114c61ba8529834601fc623451986ea13fe03f81a2896b07cc73043b9991601ec5fe437b9a5612d41ba81a303fe07cc1bd92611a2213fc68e437b896a07cc0ff800706ea068c1dc837b044245f4264c46918110dee28c917d06f50ee625a81f303fa07fc1ba81a307ca132429490d522fa0ee468f452986ea068c1f2846922fa0a8228cc1e9191513262648c8b00aa4acc8608e9a89933b3c02a8cac896b12d426481f30a320c7c74392cf15d514660428c068927060c24944c9a84212d647e83e506ea12d41e784c92772435429581fd03e641b45a18dd322ce480227fd0d527722fba264c4b51c3a130607d93f4897b02145fe44b583fe1faa258c6cb227512be91e8e20895b4354685449b89c603b412b4493a462454a248c03d1e461e8c0379131040a041c2fd9055206d123e363919c89170a2423383a688df0254070446980f6314a233cfdf0ebe14cca1e8372803f15cc00f445189c6068a14bc297128d112e5e788291a0d0e061c08bc088931aec53385ee888b3a0c70991571805110e23782e6888308ac37e4423865244ea20dc0690119104e9fd8e7e882301ec626440b88de16f417343f98baa1ad4865428380f630c213ec28304fa04d47f1437b86f630721e1c5b5212d0eee56d920c877301545da43b188ca0b9a1c0c07b18810dee03d8cac86bf01ec642435ba2fa068a1acc6670cd20dda1a3c05518810cbe36a93fb077a41a42668427020e46ec7ce913085b7474c7f042a19776015461d428b8b621df211eca791e660b9a0eec7d503b9068e0d18cec847300ac0ea83348347068c150828b00f608e467a82db21be30fc1a3835903f60cbc0838fe704790d6615081a3051608e403d8cf505b6437c61f8347079637349f28e01285a1afc1abc1f71a590d1e01e85df068e181c197919f2836035c04e854f19e207ec18883d104261db49f28a9922d50d1e6fd93e5134238043da8f230f4644c49038107084e430c1de825e85b70b6c67a4335879621a429c841722ce176c357819c84734b6c0d1828b047201ec2da82d7066a43041a3835583e607f46df4347a7ca0a3c6db4335851601ec0d1823905ae16d419a81f3036a371a19ac1b51b690b5e9ac8c6285031ac48ce423980f60a0411c935885030b5c684423983e62acc5178dce8347068c150828b073601ec11c853315be496c1da8c3f21861ed44d08cf084730a8419a828a836b2b8c4d041a3854208e40da83e503464f241cd90d507ca31d419a8adf1b9a37ec14e8280866b435496d43338cde19ac2d14013802650e2196c01308d10c9e0098f7c8157004c05540af802602ba04fc013013d0c5e0098f36862b004c871430f802641d2186c01320750c260098f3485fb004c58442f980263f4217ac0130d190bc60098f3085df004c79642eb80263c62173c0130785009e0098026858b1b5427c42a1a6fe06d415082c51bcd0a861508cea85c311c47d989cc85bb1b1c16542a185420a2c03d82dd0b6a30fc91e850b06c6430c3cb42dd85164dc403d82db99f228bc61f42d79b7a28bc63142cb95161edc55e84d127350a8615082a59ba207dc6e042a1854a06d415082c5a7d22fa2150c2c505964bfc2da937100f60a8416b8a6d05b603c40fb8dc685b700f46ea940f1a521354a0893f905c10b5e03d82e918ce07dc63242a190020a8453642d38a821e92165c2c503aa4dc401482cb0c0a33e2165c56d0b0a0f94950850b0022263c1cf84b4858b06d463742b18a5a) (ReplayFast.packedGroup 6 0x345c3e58d1917420ccc4c985a11e2a133a06bc08506ea068c09381fb05d2346c09381fb024e00f430380d70a92478c10292c5145e347c8c98d1885d301ec98d812683bb0774147c1fb024d07760938ac71a21050e29981dc824f007c093837502860ba456e834702860ba41cd801f0a6649942048add024e0a3c1ba84691aae347489480850e5e1cc40d142e980f6049c1478c53145e35820a1c12700f650ba093c375003e0a3c2ef812700f60ba454783e505de0d7c0a18aad145e2bb21afcc47145e34e2177c07b05ba4dc4517938e85d30a3c2ef801f06ea0ba4093807b06ea0bbc5178c4d010a03b40d142e9851e177c00f837505d201ec09382ef9aaa31441ce8d1a824f0754014852d246e066c0e58177024d0ba68a59196851f0a3c6b283750a7a2a3c147835f003e01ec12682e91a760f2c7ef80e303aa05049888c5324322bd419b846b05de0a0c04a93e086bf0dd414782e9068f389429e42e986ea14f4147807b22e6314a147c01f03aa0a3c01490df06ea43542c291510a724ac42888d62851f0d1c174828f1a7a0dd416e8d2f0a790d1e174828f06ea0c5c29e428fa5fe0dd404281a301da104401e92f3051e354a174c34700f631541748d3c868f4bfc1a3808505d234d41ba81a30b6a2b8c3fd434786ea02140d1807b23ce313219bd3e51ab90c7e07680eb1d490c5e0768d58853703c4690428b879e43c20e6c21f039a075c117833f066e07e4122428388d60f2c01680f91f863d6c06e85270042025415d915a84e3018c1e5802d091508362389178837f199433483e8837b118414541b5879e0f0a0bec41710d1050e11c903c824f15ac2cf923d131d023e23293da810316e4221403b9fce08c4083842727da44c200fc081011e049c00f914901d2479c01c83d106a60c7c26f91c713aa1ed413880b9016a3c8c0c49271231a478c89881bb0cce109200fc127011e00ec00f831f02860a3c2da8e452182051e70a814583ee34a20a1c375011e020401d9191003e45f40d1831f1c923934064d2cf1629007e0938081011e00ec064831f028605145978e470c0e07ec938801f23190516093808f07a208320a1c04d1c96181c22540c98102023c8c880c8824f00ec1ba812723ce0dec0d14127811e02041ba91910076049c8be81a3028616d403f8c81218231e40fb8c7682870dd4047803b22fa068c03f8c7703f63212093c375190e02768be84fe811f02740a185b5024e06d4047409d828a0204093808f13421ed43d184a90a9e152c7918f2722620c443db87c509be28bc1e8835304261d9c3b68743013a2a648a38b910d0616ca04ec127011e26843da8f231e4e44c418887a3240e02743db87c509be05f40a3814300760f441a9811d01da06f422c84710efa12242e18d78837b1e8c90384271e4644c4083825e82fb06f40a3d3e5024d050e0408147024f00ec1c0408f811e05f42da8127281e050c0dec03b1a0d05f60938081028f28bc064408f811e051601d81fb1a15050e9f28127807612840a2817d097a11940fd8147079e049c0a183170b6a43040c0c1f718f105f60a2803b01020f448f9842b219e1ed40a187a303f60ddc0fb8549028e0f3c247928918f1051e1af8bf6824f00ec04083d107ca15348cb87b50f460ddc2138347024e31020a2c03b0a81050e5fc807b190d032601d8d0c811f33ec01dc08107a200ec86e87110f72471c040803b038249c41e890dd0e1a1e8c92885750a9e199c38887b907d646ec01c835303123c8c38a914903fa07cc8be831f085a111c04790671e4e0c4451087690eda1d9439987430f16047412c80c902fa0a6a047c375007602040ff83d103e64374386804d0f4646ec928854922fa068c18f8427011e050c94492ff1921050e1ba81ff07a2464401c81f321ba1c443dc83eb22fa068c18f9043151e39a41dc8e84811f02042228c97024e3a2201dc3d1010200ec8bf808f06ea0f4401d917f034601fc86b408f945e07cc4d093e50f6e1ed438d8f230f4646d479391310952481c04e83110a9e021e1099471023900ee0408375037a051c01d80870b6a023c9aa808503462b8c564408f810e07fc547856d06ea07cc2aa8c9100f62a7405d4087810e28bc25d4087850607cc9998c90807706f40a3808125fe0f441a983750302068c1dd803d145e2bdc87381f315921edc3da87bf0e363c8c3d180671e4e44c401d84a9240e0c440a181450cce153c2148213010e1da40df86750ef2023c0be43bb86ea06040d183cd07a207cc27283eb0f6e1c6c03380e3077648ec64c43bb87ca433c02a86bb224e324a0c0c1ff151e0f3435d84f516d2299c0c043b980fe2ac42498cc88543019c07193f4828f07fc0a381f31d05051e0ff8375028e0a841dc803d03e6302404281a325e62b243da8f232262041c7f38e88877307cc1dc42a1810218140ff8d64828f06f41ae808103fe0d4c1ba87ff0f6e1ef43da87b90f7e07cc38d87051e461e8c3d780670542177c1dc803d23c6506c89884a9181206241888669013a153c10987690f121ccc0df80850346051c0a18145085219d422b87790b0e192c20a43b983fe1322150c0810ffe07fc3da87a303e6120c0fe8d2d07960ee41f2846905410ee603f8ccd219e48e466341bd81020dd40de83b90aa2154c83b851503e64bfc20985550776068a2aac07f1921)) (q (ReplayFast.packedGroup 6 0xf400f8313209e07aa19bc34503a208ba197c2ef1b66460c71e42efa6ba460c9ab42b3859616d486080cd044215b400f807f065e16d486080cd0442007c15982b983e6397a159c5b521820f9c06640d78b6a0b2c86080cd0ada088447e801f0566035c147821f251201ec0fc913b0ab60cdc2da90c101ae0334110801f017a0bbc146cddf182a416475b40d7819a23f42da83dd007a0ae40d287191e461e8c8988f2701ae041c10292f713fa17ec2a4837d084e132c1df83b308da0a3219bc6df03a2491c12242ef834a1c743cd917106c502f600f8eb51c7a309c05e834681af44c4133801f01ae37ba15cc01f1bda439c6cd42b38b6a0b2c86080cd0ada088400f807f066e0bbc15c8719236a0aca1a3c01f1dda309c65c83d90072424494443378ada0a3a197c7591c550c4e6f690eb1dd90bbe3ac8eb485d311ac1b7836b001e127487042dd87ba1242165c01f17310ace3148d90851f1d64652428d88163e3c797426782223e1a11ec01f1d6e36440e5c03d0395081e00f912f1d6d07ae6ef90eb1d6d079e205823c83bb041c03b84b10971033600f80cd1a91072e992909c834b46d48c18cce819b033486f801f1459049e0fb8e5e822b0acc08a828c81af00f400f90eb274a3672066c0cd00d2007c06b87591d71035e09380cd06ea0e8c00f8d33007a007c5e580d705721c343cb805306c606dc28580112562282a093c0cd010a049a0c4c8212275049e2da801f1ed6019c861871881af340c9298bca819b033400a801f06ea017c62540cd803e312c699807f1ed6434a05dd3bb2189028e31582e680b7016c3f3409d80ca447c173409b937a26e42bd89be80bf4a2403f866f0175017613c8f731f15007e02e80a3013a007c1e880d7031214cc093809b019a07ec1f688ef0b8e017c0e58d1e8313028c04e8127013603340fd932b1a35049e093809d03f6079a093c1dd0145035e04e8127279d02760c4805d003e00b40d285332426105c1e580d706ea0f44051809d0136019c06683eb26ce068c0718a8f066e2bd47de81d70d5606720d2c0d7040e028c04e809b07a203341f584d101ae0cbc19b418981ae049c6ab40d786ea017406b801f07ca050c00f805d10d2028c04e809b0a72175432c8067083e100491e8a34813b062404e8d652666314a0c4c01f00ba027409380d707ca0dd40a18d592666313204ec127003e017406b90df25b22a3c01683e506ea355c6298af50139049e05183d1034a0f440f5818901e203a4071837507a245fc0d1805d01ae007c1f281272452075c29990b3079a01fc83692571ba630f41de9258824f049c1ba805d01ae007c1f29317040f028c6b291911ac1049e05183d1034a0f4409381eb83f60dd48bf81a303cf01fc621412781460f4409381a5813603348e34189a7fa028a093c37507a245fc0d1805d003e437c91440a3834a0dd41f2801f01ae01740c481e70f6a3c8c051812701ae2f548948bc2824f069400f805d21be049a0f3c0a301ae26845e641cb8796005401681d70a662c4423341a780aa2f52051c0a3034b035c104418997a6050e7ef80150a7240f40be81d7062641b2051c0d717a6007c02e80d721be2ed49998bd4813b0f2c245405d813a4f4404e80a30286026c02e8d3a813700e400f817b07a20d4c38c871d0e361e8c0c487110f6e0d64928805307da15dc04d405d80ba050c05183d106ea019c07180cd07d64d9c9fa81a2819b019c01c801f02f60f441a987b70f6a1ee479187a303121c44793913106b246ec0298051034a02641889039052a099c8c8876b042607ac0f3877d0e020fec06687028287028c8b18067028602741ba8529013a03ac69041438286027469d414380ba007c1e79159091e027405181a71a71027656380a307a2050c04e922d01461e641b1850b00ba0f3c3d890a709a246a455e41438e1e1e943db82071add027602e82dd0146027412640a38286028c563812781ae2f4a051c05d0d760b2a02ec0a3024e072c02e828f05a73b0c0fd8e60851f072c051812700ba007c1478ec5145e3b0492b8e6103ee1af474a428f803e072c051812700ba05ec1e88e61051e3b0429881d724ae14b403381f70f62038c74a92591f310a3e05181270396017400f8e610b6a0dd493081a316ee2dcc8a480e303ee3a541a192a5247a1af41d98f99170a49b41258191268608ba02ec06907a22cfc3ac8aff00ba3cac58d870d0ade523a02ec05d0afa0b4a0e5c1cb234251920e5c0a3024e4ff48d083d1003e05ec5698acf1a22072c69e8a2f27a6071423d90ba8397028c09391a107a20ae43da83eb128e13441978d36824f028c01e806901ae049c60b824d0eb2463c61885b5180607dc9fd8c0d09f630b2093c0d723422f1a051c1270146072c03f8ca6824f049c0eec37506b5072e0518545188d069e8c88d3c82a345fc27f41278286028e8d0946f158e069c09380e3003e00e48d088fd07a20dd404e8aaf0eb2464457f8cc3157a134464881f7193e48f435e83450a160c1437d830116d2028c12581910dae1b440a8822f058e068c9369342813b0dd404e41a7a342035c5e6414381ae2f1a093c067003e05ec8a481a681af035c00f81d5024e050c0ee412786ea14f400f80d70a7e0754014837503ba2b741cd853324b649940f787d51dfe072c96883b308124c0c7ea8ee7051e) (ReplayFast.packedGroup 6 0x274797423d89be00c410685df047a05041408fcd0eb201bc1aa42818282177c628806f87ae00cc90a92050f6e1ed43dc81f30e363c8c38891b500da01bc53b8099062206e4043423d841a0164046420d806208340188059047a0a0403185b5043e2bf403f913b133230cc5f384c509c6460c07690b70e3e1c6c60d8f3f0f6e0a32140c031047a0a02155c4c707110a0657e807f0502138c57d8dfe8503087c4cc810700fe2bf457d8280851b0d1c7cf42819bfe460c076871f1fde404a11ec03100b208f45b380630b6a087c03f8999020e2bec5f284e30b822a3c5f2918301da1c6438e871f0e6e1e6c7f7907702b230641e690b708b24a949278d290d3a0b3c2e9904d013a2f6211ec4df0062018c2da821f2276266411e83cd216e131495282b4847b087c89d899906524a242b0807f038215b42e08a8f00b20ea44fe921d1412131c10a822d05561bfc35e82b483bb087c0ee8998841b116c26a83d3043e26640ee87d10f7647ca062c6d509e20d3c8d58a0880bf07041eb88cf14ed00c601880bd1a8100c602c80c5047a00c402f807f102a068a02fc5b500c602f402f807f0346138c076820d15f63ab2106d0b7154a116431a405f8b822a3c05e805f1d5d00c611e820d043e02f42b682810ef6410c0f9828d006206b473742818b822a3c02f423d87a60542106c0bd1791031602c80bd0b6a031460f8cb1041a3b74110820f8eb23aaa106d2530501031602c823d0eb2016405e823d041a16d41078ca3196a317c55280e908ba1a74062420f90fa083a11ec20d047a02f462481c120e203a42f0423d817a2f5c43e8bb8841f363c1108d96841b083410780bd047a02f43ac85151f3e03b40d182ef24a6402c65942efa0163082107c0bd041e08f660f89731961083e1b58758841b083c05e820d047a0bbc1e6877a85df16d418a8c211966070483880f1087d083e05e820f0b6a0a0675583cd03fa4a9474e420f817a083c11ec77b03e60884738420f817a251c0f987b90e222ffc64680331e7107c60f88f3880b301ec02c820f156a2e6208bc1090222337202cc059041e08f41ca8085022e38f477790770f423fc4177411780b220541bb4059841e08f41ca80591a122e4c75c82812759016610783131a66016429f828080b308f41e68841071e0e5404282b70202045c94d8059136d045e1078d25047a0e3c6ec803f07060f3478f8523108200ac8d18117045a14fc8ce89c50d2205b2189c20f0b6a08f41898d3285bb1c7c79f8fef0e321eb4076811107c20b74583431380ca00fc1e6936d062642da1bbc20f010a33ba189cf1f071e376488f420fa5fe083a16bcab51c39083e107831305ae505c1afd37519010b5e107808505ad0c4e10785c1151e0c4c1408c7b06ab07cc6454313847a083c2e08a8f06ee31ec0fe8c9a841f083c1aa8f6326e20c4c68243558b822a3c1af828106aa12d4716435f847a0d541af85c1151e0dde01f83cd10823c7c1c78523070637640b686a923390d7e74a81fd1c590d6e8a589a086ab4cfc107c3d7047a0e540428355041e0d6c7b18db51bf241dc3cd87b907d60d1435e86d509a21bea1adcf631b6a07f46ea420f8b822a3c042820f05020d669db8db0841f08f41aa85c1151e02142da820f1bc22c741e68f1f071e0d6489982b706b5083e042823d0b822a3c2da820f161e36bc6d8835901e20f3478f838f02022174899420f841e170454785b5079a00ac1c793dd1bb21dc415b835e86ab021411e839506aa0ddc6da8df9251a37da1bbcf6306ab17045478355050202141bb8db085030a0411e437786aa021411e85c1151e4edc140c03f079a210478f838f0a460e0c6ec828102d90d5604283551b6a36dc6d780f11f1a019a1aac08506a90dae935907686bf0e3c2e08a8f0b6a29e41ac835b820221721acc3cd013a3c7a1a3c50b244908360328edb041a3aaa19bc51522e908f605e8d01017a08f2189c4e50f050b7688784d683d707ac68042cb824a41fa159c6510cf90a3e7638284851b14540f98f9f1cda03a46be423d83e6344a0f5c1f303fa394a0efc3d307ae32ca039c343247a06442da923d0d7a1f3418282ff0da201ca067c0cf170902ae2da85fb2276141c36b80ab1e39045e0ef8117219250720d4c9cf1889035e35e9010819b17543d8914e817b02f42da80d7218248fc06640d7817a437c47e801f1a4a035c0d481eb019a0f3c797919d0a16149429b86af286e329495c8c6c83d7437c2b68b4d051d06a606b801f1a4a01fc95a40d7803e349405e90df03d606a406b80cd079e3cbc18a850b0efe081e7cf8126835316d400f8d2521be06a406683cf05ba3cbc3cb81f70a160d8c72f40d7803e349405e90df01ae049a0f5c01f1a4a02f486f85b5047a07ac06683cf1e5e3d242858f9f040e377a0f5c01f20e60f3c5d480670e321c74791879b03d508f600f8d2521be06a406683cf1e5e467428586af047a11ac07b824103ee2d2a11ec01f047a0d8c7cf879701ce1e8c7868d9c8353437c1ba85b50a5a495c0eb80850742428c37185a68313062407040d780d218a205ec5b505964304066856d044223f400f80d705660cbc38c871d1e461e8c3cd81a9051e087c03d81f9227602f436f8336817b007c05e904f051906a62da90c1019a08841ee803d22623c9c083820513fa07ac23881a883d7))) (q (q (ReplayFast.packedGroup 6 0x23487786d505d717e41bf84ce859f256c4d7844f136501be00185d5057a23f486f887f026a096c13f801100de07541d440c58006175486f812102020adc008898f0cb63efc7e780c4857b000c11e812183aa0232023c04720160482066c5b514f217540c4829d019a0a7c77f41218006041447e81650062437c2858a0702423e7c0fb8c8b22e637020b2c215051a067a090cf9f1d2a326c6e8914b0ff50286a038a2514620b4451e404780ca16d453c88fd000603540508121131e0a74023800f004202447dc819b218a14dc1a48803002605940b586fe85732f4403387e121fa1c6215ad2171889059600180a102420a7447e85b514f2011c0488fb9001e0084862834900ca03540cd85371006004c4c786ff000623f40508121053a011c00780210b6a29e40488fb90336019406a85371006004c8628349131e059406e88210df10a76135823d04b606442ea4047931e01942da8a7921be0354066853726620c244018047056a057c0b5930b0c5a0a7215ac0470b6a29e486f824101b618b40b2829da0ca47ea066c21502be0332090c0a10b6a29e447e800301aa067c0c485371006048414e42af83a643b4175429d800623f4050818901aa16d453c85371006067c14e815f02d605a499180e08313067c2da8a790baa1ec4008829f024308740908188853f3ee43e9811e833f16d453c800f0042024404a8197033e49a40e98fb92686184a14ec0a1000616d453c88fd01aa085429b8803048249b406f80db10420af4a2286250692059499140a1806216d453c88fd0006035408280a1131e0a3429b933110060944046824104de00fc877862d13b613e48fd428d8baa085412d81d31dfd085615785d48143041401885b514f223f400180d5011a00a40ea91cb032e08f400880210a6e200c06d943b00de085409e89db014108f610e823c8503041450380c5883a13e44ef89e5089e258a050c0a1018908f689d831d045d01be2da8a7900de0874211406f842a43b41c140318006437c03d807f043e266489d8329047a00c4001821f2276266403d90df00dd090e184825b0ba908f6001821f13323eac2da8a7911fa40bc0e9834b045d0836207829e83bb280c16c89fe83831a64160414790424b2c16040c589f23d1202cc4e3227d000e02c80031a05016600180bd1a7e01640018fcd0ada031415c4059800601640fe81f3028e34920b7c03302dd051e35e919d079a397a02cc00300b22ad49d64059828e0164001935a828f000c0a381c124a607cc64741c180061d640a3c07f028e41dc3d08ff1065d051e03f8eef102a37c2001d2ff000500c609c80ad1511000e02c80031782000c6828003017a340401880030b822a3c02c81c1028e251c3db87b50f721c6c7918711236a07740f8cacb14ee08140db84ef045d07762da8a7918f6315c0c0c3cd0501051e0018031028e0704570820503ba16d463d8c77079a4a940c04147800600c471783cd0b6a4a940a341dd853a2b2a0e0c21f133244ec08386cb0382135422d81f0838301fc0e0918319c9070610f8999020e01fc38f8fef15f636dc27180ed202500c600181c10e4200c20e0c00315f63d8c63b81f718f2035c91e8c630a164a7a018c0311ec6320a018c07f09fa36da001c059000600c49aa40c595fa1d62018c0310b6a08341e981dd0ada070411e806914ee41c4833870d0e22038c0838f230f722b2c902820509a217ec2b08059018908f610681dd251a000c0189375095616d4031821f00fe266489d81070d9612d485b84591f9e07c61e98ff307d5077610680030062077426c828c83bb08340018031048608f403183d30b6a07c457e807f216e37e422c84dd12863e6c0ee42438062000c106875915fa01fc6fc8ab70a1607f42ea86bd1d45083600180310b6a0834019824324a63ce438681fd1e462b2c1028ae11d7e34a41e692a4848701a412182b50ab21b54a2142b5a4c237e406b8e8103ee3a8a146d2050f6a1ee499c81fd1e461c445658a77040a06dc7ee822f1bf20d0c75142439df63f343ac8ebe841b000c106423d997e3f34653420d83e639fc57d8c9083e3329c57e8ec080df131c544400380de000c02c81f1041a0dac2da8a790b822a3c4a387b703e61c6c8da8bbd17fa0f3411e420d841a090c26f92050f6e1c6c8da8bbd062a0f345e3424383e63012106c5151f3e4cfc0748bbd03e630148058bdc83e3000c10681f0847b02742eb41f180b22ed2037c003041a00c402c875926c63f343434003847a08342e08a8f0b6a29e400181f106d6251c01987b703e61c6c8da8c8b079a3cbc04e8c58800708f40e0856d041a00c402c85b50bbe000c1eb907120ce29dc8bf80e3020e1c340378f2309a22b2c10285fb0ac20316046834f02e647141174003847a083400184df048616d453c81c10b822a3c02c80c5079a0a348da8f2f013a30f2146c3cd0b6a29e42e08a8f0e3e3cfc0fe919d1e5e1a7404e8b9118c2035c62d40c58ada32a41d480c4848730fc0c3c1c1126e460a001c23d0382083483b8515208607cc3cf8f9f00061d3407180ed01e2061c1218c65188a1af45c2423d841a00c411e81f31f9a1d64688423d847a083414691f30f6a1ee40f98f230e2232545658a77040a06dc117834315d50a3611e820d0b822a3c2da875914f24b346398de500660f340b78ccf0503) (ReplayFast.packedGroup 6 0xc40a486d100ba2da497f8073027e0484080834b011a087c94490ff1ee609fc09c8105048104860188120827f17540188345020204860c29289011901ce00180310baa05240398821017a16d4537807f01aa0d3c1d1850b25fe04fc04d92b1024101ce05e80310b6a000c537807f01aa0d3c1d185d50292017403980cf045e086495880ca829316d43e6413f85fe028404d4121814229040c88a0d045e06cc06540d58eb23aba04dcd251d3a34a49458e928063000c2e08031024250a42da85591f16510c53c852d1fba035437286e30dce4bbc04d81db033210c497841218062495c00140619eba127a018d2ff006248f401880612775035e06b8ca91bc604246c940d784ce31a40858c5c80c3000c29b80310ba2048406b80610cfa024e1a2820680c304840b58093000600c41db83b30ba200a401f8fd301ae1b542da826f04d6092c1a08207055a018417581650325024e2da816b0242000c0428149027e0c64014803f1fa60ecc0af9095045617ec89d85610db60a1493484330126185a09fc003005200fc7e983b3007e057c00181d5045e04fc9a1843325f64b220a4c003006205ac09080850ba214dc84a80d504960cfc18282ff083a385c07f91bd24963d92090c031068a000c0b58029007e3f4c2e883b3076e14dc0af9095024219f437c818d0da21b5c20e802102ea49a487b8284824305ac04284f90062000c0b5808500f650ec0ec822f0ba2092c18280e3050e09b41378029007e3f4c29b850b02be4254164817b0b82177c37d81890bee0e24595823b02a605247e78121089a26ac4be864708fe091a0a4ca4b13f628ec50989a514f60c2c04c81490466270a0a9c22d1f9e183409087f30ff21ecc7bb945504a23c5c12c815312d1094622689848477142c21e8d38845b08b411d8577142a27d4500896d0c8e05247d8423b934629d451c8a7d13f20a4c148422d940a15dc524419f88da28420c9cb63026905ae01893bb00621af4018834502d5063636886d724d243b40138093080a0a3a0c5d2b10df105ae00180310baa05ac0ca818d0322092c11d85b514f20f341db822d045d05ae00180310baa16d453c83b711fa05ac0c5813f055e3ee40cf809301fe49a418183050d2a0b8a0c5c00302d6074c01885d50316064c47e85b514f20f341db80cf0bfa08b61d4822c819f0d0c17f83230d2a033a116c21d268643b40578382819f0d0c067416b806208f40b58345020105ae1a18b8505fe03d40b582c70d2a1bea093c127148d018601f815f005201841c1818b015e4282103c6ff058a1be20f3c00f2089062637d86ff0dae3ff20b4c097004d05962da84f913fa1b5403b82ea82c704b4172415f8ce22c2a093c2d9059a28aa066c3fd0711026e37f86d12135011e19483250bf900c60938003008e16d453c88fd01aa263c018810300ca026c29b8f7f100605ac00986fe81371ec406640318062349480f8127131e000c023808521be026c0c881e71a99026e4c78d250baa0a3412d8f7903a6026c0fb8e7a824f011c0188d250b6a29e447e800301aa049c10e833922760ca441089c50206067c0c485371815049e0018047006216d453c88fd01aa081c29b81270206067c081816902be05ac9918c0a824f000c2858d2511fa437c09381630fa605920b1cb6905aa3d4c0cf80da824f34940b189c50fa60b7c09381f7263241f2103c003008e00c469288fd0baa1ec406687d3020605961a789c4808f041402341219f3e3ad46ef87cb1d6d011e0908046827f087415e84231331048650380310006437c090850b1f3e34ca090c003024207544c7809b1a99048600181210baa14dc0c88f7f0201048612d8f8903a60406117821f011901be40180da808f000c0188d25140e011c28590df040d011e47e80030baa05940088f59045a2712018c047020601bc0018031043a0ce414e913b10420482018c0471ef2000c86f81010a6e01bc0428031027e06444c78f7f045e081415c81e7875226da09fc0471ea601bc1a781218242011c7bc810100de00c44e280030b6a29e447e82b509a21e4c89a90690d5210bc9344121808e3de400190df020214dc0378085006204847bf8fbf04a204fc0b984d107520ad44e882cd13ad0486037804700623de4090821d067244ec41089c51a523114693829719a504860238f5300de0d3c4e28d29008e00c47bc82b509aa349a080c1010baa01bc090865b131e3dfc36a84f10df904860808003002208a45704101808e000c2ea806f010a00c486f81210202087436b913a82433de4081898f0cb63dfc12d81d3013608bc10282b88203011c00185d51eb21ec42da8a7911fa03540088fb91ef2040c2da8a79045208b489d89c50d1634a435a8637012610c42038409090e349a04dc09b020216044f5410193e615f44f640c593a60b344ec406f808e00c447e800321be03542da82b702020af47a9806f0a6e03141408029007e075420e82ef218a065c43f898f26623dfc877822f0242079c18483b3012e1f7c17542ef8b6a29e4010801d03ce0ecc2e88db922090a06018808c818b000c037804700620af486f80c5131e4cc47e78280824320ac436886b109e214c42c8581029227ba062cf5302020adc7e7841d09f2277c4e38d21081e349a037c031008e000c062806f0242000c3d885d50b6a1f54008865b1f7e)) (q (ReplayFast.packedGroup 6 0x46601983d702824cac55c860714e2021c3da927503f6135422d8f230376070c0df806d02320c44109876916421cca148c291052d0a765d78bad04663a3214bc3e5000600cc1eb89a10f6e1ed43dc871b1e461c440338d6d00a603c410281b7174234b2148caa302820a5c94a82910537007c2e6429780660f5c995860714e2021c3da927503f6135422d8f230376070c0df806d02360464109876915821cca043c03307ae4cac3038a710f6e1ed49f8927503f61c6c79181bb236a01b41888099010d0a4e1c68dd9102d0a0698d828085230e342ac853303ae1682147c60722890a361f28285800633da140cc5507ca000c629404fa69e013a13ac205045d096e8cb8fcb1c350966019820b23d5091e1238de884a327347b7809503ce3bfc15d8dc2846707144d041f58ab20aac2ff41278e361edc9da401b824e006c70e41278036049c3438bf0824f006c09381f507aa45fc11993b706860d549da87b50f720926791871126a22b2a119cc7b276a1ed479190891c1907d600d83e503ea27c2093c01b046608b40934233846601fc6e0423383e601fc6d8412787ca049c0fac0030241049e09391830e3e3fbc07684e3003e092410f81f50db23ac20fac01f046638a40fa8e5c8467087c09391830e3e3fbc0768232849338cc76781f51cd1049e1f2812700fe36c40ff8de6848f498465742398e321c6c79187b7047108ee078835a844703c443a401b8036088c11d4239a32e08e4732423b8536019c38d87b71342311a111c01b04460f5414d887484472f1c111829b003e460c38f8fef1a7a087c698823389c61b6207acc8b03f632b200dc0f511fa006c116c3d522fd006e00d8c4724c22f1a00dc01f0382006c6988d3d008a3eac10f807902c640bc0958fb9248d07368ee823a80370f9469e8bc719aa000c8c1875b1a761c6c69b87b7039a006c69c422380fe33aa07ad46508f208b411180f526ee08ca07ac0f500fe08ec6238bc71a2234e411ed08922c2465a11dd2570a5a075c9d14239a112465c655422d88f23e641118233045a3442119c0670e361edc8cb923f1bc908b603f8c4722ca2f1a113c69905cd088e1f2812683b70f4c0ed4219a0a2465a107c01f1a81081e26f8a5e82d30e0c93e816883d3155ca3c41df803e351a0b6c3cd071e210478f853502da107a0eed2770ac6187c1b941db87ae4e020ecc4f5273904fe38d8799027d06460c88aba83a719bc1c341c196ce2db20d9cd6b1ba106ae1ec9392809709dc13a804b05f106668c18cf68327031c54841918dfe0c7437b418f803e34c20c6c01f1a89062626a84dd1bf5061630d862682eb4874973899882db0ff4858416b80560dc4823834c82cb151c06a4153802a3f7c1e6853902fa432a0a5c01927b62a520a4cfa91529051e29c88692552004209fc3cf00ce038c2ea8b692581049e0018d3c824b3ed4933412186f238ca08fc5390ba901760e08f5300ca0b9a018c2230afd000e02e8003169a00c208acb672201044e0fe81e8820725c411c40af87b602ba080c31f16650356338816c819700b48ad40bda90a4f1205dc50109ed02be1a99018815709e42b44019871a006204fc5170a1d026e26f8980806300c4001805d24ae3e2491b40318296017405e8031013615b49b88d308137000c02e852d0ada170405e8031027e16d48399257246e075c3d883cf020208bc588823d04320e8450f82a30d7a0a143e9811f013604947eb409b841e027c3ac8ea903be026a04fc0f10291026e72e8ca31b1e3a4c6098ead00660452049cd29090e349202ec0030b8202f4018813f00ba1ad435e80930dce0d2c04d913b044e424a04dc0930b8202f4018813f00ba1b9c0a985d10006030c1a5822b0bfe141c05d40938006170405e8031027e017435486bd0d7616d40498f2f076e051c53c809b205201ec03f821f251204040d581d321fe02ac8178102813716d4001809321be170405e8031027e017435e809f15c21b542fc85071f2e0e8c06a82290135027e00180930b8202f4018813f00ba1af435d869d013e07547cb850728861b8c28881211d3d027e2da8003012629e42e080bd006204fc02e86bd0d52051c79783b70f62437c35d83a301aa026c06587d90a0e08a404685fd0dae1b947dc829f0206027c05789888207063c08189c51a45032e2e080bd006204fc02e86e3045244ea04dc011131e282a049c0310b6a092404d807b0125026e00185c1017a00c409f805d0a16437c35e86bb0d3a044c0ea822f043a08643e9809b02420e7c7b980cb131e049a090ced51dc63b7422d84d501e2493a089c031024206142da8112824302f4018800321be03541d1850b0b8204fc02e86bd0d7608bc080821d0432026c09087d31ee64ac40934153830a089c2ff414ba1be000a090c031017a08bc042821907460482093c1dd024e15dc51f82d1146d04fe5478b8680bb00c42da813f00b905266c580e91d3904fe36a87cd0ba9048606580d4812700c403f9289030a0402039d3032225017600185b50062017401481d500e6024c1a5822b0bf6141c8624093800600c42ea814900e620842da805d010a07542858a6f25fe02f411785f7013602844c78a07020a26ec6a14073800616d402e808503aa1754018814914de4bfc05e8ba10bee024c3748e19073e29747e7814a80bb000c2da8a790baa) (ReplayFast.packedGroup 6 0x24a062c3cd1332278c10d822b0c0a017406f80c5181d062e3038bd08247048c9ec83e500062f5205cc8690f8a102405c848c824723f41f2808d272e048c23c828127b1048e0c59397024608b49eb84df07aa088a116c12309be2ed4116886908120a645de422d87aa2f04111860526c5089e952923d0a6a4332091c06508e2296c0918fe3012a4f641e686dd2711062e9cb847909be089c26f8bcf176a0f545e8860507de062c5e14227850206e41138bbb03fe2eda113c3d5045a07ec9318227180908b660481f317ed089e3da800517da07fc604422387de1edc38d91b51779062e00287b482eb1af40c58304800b3c8c105800514510536855915480bf2f3c26a825680a7180c1ea82568003006c000805f00a60a72043c697044d014e02f807f00a60f9403593c880a723f4029805f010e08b403f847919ee0a040a6812f276a333c9e087b6829b01145b3806304462662051c2810445021e1f2805f00fe11e47e784f9010e16ac301806b125a0aa40fd8dc8810f23f4029805f00fe02fc03f808723b20f9423c84f91f9e26943028d61071a262a043c07f08f20f3414080870e6a03fc051899904560532043c479050201fc7e7804516ce018c1ea85df0556041c03b93b50f6e1ed438d87ad055a05d4043842707123d3c1578027012a0a8a157c36724790ab68c18cf2855701145b380631332085c151863123662bc41c486310c421d741fe806f181621a417981790baa0d9c01342a3879a4e2404ec3cd0a6a027214ec07f07aa0a748e341e1871a48740568af10aba2d9c54a829107fa07848868436853b11e4503914a8147011403185df07ca3f3c27c807713820a7409c8279065227a42f680a313c10a7613f80ad0712028e2b28fc901450a461c68a950a5608ee8ea85a684470f3495d90b70bea0e2421786dd07f1037e5cd852b001e0852049cb6700c611e41e6805d01be42dc00780950b72433488e8373081219847d489e7012505ee432812d025e0f542ef845908ea1b844f485e70bd6474202ec2c10d2e01720a6c47907ca3f3c27c89b113c605343028cf4824f21a4204812682a3381411e8dcc824f403405cc69d023d017e1ea805f02a211e405c8a6d10e902e60a8805f08f2281c1ad405f82a2017c0fd860307aa137c148825680bf054402983d511fa017c05c8223188902e6093823b02f600cc1ea8b41167a395c26f89a10c0a48543da9275040602e479181bb0ec235b43bb806c82f705ec0e38aea851f07cc11e8d0880bf017c621838d06ae42cc9b2405f824e0a3c1c68479053a0a8c6ec805e854738548598e88853b0e348aa90b31e4234b420480f1090d0a3e0bd915480bf0d3c278829d051e048c02f429d871a2e6c0058383070a10cc217855d029219ea148c0f11a1d05461f28151011909d60ff8dac840f02dc12d415182a2081c0fd8c430c060d0c1ea80331a3629c49a79272840f054402981fb071a11e447e81b90c0607fc13a84f1040d09d630185ab1c2a23e415441518522054414e8c4306860f541f692750f6a06dc79182751ad90a761ea8605192a0d0c4d087b50f723c8c388935282a30a440a8829d0c5e07cc620853924790a7630286bd023e44f20a8c3d502a205ec14e860507da1ed4791908918a50a7614e8cca852f33ec0e38d1a8523014c47e847903720a040a888fd08f20a0468e428f90fa361a140c38d079a2a545cd852b030a08ce00593e32711054609381f31909014e0a88052838b16bc50e415187aa0542029c29b00a5049e4d0916104b1014e00f83e5024e0e9c0c690b300a50276866809c824f007c0e28127236a019c0788cd71a46344c0e681e983e634020e2c56d003e32dc5c58b8d054626840bd81c51ce5014e6248d01038e350a000c05300fe0004094ccf923061c6c3db89b5238d000600d805300fe0004094821f03d2046e271811a83d3087c4cc881303d208cc0d2871b0f6e0a3c67a4233825e33ca0f4c3e5000611e47c68199a79a019a068c7450e8e1ce4388913901a104a6029807f0251000610f807f025226641f2800303323e340f484df07ca000c23c8e23043e066438f8fef0e3a1c4438c87371332041c05a91cd000248aa0f4c3e50006087c0cc871f1fde1c7438881e8816b02d466741e9825e380427180ed016904a60d18451043e046e8c180ed02331c7438f87111fde02d605b902322ee055a043c3d309aa12da029c01b15460a041488af700a6050408c81291ac600cc1eb932b0c0e29c404387b524e64fc40fd84d508b63c8c0dd81c3016a06fc036811b255504a60bd847911fa15b409481b9a1560ed4290853303ae0e341998f210c661f542a383830cc240720bbc201228504a600f8b8f046639d208cc053023206e202fc4f1071a11c48e18129099a10cc2178f0f0da614bc2d381e90b41014e01983d711fa017c6b288690a7226843db87b50f721c6c7918711236a019c036805301c6041c0db9151262a3bfc330817715f201bc671405f8372017c68641b980660f5c26f89a1242a1ed43dc80b501723c8c3888d6d00da014c18881b9167640e20dcc1f30372084c3b48b5b0e650a461f288fd00060a4414b82a305260aac01989a10f721c4479c8d0a85570f9400193611a110a8e00f8e3a852f0a441f28003003e2a8c47e8119052e38ea14fc1b724e90a5e14981ff1a11)))) (q (q (q (ReplayFast.packedGroup 6 0x1fa47ef806308ca46b42e083cb16ce01144cc8217043617d49648389085e06bc141805d01c23bfc29380bd0a7506be7ef802d08ca46b41e58097260616fc05ec2f5017906a60fd8dce822701fc08941858986114a0bbc3cb23f20bd424f412380fe0eb4089c113249902f619d80bc822717041f2806b25b501b65b388fd279e01b4591807f0226355c7e7812307d600b429c87b70e36019c39a8a07055607bc096812b205e3ee45f1412396463f3c1f587b70e36019c09181f302ee3a12091d33b1b69044e0898d5680db2d9c022806302461fa40dc8d57005a0f34040806c8247048c0c284bb1c91061603f81839a0a05de0a880b704b64dca0a8c1f31b8d048e9b78113808a0e3490e829103c24e1a036c8690a724c540ce8f4f2149006e000801b00da0a6c00f83e50226050c6a24113803e03260f48d1280db007c7708cb11cda07cc0fd823d1c6e3b7c76e81f724ae1af474e401b8036000403680c9189a0f94629932f02ee0232064c001003601b447e811302a203246b2812302ef11942758fe102a50326064926102c34de46de40c981920584748415188ca05dc0c1818502a249840d4823d19e906a60168b131b960cd4302829e82a349840a8418588ca13ac7f081531a3a08f46b04183851e0a5a0bbc38d1bb201641d692c282e307cc685411391fa044c6ac81b91aaa052611e8d16822735640368113051e3a040e38e1282270e349b78b9b0a56002c1c1842f02921752036d31b07ca23f49e7806d011a0eb41eb84eb022608040fd8e8f1cb6181c02f411388ca13ac7f08fdf005a180c01983d7250649d48cf93f106860ce41a48f7f036e081405990ed035e079c165406d80da044a091d26119f1044e0fd926104e901b692684eb0c060f5c818805f86864a0a02cc3cb17362a540068053a2ce0b9a00dc00100360a6c00f805307ca016465b814318fa07cc646405980a603dc00f83e51dca050c71c81f31cdd014e00f8edb003e32c477091f30f6a3c8c8448e6c8037000447e801b26364f3c0ed80591abe014c477933919e5014e1008d290686180c029405987ca02340ed805902ee0d0c07d84d900d9016630184f5069e4a0a029c03324ea467c0b892828037017c00d805300b1033e33881d280db0fac3da87b91e461c4456593990225014e1f2806d07961afc1a2948500a600648a0818280a7076c0bd8053019d01b68608b0d00da29ac07d808c80b3016477e8cc101ef048c8f94059850206140ed8059019f048c1f5405989a23f3c1a186bd0dfe1bec95880ce8037017c00d83cb03b603dc69681a90ada42ac02c83eb03fa1ed43dc8c85166e2cd498e41a99a5a3a9c0fb86051d21014e029860509b23c1a0bdcccd0c0a332a091c7b90e221ed479183e503e103de0ed80df8d7603dc1e585d50bb22da403684a701c63eda036c12322cd006e00d806d1a59006e06f801a829b39140f98e7e81bf0f340a6401b83b6061400d8fcf07d61ed499c8f231b8e09646fe401b830a05ec268834f133a06a4033801b10d2047c53786b501be43320d4c71904921c720c2ccc30c0a32fa0bdc1db07d61edc3dc871b0e22019c00d88690a72047c5378e410d6a16dc2dc815f0c6e037e2008a3480bf017c0bd80df0307088c8ec922082f7037c0bd80fb068601640ed818518a505ee7818cc11d0607cc11e8e4703723c0206fc18307ca02349dc86c7079a076c07d817b09a20fbc3da87b91e461c440d4817d1fbe14e472080de83534cbc56581a9041648ca0d4c2971a3d05ee1e6817b22dd060e14081db07ca0fb43db871b00ce038c046834302e705d40a3d08d02031af4180405f80be48b2036c1f71d05017e02f83e500da023207bc4d10d76060c84c8a6722ce2c0a036c1db01ee01b41a78183274e42648b386bb290901b61e6825707de038c3da87b91e461c448aa817d1fbe21a429c81a91c8200cc0368f1314ee037c08380b3036e12540a3817281ef03dc23590d080bf076c02f8fcf04ae0fbc0808a6d0f6a18bc7918e7f127e371a02fc05f03b60fb43db871b1ef2019a06fc5db02be433202fc1db00be13441a780df071a2e6c54a800b042a1ad48908382842b1bfc8ea838281bf0fb43db871b00ce038c00d88690a72047c10a80951f51017e0ed825700be038c06f422d894e057c76c422389b21394700418b99c235749018c52830b0fbc3da8f23006647ac089817124e905ee1e684a509460bdc091c3651bb1044e01992812429028e13387848127062477e405f9646095c1f780e30f6a3c8c00d8869030a187c62688690a7200cc93a806d036e041c8a88eff0cc201ba00dc1130035016626c8d5c80a71364782401b993e3a9471081c71d450006000801b003e2f2200dc01b0002048c1f280530006204c5e9818b00fe016426f8a971fc901661f28003149a2fa2029c01b0002048c47e807f00b2017c5ea84df08f21cd4029405fa72e11e41408bd509be0f545e886050445014e0298bd280b323f400d8001024601fc0228b6700c611e402c805f025e2664051809317a9017e09188fd17aa01fc02f809387ca024c5e9405f88f20a041ea807f02f64efc02f417b88f203167a08bbe80b32f5403f8479018a0164097899927be086c02e83cd17a503161f2809380d62efa02ccbd300fe11e40828a0700b211e41f284f9018a04b403b89c102f6) (ReplayFast.packedGroup 6 0x69c5e4400191fa00640008bcd005e2f4c5e18a8d03e62f040fb8fdf0a7205f49af8bc4805f0064104402788321adc253401b82121cac88d4019803600641f280031a764f4400dc0190036009a012c4e50232019a00dc3e511fa000400c802500fe087c0018999003600bc98283e50006087c4cc802f04462d9c022806307d61edc38d806701c635cc02b80eb1a5a38941e5846b235a00dc961405781c62d9c0228063000637ec1e5846b235a486496d80378b7601b2017c10707ca000c097828d262202dc27294028043482c3db871b2622019a00dc019004a000403f802f0042006c1e9803583f6346200dc3cb043e26640838b671026011403480630bbe23f402b846b235a02fc2de85bb252a181c0ff83ed040207ec3db87b90f7e1c6c38887af0e96019c071807719f62b1456084e5016e408c80b802d1fbe006c0ad8037006a070c22a8289287a01cc7a6837f12ed01de23591ad0b760f2c6d692e300db3f7ca1e86bf0459015e40983e5000601b402b402187ca000c7e780210c0e0fcc3db871b033100864098020805f087c4cc812f005e181c0fd8ce719a20394033871b1fd901b630383ed0f6e1c6c030d42500cd00be10f8999025e041c4098057075633d40fd8d8501ca00ba02bc23703f607b46c2402f89ca4492012c019004a0f940019464804b00640008025004f007c1f2800305363512012c3e5011a0f9447e8003004a009c629802f00ae0f5c1f2800300c207dc6968d5d23e61ed43dc8f230e223c2c53b8af50316041c0db828280c30f940018d1c80af0f94001817107ca000c07b8e88805f0f2c1f28003005e48b47ef846509d63f841e580fb1ece3ef420b90050d661b147fc853b003a412a017c3e5000648e4190402791fa0094013802f2636181c0a085df07ae29c499593f124ea1edc3da820103f60a540dd871b1e46019c78583110132084c3b487670e7a015c5a78b510e65015e90180f2805f23f414981ff005e07ec64a402f83f60f5c5aa8b57263e47cc743402789d6009c98d860707ae4a0c10081fb0686343a013c293252900961f28003284d00860fd8e808037005c010809502be032a00cc00111fa006400d8d35004e063c69e807f003e07041f283a915e2487493e8025079e00bc4b380610d8e01b402b846b01f24fbc81a406d8d8e0f546f28de31b82181426c81f304ae36c407190ad068a0654182406187ca0ea41e78af100c60a9402b846b05ce02fc05b85b90bea3f2406c811280af0f5490587b70e363e4c033402f879e01140318465085e020417385b70bea433478889990d8212fc091806105e2029c06a810d002200ba013c18f1a7a34d403f8025008a0f94013806d00ae2c348ac90c10a3a00bc8b493090b160e243ae810d02f2085c5d0405787aa387429687b100ad01b69db806c804f0f5400f81c108ca009c58682a500af482c3db8e1d0e3617540eb80671dfe038c07280eb21c23622013c04500c60c34217925d2439009603f8d3b07ca01ac9de401b8032000400d8247004a311c93082471bca08f46e04025988e009401392611bc245641ac402780660f542b6802703fe180c1ea88ef23de1ed43dc8b19162e4c72012c3d5004a31a464d80eb26d1009602b803307aa009403b91851ba101de01983d503fa4614036d0af1b61015e02b8cad0402326a02bc3d50ada00cc01381ff00ad009e8c28de6804b46146f0401b803234f401380010032006c01282390541009607a802524be1ed47919275036e2b2c1028ad712a500963018024804f23f400080191a7a006c01386bb09ea112492b80fb1c39017e0f98d10804f03d41ea856d004e017c26883eb0f6a1ee45698acf2639017e2b68d3b07aa180c02f805787aa23bc10087b50f722d845ae931c804f07cc0ff8e668037329c762801b1d8208f4730401b9d8a0b4c2b68b7116ea329c25a8e2d067a019c7cc81cd14c90066000801b0032083c03f81a3004e0f940a1801f00ae351c00f8d01040e350a02bc01f277207aa013c1a3003e351c1f2806b1a89006600d800111fa01b4013801900ee015c098807d01bd04c61ea80de80af01fc09883cb16ce0114031822307d61edc3dc871b0e22019c07191d92586486402b802d036e259ca12846b050646b4095818507123d3c282819b0b7e0d94196413187aa4be203bc01916ce018c23291ad00ee459c8a940779aca01dc5b383d525861fa427281311ac204bc302931104ad04c61ea84e51a3a35840fb86051a5a095c141931080ef01fc5b38e091c0a373403b91970fd21edc0fb871b1a5a019ca12812f0505048e232842f097e0bf4360849e80ef36ec70291d904b500661e58b6700c60e341d6801902962bc490e91ad0aae01dc2df862d0c3a0bd434b843704de02b4129899904560bfc0508d2c8227265c4ba85e7132101de0318b67003246b41c68af10aae052c03f83ad017e16fc3498d6523b201dc96d40bd89d20cec33d407787aa265c7f4812f00ee4c444ba80670bce1c8a013c06d11fa048c013924100fe0f941ea806b0c0607ec6e4820109b24b8c12b86bf068a038c18283012562423437c40278b8201140318465235a044c01680bd026204bc0b4817707123d3c28287ed004d05de0978fdf005a119403f83cb16ce0114031842f097e0dfc04b817703924c0c1b2910d064e07bc07e40bd8226)) (q (ReplayFast.packedGroup 6 0xfc4302913d1d0101f63da8f2302fe345a02bc005000201ec00381db013600d4781809300fa3c04302805707dd01f600093f726dd00160038001013600d400280c5000201ec03e8f7b212a10243e58e8b03e6393203ec0ed071e33348968f06800b000403d800703b6026c03e80b321aa425461f80050c0a2aca002c001212a032c93387b5000a339a065cdb703e63722059c07d000201ec00381db013600d463a8e01031202cc702860507de1ed40028dcc816700049fb92de80fb000403d800703b601f40008f7b0812425486a87cb0936181468481f31d0d01f6000807b000e076c04d803500fa02cc0bd849a8167000403d81db093618147828a971ff501f607684e3000201ec003809b006a00fc1c783e527ee078c7ea80b3267e331c8c181e50e3e1a747f78f3f02ba4204195840902d613e437f40078002026c01a83e5000e01f4781909500db39240f9806c80fb001c000809b006a01f4062ce09212a058203ec00102da000403d809b006a001c99f8ccc800f01f4003409f82a236d203ec09b00f9001e0038001013600d40b6936e800f001c000809b006a05b467b400787aa00041c7803f070610cc1a6809b093618140658f851faa0314000838f007e0d341ea849b0c0a032c7c28fd500020e3c01f8383086601ec04d8007013d032e000809b006a0e3c82083cd1ac20e3c932803f0706078c11d40c5a152422a04dc085000100d69e7809b006a06a4926800127ee07ec7458e8f0c0e049201ac09b2792180c0928034816b00fc1c7905c813701f404d924c813f03041a6855d071e00fc1c18433019e09ac11281ce8137026c0ff807d283d026e04d85c100fa4b6a04dc60301330f5424d407d80020e3c01f838308660d3400381d521de01dc28085332152159203bc38f007e0e0c21780cf005649942a3819c804301ec0004009816e33e2000c02100ee0024000809b00fa027c04c40a784321d6204fc6c7013e0f940018a8b0f6e250c61b83d504d1027e3638be507a62a2c3db91f081370024000807d204e02665638bd280fb00040048021018a026c5e6402180ee0024000807d0042146403f93a9176901f6000807700fa01fc260824c80fb000403e807f07ca000c126407d8012000403f8bd5177a1d648cb87b70e3646d45e6407780ee00245e2407780124e5200cc46504fa13a41188fe70daa10cc217813524120062010c07f0499006618d86fa80130024000802100310126545871b0d8e34bc033402180420f9400189b4806f142c85640218d764e74268905107d50066000801f016a23f4000800900ee006404c8ac7006e35743ad8ab71286142c3db871b00ce03ac6968ce11ac2145468e8d0b03de00846b2821f1f560452010c35107a6250c3db81bd156e35842868af315de34b43cc83610c92050423c835d07ca008422f86bf0e1647641d480bf132900de5b38d5d156e250c28587b70e36019c0758d2d262234740f98d0b03ae07bc7e1902f042e0122010c351232e16bc8af40198002007c05a80a7013e01dc004800111fa0064010835d07ca00dc12787e9028202fc8ec83a912d601f40978999043e3d0c4c88f090afa263203ec03707ca0d741d4814123b202fc5b393110196257c03e80fc80430f5447e87e9004204bc9058d1d03ee1edc696879921723f0a010c3d50041032e6d58f09243e0394272871d0e363e7c38887b7202e15f41f940b5958e3512053c019258500de01b8d64813f01dc000809980fe097203ec045043e3eac01b813313320914127812f03de092c19f8f750a0247fc30e934480ef002400083e5011a07641264073a04e0932036ce8300063a12012c66d021d002600083e50012000c563824d043e009403f806d07ca000c08d87211c0101b61f280090002000c126802500fe087c03683e511fa000400480250006093403f8073043e2b1c1ae8b671332093c083812f0ac2388c0d2910d1f3e1c6438e871f0e360a1c39b87111fde3cfc3db807709c60b0c8bf815912320eac18380d3016901de2858ccf013e41340f78a7e80e70f94001824d043e00dc036c11b034500961f28003049a2b1c03f802500da0f4c77e4025958e0f94001824d003e3b7c03f8dfb043e26640978e23004900de10f804503ea2662004c0090032000447e803725d201fc09440379aae356400f8d4100fe01cc01b807d00ee026428587b70e36019c91e8b5880fb37e46e390530a1607dc03e4099a32e250c77d4077a0a62adc77d403780e601fc1ae83e5049e01dc0c187e900223bfc01b873500ce1c6c3db91971aa900de09789cd0baa0bec01b40778a163d0c8298f9f133204bc6b8407387aa01fc03b809903ae0f547e783eb0f6e1c6c3cc806706c2038c9868073039a0ac204ccfcf07d61edc3dc871b0f321c4403383630a1602640758e59095d02666da81fd00fb48f46ea4077a72214b46788073039a00da039c52d07aa48f415b936880db37ec04983eb00af1edc38d8e2500cd00de09793df1332427c2ea4009800200246ac8f6318a900261ea801900020d4412687590012465c4e4860520a6143428987b70f7a2a4438d87ef00ce00dc8bf91b501e21034240847d0efa16b42d782030ec61d8430c873f0eca1994333826104c609940df811d0be6457410840378eb20f543028a910292031a00ccac70003000400c8bc6805f) (ReplayFast.packedGroup 6 0x79e0a081e683d301a412641e783ce07a20bac34502e9009e1e5802683570d4c0d5421387b244da0dfc1bf233908460418002841f3fdc0014207a336000a101c1bf062907d6285851083e31064a1e41ef87960ba20f6c759009217c40a441eb841603d20f4c08b0295079e04581c703c7078c0cc41e5841647a20f1c539029207dc91e818a83c33eb40a441b991be06e20efc7591bcd076e37e83310dfd076605490fa83a70f3411341cf8eb205620a8c75902a107363ac8cea838f071c0e4808b278d07260f98148838f3394045809a83871d646f241c1849a33aa0dfc3c9000506f605b8048837702dc5da410d821a048405b92ea837300b4011838b248610bc9ff8f1a835f13cc35d90ad274214dc2dc81911eaa19f41538ce883530e2c78d802d0046490c29383fd086e09fc2b28a72834f0e5c29592d28347139c1e3838b07ed0676273944882e71b1c1e78345224e05ca0cdd2871f3a44a2000c00111ed06660009024832f00047b54195800229a20c9c0011731063e00092d6831b0004582418b800234920c4c0011be906160008d4c83070004308417f800218320bec0011df105ee0008e4282f3000476b4177800239f20b8c0011be505ae0008d4e82d30004778416580023bba0b0c0011dd905760008dee82b7000475d415980023ad20a8c0011d7105360008dde829700046994149800234520a1c0011a9504fe0008d508277000475e413380023bda098c001185504a60008ef2824f00046f6412580022d2a091c00119b104860008d7e823b00046cf411b800235da08cc0011b35044e0008d94821f00045ca410d8002300207dc0011ced03de0008e6a81eb000472f40f3800239e206fc0011cf503560008dc4819f000464740cb80023b4a064c0011a7d03160008e348183000476840b580022e22059c0011c55029e0008e3e814b0004708409f800238f204dc0011a0502660008c4a81270004636407d800232ea02fc00118fd01260008bca806b187c0b2402180023522002ccef0003000403d805f0c52008400283e5006a000c0248c54800b0f540248005000201ec049807d1bae18140c94093806a024c03e80010092001403d8dd70c0a0f5427280a704ae1b1c9a340938002012403d809b187d01f6000807b00bf0014623804980be0f9401a800301264cfc6ac809300fa2b243db805f07ca00d400180488127017c1f280350006026c67c407d806a01f402fc05f000200d404981d50a5a3bfc96887d5246e495c03483e500063e241178225247a090a049c09300d21d64049803500be00040ea83e50006414c2858f9700223d3c95885108127024c04c80a52296027a052c141000a4dda04fcac901250266049805f006a027c2928ac9006a017c00081d50126170454780050f6a3c8c56a8d1102fe041c084811103ee335469b80991a41027e85680348127024c03487590126026c1eb860515224c3401a809300d21aec053405f80be4cfc052405f814a0f5c04f805f09ca00d41f587b70d762a2a02fc09f00be029403483e5006a000c7248ac9217a1d6204fc3e5006a000c002812100bf027c30280690eb2017a03ec3e5000601f2055c1091b05027e02f809f014a02ac1eb849b1a0902ae02f80a507ae00d435d84e507de04fc3db40a580d202943148069013602ac05983e5006a000c9bc8069013602ac0598605155102ce1f28035000600146d8813b1b7902ae052809f014a01a4314809b014a0f5c055902d1b6902ae1f28035000636f4684803720a5029604d800506b1027e1eb8069066e1d6202fc00500be001467f403580024fa401a409981f2094201ac035000a34ea01ac00127d207ec01a4093800a026c675407d800a34f2036c21d01564c4a01ac0051a21007e13d92bc803b04bc12f400587ca00140018093003a4cfc1f2809b000a01b4142401d800a01b41f2800300fa355c000803503aa468c04d853f000a007400f403580da0f940028003000201f41ca803526dd024e0368469000101f600283e500060634036c1fb00020a6c00283951a3607ec000807b188607ec03e806d07ae181c24d407d80020214673406d83f601b203bc077016901b6000829b007e0e3c0028085266a43bc819853f003a345a02bc109260d007601f838f070602941a6855f019e0f2c7ef8841018250f400e9298803f00140008395007e0e3c1f2853f000600d404290ef007e0e3c1c180a5069a157c06783cb20be202c7ef884101820354a1e8f5704d63ebc2de86db00ba133424a869a800f0f2c78f91a30a4e015a002c01f0002001c036800500fa2b64081407d800e0324036c5c1151e000400283cb071e00fc42080cf22ce105c8d886af0bb1015e1c790b1057e09b42b2834c800f001c6a285cd000f000400283cb1e3e02141c7803f0056001c01a81d521de49f402b9331032d015e01f838324fa4a6415f403587964182003c00500022b7402680070fd612b2003c00115ba4cd2002c005041e00d40008085000a068c003800107aa4354076805709360f5400090d50c0a049c6844057803e0f540f9849b0c0a39c2003c005000e026c0d14007800e00d600281de800f001404c860303190016000809b006a00140038dfb212a027a003c0050002001c04d803507ca015c84a809300fa01b2049c00100f60d7a03ec001212a43540a6811100fa))) (q (q (ReplayFast.packedGroup 6 0x2e9c6d390c3240e01942dd842703e208d443b801e8157001c61d8eeb016e3fd486d94151e0d029e05280771a7602340cc4033814a01dc0cc8033014e307475890590342505476440a7872e50cc5e98d4520b23572019c077014e00cc69d40a7800e3592052c199011201dc6ab807721f22f4a03bc1e90332022403b80a5012e0822052cbbd26fa07ec97a409fa1f22f62008cd59000e13840088ce2812f03949be407780ee02240cc407780ee4f44104819921f2005405b93cf1fea07ec10091f500ae346203bc007248101c600390f917a9015e03280f909ce3ffc16d9004809f001c6af400980122f52019c015052500a6170822e8037001c09f4011952e1d1402b400780d2013c008824d204e01a40e380070036013c008824d07c62f0c10581f7178a1b1c5458727005201c2008c0070022006c5e3402982222f3a008c04f002200a429c90ac8053001c00d804f005200cc03b8c0903363094046c38b1c1500ce008802911be013c00d8007154200cc0a98c388067004401488df0036001c019404f8036001c5e680070036013c0e38815178d02160eb92570792287c37783f6809f00a4027801b0022001c2ef81b9045901de00d80070411013e00d8011000e071c027802911be0e2c6178c2301da138460381fb225230e405c8726809f004400d80072166066446f8c39006707ec603401b838e0f8c05b81e5038e02dc003808507c601a400d803321b63fd4392870f021202341e3804f1af62fec6c1404f803601a404281c7000e02dc019804f07c61c94083808d078e436c38687a3144e1c3c38d8ff5002201942358983017e01dc68c84e71fc64a4485384cb05ce3974733842f0d2649a48bd404f816e01a43ac8e6501ea436c7fa870d1cc63ca4a1983911cb900ce00d81c7016e0044003808507c6013c86d87250e1e1c34084871b0f46289c01981211afa0e2c85980bf00ee361a019c3e30e4a041c7fa8033002a177c032846b017e052403b809709ce3f8c94884cb235a1a4c04f81531ce5027e1c5842f0431025e0d48e6e80ef0f8c300806726ce07d2027c0111a3600ce46f81488037071c87c8d168023071c0e480b70036029c0198ff50022436c70a8e0d286a0292008c1c7039202dc0348011003600cc11c92531a2100ce05381c9038e02dc00d8033009e436c7fa870d1c2a3ca4a19838b1c1d013e01980a70392071c05b801100360f8c027807724de3fd439281091afa068c6c14077816e4bac6c2404f80664cd405383cb0392071c05b801b07c611ac7fa8725020e013c07c8f5b01ba025415d807709ce3e8468e4077802a2d4c744911d2711013e2358d1909ce068c94881d9099500ce99a80a7079600540e481c7016e004400d800707c605dc09280a501be49bc7fa810d01ee01dc9ee91670516088a00dc3e303c90046034856d0eb2027c00d80fb0392071c042804f072e50cc019809701564ee400840ab9c4e44640a24097872e50cc97a91191a3100ce0e48033038e02141f181fb25ea446405590e4809f006c0c780f2803703ec0e381c9016e0f8c00d81e5016e4bac6ba401b809e025c1cb83c501f6071c0e480b707c607cc1fb84d121f23604072801a81f701a42b6875901f6027e68881f319fd013e03481c90ada1d640e383e3009e07cc04f8e2c809f02dc019804f1cc103ee0e481c7010a4cd405380f301f64ee496140fb872e50cc00f852b03de1752079c193277205dc0f9817a814f071c0e480b707c6029c04f81e51c25029e0f98d17013f071c0e480b700660f8c027d183007e1c6438e832b1e461c440278d6c812f07240e3814903e64224792809e80ef03cc0f980a6807f02dc27090028053001c042841a80234c44008401fa432004688c8d5c800f01340e4808900d2001c00882370ada056c2968759247a03d40fb818a802343540cc4007800e00440e38815029500460038085003e00440c2401f88f214fc0ea85df234601dc85a908b06990046064819b0291001e03480070ada00440e78007002215b403490af046e056a008d0d515ba05a40fd80fa800f01a40038151000e02142ef801f02b207540148011032e3e7a00fc069020608ec04285df021e032400f814a804b07dc0a4401f807e0f3c0ea80290d7642b40088b690bb2057c7cf85b9003e038c1208194803f1b1c01f853f03aa00a4953923d174205cc29b8525044a007c8d980f90cfa0e2456180970049043e03481030476071c897927b033603cc81381ea820701a42e0824d03f603d2003c00702ca043c06f810303f605f2003c00701f6082c93d80c1212a07ec0b4400783aa02142ef800703c208f4105927b02f202d4081423d824a040c0bb41e183c207ec07b415b8eb2056a11dc24d02b508e63ac8e64846f07ec0a441c9813602249d9409b8392026a116cbc903362f0a111c1fd031507b62b683690c3e47547888a0a806b0e2c1e29243006a0dba008c56d0a16160c00841c7838e01a404281cd0446071c0428ce7010a17c467541c7838e07b446f8085045a42cc1c58cf519da066c673422d8446021467383e3041607ec8ec91e8844f38048ec851b1bd5088e0f6808501122efa10ec47308ea49a43d842198a763c6a10ac0bf03eb26441fa89a48023142c0fa92b1002107b604280048373237c0dc81a883cf41ec8314085811601a40f3808503d9) (ReplayFast.packedGroup 6 0x7ec0048ce680270024009835900d218a400f803b002600440048069038600b400883c90b6a002492981fd254a2f7a016c3c90b6a36b40fb92a51b5d007e009800925b5004e00488fd0022009c034803b003e012c01685b5079206fc1078a790d3a142c0098ccf08ba014c95282b7041a2f840b78de28027019410e80128097009c0048cf0803f170400f402d849a379a003c009000e33e2013c007001233e402b8003009601a40169433156a119402c827d11fa0f2c07e8fff004e105c1b290ca80af0164016804b002250cc1c5805700c10166016804b08ca23f4032801109ce50cc7f0838b200a3ffc071806700af002438c8f2919d900f6004803b177d00b647e804b0076015c0168059001200f4667405980120234002402d80960f2c0048011008e16d401693c9044d00b61e580470b6a16ec032838b1bb207c4921802d25b5015e0048bbe809f002467a404b8096002403481c30eb205341e38dc103f6077c2da907305ad012e02580690ada013c47e8018809f012c101801e8097012c00480690ada0732025c03b00d20024025804f074a382a027c03b0012013c00f8ccf156a015c02c8de31a52039c06e8f9e80b3333c133846301461c9c39c879900b206cc6e88fdb01a5016606e836280af2ad4637404f8d1e007a025c003049a0532023c06508d60b9a01ec00919e6072c676403b8112004200fc00900d20702008c0050013011c008800901c603ba008c047014d0026023803b000e3e4401e801f0012004200fc03b008e001c7c8803d0096007c0b68ce321ce351a01ec007008e015c00480bf009e007c02583cd007620ac00a805908ca0674363803c80b301a409b806d12b5015e027804b008e00ec003839928663e44023803b000e01a409b806d1359013e023801a8097011c00f80070036012c03b801f008e00ec00d804b000e35646718a231a79012e1e486bb09e61294025916c808f007c0238221009e000c2da92350daa0e2c2fc80bb041d013e034803b026e013c39a80ff003e025c05f805b12b602dc5e680b9179d011e00f804700a7000c2da8ae1246a13b436a85f900a6163c2204053800648d427686d500a61ad42da85f915c229e404483a50452157c1bf820f0a8641a40619341033d014e00185b50bf20f242e986fb0dee162c15382b2808f007c10780a5017e015c0238069007604dc027841d0e6a03fc00f8053040e1bbc02c4053817e01a401d8137009e107439a80ff003e16d42ca858b00a60b3c2fd83ab0212044410290e917b1014e034803b026e10742ca82cf0212044406b87c71b41011e034803b026e013c20e873501fe007c00183c90b6a015c34e804700a60b9c427810901ae1ea466d40538d52000c2da862b08ee100c1c9908f0dca1b8c029404780d200ec09b873501fe02fc02d82cf12b626bc37786f1089a011a02dc1090222027c6d04059822e0b3a027c01f009e00ec00185b5036a1aec2798e0b06ca4304980404f803e00ec55a80fd009d015e0df801e80a7016c103404f80060f240da86bb09e6012e25284a314ae0ffc210403b809600ec2388057015602b400f80f3009e01c40038c311d0a3b840d0870d102207cc72483f52165013e056803b01e6007c1c59234809700ec238800700ae02ac00f80ad00ca01a407984e711463e84a19838b007a2ec4a18804a807b139c7f08053162900ee02b80ab0076001c0048059000e0c5c06f803d21e6013a02cc0ab00ae02b401d80f5003e01a4037802327ce0162037c01f000e069c2048d590f96357a02cc38b1bb20f34011803500160e1402c83bd08e6447c2e791cf04fe187c2b240598716008c01a800b070a1d746ec83cd00ca488c2dc85b71f9209fc136827901b210dc09e862100de038433e810505da0bcc37c403b80d203dc02b80ad0156001c00f80090076001c06f8059154e41645d540f784ee09cc09e898280b3037c01e846b000e01948d69167051634bc8798d5e80a70f340298868807711ac02b80ad015603d400f838b1bb200ec28481a723ee016201dc01f015a015c05580f5071642cc1e6803b1bb2001c01193e722ce0a2c58a40f5800e04c4493813281e7015c00d40df800e351a056c057015602b4003831701dd02b600380570156007c05680df09ce3e8469780ef800e019c38e871121b62f5206fc00717aa001c4938d5e815b007c003813b0262466486d937d02521c3c0758a8b0d8e062a055c057014f022400d4057803e015c05680a7017216d453c820321f22a7c0c040a78b6a000c1e4806505ce11ac23980aa80af029c00f85b500060f2403282e708b2080c05680ef017202943e3805681bb142c10740b985ba460a056c01f040616d400183c900ca0b9c23580a70592281c0528d5322322f32055ce4f1b1a14d420f40a7814a007c2da800307920194173846b0406029c6948a0722322f12053c01f00060f249dd40a5803e025e044800280ef13846ac406d821204446d44057a1f23062023c96513ee053c4d8403b80ca504a019c4db09c2058200cc2311fce02b409a804700da0f041da8018803f01a41268199011201dc00f809717a5007e0528077033200cc053801f183a0e9405b8ff528663b2200fc19900ee02ac00a801f184a44bc01d8c34803f0f1c86d870d003e3ca46cc8e7300ae0d5a00fd0db0e1a1e8c05b8ff51dca)) (q (ReplayFast.packedGroup 6 0xba012c055009600fc01280c30092016409b84e708ca3f8402b802d01fd016602480c3026e009401f84e708ca3f84025805500ae01640a9802d00b607cc0554059807e50cc01280550f91015e1e380fb00de289c93787a500c2429c0a980d280ab00fc0259433071650bc81380cc8097012c01280c3009204dc02a80df005a03ca02ac1a3007d012e56380cc805b289c83781a0804b00fc016800d00aa00bc273846500963f840128153227a02b202ac02d001a015406788df03fe016202ac4e70196012e1ae8397022d00b6006802d158e07fc06e81fb009500b645b802d0eb2015a016c4e7078e0fdc1c8875901fa039c0fb80b30d8e0472006c13701e611e400880c3010a00b409b800d0c02012427080b7042900b609b802d00c2024c03488df039900b623c801100920034016805500be13b4563806b022e0e2c3ce807080bf0034016805500ee2b1c02f40778092003446f8ac709da045c1c8879d00ed015603e80550132237c5638096810b07fc006405f80be0154684937b01b9012e02580e680c304dc030402d81860034024802d010a07fc06b408588f2004422d84ab0b56237c0d484d3035601c43008085251e1c648c1808b00dd00b601680cc810b24b41fa88f8805b0f7c22d85ab0059003601a810d0792030c00683df08b6021405280e709a6028a052c085018600341ef845b0b5e00b406640858092030c01a800d08b604341e480af010a032c05c8125014902e61ef8353144e1e943be85a92549029608680490186003405380a50282460c38c8a29017e02dc41b40af810a02bc05c81f7015902be01a810d001a030c02480d903ee116c05785af07be02ec077802d016503be800810281b303c406c81fd01dd03c60868035001a012407780f1026616a409e413388b604cc0739001035602aa09ec0f10792175c537850b1f3e039a042c479002200d40068085034e10240f380ed014b022c0794085818600d400683c907be116c2698085014700b48c58484810b003402480c3006a028c03b8391010a027a051c1c5255e039a006c035001a012409b879d01e5003600680df08f200441c8808502060e446ec83c901460054295889104662a52051c391010a18a404fc0dd03e6039a006c0c30092027c006813701461e7403440a3826e289c3d2871b230603ca006c0a5001a01c204fc47900220dd4024814d0292027c09e808b09da02640c380a2813f0dd40a488b7001a07cc04f414d88f200441ba9001116e003404b904f0f423fc48c1808b0145052602a800d1a1105166b380f90d8a08d404a91171eb504ce22d8132827f04bc237411f8b76159a036c11f092a21a2024c06d009104f61c5919a80db020c036413b85ea3cea09cc4f3273900360068137102a03ca006c0cd08f2037c0068010822f045c1fb4137811601fc01f413581060042099c4d3238104c61a983d9075d04a65b393da824b0e2c06f404b815a237c025411d8baa13b491a834501120e942ca86fe822f0f140664113859200860fb8020808f07c41e585bb008d02d65b380b48223136c0a1410f80c60ec2086c479002104260018105958e05aa003c0070375040e00393648203001c9a340c7800e031a07fc007196d03f60038cac81f7001c63a40f7800e313a07ac007187903ce0038c3e81df001c64440e7800e322a06fc007189103760038c7a81b3001c63b40d7800e3102069c00718d1033e0038cbe819b001c62340cb800e3142061c00718a902ee0038c9c8173001c65040b3800e326a049c007012502b60038c948157001c64640a7800e310a052c0071965028e0038c70813f001c649407d800e01f204cc0071989025e0038ca880ef001c6514071800e32d2037c00718d501b60038bb480d7001c6554069800e31ca02fc00700bd01860038c6280b7001c63e4059800e320202bc007194d01560038c828023001c00840538d7e359c88a8138809f13a48c4404b800e033a01fc007013100f608e8055022500ee0b580c90006015409f4035800e314a017c0071899008e2da83c90ba6081c1b2802e801b15b4011842f0716005401a800b086647f40068dd90dba07b48e7402f878e127a013c0fd105500960038cca8043062c100817680230264000c021000200ec004c16b00d604fa000c07f004e01ec024807b007606f407684e100fe02fc5b38045001223f40319183007e1c7c7f78157020e0c2c4cc9387005e086c01282c9007a000485b93c303a617d4066924a8003401c20e8001029200444b081f323ba02ca01ec5c109f226944b6803d216e16e437089a923b61e443fa817f0306178c2b685f5134500f620e800113350096012818a807701fc002402f88b218d45b4402d86a21e04827400980fe0024013c01b003e01ec017401fa3061c748c080c8801301fc39a80ff00f6012403d80bf00c600142709183016e00fc0a489630e3e002419584f91fde0f340ab8081020e26647af81f70202062a00dc1b10311004e0ae8133207e032a008c3a9130d002609180e9200e052a003c0090036001c0048002800f00240b58007011608da004c08b000f001c009801f001208840274009802200f400f85b50026009c004802d12124372016c8fd21be16d453c8db521861c640c081a4802300b400493c70012004400f8013071642cc672402d801233b200fc00919ee) (ReplayFast.packedGroup 6 0x7010600040f1809a8003001c00182110002052c81380108003050c0008123000e01fc0064003826e0054005800303f60352001c003000e00540044003800e005403d800b158e052c00180b511fa001400780c104e207fc062400f800e005403d801f009100160038013043e2664083800701ca01ec02480670e3e3fbc05b81550656087c38e8711269a405a001c007002a23f4005800100f601241ba8ac7029600140c68ccf00061e740ff811904e2046a002c015000a001c03d800f00910036002800d000d004e00a8001001607ec090400f81ca4422006c0e500f60124231901502160342005c01502d5000e003803d0003005400580110002062c00181128003001c00a88fd0016004410f81f900460d140008999001a08bc0eb800f1f71003600380150016004410f800113320d1409b80188003001c03d8049002a04dc0058107025a0044000800d11fa087c0fc802300062e840db8fb925b6063c05b871301da05a2006c033024e134c0ae400b802e004c00086bb00160d1407c8147060a05d4561925712dd002e00a8137000a00540c5800b029603ac01b8f9e80170034003801508d604dc47e80170b82002c094803a802f005409b80130055002e0058015051601b40c94013801a001c2358013235a16ec1e58137002a23f410f81f9008e008c0018001002e05140104017800e000c022899902c6014c0104013802a04240a5400b802a004c0a581090015004e0068007002a23f4005821f03f2000c0238f6d002a0082005c015026e11ac0058a870055002e00a8137000a00540008111000e005403d8049016e002c083813701c6055c3a387af005600342358001079e1aec1738a630b72102498781908017001c00e801501f201ec09b80bf08d60004024802501c2005c3ae800b0036004c05b84db133e10ac064400b800e003447e807b13320e2490e821b042e08ac0058fc9235a0ea2012c007211a00944cc821b12f10096003807b009210ec00d8013016e136c4b289a90966267a00ec00701f201ec09b80bf08d60004137827b04fe010409580910162007401291070869009600388fd12f20452011c00704de09ec09590fe803b001c0958fea8033001c10f8015000601ec024822f036e063c0b4817102f242fc8c1400f800e09e4814811f2625002e0ed899d203500060038471025e01ec0078023002e002c022804101c20054000821f003a10e47d1862d004e0e9c00c802906460092014c5fd0bfe0ed42c58372804f001c00780230082011400a84710002007421c86311f46080c00b938d01c6010c00580290ace001c000821f004e052c1b683b50bf500a6003800f00460104022801508e2000400e84390c5a087c7d18017001600a41b683b500620092014c007001e005400080230406005c9c680e30296009e5638fa7081e05a2012c007025e11c40708fe3047e074401482c0801f001c0418007001a003c03d8471025e3f8c11f8137005a01e44cc8017001600941d380e1021e009c043836f06da140c802808f0b7d00b6006800708e204bc7f1823f043600b41e7802f011e0a2c02e813f013a45ea017c007042e003c10f807b026e00b41e7810f1f921704127803a805b001c09b821f00550086010818a8057001c0048004801f001c0068471025e3f8c11f8015005606b410d802d01b63dbc0078095005e04140a583cb009e021c054852f166100be003800d08e204bc7f1823f079e02047c79384805b001c00a802b035a08ac10d8471025e03e40c5802d029604141e7805d01c2001c0488015005606b407c818b042e00bc35d8020805f001c238812f1fc608fc05e402d800e0034238812f1fc608fc1e5805d009e04fc0708feb0872003c1c683ad06de0db412a851f02760282015c007002a11c40978fe3047e04dc00b800b008a01049c680e101f201d40128027005600340038087021e03e4238812f1042475c267849708720dcc318852b0b7d00ae006804710420dcc50d836c804f001c0a58ac7007500960038017271a03e4097847101c2208424c91bc8047001c0d6821f02690066003807b008a020c1d040158106001a006c063000f006409b80f300aa02dc01f800d09da013409b80bf09c2262c00380cd07160052003c00706ba031c20e899a802b1e7406f400d802a0064025800d01ee116c26984850d3a06fc1264019800e00ba00ac007005e033400a8019014e437c0f980d6803300d40fd80a6802b03dc066803f001a059c6c6877500560e641e28007002a030c06f8035085643540ee8a590195005606184d308b600fc0068d8d000e393c32e841f08020ffc0b3801501c603a406f80f52492036c3e781070425005601f85ab001a36342048167026207ec0554007807e00540468006802b04dc079804b0092037c00a905901ed001e02b80cd002a03dc01f84db0096012400390591ea2037c07a824d0d1e00b200ac073019a009402b803f09ce119409b80590732012405f80b7002a0c3c10180230d8e04040134015807e04dc27380252012005401c8065003100e601a803f004a139c2328fe1002a40147ff80e300ae01641cc8049016e0e2c033871d0e22014401c85cc80b350cc01f4025807e02240124057826e03ca02ac0490097022401f402d811a00b42b68759019900b60128139035e027a012c025001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30782 : (runProg 6 (evenMask 217) (s30782,get4 s30782 0) p30782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s30782 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u6 Z1115 6) 22),Z5345,(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R u121 Z2100 121),(R Z6810 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2860,Z7480,Z2860,Z2860⟩⟩,⟨⟨(R u72 Z388 72),Z4252,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u91 Z1391 91),Z5854,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,Z7089,Z2342,Z2342⟩,⟨(R u57 Z3106 57),(R Z7619 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4584 u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1550 u86 86),Z6257,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u121 Z2516 121),(R (R Z7206 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3317,Z7837,Z3317,Z3317⟩⟩,⟨⟨(R u22 Z896 22),Z5005,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R Z1812 u103 103),Z6560,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2665,(R Z7326 u85 85),Z2665,Z2665⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z5412 u120 120),Z1193,Z1193⟩,⟨(R (R Z2167 u74 74) u108 108),Z6851,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2933 121),Z7516,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4384 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),Z6016,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z7124,Z2377,Z2377⟩,⟨(R Z3180 u64 64),Z7703,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z753,Z4640,Z753,Z753⟩,⟨(R u91 Z1591 91),(R Z6349 u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2571,(R (R Z7238 u10 10) u74 74),Z2571,Z2571⟩,Z3378⟩,⟨⟨(R Z935 u86 86),Z5033,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1866 u108 108),Z6665,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2696 u120 120),Z7383,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5668 u36 36) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2226 44),(R (R Z7039 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2950 57),Z7542,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4464,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1495 u85 85),(R (R (R Z6181 u10 10) u74 74) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2418,Z7160,Z2418,Z2418⟩,⟨Z3201,Z7755,Z3201,Z3201⟩⟩,⟨⟨Z777,Z4684,Z777,Z777⟩,⟨(R u128 Z1645 128),(R Z6407 u85 85),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2590,(R (R Z7259 u10 10) u74 74),Z2590,Z2590⟩,Z3463⟩,⟨⟨Z1005,Z5108,Z1005,Z1005⟩,⟨(R u101 Z1903 101),(R (R Z6750 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,(R Z7413 u85 85),Z2753,Z2753⟩,Z3710⟩⟩,⟨⟨⟨Z191,Z4156,Z191,Z191⟩,⟨(R u27 Z1373 27),(R Z5771 u36 36),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u37 Z2290 37),Z7063,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2982 121),(R Z7591 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z670,Z4536,Z670,Z670⟩,⟨(R u22 Z1515 22),(R (R Z6209 u10 10) u74 74),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u44 Z2448 44),(R (R Z7185 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3263,Z7785,Z3263,Z3263⟩⟩,⟨⟨(R u72 Z808 72),Z4912,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6495,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2639,(R (R Z7287 u10 10) u74 74),Z2639,Z2639⟩,Z3527⟩,⟨⟨(R u88 Z1033 88),Z5173,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1973 37),Z6783,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2808,Z7447,Z2808,Z2808⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3860,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1162,(R Z5375 u36 36),Z1162,Z1162⟩,⟨Z2117,(R Z6815 u85 85),Z2117,Z2117⟩,⟨(R Z2880 u64 64),Z7486,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4272,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1395 27),(R (R Z5962 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),(R Z7096 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3118 57),(R Z7624 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z726,Z4598,Z726,Z726⟩,⟨(R u27 Z1558 27),Z6277,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R (R Z7211 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3339,Z7849,Z3339,Z3339⟩⟩,⟨⟨Z911,(R Z5013 u36 36),Z911,Z911⟩,⟨(R Z1817 u103 103),Z6572,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2675,Z7343,Z2675,Z2675⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5592,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u44 Z2172 44),Z6860,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2938 121),Z7522,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4412,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R Z6101 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2381,Z7132,Z2381,Z2381⟩,⟨(R u128 Z3186 128),Z7733,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z760,Z4652,Z760,Z760⟩,⟨(R u91 Z1598 91),Z6364,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2578,(R (R Z7243 u10 10) u74 74),Z2578,Z2578⟩,Z3385⟩,⟨⟨(R u27 Z954 27),Z5041,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1870 u108 108),Z6681,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2700,Z7390,Z2700,Z2700⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1330 u10 10),Z5733,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2233 44),(R (R Z7044 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2954 57),Z7555,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z619,Z4480,Z619,Z619⟩,⟨Z1500,(R (R Z6189 u10 10) u74 74),Z1500,Z1500⟩,⟨(R Z2429 u103 103),Z7165,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3209,Z7760,Z3209,Z3209⟩⟩,⟨⟨Z783,(R Z4696 u120 120),Z783,Z783⟩,⟨(R u88 Z1649 88),(R Z6417 u85 85),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,(R (R Z7266 u10 10) u74 74),Z2594,Z2594⟩,Z3472⟩,⟨⟨(R u88 Z1016 88),Z5121,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1934 101),(R (R Z6755 u10 10) u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u22 Z2768 22),(R Z7418 u85 85),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3746⟩⟩,⟨⟨⟨Z300,Z4166,Z300,Z300⟩,⟨(R u91 Z1378 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z7072,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7595 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u6 Z680 6),(R Z4556 u36 36),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u22 Z1520 22),(R (R Z6218 u10 10) u74 74),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u128 Z2464 128),(R (R Z7191 u10 10) u74 74),(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R u128 Z3296 128),Z7792,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u72 Z817 72),Z4935,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1758,Z6525,Z1758,Z1758⟩,⟨Z2645,Z7296,Z2645,Z2645⟩,Z3539⟩,⟨⟨(R u22 Z1044 22),Z5177,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6790,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2819,Z7451,Z2819,Z2819⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1169 u24 24),(R Z5379 u36 36),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2129 44),Z6837,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R (R Z2885 u24 24) u64 64),(R Z7493 u85 85),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),Z4290,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),(R Z5980 u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2362,(R Z7101 u85 85),Z2362,Z2362⟩,⟨(R u121 Z3138 121),(R Z7630 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z733,Z4612,Z733,Z733⟩,⟨(R u27 Z1570 27),(R Z6297 u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2554,(R (R (R Z7217 u10 10) u74 74) u85 85),Z2554,Z2554⟩,Z3353⟩,⟨⟨Z924,(R (R Z5017 u36 36) u120 120),Z924,Z924⟩,⟨Z1850,Z6613,Z1850,Z1850⟩,⟨Z2682,Z7354,Z2682,Z2682⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,⟨Z1254,Z5606,Z1254,Z1254⟩,⟨Z2211,Z6872,Z2211,Z2211⟩,⟨(R u121 Z2942 121),Z7528,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,(R Z4432 u36 36),Z560,Z560⟩,⟨Z1447,Z6164,Z1447,Z1447⟩,⟨Z2392,Z7139,Z2392,Z2392⟩,⟨Z3193,Z7738,Z3193,Z3193⟩⟩,⟨⟨Z768,Z4664,Z768,Z768⟩,⟨(R (R Z1630 u24 24) u64 64),Z6378,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2582,(R (R Z7248 u10 10) u74 74),Z2582,Z2582⟩,Z3403⟩,⟨⟨(R u91 Z979 91),Z5066,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1890 101),Z6694,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2720 37),Z7401,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3665⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4124,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R Z1356 u74 74),(R (R Z5757 u36 36) u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2242 44),(R (R Z7049 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2974 121),(R Z7578 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4496,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u22 Z1505 22),(R (R Z6194 u10 10) u74 74),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2435,(R (R (R Z7175 u10 10) u74 74) u85 85),Z2435,Z2435⟩,⟨(R u128 Z3239 128),Z7770,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z790,(R Z4712 u120 120),Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6431 u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2616,(R (R Z7270 u10 10) u74 74),Z2616,Z2616⟩,Z3509⟩,⟨⟨(R u88 Z1022 88),(R Z5128 u36 36),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1959 37),(R (R Z6760 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2796,Z7434,Z2796,Z2796⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4192,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),Z5789,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),Z7077,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7601 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u6 Z691 6),(R Z4568 u36 36),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1533,(R (R Z6222 u10 10) u74 74),Z1533,Z1533⟩,⟨(R u128 Z2471 128),(R (R Z7196 u10 10) u74 74),(R u128 Z2471 128),(R u128 Z2471 128)⟩,⟨(R u128 Z3303 128),Z7805,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u72 Z823 72),(R Z4948 u120 120),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1762,Z6545,Z1762,Z1762⟩,⟨Z2649,Z7303,Z2649,Z2649⟩,Z3566⟩,⟨⟨(R u22 Z1100 22),Z5184,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6796,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2829,Z7464,Z2829,Z2829⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1181 88),(R Z5404 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2160,Z6843,Z2160,Z2160⟩,⟨(R u57 Z2929 57),(R Z7498 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4304,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),Z5998,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2370,(R Z7105 u85 85),Z2370,Z2370⟩,⟨(R u121 Z3150 121),Z7694,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z742,Z4626,Z742,Z742⟩,⟨(R u91 Z1584 91),Z6311,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2562,(R (R (R Z7222 u10 10) u74 74) u85 85),Z2562,Z2562⟩,Z3372⟩,⟨⟨(R Z931 u86 86),Z5021,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1857,Z6621,Z1857,Z1857⟩,⟨Z2689,Z7367,Z2689,Z2689⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4084 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5633,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),Z6878,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2946,Z7534,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z585 44),Z4448,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1470,(R (R Z6174 u10 10) u74 74),Z1470,Z1470⟩,⟨Z2406,Z7146,Z2406,Z2406⟩,⟨(R u128 Z3197 128),Z7744,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z773,Z4676,Z773,Z773⟩,⟨(R u88 Z1640 88),Z6393,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2586,(R (R Z7253 u10 10) u74 74),Z2586,Z2586⟩,Z3443⟩,⟨⟨Z992,Z5082,Z992,Z992⟩,⟨(R u101 Z1898 101),Z6739,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),Z7407,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3691⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4146,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1363 27),(R Z5763 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2276,(R Z7055 u85 85),Z2276,Z2276⟩,⟨(R u121 Z2978 121),(R Z7585 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z665,Z4520,Z665,Z665⟩,⟨(R u22 Z1511 22),(R (R Z6200 u10 10) u74 74),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u44 Z2440 44),(R (R Z7180 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u128 Z3247 128),Z7774,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z801 u8 8),Z4728,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6441 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2626,(R (R Z7281 u10 10) u74 74),Z2626,Z2626⟩,Z3517⟩,⟨⟨Z1029,Z5141,Z1029,Z1029⟩,⟨(R u37 Z1969 37),Z6774,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2803 u86 86) u120 120),Z7441,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3778⟩⟩,⟨⟨⟨(R Z352 u103 103),Z4224,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1387 91),Z5820,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z7084,Z2329,Z2329⟩,⟨(R u128 Z3089 128),(R Z7607 u85 85),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z707,(R (R Z4575 u36 36) u120 120),Z707,Z707⟩,⟨Z1542,(R (R Z6228 u10 10) u74 74),Z1542,Z1542⟩,⟨(R Z2483 u108 108),(R (R Z7200 u10 10) u74 74),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z7812,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨(R Z878 u85 85),Z4979,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1787 u36 36),Z6550,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,Z7317,Z2656,Z2656⟩,Z3574⟩,⟨⟨(R u22 Z1104 22),Z5293,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u57 Z2067 57),Z6804,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7475,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u22 Z1117 22) u24 24),(R Z5363 u36 36),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨(R u121 Z2102 121),(R Z6812 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2862,Z7481,Z2862,Z2862⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4260,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1392 91),(R Z5857 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,Z7090,Z2345,Z2345⟩,⟨(R u57 Z3110 57),(R Z7620 u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z4588 u36 36),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R Z1551 u86 86),Z6261,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u121 Z2519 121),(R (R Z7207 u10 10) u74 74),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3321,Z7840,Z3321,Z3321⟩⟩,⟨⟨Z898,(R Z5008 u120 120),Z898,Z898⟩,⟨(R Z1813 u103 103),Z6564,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2668 u36 36),(R Z7327 u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,Z5509,Z1194,Z1194⟩,⟨(R Z2168 u74 74),Z6852,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2934 121),Z7518,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4398,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),Z6018,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,Z7128,Z2378,Z2378⟩,⟨(R Z3181 u64 64),Z7719,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z754,Z4644,Z754,Z754⟩,⟨(R u91 Z1592 91),Z6357,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,(R (R Z7239 u10 10) u74 74),Z2573,Z2573⟩,Z3380⟩,⟨⟨Z936,Z5037,Z936,Z936⟩,⟨Z1867,Z6676,Z1867,Z1867⟩,⟨Z2697,Z7384,Z2697,Z2697⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R Z5708 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2227 44),(R (R (R Z7040 u10 10) u74 74) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2951 57),Z7543,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4468,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1496,(R (R (R Z6182 u10 10) u74 74) u85 85),Z1496,Z1496⟩,⟨Z2421,Z7161,Z2421,Z2421⟩,⟨Z3202,Z7756,Z3202,Z3202⟩⟩,⟨⟨Z778,Z4686,Z778,Z778⟩,⟨(R u88 Z1646 88),(R Z6408 u85 85),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2591,(R (R Z7261 u10 10) u74 74),Z2591,Z2591⟩,Z3465⟩,⟨⟨Z1009,Z5115,Z1009,Z1009⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R (R Z6751 u10 10) u74 74) u85 85),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u22 Z2762 22),(R Z7414 u85 85),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3727⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4160,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1375 27),(R Z5774 u36 36),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u37 Z2291 37),Z7068,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7592 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,Z4544,Z671,Z671⟩,⟨Z1516,(R (R Z6210 u10 10) u74 74),Z1516,Z1516⟩,⟨Z2450,(R (R Z7186 u10 10) u74 74),Z2450,Z2450⟩,⟨(R u128 Z3291 128),Z7787,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u72 Z811 72),Z4914,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6509,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2641,(R (R Z7288 u10 10) u74 74),Z2641,Z2641⟩,Z3530⟩,⟨⟨(R u88 Z1034 88),(R Z5174 u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1974 37),Z6784,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2811,Z7448,Z2811,Z2811⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1164,(R Z5376 u36 36),Z1164,Z1164⟩,⟨(R u44 Z2119 44),(R Z6816 u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z7490 u85 85),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R Z4276 u36 36),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u27 Z1397 27),(R (R Z5963 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),(R Z7097 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3132 121),(R Z7625 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z728,Z4600,Z728,Z728⟩,⟨(R u27 Z1559 27),Z6285,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,(R (R Z7212 u10 10) u74 74),Z2541,Z2541⟩,Z3341⟩,⟨⟨Z913,(R Z5014 u36 36),Z913,Z913⟩,⟨Z1845,Z6589,Z1845,Z1845⟩,⟨Z2676,Z7344,Z2676,Z2676⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z5594 u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u44 Z2175 44),Z6861,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2939 121),Z7523,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4420,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R (R Z6102 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z7133,Z2382,Z2382⟩,⟨(R u128 Z3187 128),Z7735,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨Z761,Z4656,Z761,Z761⟩,⟨Z1606,Z6369,Z1606,Z1606⟩,⟨Z2579,(R (R Z7244 u10 10) u74 74),Z2579,Z2579⟩,Z3386⟩,⟨⟨(R u91 Z971 91),(R Z5052 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z6684,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2703 37),Z7395,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3651⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,⟨Z1344,(R Z5734 u120 120),Z1344,Z1344⟩,⟨(R u44 Z2235 44),(R (R Z7045 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2955 57),Z7558,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,Z4484,Z621,Z621⟩,⟨Z1501,(R (R Z6190 u10 10) u74 74),Z1501,Z1501⟩,⟨(R Z2430 u103 103),Z7167,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3211,Z7761,Z3211,Z3211⟩⟩,⟨⟨Z784,Z4700,Z784,Z784⟩,⟨(R u128 (R u88 Z1650 88) 128),(R Z6420 u85 85),(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,⟨Z2597,(R (R Z7267 u10 10) u74 74),Z2597,Z2597⟩,Z3475⟩,⟨⟨Z1018,(R Z5123 u120 120),Z1018,Z1018⟩,⟨(R u101 Z1936 101),(R (R Z6756 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u22 Z2771 22),(R Z7419 u85 85),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z4174 u120 120),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),(R Z5780 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z7073,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7597 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u6 Z685 6),(R Z4560 u36 36),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1527,(R (R Z6219 u10 10) u74 74),Z1527,Z1527⟩,⟨Z2465,(R (R Z7192 u10 10) u74 74),Z2465,Z2465⟩,⟨(R u128 Z3297 128),Z7794,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u72 Z818 72),(R Z4942 u36 36),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1759,Z6534,Z1759,Z1759⟩,⟨Z2646,Z7297,Z2646,Z2646⟩,Z3540⟩,⟨⟨(R u22 Z1046 22),(R Z5179 u120 120),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6791,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2821,Z7458,Z2821,Z2821⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1170 u24 24),(R Z5399 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2131 44),Z6839,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2915 57),(R Z7495 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4292,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),Z5986,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2366,(R Z7102 u85 85),Z2366,Z2366⟩,⟨(R u121 Z3142 121),Z7688,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z737,Z4616,Z737,Z737⟩,⟨(R u27 Z1571 27),(R Z6300 u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2555,(R (R (R Z7218 u10 10) u74 74) u85 85),Z2555,Z2555⟩,Z3355⟩,⟨⟨Z925,(R Z5018 u36 36),Z925,Z925⟩,⟨Z1851,Z6614,Z1851,Z1851⟩,⟨Z2683,Z7357,Z2683,Z2683⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4072,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5608 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z6874,Z2214,Z2214⟩,⟨(R u121 Z2943 121),Z7529,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,Z4436,Z565,Z565⟩,⟨Z1455,(R (R Z6169 u10 10) u74 74),Z1455,Z1455⟩,⟨Z2401,Z7140,Z2401,Z2401⟩,⟨Z3194,Z7739,Z3194,Z3194⟩⟩,⟨⟨Z770,Z4668,Z770,Z770⟩,⟨(R (R Z1631 u24 24) u64 64),Z6385,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2583,(R (R Z7249 u10 10) u74 74),Z2583,Z2583⟩,Z3405⟩,⟨⟨(R u91 Z980 91),Z5070,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),Z6696,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2722,Z7403,Z2722,Z2722⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4126,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R Z1357 u74 74),(R Z5758 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7050 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2975 121),(R Z7579 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4504,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1507,(R (R Z6195 u10 10) u74 74),Z1507,Z1507⟩,⟨(R u44 Z2436 44),(R (R Z7177 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u128 Z3240 128),Z7771,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨Z796,(R Z4716 u120 120),Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6432 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2618,(R (R Z7278 u10 10) u74 74),Z2618,Z2618⟩,Z3510⟩,⟨⟨(R u88 Z1026 88),Z5131,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1960 37),(R (R Z6761 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2800 u120 120),Z7435,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4204,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1383 91),Z5793,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),Z7078,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,(R Z7602 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R Z694 u10 10),(R Z4570 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1536,(R (R Z6223 u10 10) u74 74),Z1536,Z1536⟩,⟨(R u128 Z2475 128),(R (R Z7197 u10 10) u74 74),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨(R u128 Z3306 128),Z7806,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z826,Z4949,Z826,Z826⟩,⟨Z1763,Z6546,Z1763,Z1763⟩,⟨Z2651,Z7304,Z2651,Z2651⟩,Z3569⟩,⟨⟨(R u22 (R u6 Z1101 6) 22),(R Z5187 u120 120),(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6800,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2831,Z7465,Z2831,Z2831⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1182 88),Z5405,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z2164 u108 108),Z6844,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2930 121),(R Z7499 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4308,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1420,Z6006,Z1420,Z1420⟩,⟨Z2371,Z7118,Z2371,Z2371⟩,⟨Z3155,Z7695,Z3155,Z3155⟩⟩,⟨⟨Z744,Z4628,Z744,Z744⟩,⟨(R u91 Z1585 91),Z6318,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2563,(R (R (R Z7223 u10 10) u74 74) u85 85),Z2563,Z2563⟩,Z3373⟩,⟨⟨(R Z932 u86 86),Z5022,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1860,Z6658,Z1860,Z1860⟩,⟨Z2693,Z7371,Z2693,Z2693⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4088,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5634 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),Z6881,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2947 57),Z7536,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4452,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1483,(R (R Z6178 u10 10) u74 74),Z1483,Z1483⟩,⟨Z2409,Z7147,Z2409,Z2409⟩,⟨(R u128 Z3198 128),Z7745,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z774,(R Z4678 u120 120),Z774,Z774⟩,⟨(R u128 (R u88 Z1641 88) 128),Z6395,(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,⟨Z2587,(R (R Z7254 u10 10) u74 74),Z2587,Z2587⟩,Z3446⟩,⟨⟨Z999,Z5083,Z999,Z999⟩,⟨(R u101 Z1899 101),Z6745,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),Z7408,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3692⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4148,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1367 27),(R Z5765 u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2278 37),Z7057,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),(R Z7586 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z666,Z4524,Z666,Z666⟩,⟨Z1512,(R (R Z6201 u10 10) u74 74),Z1512,Z1512⟩,⟨(R u44 Z2442 44),(R (R Z7182 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3251,Z7782,Z3251,Z3251⟩⟩,⟨⟨(R Z802 u8 8),Z4904,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6443 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2627,(R (R Z7283 u10 10) u74 74),Z2627,Z2627⟩,Z3519⟩,⟨⟨Z1030,(R (R Z5153 u36 36) u120 120),Z1030,Z1030⟩,⟨(R u37 Z1970 37),Z6779,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2804 u86 86),Z7442,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3780⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z4228,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u91 Z1388 91),(R Z5843 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2333,Z7085,Z2333,Z2333⟩,⟨(R u128 Z3096 128),(R Z7608 u85 85),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z713,(R (R Z4576 u36 36) u120 120),Z713,Z713⟩,⟨Z1545,Z6237,Z1545,Z1545⟩,⟨(R u57 Z2490 57),(R (R (R Z7202 u10 10) u74 74) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7833,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z883,(R Z4981 u36 36),Z883,Z883⟩,⟨(R Z1788 u36 36),Z6552,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,(R Z7322 u85 85),Z2658,Z2658⟩,Z3575⟩,⟨⟨(R u22 (R u6 Z1105 6) 22),(R Z5294 u120 120),(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R u57 Z2076 57),(R Z6807 u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7476,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,Z5366,Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R Z6813 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2865,Z7483,Z2865,Z2865⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4264,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u91 Z1393 91),(R Z5863 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z7092,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),(R Z7621 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4592,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R Z1552 u86 86),Z6264,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u121 Z2525 121),(R (R Z7209 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3326,Z7843,Z3326,Z3326⟩⟩,⟨⟨(R u22 Z901 22),Z5010,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1814 u103 103),Z6569,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2670 u36 36),(R Z7328 u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1200 u85 85),Z5587,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6853,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2935 121),Z7519,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4404,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z6022,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,Z7129,Z2379,Z2379⟩,⟨(R Z3182 u64 64),Z7721,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z757,Z4648,Z757,Z757⟩,⟨(R u91 Z1596 91),Z6360,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R (R Z7240 u10 10) u74 74),Z2574,Z2574⟩,Z3382⟩,⟨⟨(R u27 Z941 27),(R Z5038 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1868 u108 108),Z6677,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2698 u120 120),Z7385,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1328 u10 10),(R Z5710 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 Z2229 44),(R (R Z7042 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2952 57),Z7552,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4472,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1498 u85 85),(R (R (R Z6183 u10 10) u74 74) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2424,Z7163,Z2424,Z2424⟩,⟨Z3203,Z7757,Z3203,Z3203⟩⟩,⟨⟨Z780,Z4688,Z780,Z780⟩,⟨(R u128 (R u88 Z1647 88) 128),(R Z6410 u85 85),(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,⟨Z2592,(R (R Z7262 u10 10) u74 74),Z2592,Z2592⟩,Z3470⟩,⟨⟨(R Z1011 u24 24),Z5116,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1932 101),(R (R Z6753 u10 10) u74 74),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2764,(R Z7415 u85 85),Z2764,Z2764⟩,Z3743⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4163,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1376 27),(R (R Z5775 u36 36) u120 120),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u101 Z2304 101),(R Z7069 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7593 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u6 Z673 6),Z4548,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u22 Z1517 22),(R (R Z6212 u10 10) u74 74),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u44 Z2453 44),(R (R Z7188 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u128 Z3293 128),Z7788,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u72 Z812 72),Z4930,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1752,Z6510,Z1752,Z1752⟩,⟨Z2642,(R (R Z7290 u10 10) u74 74),Z2642,Z2642⟩,Z3536⟩,⟨⟨Z1039,Z5175,Z1039,Z1039⟩,⟨Z2011,Z6788,Z2011,Z2011⟩,⟨Z2813,Z7449,Z2813,Z2813⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,(R Z5377 u36 36),Z1167,Z1167⟩,⟨Z2122,Z6833,Z2122,Z2122⟩,⟨(R (R Z2883 u24 24) u64 64),(R Z7491 u85 85),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z4280,(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,⟨(R u27 Z1398 27),(R (R Z5964 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),(R Z7098 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3136 121),(R Z7627 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z729,Z4604,Z729,Z729⟩,⟨(R u27 Z1560 27),Z6293,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2544,(R (R Z7213 u10 10) u74 74),Z2544,Z2544⟩,Z3351⟩,⟨⟨Z918,(R Z5015 u36 36),Z918,Z918⟩,⟨Z1847,Z6591,Z1847,Z1847⟩,⟨Z2677,Z7347,Z2677,Z2677⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5595,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u44 Z2179 44),Z6869,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2940 121),Z7525,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4424,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R (R Z6104 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,Z7134,Z2388,Z2388⟩,⟨(R u128 Z3188 128),Z7736,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z764,(R Z4659 u120 120),Z764,Z764⟩,⟨(R (R Z1628 u24 24) u64 64),Z6370,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2580,(R (R Z7245 u10 10) u74 74),Z2580,Z2580⟩,Z3388⟩,⟨⟨(R u91 Z973 91),(R Z5063 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),Z6689,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2714 37),(R Z7398 u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,⟨Z1351,(R Z5748 u120 120),Z1351,Z1351⟩,⟨(R u44 Z2236 44),(R (R Z7047 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2956 57),Z7559,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z622,Z4488,Z622,Z622⟩,⟨(R u22 Z1502 22),(R (R Z6192 u10 10) u74 74),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2432 u103 103),Z7170,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3233 u64 64),Z7763,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z787,Z4704,Z787,Z787⟩,⟨(R u128 Z1651 128),(R Z6425 u85 85),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2600,(R (R Z7268 u10 10) u74 74),Z2600,Z2600⟩,Z3495⟩,⟨⟨Z1019,Z5125,Z1019,Z1019⟩,⟨(R u101 Z1937 101),(R (R Z6758 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2774 u38 38),(R Z7420 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4178,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z7074,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7599 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u6 Z686 6),(R Z4564 u36 36),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1529,(R (R Z6220 u10 10) u74 74),Z1529,Z1529⟩,⟨(R u128 Z2469 128),(R (R Z7193 u10 10) u74 74),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3300 128),Z7803,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u72 Z820 72),Z4945,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1760,Z6536,Z1760,Z1760⟩,⟨Z2647,Z7299,Z2647,Z2647⟩,Z3542⟩,⟨⟨(R u22 Z1051 22),Z5180,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6793 u85 85),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2824,Z7462,Z2824,Z2824⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1173 u24 24),Z5401,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2142 u10 10),Z6840,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u57 Z2916 57),(R Z7496 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4296,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),Z5994,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2367,(R Z7103 u85 85),Z2367,Z2367⟩,⟨(R u121 Z3144 121),Z7691,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z739,Z4620,Z739,Z739⟩,⟨(R u27 Z1572 27),Z6305,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2557,(R (R (R Z7219 u10 10) u74 74) u85 85),Z2557,Z2557⟩,Z3357⟩,⟨⟨Z929,(R Z5019 u36 36),Z929,Z929⟩,⟨Z1854,Z6616,Z1854,Z1854⟩,⟨Z2687,Z7362,Z2687,Z2687⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4080,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5610 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),Z6875,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2944 121),Z7531,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4440,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1468,(R (R Z6170 u10 10) u74 74),Z1468,Z1468⟩,⟨Z2403,Z7141,Z2403,Z2403⟩,⟨(R u128 Z3195 128),Z7742,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z771,Z4672,Z771,Z771⟩,⟨(R (R Z1632 u24 24) u64 64),Z6389,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2584,(R (R Z7251 u10 10) u74 74),Z2584,Z2584⟩,Z3437⟩,⟨⟨Z985,Z5075,Z985,Z985⟩,⟨(R u101 Z1892 101),(R (R Z6731 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z7405,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4140,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R Z1358 u74 74),(R Z5760 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7051 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2976 121),(R Z7582 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z645,Z4508,Z645,Z645⟩,⟨(R u22 Z1508 22),(R (R Z6196 u10 10) u74 74),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2437,(R (R Z7178 u10 10) u74 74),Z2437,Z2437⟩,⟨(R u128 Z3245 128),Z7772,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4720 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6433 u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2621,(R (R Z7279 u10 10) u74 74),Z2621,Z2621⟩,Z3512⟩,⟨⟨(R u88 Z1027 88),Z5136,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1961 37),(R (R Z6762 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7438,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4206,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1384 91),Z5797,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z7079,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3072 44),(R Z7603 u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z700,(R Z4572 u36 36),Z700,Z700⟩,⟨Z1538,(R (R Z6224 u10 10) u74 74),Z1538,Z1538⟩,⟨(R u128 Z2477 128),(R (R Z7198 u10 10) u74 74),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨(R u128 Z3309 128),Z7809,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4969 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,Z6547,Z1765,Z1765⟩,⟨Z2652,(R Z7307 u85 85),Z2652,Z2652⟩,Z3570⟩,⟨⟨(R u22 Z1102 22),Z5201,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u72 Z2055 72),Z6801,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2845,Z7466,Z2845,Z2845⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1183 88),(R Z5408 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6845,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2931 121),Z7512,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4312,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),Z6008,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z7119,Z2374,Z2374⟩,⟨Z3158,Z7699,Z3158,Z3158⟩⟩,⟨⟨Z747,Z4632,Z747,Z747⟩,⟨(R u91 Z1586 91),Z6328,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2568,(R (R (R Z7224 u10 10) u74 74) u85 85),Z2568,Z2568⟩,Z3375⟩,⟨⟨Z933,Z5026,Z933,Z933⟩,⟨Z1863,Z6661,Z1863,Z1863⟩,⟨(R Z2694 u120 120),Z7372,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5661,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,(R (R Z7037 u10 10) u74 74),Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7540,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4456 u120 120),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1489,(R (R Z6179 u10 10) u74 74),Z1489,Z1489⟩,⟨Z2414,Z7149,Z2414,Z2414⟩,⟨(R u128 Z3199 128),Z7746,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z775,(R Z4680 u120 120),Z775,Z775⟩,⟨(R u128 Z1642 128),(R Z6405 u85 85),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2588,(R (R Z7255 u10 10) u74 74),Z2588,Z2588⟩,Z3452⟩,⟨⟨Z1003,(R Z5084 u120 120),Z1003,Z1003⟩,⟨(R u101 Z1901 101),(R (R Z6748 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z7409,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3694⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4150 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1368 27),(R Z5769 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),Z7058,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R Z7588 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z668,Z4528,Z668,Z668⟩,⟨Z1513,(R (R Z6202 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2444,(R (R Z7183 u10 10) u74 74),Z2444,Z2444⟩,⟨Z3252,Z7783,Z3252,Z3252⟩⟩,⟨⟨(R Z803 u8 8),Z4910,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1712,Z6493,Z1712,Z1712⟩,⟨Z2630,(R (R Z7284 u10 10) u74 74),Z2630,Z2630⟩,Z3521⟩,⟨⟨Z1031,(R Z5154 u36 36),Z1031,Z1031⟩,⟨(R u37 Z1971 37),(R Z6780 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7444,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u72 Z386 72),Z4230,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1389 91),Z5845,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2336,Z7086,Z2336,Z2336⟩,⟨(R Z3102 u108 108),(R Z7609 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z4578 u36 36),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R Z1547 u86 86),(R Z6241 u85 85),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u57 Z2493 57),(R (R Z7204 u10 10) u74 74),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u128 (R Z3315 u120 120) 128),Z7834,(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨(R u22 Z888 22),(R Z4987 u120 120),(R u22 Z888 22),(R u22 Z888 22)⟩,⟨Z1791,Z6554,Z1791,Z1791⟩,⟨Z2660,(R Z7323 u85 85),Z2660,Z2660⟩,Z3577⟩,⟨⟨(R u22 (R u6 Z1112 6) 22),Z5340,(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u121 Z2093 121),(R Z6808 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7477,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1160,(R Z5373 u36 36),Z1160,Z1160⟩,⟨Z2112,(R Z6814 u85 85),Z2112,Z2112⟩,⟨Z2871,Z7484,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z397 72),Z4268,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1394,(R (R Z5961 u10 10) u74 74),Z1394,Z1394⟩,⟨(R Z2351 u38 38),Z7093,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3117 57),(R Z7623 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R u27 Z1554 27),Z6269,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),(R (R Z7210 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3337,Z7846,Z3337,Z3337⟩⟩,⟨⟨(R Z907 u2 2),(R Z5012 u36 36),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1815,Z6570,Z1815,Z1815⟩,⟨(R Z2673 u36 36),(R Z7329 u85 85),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1232 88),Z5591,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2170,Z6857,Z2170,Z2170⟩,⟨(R u121 Z2937 121),Z7520,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4408 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z6024,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2380,Z7131,Z2380,Z2380⟩,⟨(R Z3184 u64 64),Z7727,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z759,Z4650,Z759,Z759⟩,⟨(R u91 Z1597 91),Z6362,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2577,(R (R Z7242 u10 10) u74 74),Z2577,Z2577⟩,Z3384⟩,⟨⟨(R u27 Z945 27),Z5039,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1869 u108 108),Z6680,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2699 u120 120),Z7389,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R (R Z5713 u36 36) u120 120),Z1329,Z1329⟩,⟨(R u44 Z2230 44),(R (R Z7043 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2953 57),Z7554,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4476 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1499 u85 85),(R (R (R Z6184 u10 10) u74 74) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,Z7164,Z2427,Z2427⟩,⟨Z3204,Z7759,Z3204,Z3204⟩⟩,⟨⟨Z781,Z4690,Z781,Z781⟩,⟨(R u128 Z1648 128),(R Z6412 u85 85),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2593,(R (R Z7263 u10 10) u74 74),Z2593,Z2593⟩,Z3471⟩,⟨⟨(R Z1014 u24 24),Z5120,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1933 101),(R (R Z6754 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u22 Z2766 22),(R Z7417 u85 85),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3745⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z4164,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),(R Z5776 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z7071,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7594 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4552,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u22 Z1518 22),(R (R Z6214 u10 10) u74 74),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2463,(R (R (R Z7189 u10 10) u74 74) u85 85),Z2463,Z2463⟩,⟨(R u128 Z3294 128),Z7789,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u72 Z814 72),(R Z4933 u120 120),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1754,Z6517,Z1754,Z1754⟩,⟨Z2644,Z7293,Z2644,Z2644⟩,Z3538⟩,⟨⟨(R u22 Z1043 22),Z5176,(R u22 Z1043 22),(R u22 Z1043 22)⟩,⟨Z2019,Z6789,Z2019,Z2019⟩,⟨Z2815,Z7450,Z2815,Z2815⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1168,(R (R Z5378 u36 36) u120 120),Z1168,Z1168⟩,⟨(R u44 Z2128 44),Z6835,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R (R Z2884 u24 24) u64 64),(R Z7492 u85 85),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨(R Z429 u10 10),Z4284,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1399 27),(R Z5978 u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2356,(R Z7099 u85 85),Z2356,Z2356⟩,⟨(R u121 Z3137 121),(R Z7628 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z732,(R Z4608 u120 120),Z732,Z732⟩,⟨(R u27 Z1564 27),Z6296,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2553,(R (R (R Z7216 u10 10) u74 74) u85 85),Z2553,Z2553⟩,Z3352⟩,⟨⟨Z923,(R Z5016 u36 36),Z923,Z923⟩,⟨Z1848,Z6595,Z1848,Z1848⟩,⟨Z2681,Z7353,Z2681,Z2681⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z4056,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),Z5596,(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨Z2207,Z6870,Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z7526,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4428,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1446,Z6148,Z1446,Z1446⟩,⟨Z2389,Z7135,Z2389,Z2389⟩,⟨Z3192,Z7737,Z3192,Z3192⟩⟩,⟨⟨Z765,(R Z4660 u120 120),Z765,Z765⟩,⟨(R Z1629 u64 64),Z6377,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2581,(R (R Z7246 u10 10) u74 74),Z2581,Z2581⟩,Z3390⟩,⟨⟨(R u91 Z977 91),Z5064,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6691,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2716 37),Z7400,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z4122,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1355,(R Z5754 u36 36),Z1355,Z1355⟩,⟨(R u44 Z2239 44),(R (R Z7048 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2973 121),Z7564,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4490,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1504,(R (R Z6193 u10 10) u74 74),Z1504,Z1504⟩,⟨(R Z2434 u103 103),(R (R Z7173 u10 10) u74 74),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3234 u64 64),Z7766,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z789,Z4708,Z789,Z789⟩,⟨(R u128 (R u88 Z1652 88) 128),(R Z6429 u85 85),(R u128 (R u88 Z1652 88) 128),(R u128 (R u88 Z1652 88) 128)⟩,⟨Z2604,(R (R Z7269 u10 10) u74 74),Z2604,Z2604⟩,Z3508⟩,⟨⟨(R u88 Z1021 88),Z5127,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1939 101),(R (R Z6759 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2784,(R Z7421 u85 85),Z2784,Z2784⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4180,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z5784 u36 36) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z7076,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7600 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z687,(R Z4566 u36 36),Z687,Z687⟩,⟨Z1530,(R (R Z6221 u10 10) u74 74),Z1530,Z1530⟩,⟨Z2470,(R (R Z7194 u10 10) u74 74),Z2470,Z2470⟩,⟨(R u128 Z3302 128),Z7804,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u72 Z821 72),Z4946,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1761,Z6538,Z1761,Z1761⟩,⟨Z2648,Z7301,Z2648,Z2648⟩,Z3564⟩,⟨⟨(R Z1068 u5 5),(R Z5183 u120 120),(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6795,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2827,Z7463,Z2827,Z2827⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1180 88),Z5403,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2148,Z6842,Z2148,Z2148⟩,⟨(R u57 Z2923 57),(R Z7497 u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4300 u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1403 27),Z5997,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2368,(R Z7104 u85 85),Z2368,Z2368⟩,⟨(R u121 Z3149 121),Z7693,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z740,Z4624,Z740,Z740⟩,⟨(R u91 Z1580 91),Z6309,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R (R (R Z7221 u10 10) u74 74) u85 85),Z2560,Z2560⟩,Z3359⟩,⟨⟨(R Z930 u86 86),(R Z5020 u36 36),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1856,Z6618,Z1856,Z1856⟩,⟨Z2688,Z7366,Z2688,Z2688⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4083 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5612 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2219 u108 108),Z6876,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2945 121),Z7533,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4446,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1469,(R (R Z6173 u10 10) u74 74),Z1469,Z1469⟩,⟨Z2404,Z7142,Z2404,Z2404⟩,⟨(R u128 Z3196 128),Z7743,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z772,Z4674,Z772,Z772⟩,⟨(R u88 Z1634 88),Z6391,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2585,(R (R Z7252 u10 10) u74 74),Z2585,Z2585⟩,Z3441⟩,⟨⟨Z989,(R Z5078 u36 36),Z989,Z989⟩,⟨(R u101 Z1893 101),Z6734,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),Z7406,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3690⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4144,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1362 27),(R Z5761 u36 36),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7054,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2977 121),(R Z7584 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z647,(R Z4516 u36 36),Z647,Z647⟩,⟨(R u22 Z1509 22),(R (R Z6198 u10 10) u74 74),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2439,(R (R Z7179 u10 10) u74 74),Z2439,Z2439⟩,⟨(R u128 Z3246 128),Z7773,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4724,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6435 u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2623,(R (R Z7280 u10 10) u74 74),Z2623,Z2623⟩,Z3515⟩,⟨⟨(R u88 Z1028 88),(R Z5138 u36 36),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1962 37),Z6770,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2802 u86 86) u120 120),Z7440,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4212,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1385 91),Z5799,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,(R Z7082 u85 85),Z2325,Z2325⟩,⟨(R Z3074 u64 64),(R Z7606 u85 85),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z701,(R (R Z4574 u36 36) u120 120),Z701,Z701⟩,⟨Z1539,(R (R Z6225 u10 10) u74 74),Z1539,Z1539⟩,⟨(R u128 Z2481 128),(R (R Z7199 u10 10) u74 74),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨(R u128 (R Z3311 u120 120) 128),Z7810,(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨(R u65 Z866 65),Z4974,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1786 u36 36),Z6548,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2654,Z7312,Z2654,Z2654⟩,Z3572⟩,⟨⟨(R u22 (R u6 Z1103 6) 22),Z5261,(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R (R Z2058 u103 103) u120 120),Z6803,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨Z2850,Z7474,Z2850,Z2850⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1184 88),Z5409,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6850,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2932 121),Z7513,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4372,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),Z6010,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2376,Z7122,Z2376,Z2376⟩,⟨(R Z3179 u64 64),Z7701,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z751,(R Z4636 u120 120),Z751,Z751⟩,⟨(R u91 Z1590 91),Z6333,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2570,(R (R (R Z7225 u10 10) u74 74) u85 85),Z2570,Z2570⟩,Z3376⟩,⟨⟨(R Z934 u86 86),Z5029,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1865 u108 108),Z6662,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2695 u120 120),Z7375,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5667 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2224 44),(R (R Z7038 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2949 57),Z7541,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4460,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1494 u85 85),(R (R Z6180 u10 10) u74 74),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2415,Z7159,Z2415,Z2415⟩,⟨(R u128 Z3200 128),Z7754,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z776,Z4682,Z776,Z776⟩,⟨(R u88 Z1643 88),(R Z6406 u85 85),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2589,(R (R Z7257 u10 10) u74 74),Z2589,Z2589⟩,Z3460⟩,⟨⟨Z1004,Z5085,Z1004,Z1004⟩,⟨(R u101 Z1902 101),(R (R Z6749 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2748 u85 85),(R Z7412 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3696⟩⟩,⟨⟨⟨Z187,(R Z4152 u36 36),Z187,Z187⟩,⟨(R u27 Z1371 27),(R (R Z5770 u36 36) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2287 37),Z7059,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2981 121),(R Z7589 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z669,Z4530,Z669,Z669⟩,⟨(R u22 Z1514 22),(R (R Z6204 u10 10) u74 74),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u44 Z2446 44),(R (R Z7184 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3257,Z7784,Z3257,Z3257⟩⟩,⟨⟨(R u72 Z805 72),(R Z4911 u36 36),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6494,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2632,(R (R Z7285 u10 10) u74 74),Z2632,Z2632⟩,Z3524⟩,⟨⟨(R u88 Z1032 88),Z5158,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1972 37),Z6782,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,Z7445,Z2806,Z2806⟩,Z3786⟩⟩,⟨⟨⟨(R u88 (R u72 Z387 72) 88),Z4250,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u91 Z1390 91),(R Z5853 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,Z7087,Z2341,Z2341⟩,⟨Z3105,(R Z7618 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z4580 u36 36),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R Z1548 u86 86),Z6249,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u57 Z2499 57),(R (R Z7205 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u128 (R Z3316 u120 120) 128),Z7835,(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨(R u22 Z894 22),Z4988,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1799,Z6556,Z1799,Z1799⟩,⟨Z2662,(R Z7324 u85 85),Z2662,Z2662⟩,Z3579⟩,⟨⟨(R u22 (R u6 Z1114 6) 22),(R Z5342 u36 36),(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u121 Z2096 121),(R Z6809 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7479,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30782 ok30782)
