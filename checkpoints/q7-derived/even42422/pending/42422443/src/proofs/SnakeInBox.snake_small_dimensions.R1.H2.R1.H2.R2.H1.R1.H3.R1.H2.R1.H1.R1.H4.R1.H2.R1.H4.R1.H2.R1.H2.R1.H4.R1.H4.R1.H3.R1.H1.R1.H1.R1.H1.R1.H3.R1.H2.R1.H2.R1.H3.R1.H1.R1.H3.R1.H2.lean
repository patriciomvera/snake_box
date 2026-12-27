import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s29677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568469331996) (lf 57349) (lf 57349)) (node (lf 7315234829) (lf 9150593972437638709312) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 114358605185036) (lf 14430134419) (lf 14430134419)) (lf 16712114405)) (node (node (lf 10470137988) (lf 136352327729216) (lf 10470137988) (lf 10470137988)) (node (lf 483379) (lf 9396215820) (lf 483379) (lf 483379)) (node (lf 1008927827197329564) (lf 8117360116132747804708) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 115457138711704186634616894)) (node (node (lf 4093878299) (lf 9297933718055750565916) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311931) (lf 14765416540) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789605) (lf 120958896275516) (lf 15369789605) (lf 15369789605)) (lf 3293453)) (node (node (lf 88255274414894044026257412) (lf 6862999537914772619308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 108860778528776) (lf 17248559293) (lf 17248559293)) (lf 132507192090799) (lf 3178845))) (node (node (node (lf 1089541) (lf 125354929586206) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 9372026969911710318676) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553853078) (lf 6493992588950267789338) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023655)) (node (node (lf 5704458259) (lf 138552827412566) (lf 5704458259) (lf 5704458259)) (node (lf 1098979476296319140) (lf 1112511164086730778) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195679) (lf 8191291207615796346916) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841345)) (node (node (lf 14832345229) (lf 9150593952646429409308) (lf 14832345229) (lf 14832345229)) (node (lf 95507501207548606221221916) (lf 17181892736) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870067985174806694) (lf 9445723866517553774662) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 963880282963492908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125358554284164) (lf 8707863076682223829000) (lf 125358554284164) (lf 125358554284164)) (lf 70926084202577) (lf 3539303))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (node (lf 12819243183) (lf 806221308240166920) (lf 12819243183) (lf 12819243183)) (node (lf 6376087579) (lf 8117414153830718210074) (lf 6376087579) (lf 6376087579)) (lf 17114816731)) (node (node (lf 10671546503) (lf 7822122132363240767512) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 12013928496) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 8781713118765142343716) (lf 8657838175) (lf 8657838175)) (lf 70926084087873)) (node (node (lf 14966579355) (lf 9150539910550412492830) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808194401697964) (lf 7305604282303086018568) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68726792429613) (lf 8707863116264642429008) (lf 68726792429613) (lf 68726792429613)) (lf 3408183)) (node (node (lf 22542605918217) (lf 9298167914032467279916) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 8707556834106585333772) (lf 114912455614601) (lf 114912455614601)) (lf 141303419117745) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 123157382692916) (lf 92919001325701) (lf 92919001325701)) (node (lf 11216124835161333678124) (lf 1153057303420731400) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12839492374438441861204) (lf 8191345245313766752282) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719069)) (node (node (lf 10404369013426366930962) (lf 7896161310237346398232) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9150449853405299277976) (lf 1062958375723958342) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1153045214564942032) (lf 8707854091473201627184) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162371)) (node (node (lf 123158188507292) (lf 1117002670025932840) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819226783) (lf 8781388844198808289288) (lf 12819226783) (lf 12819226783)) (node (lf 1135039063399415980) (lf 8781713149551467921500) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342663)) (node (node (lf 828759099802157192) (lf 9298023803242437673012) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7449862223) (lf 96766418878476) (lf 7449862223) (lf 7449862223)) (lf 2023635) (lf 11274838056)))) (node (node (node (node (lf 286727) (lf 13423050780) (lf 286727) (lf 286727)) (node (lf 33538393350157) (lf 9298239982621621616704) (lf 33538393350157) (lf 33538393350157)) (node (lf 7852499029) (lf 8191345237617185357836) (lf 7852499029) (lf 7852499029)) (lf 16980549845)) (node (node (lf 11678236806) (lf 15034024032) (lf 11678236806) (lf 11678236806)) (node (lf 1532083) (lf 1153057303689166860) (lf 1532083) (lf 1532083)) (node (lf 1135030266232471708) (lf 7305757420083579682852) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304358887647)) (node (node (lf 51131384569883) (lf 9150395794262824747036) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 1112519964609069148) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547813) (lf 130854501072956) (lf 16443547813) (lf 16443547813)) (lf 3227925)) (node (node (lf 125905692565667) (lf 9150395803058917769260) (lf 125905692565667) (lf 125905692565667)) (node (lf 17248559281) (lf 8117504215927661133832) (lf 17248559281) (lf 17248559281)) (lf 131407411994799) (lf 3293533))) (node (node (node (lf 106501) (lf 139648580960286) (lf 106501) (lf 106501)) (node (lf 130304812884109) (lf 9150666042126304673878) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967255) (lf 8117306067439661121562) (lf 8120967255) (lf 8120967255)) (lf 140754200477940)) (node (node (lf 10182981046451145162756) (lf 131956428636256) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564857) (lf 806241101328810020) (lf 1564857) (lf 1564857)) (node (lf 122610245099679) (lf 9445669804630327558180) (lf 122610245099679) (lf 122610245099679)) (lf 70927023743073)) (node (node (lf 1302559) (lf 9298239962830412316700) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 6936606350433440595976) (lf 106115557187765) (lf 106115557187765)) (node (lf 8255283307) (lf 9445732873716808532038) (lf 8255283307) (lf 8255283307)) (lf 3195179)) (node (node (lf 6912548903) (lf 7896161321232462676012) (lf 6912548903) (lf 6912548903)) (node (lf 12027664488512300269574) (lf 130851011411976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 70926084186161) (lf 3260781))) (node (node (node (lf 1368199) (lf 105564659515436) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 846775145363636232) (lf 16040583343) (lf 16040583343)) (node (lf 14832853147) (lf 8117459189826991996954) (lf 14832853147) (lf 14832853147)) (lf 2072701)) (node (node (lf 1677910025) (lf 7822176175558769311768) (lf 1677910025) (lf 1677910025)) (node (lf 8120705081) (lf 1112497972228702268) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 8117459201921619902512) (lf 70925010313297) (lf 70925010313297)) (lf 141304358904001)) (node (node (lf 12953313437) (lf 8855211866882985787432) (lf 12953313437) (lf 12953313437)) (node (lf 4362592315) (lf 84671522357256) (lf 4362592315) (lf 4362592315)) (node (lf 13429788191944845590572) (lf 130855843250256) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522875)) (node (node (lf 97318121824421) (lf 9150666019036560490540) (lf 97318121824421) (lf 97318121824421)) (node (lf 876623) (lf 6936714439023520940044) (lf 876623) (lf 876623)) (lf 9445818464107209818288) (lf 3473785))) (node (node (node (lf 900803497552822404) (lf 116560715481146) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132503030849709) (lf 806241099718197260) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839492374438441811996) (lf 9445723842328297963546) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104664527069)) (node (node (lf 120407194837147) (lf 8855401009271242670104) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 1153057307581481030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369789603) (lf 8707863098672456384560) (lf 15369789603) (lf 15369789603)) (lf 3293443)) (node (node (lf 303139) (lf 8265096200508301541416) (lf 303139) (lf 303139)) (node (lf 35738356260913) (lf 8117360100739585015816) (lf 35738356260913) (lf 35738356260913)) (node (lf 62129856929895) (lf 140752387571806) (lf 62129856929895) (lf 62129856929895)) (lf 3260747)) (node (node (lf 1342130966965354530) (lf 9150666023434607001652) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 184725470322766) (lf 8117414146134136815628) (lf 184725470322766) (lf 184725470322766)) (lf 2056371) (lf 16107044931)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59927477723173) (lf 1080980472224153684) (lf 59927477723173) (lf 59927477723173)) (node (lf 134155184283858) (lf 9445723834631716569100) (lf 134155184283858) (lf 134155184283858)) (lf 16443416757)) (node (node (lf 11678236806) (lf 17047289982) (lf 11678236806) (lf 11678236806)) (node (lf 4094074917) (lf 846775146571595802) (lf 4094074917) (lf 4094074917)) (node (lf 69825498701855) (lf 8781496945983028166692) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106302)) (node (node (lf 51131384569869) (lf 9297996768450533867548) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 1153057309192093790) (lf 35738221977629) (lf 35738221977629)) (node (lf 13208400238163494748198) (lf 114362497499206) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162395)) (node (node (lf 125905692598437) (lf 8855274919476792344620) (lf 125905692598437) (lf 125905692598437)) (node (lf 811075) (lf 8781587002582412951560) (lf 811075) (lf 811075)) (lf 1080995317913796782) (lf 3277151))) (node (node (node (lf 11074084997) (lf 102265856147496) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877965025420) (lf 9298240000213807661152) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510256153) (lf 7305703371390492999706) (lf 6510256153) (lf 6510256153)) (lf 140754200477880)) (node (node (lf 10182981059645553180676) (lf 136354743648356) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564851) (lf 936847139790258212) (lf 1564851) (lf 1564851)) (node (lf 1144037465621479582) (lf 8781641061171104284708) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889590881)) (node (node (lf 12819095707) (lf 9372080982320913285148) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138589) (lf 8190984947447971807240) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906726115) (lf 8781713137456840015942) (lf 15906726115) (lf 15906726115)) (lf 3326251)) (node (node (lf 15503532199) (lf 8265105209906579554348) (lf 15503532199) (lf 15503532199)) (node (lf 118210990497927) (lf 9445804897225986129928) (lf 118210990497927) (lf 118210990497927)) (lf 132507192107217) (lf 3260783))) (node (node (node (lf 1122313) (lf 123156845821996) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 1112503466297262088) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569883) (lf 8781541976481743814682) (lf 14698569883) (lf 14698569883)) (lf 70926889361469)) (node (node (lf 12416393353) (lf 900814493674995736) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 936857582130823238) (lf 12416622745) (lf 12416622745)) (node (lf 15101321437) (lf 8781541988576371720240) (lf 15101321437) (lf 15101321437)) (lf 141304224686273)) (node (node (lf 15101075615) (lf 9371729708147047514152) (lf 15101075615) (lf 15101075615)) (node (lf 8523341855) (lf 6493992579054663139336) (lf 8523341855) (lf 8523341855)) (node (lf 130307900350637) (lf 9445804936808404729936) (lf 130307900350637) (lf 130307900350637)) (lf 3309885)) (node (node (lf 97318121808009) (lf 9372062976718496792620) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246157188972610) (lf 8191093036038052151308) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 111830139851395718072385586) (lf 3391869))) (node (node (node (lf 900812294652502148) (lf 131953878499386) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607917) (lf 1112497969007476748) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103053766869) (lf 9445732849527552720922) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345131196)) (node (node (lf 120409073901723) (lf 9150666008041444212760) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004373065261234) (lf 13960110160) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1053968771944571042) (lf 8781713125362212110384) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3178761)) (node (node (lf 15235063971) (lf 8855401018067335692328) (lf 15235063971) (lf 15235063971)) (node (lf 12953575613) (lf 8781442887394336833544) (lf 12953575613) (lf 12953575613)) (node (lf 69826438324327) (lf 140753327095916) (lf 69826438324327) (lf 69826438324327)) (lf 3211601)) (node (node (lf 4094042157) (lf 9298023806540972556346) (lf 4094042157) (lf 4094042157)) (node (lf 132506252353737) (lf 8117459182130410602508) (lf 132506252353737) (lf 132506252353737)) (lf 9224480056518695862450) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 8265105231896812109908) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 9445732841830971326476) (lf 122609976631495) (lf 122609976631495)) (lf 974951)) (node (node (lf 679955) (lf 138552693194836) (lf 679955) (lf 679955)) (node (lf 134702859460773) (lf 936833392875012122) (lf 134702859460773) (lf 134702859460773)) (node (lf 105784551419033653416149022) (lf 108862657576996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2105473)) (node (node (lf 103914386186381) (lf 9371810766343270563868) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 16577839214) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720846534) (lf 8191345269503022563398) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293467)) (node (node (lf 125906229502117) (lf 9150449846254446313516) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674885) (lf 8707854069482969071624) (lf 15369674885) (lf 15369674885)) (lf 1974385) (lf 3424613))) (node (node (node (lf 1351813) (lf 117659019165736) (lf 1351813) (lf 1351813)) (node (lf 7449485359) (lf 9372081019704308629600) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248956256280) (lf 96767358402586) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980599019)) (node (node (lf 10268893319) (lf 139654083887216) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 16577232932) (lf 1564823) (lf 1564823)) (node (lf 6510338141) (lf 8781650068370359042084) (lf 6510338141) (lf 6510338141)) (lf 70926889394241)) (node (node (lf 1826975) (lf 7895981169550786134046) (lf 1826975) (lf 1826975)) (node (lf 103915996946589) (lf 9445363544462503018504) (lf 103915996946589) (lf 103915996946589)) (node (lf 1126030764565946594) (lf 8707854109065387671632) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211569)) (node (node (lf 15503581351) (lf 9371909854331165917228) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789254) (lf 7674539165976971395084) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 132507191877809) (lf 3482023))) (node (node (node (lf 1188972292462395396) (lf 138550008840236) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62126769446953) (lf 16577003528) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725987057749) (lf 114359544709146) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658288700)) (node (node (lf 50031738707987) (lf 8855211858086892765208) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 999907980940656710) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474257) (lf 8707800048277673082928) (lf 141302345474257) (lf 141302345474257)) (lf 9482770506747171569856)) (node (node (lf 15101075609) (lf 9298023796645367906344) (lf 15101075609) (lf 15101075609)) (node (lf 17114341567) (lf 8117306057544056471560) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091565) (lf 9445732885811436437596) (lf 139104396091565) (lf 139104396091565)) (lf 3162439)) (node (node (lf 828759099802173604) (lf 8855274923874838855732) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6376005711) (lf 7305703363693911605260) (lf 6376005711) (lf 6376005711)) (lf 2007251) (lf 3383707))) (node (node (node (lf 147337511141389) (lf 116561118134336) (lf 147337511141389) (lf 147337511141389)) (node (lf 1080969475564880044) (lf 999897532962947084) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709890928797) (lf 8781713113267584204826) (lf 123709890928797) (lf 123709890928797)) (lf 9445872510601273245884)) (node (node (lf 981886983818403986) (lf 6641602571436743295004) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548349) (lf 1062963869255565392) (lf 1548349) (lf 1548349)) (node (lf 13134604257418382426148) (lf 8707755018878469062716) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178765)) (node (node (lf 55528357437477) (lf 9371954888128416448552) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559225) (lf 8781496930589865377800) (lf 12953559225) (lf 12953559225)) (lf 110621361578709332567638062) (lf 3342673)) (node (node (lf 3020201997) (lf 1135017070146060352) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 8781541968785162420236) (lf 14430150867) (lf 14430150867)) (lf 8389566565) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 9298167925027583557696) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 8707800028486463782924) (lf 14698569875) (lf 14698569875)) (lf 16712114389)) (node (node (lf 11543879812) (lf 138551351017536) (lf 11543879812) (lf 11543879812)) (node (lf 417827) (lf 16577036300) (lf 417827) (lf 417827)) (node (lf 9298167940976811344028) (lf 8191147092427720228900) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711701987074490430)) (node (node (lf 6241361947) (lf 6862999529118679597084) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504365) (lf 16577691740) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 8781641074365243818044) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 95119098552483) (lf 7084360466799689891884) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953526449) (lf 8707754990291166740488) (lf 12953526449) (lf 12953526449)) (lf 140203907735783) (lf 3195229))) (node (node (node (lf 872488965) (lf 131951999451166) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 9150593984532266614870) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510272597) (lf 6936714446720102334490) (lf 6510272597) (lf 6510272597)) (lf 2023639)) (node (node (lf 3557007385) (lf 139652339056726) (lf 3557007385) (lf 3557007385)) (node (lf 1098981675319574692) (lf 12013748250) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025162911) (lf 114360215797796) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808625)) (node (node (lf 14832607389) (lf 9371954881531346681884) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919622172) (lf 5682227753418909384712) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1925227) (lf 122059079008326) (lf 1925227) (lf 1925227)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 1080973873275338796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15302557828) (lf 8781650052977196253192) (lf 15302557828) (lf 15302557828)) (lf 70926084202545) (lf 3178861))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 1112466082901360648) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967087323) (lf 103364428267546) (lf 14967087323) (lf 14967087323)) (lf 17114816699)) (node (node (lf 14429708439) (lf 7895909108658213191704) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 16577331248) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329681) (lf 103365904662576) (lf 70925010329681) (lf 70925010329681)) (lf 116061638510497148122693696)) (node (node (lf 14966579351) (lf 8412724190796216795166) (lf 14966579351) (lf 14966579351)) (node (lf 9298023808194401697948) (lf 7674539163777948139528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314408036) (lf 8781650092559614853200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424567)) (node (node (lf 26940786663433) (lf 9371954890327439704108) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 8781343810401557757964) (lf 14027399305) (lf 14027399305)) (lf 1153054011731837136) (lf 3408249))) (node (node (node (lf 110511187370117) (lf 131953475846196) (lf 110511187370117) (lf 110511187370117)) (node (lf 11216124835161333661736) (lf 806229005090111500) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12839366271999406669852) (lf 120956614574106) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224653533)) (node (node (lf 10404369013426501148690) (lf 8265096191712208519192) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1531963) (lf 1112518863621029958) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8781641067768174051376) (lf 6913040483) (lf 6913040483)) (lf 3195139)) (node (node (lf 123158188507288) (lf 1135017068535447592) (lf 123158188507288) (lf 123158188507288)) (node (lf 17114325167) (lf 9445471630853560107016) (lf 17114325167) (lf 17114325167)) (node (lf 1135037413930598572) (lf 9445804943405474496604) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162443)) (node (node (lf 1342104577880981538) (lf 8855392017465150701620) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1712209) (lf 8707655913298387664908) (lf 1712209) (lf 1712209)) (lf 2023603) (lf 11543273516)))) (node (node (node (node (lf 286739) (lf 116558702215196) (lf 286739) (lf 286739)) (node (lf 59927477755949) (lf 9372026958916594040896) (lf 59927477755949) (lf 59927477755949)) (node (lf 761941) (lf 120955675049996) (lf 761941) (lf 761941)) (lf 16980549813)) (node (node (lf 1294470) (lf 16107765872) (lf 1294470) (lf 1294470)) (node (lf 1466531) (lf 806234503587856410) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 8117414159328276348964) (lf 1826911) (lf 1826911)) (lf 141304358756543)) (node (node (lf 4093878285) (lf 9297969746852769595420) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860077) (lf 14899634270) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008066820260004) (lf 140750105870396) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277077)) (node (node (lf 125906229436579) (lf 9297969755648862617644) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545776) (lf 8191291192222633558024) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140203773485231) (lf 3342685))) (node (node (node (lf 2483134469) (lf 94569274638376) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580074636) (lf 9298239994716249522262) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510272537) (lf 90170288537626) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284664)) (node (node (lf 10182981059645553180690) (lf 136354475212896) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1515687) (lf 846775147242684452) (lf 1515687) (lf 1515687)) (node (lf 140202699612319) (lf 8191345250811324891172) (lf 140202699612319) (lf 140202699612319)) (lf 70927023743041)) (node (node (lf 1288081174635470870) (lf 9372026939125384740892) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 139101174472891) (lf 7305541231908302716936) (lf 139101174472891) (lf 139101174472891)) (node (lf 893035) (lf 129755660517446) (lf 893035) (lf 893035)) (lf 3244331)) (node (node (lf 6912598055) (lf 8265096202707324796972) (lf 6912598055) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 140746616209416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129722499121) (lf 3309933))) (node (node (node (lf 1630343) (lf 13423181868) (lf 1630343) (lf 1630343)) (node (lf 1071961176731410598) (lf 891811141637423112) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070931) (lf 8191246166121964421146) (lf 14967070931) (lf 14967070931)) (lf 68727732019293)) (node (node (lf 204823) (lf 7895963151853741735960) (lf 204823) (lf 204823)) (node (lf 8120639529) (lf 990895280101228604) (lf 8120639529) (lf 8120639529)) (node (lf 8657838161) (lf 8191246178216592326704) (lf 8657838161) (lf 8657838161)) (lf 141304358772929)) (node (node (lf 15100797085) (lf 9150359772062875484200) (lf 15100797085) (lf 15100797085)) (node (lf 8523358271) (lf 8707556831907562078216) (lf 8523358271) (lf 8523358271)) (node (lf 13429788193594314358828) (lf 140751448047696) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178813)) (node (node (lf 92919941079177) (lf 9298239971626505338924) (lf 92919941079177) (lf 92919941079177)) (node (lf 745539) (lf 7305649320498383061004) (lf 745539) (lf 745539)) (lf 1153054011731607728) (lf 3187075))) (node (node (node (lf 900812293645844612) (lf 123157785346106) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849705) (lf 1112485874379390988) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709890978005) (lf 122056126218266) (lf 123709890978005) (lf 123709890978005)) (lf 139104664527037)) (node (node (lf 120407060603027) (lf 9150548914451132366872) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559963) (lf 990906279244038224) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772475619) (lf 129754184122416) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 319523) (lf 8855392010868080934952) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 8191147077034557440008) (lf 35738222010417) (lf 35738222010417)) (node (lf 69826572574827) (lf 8781713150650979549278) (lf 69826572574827) (lf 69826572574827)) (lf 3293515)) (node (node (lf 1342130966965370914) (lf 9298239976024551850036) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1513271053890756686) (lf 103363488743436) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859795) (lf 1080962874132160564)))) (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 1080981571735781462) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 122055186694156) (lf 1761367) (lf 1761367)) (lf 9298276040562678857908)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 891811142845382682) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232909938719) (lf 7674737337554715590692) (lf 52232909938719) (lf 52232909938719)) (lf 9445881521099733975230)) (node (node (lf 10537361549) (lf 8265006121918684200988) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311925) (lf 15839158380) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143526599) (lf 8707800060372300988486) (lf 131407143526599) (lf 131407143526599)) (lf 3195163)) (node (node (lf 125906229469349) (lf 9297996777246626889772) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369674953) (lf 9445669789237164769288) (lf 15369674953) (lf 15369674953)) (lf 1144046262788374702) (lf 3318163))) (node (node (node (lf 1122437) (lf 105564391079976) (lf 1122437) (lf 1122437)) (node (lf 1062952877763625100) (lf 9372026976508780085344) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120868889) (lf 7674638252865355120666) (lf 8120868889) (lf 8120868889)) (lf 8523849851)) (node (node (lf 2080563219) (lf 138553766936676) (lf 2080563219) (lf 2080563219)) (node (lf 1466535) (lf 936838890433151012) (lf 1466535) (lf 1466535)) (node (lf 1144037465621446814) (lf 9445723847825856102436) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926889590849)) (node (node (lf 14966579355) (lf 900812295054360606) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472885) (lf 76974940848136) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846266603) (lf 9445795924111591833670) (lf 16846266603) (lf 16846266603)) (lf 3440943)) (node (node (lf 11745419427) (lf 8486466138791496826924) (lf 11745419427) (lf 11745419427)) (node (lf 126458200129735) (lf 6493947545257412608012) (lf 126458200129735) (lf 126458200129735)) (lf 132507192107185) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 126455380754476) (lf 22541666164743) (lf 22541666164743)) (node (lf 62126769446959) (lf 990890333439754248) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846119067) (lf 9445624763136495632410) (lf 16846119067) (lf 16846119067)) (lf 68727329366109)) (node (node (lf 101165338640520) (lf 7822194189957278826520) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622837) (lf 1112503470458011718) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 8117504237917893689392) (lf 141302345490641) (lf 141302345490641)) (lf 141303956250817)) (node (node (lf 12953297049) (lf 8855247895680004816936) (lf 12953297049) (lf 12953297049)) (node (lf 12953575611) (lf 6936714436824497684488) (lf 12953575611) (lf 12953575611)) (node (lf 139104127639725) (lf 122060555403356) (lf 139104127639725) (lf 139104127639725)) (lf 3350935)) (node (node (lf 101716168319113) (lf 9372080991117006307372) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 90169349013516) (lf 1925339) (lf 1925339)) (lf 2023669) (lf 3416479))) (node (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 1112503466565697548) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510733455517) (lf 129752707727386) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345000124)) (node (node (lf 837756402579759250) (lf 9298239960631389061144) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227824150620029082) (lf 16577593424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 8117459208518689669180) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 15235080355) (lf 9150548923247225389096) (lf 15235080355) (lf 15235080355)) (node (lf 12953575601) (lf 7305757404690416893960) (lf 12953575601) (lf 12953575601)) (node (lf 110621361578709332567834702) (lf 140753461313646) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3244369)) (node (node (lf 3288702989) (lf 1135017069743407162) (lf 3288702989) (lf 3288702989)) (node (lf 15034097864) (lf 8191246158425383026700) (lf 15034097864) (lf 15034097864)) (lf 2007157) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 116558836432926) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 8855401042256591503444) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951430) (lf 129751768203276) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 974935)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 1112503467505221658) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105785658228184424664121374) (lf 8707755005684329529380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841401)) (node (node (lf 121506572230797) (lf 8265105201110486532124) (lf 121506572230797) (lf 121506572230797)) (node (lf 33538661785629) (lf 17180917811) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720846502) (lf 120959567364166) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326235)) (node (node (lf 125906229436549) (lf 9298023798844391161900) (lf 125906229436549) (lf 125906229436549)) (node (lf 15302557896) (lf 8781641045777941495816) (lf 15302557896) (lf 15302557896)) (lf 70926084202605) (lf 3457381))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 9298276037806919712880) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 8707655920994969059354) (lf 1794139) (lf 1794139)) (lf 16980599003)) (node (node (lf 14429659287) (lf 138555109113976) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 846775148047990832) (lf 2023615) (lf 2023615)) (node (lf 53332690051153) (lf 129753378816036) (lf 53332690051153) (lf 53332690051153)) (lf 70926621089889)) (node (node (lf 14966841503) (lf 8264916051025648255006) (lf 14966841503) (lf 14966841503)) (node (lf 139100905971885) (lf 6051225685288554807304) (lf 139100905971885) (lf 139100905971885)) (node (lf 1941613) (lf 8781641085360360095824) (lf 1941613) (lf 1941613)) (lf 3309873)) (node (node (lf 15503515783) (lf 8412724198492798189612) (lf 15503515783) (lf 15503515783)) (node (lf 126458200121478) (lf 8117261023746805940236) (lf 126458200121478) (lf 126458200121478)) (lf 141303419347153) (lf 3359091))) (node (node (node (lf 9740061028098481635332) (lf 139649520484396) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11215908654132681343016) (lf 1071955126732570632) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332555767837) (lf 8707800036183045177370) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180253)) (node (node (lf 10404224882845128286226) (lf 9150359763266782461976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 1112511167039520838) (lf 12416524441) (lf 12416524441)) (node (lf 15101305041) (lf 8781587024572645507120) (lf 15101305041) (lf 15101305041)) (lf 9482770506746634698944)) (node (node (lf 105563720745112) (lf 9371810772940340330536) (lf 105563720745112) (lf 105563720745112)) (node (lf 12819325103) (lf 8191093033839028895752) (lf 12819325103) (lf 12819325103)) (node (lf 139104127590573) (lf 129757136912476) (lf 139104127590573) (lf 139104127590573)) (lf 3211591)) (node (node (lf 792726454291169416) (lf 9297996781644673400884) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449747535) (lf 7674638245168773726220) (lf 7449747535) (lf 7449747535)) (lf 2007219) (lf 3441023))) (node (node (node (lf 1206988891270258692) (lf 117660629778496) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1080969475564880040) (lf 1112511163147206668) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103322218653) (lf 6936768495413189017636) (lf 139103322218653) (lf 139103322218653)) (lf 2089087)) (node (node (lf 981886983952621714) (lf 6862963500321660567580) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 1112518864292118608) (lf 35738222026805) (lf 35738222026805)) (node (lf 1603345245797105700) (lf 8781541995173441486908) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3195149)) (node (node (lf 55528894308389) (lf 9150666016837537234984) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728441) (lf 7674737322161552801800) (lf 141300197728441) (lf 141300197728441)) (lf 110621361578709332299202606) (lf 3211609)) (node (node (lf 7315234853) (lf 8265096213702441074752) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 9445624755439914237964) (lf 14698586323) (lf 14698586323)) (lf 8389566549) (lf 123155503644696))))) (node (node (node (node (node (lf 286725) (lf 102265050841116) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 9371954901322555981888) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8781587004781436207116) (lf 1744981) (lf 1744981)) (lf 16712114357)) (node (node (lf 11544002701) (lf 139650862661696) (lf 11544002701) (lf 11544002701)) (node (lf 417811) (lf 1062947927746248716) (lf 417811) (lf 417811)) (node (lf 1135030266232520860) (lf 96768029491236) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304358985951)) (node (node (lf 33537051025421) (lf 7084360458003596869660) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 1112518865097424988) (lf 33539064504349) (lf 33539064504349)) (node (lf 134706081079461) (lf 122058407919676) (lf 134706081079461) (lf 134706081079461)) (lf 3178773)) (node (node (lf 125905424130211) (lf 8264952087519248678956) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695665) (lf 8781541966586139164680) (lf 141300197695665) (lf 141300197695665)) (lf 132507192058031) (lf 3244381))) (node (node (node (lf 73733) (lf 136350046027806) (lf 73733) (lf 73733)) (node (lf 130304812884133) (lf 9371954913417183887446) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120885333) (lf 7305649328194964455450) (lf 8120885333) (lf 8120885333)) (lf 2039929)) (node (node (lf 5704687645) (lf 125359358771296) (lf 5704687645) (lf 5704687645)) (node (lf 93696104730989123072213014) (lf 16577151002) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 8707800041680603316260) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808609)) (node (node (lf 121508719730829) (lf 8855464061865049227292) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714816837451367415836) (lf 6051162634893771505672) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7449976939) (lf 8707863110767084290118) (lf 7449976939) (lf 7449976939)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 1117002670294368300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9445732839631948070920) (lf 1630279) (lf 1630279)) (lf 62129856716849) (lf 3195245))) (node (node (node (lf 13355786375) (lf 95669054717996) (lf 13355786375) (lf 13355786375)) (node (lf 16040468655) (lf 806229004821676040) (lf 16040468655) (lf 16040468655)) (node (lf 14832853203) (lf 8781496940485470027802) (lf 14832853203) (lf 14832853203)) (lf 16846250171)) (node (node (lf 14429642887) (lf 9150287705672744402968) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 1112518862144634928) (lf 4362543157) (lf 4362543157)) (node (lf 6510321745) (lf 8707709976285125509168) (lf 6510321745) (lf 6510321745)) (lf 141304359002353)) (node (node (lf 14966841503) (lf 6420241649148895789096) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401632412) (lf 8117261021547782684680) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429734148749317144620) (lf 9445732879214366670928) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359035)) (node (node (lf 26940786647049) (lf 9150611975841031946284) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362699792520) (lf 9445426597056309575692) (lf 114362699792520) (lf 114362699792520)) (lf 1153054011731837104) (lf 3424633))) (node (node (node (lf 110512261243017) (lf 138550545711156) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524526761) (lf 1112473779751305228) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839492374438441861148) (lf 8707854079378573721626) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653501)) (node (node (lf 87421711769747) (lf 9150539907251877609496) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124059) (lf 1071965574978715718) (lf 4094124059) (lf 4094124059)) (node (lf 15504023779) (lf 9445723854422925869104) (lf 15504023779) (lf 15504023779)) (lf 3227907)) (node (node (lf 123158188490904) (lf 1144024267790204968) (lf 123158188490904) (lf 123158188490904)) (node (lf 17114325151) (lf 7305703361494888349704) (lf 17114325151) (lf 17114325151)) (node (lf 1135039063399366828) (lf 129757271130206) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195211)) (node (node (lf 1342130966160048162) (lf 8855401024664405458996) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1513271053890756686) (lf 8781442889593360089100) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056419) (lf 12080144436)))) (node (node (node (node (lf 548883) (lf 117658213859356) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 9298276011418640646208) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804051) (lf 8707854071681992327180) (lf 14832804051) (lf 14832804051)) (lf 16443547861)) (node (node (lf 1425542) (lf 16644636792) (lf 1425542) (lf 1425542)) (node (lf 1466515) (lf 806241100657721370) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 103365099356196) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 6241361933) (lf 7084387479601361141788) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860061) (lf 16577708126) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 8117504250012521594950) (lf 1892455) (lf 1892455)) (lf 3293461)) (node (node (lf 99517413531813) (lf 9371756731943835041836) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 114358336749576) (lf 581699) (lf 581699)) (lf 140203773452463) (lf 3162463))) (node (node (node (lf 303109) (lf 95668786282536) (lf 303109) (lf 303109)) (node (lf 1062952877965025444) (lf 9372026971011221946454) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8120885273) (lf 8781388854094412939290) (lf 8120885273) (lf 8120885273)) (lf 1153058410315284664)) (node (node (lf 10182981059645284696068) (lf 138553498501216) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1515671) (lf 891811143516471332) (lf 1515671) (lf 1515671)) (node (lf 1144037465621479638) (lf 120957285662756) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70927023611969)) (node (node (lf 10671579287) (lf 9298275991627431346204) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021037) (lf 7674476113383164837896) (lf 139100906021037) (lf 139100906021037)) (node (lf 909419) (lf 130855172161606) (lf 909419) (lf 909419)) (lf 3260715)) (node (node (lf 11745435815) (lf 8855392013067104190508) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768159698950) (lf 8781713103371979554824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 70926083956785) (lf 3342701))) (node (node (node (lf 13355901063) (lf 116559775957036) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 1112497968739041288) (lf 1450033) (lf 1450033)) (node (lf 16846151899) (lf 108861986488346) (lf 16846151899) (lf 16846151899)) (lf 70926889492573)) (node (node (lf 204809) (lf 8264898033328603856920) (lf 204809) (lf 204809)) (node (lf 12953526453) (lf 12617932860) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212113) (lf 108863462883376) (lf 123710025212113) (lf 123710025212113)) (lf 141304224751857)) (node (node (lf 12953313433) (lf 9371720700947792756776) (lf 12953313433) (lf 12953313433)) (node (lf 4228341807) (lf 8781343808202534502408) (lf 4228341807) (lf 4228341807)) (node (lf 139104396091627) (lf 8781713142954398154832) (lf 139104396091627) (lf 139104396091627)) (lf 3195197)) (node (node (lf 97318121824393) (lf 9372026947921477763116) (lf 97318121824393) (lf 97318121824393)) (node (lf 876611) (lf 7674584201973245181964) (lf 876611) (lf 876611)) (lf 1153054011597390000) (lf 3219847))) (node (node (node (lf 7379454317793297612932) (lf 125356808634426) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 846775145632071692) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103322218715) (lf 8707863086577828479002) (lf 139103322218715) (lf 139103322218715)) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 9150593950447406153752) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393243) (lf 999913478498795600) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504007331) (lf 130853695766576) (lf 15504007331) (lf 15504007331)) (lf 3326211)) (node (node (lf 811043) (lf 9150539916047970631720) (lf 811043) (lf 811043)) (node (lf 70922862567473) (lf 96766150443016) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826572574823) (lf 9445795937305731367006) (lf 69826572574823) (lf 69826572574823)) (lf 3342667)) (node (node (lf 1417261) (lf 9372026952319524274228) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756686) (lf 8781496932788888633356) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859763) (lf 1080987063388209219)))) (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 1144031966519083094) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376054855) (lf 8707863078881247084556) (lf 6376054855) (lf 6376054855)) (lf 991351)) (node (node (lf 188435) (lf 123159530176596) (lf 188435) (lf 188435)) (node (lf 103916265447589) (lf 936833390257528858) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418591) (lf 8117459195324550135844) (lf 69825364418591) (lf 69825364418591)) (lf 9445881518900173848766)) (node (node (lf 12684861595) (lf 8855301932278463594524) (lf 12684861595) (lf 12684861595)) (node (lf 35738221912093) (lf 16577822828) (lf 35738221912093) (lf 35738221912093)) (node (lf 127008828350631) (lf 8781587036667273412678) (lf 127008828350631) (lf 127008828350631)) (lf 3244315)) (node (node (lf 125905424130181) (lf 8265006130714777223212) (lf 125905424130181) (lf 125905424130181)) (node (lf 14295834757) (lf 8191345235418162102280) (lf 14295834757) (lf 14295834757)) (lf 1144046262788341934) (lf 3375461))) (node (node (node (lf 11074117765) (lf 13423149096) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 9298276029010826690656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120967193) (lf 8117360110635189665818) (lf 8120967193) (lf 8120967193)) (lf 8389615675)) (node (node (lf 10268893331) (lf 136355548954736) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 990890335318802468) (lf 1466519) (lf 1466519)) (node (lf 1144036915530088606) (lf 122056797306916) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926889525345)) (node (node (lf 1302679) (lf 7822176178857304195102) (lf 1302679) (lf 1302679)) (node (lf 139101174472877) (lf 8707493781512778776584) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040943843) (lf 8191345275000580702288) (lf 16040943843) (lf 16040943843)) (lf 3522863)) (node (node (lf 15503515811) (lf 8855401020266358947884) (lf 15503515811) (lf 15503515811)) (node (lf 117661167575174) (lf 6936669403027247153164) (lf 117661167575174) (lf 117661167575174)) (lf 141303419363537) (lf 3309935))) (node (node (node (lf 9740061028098481635332) (lf 131952938975276) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 1112511162878771208) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224371956933029675162) (lf 8117504225823265783834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68726792364093)) (node (node (lf 1269787) (lf 7895981166252251250712) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 990900781685899334) (lf 12953526441) (lf 12953526441)) (node (lf 15101321425) (lf 8191291214212866113584) (lf 15101321425) (lf 15101321425)) (lf 9482770506747171700960)) (node (node (lf 15100780697) (lf 7822257249148155150376) (lf 15100780697) (lf 15100780697)) (node (lf 12953575599) (lf 7305649318299359805448) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091621) (lf 8707863122861712195676) (lf 139104396091621) (lf 139104396091621)) (lf 3522881)) (node (node (lf 101716705222793) (lf 7084387492795500675124) (lf 101716705222793) (lf 101716705222793)) (node (lf 1917146) (lf 8707601870102859120652) (lf 1917146) (lf 1917146)) (lf 2056437) (lf 3441021))) (node (node (node (lf 147336437276676) (lf 138550948364346) (lf 147336437276676) (lf 147336437276676)) (node (lf 864788446912544936) (lf 990890333708189708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053766813) (lf 130852219371546) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513899808129212)) (node (node (lf 981871590655615122) (lf 6346436651858344083484) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1126003273486450842) (lf 1062963868517138483) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 59930162520101) (lf 8191246184813662093372) (lf 59930162520101) (lf 59930162520101)) (lf 3227913)) (node (node (lf 1017911383462019235) (lf 9150593959243499175976) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17248559295) (lf 8117414143935113560072) (lf 17248559295) (lf 17248559295)) (lf 110621361578709332567834670) (lf 3260753)) (node (node (lf 7315267629) (lf 9150539925943575281722) (lf 7315267629) (lf 7315267629)) (node (lf 16107839688) (lf 108861046964236) (lf 16107839688) (lf 16107839688)) (lf 8389599349) (lf 13423018008)))) (node (node (node (node (lf 1335443) (lf 117658348077086) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 9150548947436481200212) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951382) (lf 130851279847436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2040055)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 990890334647713818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424395685918) (lf 8781541981979301953572) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023841393)) (node (node (lf 121508719730843) (lf 8855401011470265925660) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810925) (lf 17181335680) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108012517094375590) (lf 8707854103567829532742) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440927)) (node (node (lf 6641602578041397330052) (lf 9371810775139363586092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14228717700) (lf 9445723832432693313544) (lf 14228717700) (lf 14228717700)) (lf 62129856946257) (lf 3408231))) (node (node (node (lf 4764803079) (lf 131952670539816) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567662002214) (lf 9372063014101892137072) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376104027) (lf 8781442897289941483546) (lf 6376104027) (lf 6376104027)) (lf 16980598971)) (node (node (lf 10671546515) (lf 139654620758136) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 891811144321777712) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 130852890460196) (lf 70925010329693) (lf 70925010329693)) (lf 70926621089857)) (node (node (lf 10671579287) (lf 8855211861385427648542) (lf 10671579287) (lf 10671579287)) (node (lf 139100905906333) (lf 6493947543058389352456) (lf 139100905906333) (lf 139100905906333)) (node (lf 68727060930667) (lf 9445723872015111913552) (lf 68727060930667) (lf 68727060930667)) (lf 3326257)) (node (node (lf 8486285992611741450374) (lf 8855446056262632734764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 8191048000041778364428) (lf 14027399367) (lf 14027399367)) (lf 141303419347121) (lf 3391859))) (node (node (node (lf 1188972293469052932) (lf 102266661453876) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 91882494649641645491191848) (lf 1112519958971924488) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 68725987057693) (lf 8781587012478017601562) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180221)) (node (node (lf 10404368998033204142098) (lf 8265006119719660945432) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 13289021510) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 8191345257408394657840) (lf 17248821469) (lf 17248821469)) (lf 9482770504547611443392)) (node (node (lf 123155906789528) (lf 954873083440300072) (lf 123155906789528) (lf 123155906789528)) (node (lf 12819325087) (lf 90169080578056) (lf 12819325087) (lf 12819325087)) (node (lf 1135039063399416036) (lf 130856648556636) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227975)) (node (node (lf 828755251310133384) (lf 8265006135112823734324) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6375989319) (lf 8117360102938608271372) (lf 6375989319) (lf 6375989319)) (lf 2056439) (lf 3309953))) (node (node (node (lf 95118293049477) (lf 123158187999296) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564863656) (lf 9395658764) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103053717661) (lf 7305703376888051138596) (lf 139103053717661) (lf 139103053717661)) (lf 70927023726687)) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 1112519963803762768) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676963) (lf 9445624781828193304636) (lf 15906676963) (lf 15906676963)) (lf 3244301)) (node (node (lf 88253503491431971867082756) (lf 9298275998224501112872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559217) (lf 8117459179931387346952) (lf 12953559217) (lf 12953559217)) (lf 132507192090855) (lf 3227993)) (node (node (lf 4094009357) (lf 8265105220901695832128) (lf 4094009357) (lf 4094009357)) (node (lf 14295916691) (lf 8117504218126684389388) (lf 14295916691) (lf 14295916691)) (lf 8389566517) (lf 136349643374616))))) (node (node (node (node (node (lf 155655) (lf 105563585773596) (lf 155655) (lf 155655)) (node (lf 59926672416805) (lf 9150666030031676768320) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241820755) (lf 9445669791436188024844) (lf 6241820755) (lf 6241820755)) (lf 16980549861)) (node (node (lf 11745353863) (lf 14362935382) (lf 11745353863) (lf 11745353863)) (node (lf 1482931) (lf 1112518859728715788) (lf 1482931) (lf 1482931)) (node (lf 1135028616763703452) (lf 8707655926492527198244) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304358985919)) (node (node (lf 51129237069837) (lf 8855247889082935050268) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 1071977669606621276) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676901) (lf 129754989428796) (lf 15906676901) (lf 15906676901)) (lf 3195157)) (node (node (lf 99517413499043) (lf 8855247897879028072492) (lf 99517413499043) (lf 99517413499043)) (node (lf 17248559289) (lf 9445624753240890982408) (lf 17248559289) (lf 17248559289)) (lf 140203907735727) (lf 3277149))) (node (node (node (lf 2483101701) (lf 138549069316126) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 8855464093750886432854) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167513) (lf 7674584209669826576410) (lf 5839167513) (lf 5839167513)) (lf 13872528070710259515448)) (node (node (lf 10182836931263069306884) (lf 126458870415456) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515699) (lf 1071955127940530202) (lf 1515699) (lf 1515699)) (node (lf 140202699612375) (lf 8781587017975575740452) (lf 140202699612375) (lf 140202699612375)) (lf 70927023808577)) (node (node (lf 990895282651873420) (lf 9150666010240467468316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714830349899516968988) (lf 6493884492663606050824) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7315742819) (lf 8781650087062056714310) (lf 7315742819) (lf 7315742819)) (lf 3162411)) (node (node (lf 8412526040113757855876) (lf 1135017068803883052) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736550504854511682) (lf 129751499767816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 70926084186193) (lf 3244397))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 806234502379896840) (lf 16040452263) (lf 16040452263)) (node (lf 16846135515) (lf 7674737332057157451802) (lf 16846135515) (lf 16846135515)) (lf 16846119099)) (node (node (lf 1253401) (lf 900812294651707416) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 891816092325429308) (lf 4362543145) (lf 4362543145)) (node (lf 8657838173) (lf 7674737344151785357360) (lf 8657838173) (lf 8657838173)) (lf 141304359002337)) (node (node (lf 10671595673) (lf 8264916056523206393896) (lf 10671595673) (lf 10671595673)) (node (lf 9298023808193998979228) (lf 8191047997842755108872) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788193594314407980) (lf 129756331606096) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440955)) (node (node (lf 31338833158153) (lf 9371972904725949218860) (lf 31338833158153) (lf 31338833158153)) (node (lf 745551) (lf 6493992581253686394892) (lf 745551) (lf 745551)) (lf 1085498367919390896) (lf 3449251))) (node (node (node (lf 756688309476966532) (lf 105565599039546) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783085) (lf 806234502648332300) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492372788973043740) (lf 8781641055673546145818) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224522429)) (node (node (lf 102815008792731) (lf 8265105198911463276568) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254890043) (lf 1112519963132674118) (lf 8254890043) (lf 8254890043)) (node (lf 15772459235) (lf 122057602613296) (lf 15772459235) (lf 15772459235)) (lf 3260675)) (node (node (lf 1335331) (lf 7896161319033439420456) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 7674638242969750470664) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 130856782774366) (lf 1957999) (lf 1957999)) (lf 3244363)) (node (node (lf 1342130966965370924) (lf 9298167918430513791028) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 184724396580942) (lf 7305757406889440149516) (lf 184724396580942) (lf 184724396580942)) (lf 2056403) (lf 15033172035)))) (node (node (node (node (lf 548899) (lf 123155772080156) (lf 548899) (lf 548899)) (node (lf 33538124849165) (lf 9372062987713613070400) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482325) (lf 8781641047976964751372) (lf 16443482325) (lf 16443482325)) (lf 16443547829)) (node (node (lf 1425566) (lf 16913072252) (lf 1425566) (lf 1425566)) (node (lf 1482805) (lf 1112485875318915098) (lf 1482805) (lf 1482805)) (node (lf 53332690001951) (lf 8707709969688055742500) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106334)) (node (node (lf 6241624093) (lf 8855274910680699322396) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977645) (lf 1112518865231642718) (lf 35738221977645) (lf 35738221977645)) (node (lf 13208400242012121219110) (lf 8191291226307494019142) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326229)) (node (node (lf 95119098552453) (lf 7084387488397454164012) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 8707800026287440527368) (lf 680003) (lf 680003)) (lf 1144046262788374758) (lf 3211615))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 9150666047623862812768) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120967253) (lf 6936768489915630878746) (lf 8120967253) (lf 8120967253)) (lf 136905708437688)) (node (node (lf 10182981059645553131524) (lf 139653010145376) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 2023609) (lf 936838887815667748) (lf 2023609) (lf 2023609)) (node (lf 1008928926708973726) (lf 8707854084876131860516) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889590897)) (node (node (lf 1302683) (lf 9372062967922403770396) (lf 1302683) (lf 1302683)) (node (lf 106115557138605) (lf 8117197971152999383048) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040960235) (lf 140750776959046) (lf 16040960235) (lf 16040960235)) (lf 3309867)) (node (node (lf 11342766215) (lf 9150539918246993887276) (lf 11342766215) (lf 11342766215)) (node (lf 127008023060679) (lf 9445795890026731372552) (lf 127008023060679) (lf 127008023060679)) (lf 141303419363565) (lf 3211631))) (node (node (node (lf 13356032135) (lf 117659287601196) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 936847137911209992) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070875) (lf 8707755000186771390490) (lf 14967070875) (lf 14967070875)) (lf 70926889492541)) (node (node (lf 10268893321) (lf 8855193843688383250456) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 936857586157355078) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490653) (lf 8707755012281399296048) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751809)) (node (node (lf 15100797081) (lf 9297942731852075089960) (lf 15100797081) (lf 15100797081)) (node (lf 4228341791) (lf 9445426594857286320136) (lf 4228341791) (lf 4228341791)) (node (lf 132507057873069) (lf 9445795929609149972560) (lf 132507057873069) (lf 132507057873069)) (lf 3277117)) (node (node (lf 101716705222821) (lf 9298276000423524368428) (lf 101716705222821) (lf 101716705222821)) (node (lf 876635) (lf 8117306059743079727116) (lf 876635) (lf 876635)) (lf 1007715) (lf 3375485))) (node (node (node (lf 900812294652502150) (lf 126456320278586) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030833321) (lf 891811141905858572) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709890977949) (lf 8781650062872800903194) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345131228)) (node (node (lf 120407194820755) (lf 9298167903037351002136) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 1112511167710609488) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15772442787) (lf 140749300564016) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 11208532131) (lf 8265105207707556298792) (lf 11208532131) (lf 11208532131)) (node (lf 11806492703664705601592) (lf 8707655911099364409352) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129856897071) (lf 130857722298476) (lf 62129856897071) (lf 62129856897071)) (lf 3178833)) (node (node (lf 3288703013) (lf 8265006138411358617658) (lf 3288703013) (lf 3288703013)) (node (lf 184725470445649) (lf 7674737324360576057356) (lf 184725470445649) (lf 184725470445649)) (lf 1728691) (lf 1144046255204073539)))) (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1117024662405972080) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641372183) (lf 8781650055176219508748) (lf 52232641372183) (lf 52232641372183)) (lf 1040503)) (node (node (lf 221203) (lf 136353669906516) (lf 221203) (lf 221203)) (node (lf 134702591025317) (lf 936847139119169562) (lf 134702591025317) (lf 134702591025317)) (node (lf 105785658228184424664186958) (lf 8191246171619522560036) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9408965512754617893054)) (node (node (lf 14832345243) (lf 9298023790048298139676) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311917) (lf 15973376110) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143297191) (lf 9445669823322025230406) (lf 131407143297191) (lf 131407143297191)) (lf 3277083)) (node (node (lf 99517413499013) (lf 8855301941074556616748) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369576581) (lf 120955406614536) (lf 15369576581) (lf 15369576581)) (lf 1144045712696983726) (lf 3391845))) (node (node (node (lf 1155205) (lf 116559507521576) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 9372063005305799114848) (lf 1433647) (lf 1433647)) (node (lf 1549291054145634328) (lf 8191147086930162090010) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17114833147)) (node (node (lf 10671562903) (lf 138554572243056) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 12013830180) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 8707863092075386617892) (lf 1843297) (lf 1843297)) (lf 70926889525313)) (node (node (lf 1564831) (lf 8264898036627138740254) (lf 1564831) (lf 1564831)) (node (lf 139101174472861) (lf 8781280757807751200776) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846282987) (lf 120960238452816) (lf 16846282987) (lf 16846282987)) (lf 3178801)) (node (node (lf 11745419399) (lf 9150548925446248644652) (lf 11745419399) (lf 11745419399)) (node (lf 126457260597382) (lf 7305604284502109274124) (lf 126457260597382) (lf 126457260597382)) (lf 141303419363505) (lf 3342703))) (node (node (node (lf 1188963496369373188) (lf 136350985551916) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62126769446957) (lf 12013600776) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810525) (lf 8191291202118238208026) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772)) (node (node (lf 32437673631771) (lf 8264916047727113371672) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1112510067527876678) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 114361021104176) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171700928)) (node (node (lf 15101075613) (lf 8855274917277769089064) (lf 15101075613) (lf 15101075613)) (node (lf 12953575583) (lf 7674584199774221926408) (lf 12953575583) (lf 12953575583)) (node (lf 132507057823917) (lf 8781650099156684619868) (lf 132507057823917) (lf 132507057823917)) (lf 3547567)) (node (node (lf 6789194545579406164104) (lf 8264979113515059462196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465223) (lf 8781388846397831544844) (lf 5436465223) (lf 5436465223)) (lf 2007267) (lf 3539325))) (node (node (node (lf 147337511018500) (lf 139650460008506) (lf 147337511018500) (lf 147337511018500)) (node (lf 1080961229026328744) (lf 1112510063635562508) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103322218709) (lf 140747824168986) (lf 139103322218709) (lf 139103322218709)) (lf 9335178535360133824700)) (node (node (lf 981886983952629915) (lf 8855193845887406506012) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004372998078618) (lf 1062963873282097232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 64328745918501) (lf 108864268189756) (lf 64328745918501) (lf 64328745918501)) (lf 3326217)) (node (node (lf 1351717) (lf 9298167911833444024360) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 103363220307976) (lf 106115557171377) (lf 106115557171377)) (lf 110620845065368920025317422) (lf 3293521)) (node (node (lf 4094009381) (lf 9298167921729048674362) (lf 4094009381) (lf 4094009381)) (node (lf 16107962577) (lf 8707754992490189996044) (lf 16107962577) (lf 16107962577)) (lf 8121131109) (lf 116558433779736)))) (node (node (node (node (lf 89070240841860) (lf 123155906297886) (lf 89070240841860) (lf 89070240841860)) (node (lf 130304812916909) (lf 9150593983432754987092) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108003719927611542) (lf 140746884644876) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089207)) (node (node (lf 945853788618670227) (lf 136353804124246) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098981675520925874) (lf 999897533902471194) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202833862875) (lf 8117504231320823922724) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841377)) (node (node (lf 12684861581) (lf 9150548916650155622428) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810909) (lf 17180917879) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108016365720617126) (lf 8781641079862801956934) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195173)) (node (node (lf 8412526040113757855906) (lf 954873083708735532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15302459524) (lf 122054918258696) (lf 15302459524) (lf 15302459524)) (lf 62129856946225) (lf 3424615))) (node (node (node (lf 1122439) (lf 136350717116456) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 9372081028500401651824) (lf 11879702695) (lf 11879702695)) (node (lf 6241869851) (lf 7305757414586021543962) (lf 6241869851) (lf 6241869851)) (lf 17114816747)) (node (node (lf 14429642899) (lf 139654889193596) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 1112503468981616688) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 140748495257636) (lf 6510338129) (lf 6510338129)) (lf 70926620958785)) (node (node (lf 12819095707) (lf 9371720695450234617886) (lf 12819095707) (lf 12819095707)) (node (lf 7084401006900703232156) (lf 6936669400828223897608) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68726792478821) (lf 122059750096976) (lf 68726792478821) (lf 68726792478821)) (lf 3424565)) (node (node (lf 1384489) (lf 9150593961442522431532) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 84671790792716) (lf 13490512009) (lf 13490512009)) (lf 132507057660081) (lf 3424627))) (node (node (node (lf 110511187370119) (lf 105565196386356) (lf 110511187370119) (lf 110511187370119)) (node (lf 11216124826914795126824) (lf 1153019920025387016) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725718556701) (lf 9445669799132769419290) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719085)) (node (node (lf 10404369013426501156891) (lf 1080973871933161496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 16577511494) (lf 16711622809) (lf 16711622809)) (node (lf 17248821457) (lf 120958090969136) (lf 17248821457) (lf 17248821457)) (lf 9482761497348356702400)) (node (node (lf 1008911880251736216) (lf 963880282695057448) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17114325179) (lf 8707601867903835865096) (lf 17114325179) (lf 17114325179)) (node (lf 1080994218402152620) (lf 140752253354076) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3260743)) (node (node (lf 828759099802173576) (lf 8855301945472603127860) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731143) (lf 8191147079233580695564) (lf 7449731143) (lf 7449731143)) (lf 2023651) (lf 10469531676))) (node (node (node (lf 94568470126724) (lf 131954281152576) (lf 94568470126724) (lf 94568470126724)) (node (lf 434227) (lf 12013633548) (lf 434227) (lf 434227)) (node (lf 1135030266232520916) (lf 7674638258362913259556) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 115457138711704186634747966)) (node (node (lf 1946378253) (lf 8855211860285916020764) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026781) (lf 1153035865829670992) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307497681061) (lf 114361826410556) (lf 130307497681061) (lf 130307497681061)) (lf 3260685)) (node (node (lf 88255274378863047984037892) (lf 9372080988917983051816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728433) (lf 8191246156226359771144) (lf 141300197728433) (lf 141300197728433)) (lf 140203907735787) (lf 3277145)) (node (node (lf 7315365933) (lf 8855446067257749012544) (lf 7315365933) (lf 7315365933)) (node (lf 14698602707) (lf 8191291194421656813580) (lf 14698602707) (lf 14698602707)) (lf 16980582645) (lf 92369446043676))))))
set_option maxRecDepth 524288 in
private def p29677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9a572c1bf00cd2b261ed8e8f1d0a0f645728cf519fa2b2474084d71d552b961ed8e8f1d0a0f647438ae516fe2e145268b8709ae1a24755c4b10966112c0458df5808e107a572c3d91bea2b946914df587b60f647478e851d560f8c12686750b9a22da3cfc79f0f8e1f6a572c3db07b23a3c7428eab09ae37d4045808f0092011c11b8ae51d671a242588eb189663abe2258ead8c46107a573c2e510e92b961e483c715ce34c457283750a8e058c0b087a30f4a1e9c06380fd02261f2c3e687c118a21c4439c8709012e0094053826105f603826fac3db1d4e1a2425884b307a6113c3118d2b07920f1c2a38e8d0f461ea45f88bb70f961ecc08487270f0e37d2755cea51d4e3aa47488d251d1a2fca754cd331d1a2fea753cd311d1a2fe2752ce7f1d47004c0454ea18f5236942324e9f896e0fba6fac467080a3a740488597002601246fa83a29d3b0f2411b8e9b85ca079a74cc44309613a5e3e6873904c208dc0474e9596fe2e145c38e9188861a247484e9388863a4626784b09d1f07c40fa8cf89d0b0f2474285470f4a1f343b88e889d1b008c73b4e8599f20db4745808b002639fc68e84c91d093a2e67c824d17ee39ec3e6873904c2098c11b81bf01220064009801b007e2e0c01181c500ee326c38087930ea20c9c07e8111020a347433c8c4e864f0c9c147823103393a2626583ee9cf739ec743c03f01153a1667c810f078e11943c387b30eea0fba741c7030ea61de41f74e8199fa1a2467d4e7d8792349473e8cf49cff04840404e7d8416151a73dc6fb0f4a0f242a38b8317ee39e601180769cef0f247314e758c46187c25a4e73856617b428d4e7182460592737c02300b139b63d987169b7716dc2c940b381be03840598dbb025539ae08282151cd301e437c8e678f961c4417280de9ccb1a242584e639cb201da730c655042a044472fc5471afa01e272ece3f0f110dd61ba83870585396e146828b003d39666be85469caf03440344e55898a3022729c6df0b0e1b62728c2e5108d393e3c9873a9c9b04e42574e4b8ef21e2c1f383c708c539267248e4b097e13146ac4e4b9c9234f425c8d449c93130426584c71a69391e6bd83b69c8b04d409b82c29c8700cc1cf4e41805201ec6be85449c7f1e4c3d54e3d80720e8271dc3d3095d15fe2bf83d49c7302fc20e4df38c3e0d7c6f946938c3e1a4a71bc2dd03bd38d614382d1053d38ce2ab819904590bbe14482ee9c6316d41fb4e2f8f961bc2716c4d1090938ae03b86fb0f9a1bcc02b476d8eda0f42714c0771c4f0f9c712c7030ea61de2177c35d05dd388e03b8e218dfa016470fc7c10de936fe30e8dbe8c6318743184e1d85aa019a70dc7cd0f4918b616f862c85d30a0406b82e89c330a041744e17812e037270ac66d0909384e06e8e119afe1be2707c3f9083d1f6601480748eab1d543ab87d68e7f1f1c39f47458fb21d12315c61d0c5538362d685a90b463532705c61d0c59382630385550cdd381e1b185909b770a946dd871c9c0b043c5dd4e038c3e18dc3474e01850e0ccc166860b053d37fe3108df48f8b1f1c3e24dfd8c0e19ca151c287054537ee31b86709bf30a1c166829e9bef182c33947bb8c3a1814169862a8ddf1bbc3dd85d09beb139428e4df38c861a4a6f8c1b90b0a147a6f7c5e9058537b630782a09af30a246bc429d850e0a72150c287054137ae0fc81fb17c535e63218d78978f321c1008bc69bd3080429585469bcf18dc34840b5816a034a6f2c8db085e234a6f1c0bb01a506f60b781bc8e171ecc3854679889203d214dc287053519d633c85d50ce93786144863d05e9377e31180bb07f21072472c61d0c0223926eec6070cee376e2f2850a9bb30a241774dd18c3a37426ebc6090ced25b630e896c9bab18840da84ed0a35374e2ea85e70821374616e86030c5d373e5028a330d7a28da51dca0714761a8451e4dcd8242372e01b80809b930b6c0ef4dc7844e371601a80829b870b540ef8dc1856e0e2a6dfc2d90c6136f601b839e8e6708f415287331b771f1c3a14db78c3a36da6dcc037010536de16e863083c3078415c869491db0b5416d816291d7086404141e18c3e10742f3868e83b7076c15581e091cb0b7431748e391c62394475842311d925ce16f863092db0b7c31748e791ce25cc4ba842312d9239e473896f084a25a2473c429085e259a471c8e111ce109447148e1885210bc4704db589aa12ca6d9c1b909ca146a6d8c6010c5136be015820500ee36b612f86fb0f9a1ce26d5c08b011a01ac03480c306c20b6c6bd4da98f961c9a6d3c6ff1b4b1ecc3c34da18a5e368400b81750a3a141c2c783a30aba19043048da387f617c26d0c1b5036616426cfc6070be11bae375872e9b3b14bc1ea4d9b8b7e0fda391c7930e45366622585f09b2f16c4297855e8e531f343944d95889e0f526c9c1c51b2300f402c4d8f8a5a08e40f2462d8bfe18b26c6c2db03b11ef63e987bc8eb31f2c3ac4d8b8b3e15126c4c52b0a89361e0e8806a9b0b1c9c3e586f89b0716c41fa46c786ca18dc3634d81819e0b0a6bfc7cb0e2135f63d587930e011c863e087208d8f187c25286c70d2535ee31081b1058535e61af82f6832b0d7c32182f2830b06140ca801e9aef0b6c05d841f01a6011403283b69aeb06c428d450f817610720c7c4e30a1d060e0c1818f003d) (ReplayFast.packedGroup 6 0x3a8675085469e330f5c67f474b85ca0f1c3a54f079e0e038278bc3c9046e098439c872903cd3c561728b429e27195469b4f1185ca317a787c2e518a93c3600d81a09e170f5c69b4f099a6a2ffc7308d409e0f002c0f44f05846e04a4047474b8646037c6bf874a8b17162c1ea4f0395fe3bba38bceb90e2e39ec3d9872c9e03193c2a387ab0f261c0477a4eff8816118a77ec4631df71e0c3b84ef98f4a1f343b840e381c633da76fce9102863b7a77bc4d31c613bd608580789de702a4775c6f30e0f1f3438346f58f821bd402e40e381c634aa564c0c702c5038e0718ac90caa346a564cac91a553a2e207840d19e92b2656484db01c62b24745864f07ee3bac69683e11a453bc601c83a29ddf11fc2078eed881a3b82775c5b51a5d3ba63e087089dcf025c0704ee5835a092a74ac0cd00bb009402e4e8b9592038c3248df5899a110c23f8443099a04e4570ce75095e022c1fc8df495ab0a241784ac981c609345648ad51d8a3a2a56ac0e307b60f647728ee71d2a192409c808f011601240238ad50caa2b8c5708d311dd234ca56ac13915aa2b5c68f8d211dd30dd412484d70d121b640b182df05853b9e68c86551a493b96564824d1d8b04847628e7e9c5b110c7164ee3807e00bc0354ee199ea0f5276fc443099e1a2423f84ad1c1f188c7074cf58a6e14d42f84ac981c60f245648cf51a3639846954ebd8272399274ac64f0ca23472745cd130caa343267acbf70caa2fc2564cebd01c63a547458d1317de193c68b84dd07923b7c2248c47020a2b2438086f90df61e4c3e587cd0f561cec39787110de6151477084f319ea04a475c4cf589ba2b3c5698e8701222dec009803b0092011c01183a306ea11cc67a815e9dbf19241e3848508fe03f408b84051dc53a2e75e83d917e634943278d2909ba3b7c2248e8b189601e437c87cb0e220f1c04b82e501c13b7e32483c7090a11fc07e8117080a01e476f8c4a9d2b3af432483c708861344242847f01fa045c2028e9517de3b8e7718c469d2b0f6c75e83c71d2a193c5fb8c4f1dc701e476fc029012e1be437e87cb0f821c443848ee29d2b04e4743844309160f1c76f8e9500f2008c37c86fd0f961f0438887091dce3a447728c529dcf0f1c6288ee5812e3b8e0708307015d3b861e4823704c20c040f34edd8026006c76e4edf97f639945fc4edd8462068276dced91a2a0f846874ed987b60f646934ed783ea151a6fdc4431d2237ec2584ed589b60fca732c4d71cc93b4e34684b09d9f16041ea4ecd846237644c84ec98d12164a760c5ff0ced3afe01780809d4f044c0404e9b9cf61e1c2a3474d8f9a1d3274bc05b1c5f38bc3934e8f85ca39ec19187270f961d2a742c4bd08c9387670e81649cfb0f1c3d187ab0f961e4c388870101ba000c03d4e7b87923a6a3c3cda90f45038e1268e7b1d92038c73d8cf907921e1c094812f187e3ae4747871b0a8e1d4c3d6478787920f1c752808b19e6004c04181ed0a8e1ea43d987871d4d038e73d824d1d92038c73d8ebf07923a140948139025e3a5c7608e7d0a8e0f846278d311d721c443e587371d8634cc765c4df1c613b0673d80e31d7e3a140948139025e3a5c3d287cd0e723b04761c69906da098411b808d002639fc04086750292220a760c7a30f961c4469183e11d723b0c6298e9d89be0fda74bc3c9078e344c7338c469d0b038c73d8ebf07920f1c7438ea50116023c009803b046e3a1404081131d2e151c62780971d3a1cbc17287930e32038274bc3c70f4a1ea43e687b30e721e1c130836d1d2e12dc26f84651a413a5e3d287cd0e7209841b38163018e0f1c3d287a90f9a1ecc37987871d2e2df4753c40b08cd3a5e01280569d0b3a947438ebf07920f1c6898e9716f634342a383670f461e9c3d487cb0f821ecc38887090f0e119425b816102c6044c0638c47012e009407082fb014d39ee73d8cf917ce08340148e769cf73a1473d812f1d4e042c5db4ea7820a2fd2745cbf3020a312a73dc0e31d7a3a1474580fd1d82093473d8ecf011e1f3426d82370e723a9c0b04e8b97de3a2c0828e87025e311a760cebd027239ec74387cd0e723a2c26a808f02c23aa611b8ea786ce0982745cd1317de3a345bd4e859d7a0f241e38e8b025204bc742854717ee39a46274e858f563a143c98bb70e0201e2745cecb01c63af4760824d1d163a1c767836d1d9a136c1f083f71d4e16d47548b869da308c442a4ecf9d0e3b341f08ea70462215442c85b50ce93b366928bf31d1a2dfa765c0e31d7a3b041e4813909aa39ec045808f1d0e1f3401d82370de61ce4130836702c6031c76585470f561e4c380807917e93b2e5fb8b830046015a753cea717093b2607e8ec781023b16042803504593b0e62885b518a53a5e75f83c91d2e344a760c3c91a26397c5f74e8b9d7a0f2473d87cd0e72098413182370122004c00d803f1d1606fc75e824d0f521eac3d987930e9e1c0403c8b2b038a0c9c5e54e8b8a8e3a2a75fc1ed0406082c6e28c9a9d2f151c74b87a49d7b082c1048bf69d771d4c3814cf5818e015a564c10500f1038e564812907b204e40978cf51cfa312c3d187cb0e220f1c0714eb9878e385a75bc03f0119399e73385469d6b1ce41304eab8e4e1f2c39b4e85878e399e73387a28f071f343c14e8185ca21c2071c2e5012e038a67ec0130036)) (q (ReplayFast.packedGroup 6 0xdac26d835d01e603d4144845305e11c9e76583268e2303d4364c01901150d761ae8c0902122ef21aec10502223182193c0fd0216372c60b426389aa04e4743808f02ba05841aa82d706d60fdc3648de31b69080e05980e307be0f7412682631ace25dc1938d5506ba3b1c1018ecb022635b4636836d0ca21c4404781290e951c4611b8e8e86bb0f746aa824d182a082476586751ada19441188858864f0f741ef8d6712ee0f2410583271d960d742a387a30f4a1f2c3e687110e4e1ce4765824d1d8e044c43b808f02523b0c4be4af98c821a4a4beceb918e121de11b8e7b18d50c9e10583dd07be359c4bb824d12fa00fc743808d025204dc09782311d9619d457c8587064e193c43b814b12010c9e1e48d59183231c432a832695f308c476688ff13960524180899695eb19542a3497d84160f741ef8d6712ee25f457a8b9515f22e9257ac20b07ba2bd46048c1915f3131c39e4af584160f247468e610c9e35624bec5b50416093476849779aca3b541e1820b09b60fdc2da824d1d8a0f244bb8129025e25f45988ba5168e193c193497d841635a41b6864f1d1a1d2c5de4977849a3b1404786830492161c118836b08ea35a443bc20b049a0db4327899b13a627041c586a505b2273a131c0b309aa04e4047808b008e0fdc131872f10df161c3cfc44b1d5a36d23a7c97d12ee1a944bf4263816613543a781390116004c1fb8263008e01240478e87049a171407183df0f3e35ba3d5c40b01511e7e05984d5010607b411b80e307be0f243d586550a8e1e943e6873904c202cc26a824d06ce1e7a3d5c24d160e2c241ba879f82c6034c154824a8e9f02cc126874f04621e7c0f888548f3f135409c808f04923bdc1b582630e5e113c093474f81c60f7c6b780b304c6038c1ef8d5d183a0f2473042638272023c26a84431bea0fdc2588e750e5e0d8c131420383da080c6e28cb686bb193c32a8d5885e70a241ae82f28e7b0f241e386551d411cee442887d0d4a2202397c08f0b0e12c2341cecf011d0c9e73e854684c71b146f340b381c602cc78c41a98272120a059c0e307ba0f5c12680b304c606a409c812f18ae3b140848d3484c702cc07183dd07ae09341e483c7035204a409c812f1a82315c76281f11a6a195473341a98166038c1ee83d71d4a022c0478013046e3a9c0f881a90792350469a826318ad06a607183d701660f7c19381a90e5d107e3418d390ca2107a397c0e307ae07c4059808b00263a9c04782371d4a0f2413087390f9a1e9439786830a8d1cbe0f88f170e130b9462d46838c9e19542418d3c835302cc04580131d4e023c12480e307ae07c41ef83dd06da06a420f44838116011c1b4c4d71d6506a61b4836d1bb208dc12683c90352120c2a3441f8116011c57d8d4f09ae1a2475e84b30896107a241c7a30f961c9c73d8c5883530c04189884710e2217411685870b0a0634719887710de20c443686170d0606a43cf818e864f022c0098ea7011e08dc75283c91a9a34ec62e820b04c7195474d40b381c60f741eb80b3025204e40978c5703e22ffc08283c71cd102ce07187ab07ba0f5c74380b30632098c0858b2c8633042c0878bfc84c7098c18c810b17fd0c6624184431d220c9c18c44838216300a193c1f10792193c2a38e8d0f5a0c9c3a9873c86d705840ae82d707150c9e07e81f104c208dc048801901ea04045dc43198216301a131ce8706da098c5968b8b172604447488b8884c70c641b681f1064e098c1b58e8d022234e21b5cbfd180e042475e844f17710c9e5ff8e8d1a81098e7488c071d1a353a059ce8701c60f5c3d581f107ba0f240598b2d17162e3c1318e611711098e74383c91d222e4c3278e5e816702cc07183d703e20f741b582631a6a2ffc6a086551d19098e07180b306d60f5c0f8824d0906300c03c87010f261cec3a8826104c608dc0df81c501223294009801b0e120c9a241c0e301660dac1eb87ab03e209341e4848307ae07c41e483c70c9e19545fe8d3d00f23af438086f9089e1e4c3e58c551e1e1cbc3888f0686d70f5c1ee8d3f07ae1eac0f8824d09a2110c7488e7506d62bdc60180790e021e4c39d875104c2098c11b81bf038a0244652801300363c6c193436b87ae07c412683c906d6120e74685470f4a1ea43e687b30e721d3c1308263046e06fc0e2809119fa2f321b5c3d70c92193c78140b39d0e038c1eb87ab03e20f2424180b3165a2e247308b8e8167038c3d583d703e23a1c24183dd07923c2407187ab07ae07c4743848306d20dac1b683dd078e1c2457f8af515f2300c6a780231d7a01e422786f90df6316c3e587cd05ca1c4437980b30386364257fc0e307ae3a34600470987ae3c2c32a8d4689070db41ee83d709062e2c7488b9289070db41b383dd07ae2bfc5ff8d411a8a3a3401184dd00f2192418086f90dfa1f2c3e087110e123c7c62b81170892120c33c815f080a024c06380a89e3f0f1c7734aff86da0f5c26884431d2239d46a78c0715fe3a3478dc6491ddd1eae1ef83d7180a042c1e483d707be35341058c0507ba350c09c8e871722008c03b87010f261eac2a284f30dfa1f0438486f90f961c4439d8e8d1cc234ec1268f1b04c2098c11b81bf038a024476e8ca69e3b0fe42f84f1b87ba0f7c1eb8d4309a20f1c1b3830106263b9c62e81170cf2057c04980c7014d) (ReplayFast.packedGroup 6 0x10541d44f8183e614b473c8ebb0ed93dfe102810d0d193df638485f10a660f527bdc7630f1d3de629687629eef157c2b186630b953dd62f5841c9ee700740d04f718a0e098a7b0c205038a3d840d44f6f85a60a7a737c205038a1d2e73c874b1cdd3db639c8f6b83e601da7b4c12f01213d9e22885f09ecb1c241ea4f638252385e07f8e168df700f4011810d0df53cf6297821b1e793d863a58e789ebf00e42838d6c9ebb1e3c24c4f2580663c927adc1d500cd3d66331855c9c8f0efc2838e428d1b00ac0b4807b077336146c742438b6614bc0228033077e3c941ce806b076a03440678ddf1c8e1a341218592839b011401983bf1e4a390c1ce806b09fa073428d83b89eaf1b847a74f558c220a7a7a9c2211b713d46324855c9e9f1be403d4f4d8072141c1d14f4b851e02ba321c6370d2d0d7e1af86430d2d3d26272851a9e8f076c4154f458116011c1614f438dfa387c74a4f4187f2107279fc52f1e7b16cc2af4f3b805e020a79cce6d07a13cde220876d0e36037279ac6111c693cce74787809e6310fc0704d8181a23602785c43d1e151e6675d807487731e641dc4f2f89321e443af4f2d8a06158c30483a29e5718243394f298eb21bc2793c3fd013d3c961df804500d13c8e37581e49e431a242564f1f812e040c06e4f198c8e0bca78bc12101093c4632685a90a953c3e0b481e49e1712e42314f098dc21bc402c4f038c1a142a76dc045003d3b6632685a90a8d2b261b38ac88ddb14ac0b486ed0ed93b4637387a29d9f0794398876c9d9b07b46dc4ec78bce3ab2762c16f003d3b0e1c485b704f53b0628085090be13ae62278e649d671a2436d4ea1819e0752730c033008a3982747cd7f087e3a3c06e4e9b821a01e2152c2a50fb53a3e00686e69cfb102c2344e7b887e3b9a73ac02300e939ce122808c9cd311043cb4e13801e07926d5c20d1cf135de10687ca91c3080473c47dd848a023a3e9c04b01211f4622284470a0217c23e6c7390f9700a403b47c78c860d7c56a41d5839a075416147c18096022a3dfc03903411ee600481e48f67104c1d4479b807e36aa3ccc3f91aed1e5e0148e128d030f5c1f4467f83de37aa0f0c61f03c1189e21a88e0831f18640c745118c32144230ac6150c4d185e30b8680875b185c33f43ab871a0eb21d3c38d074d0a4e1c683aa84ff09fc14943a9871a0ea220fc41f0eaf0f5c76c47498eae1d2239ac7570e6917463e385d0854b1f1c15247538f8e1e62376c7530dd91cc63a987308e4b1d4c392471b8ea61c6a387c7530e1d1d8e3e687628dc71f34371471f8f9a1c7a3c9c7b90f351e363e987d08eff1f4c3cb477d8f261f723a8c7930ea11dae3d9877e8dcb1f0437247698f821df23aec7c10eb91b9e3e586e68dc31f2c37047678f961e322e8c7bf0ba10f463b483d08ecb1d9c1e847638eca0f423a1c76b07a11b9e3b183d0854b1d0c15240118dce0042371c6e300211bb637680108dd31ba400846e58dca0042370c6e1002118b630e862c9ccf1b4c6df4e39880238e26f3c61f1bcd37c63108df092e718744b94db18c3a36c26d9c6211b651a3e30f868e85ef0a2417b42f585120bd234bc61f0d2d1a4630f86908c5f187431746298c3a18a234ac61f0d29027e146809e853f0a1c14f451d8c421472290c6210a41146631085189aeb18846ba451b8c42146a28fc6210a3d05d614581748a1f188c287441b8c46106a20ec6230839108631184208bc7178c73947b18af2126c3d887918f661e42709c0ff012e384c03d4e61877e01aa719c039081e37d628483a28e13111c3844de381a207540334db5825e19e40b0801901360dcc1c180891b2308fc16147b58f261ed26b6c3c5073d356629582011c81353e33e85789a8b110c2688e4c99fb09142c84cb7808232da67cc20100ed32de02182c298e3080403c4c618df23066100807a80e300940384bbd82423afa584c42700ad2bfe066877900ae1bde3a986f68e071c0c3a9877907d11bee03a86fb0f9a1bcc038c0cd00ad01be037801300e11ef630386708e8313641fb42f18caa11920d4c03d1cdd038e0d480e319fd069e15285d10f7a1d02071c0e307ae16ac67c419f834e005c0cf41a98352038c1788d3f07ba3442123c049048e02323cfc6070ced1cbe1fd84548e1311142f844838016038220fcedb07ba0f7c6a142f187ae0f642d58d248353038c09c81a90e5e0f5c1ef879f05e219d420f808f049207c40458013049a21641188ea71bb221d478885a90e110bc6071813903521cbc1eb808f07be1e7c22184d10b1612c20d4c1390352120c07182f107be35220d4c0e307ae06a4178497d83ce25de375871890ef1b6c76086dc8e271f3438947a5837e096a3cfce0d1aa11cbe3978d130b5a34ca397c5a90b56345a388c231034d0bc61788d1307b634c2178c59f0b563452101c44f02821c42071c20301c60bc4397474b8de61ce63e686fa8e5f0f7468242f1840602cc07182f109aa04e41fb808f01161cbc2c380470f3d1c9e0c881da864f00946c842f187be3422131c039073d06561448194840702cc07183df07ba093410180fd04c61c9c1938ec705e204bc39c8c15020a31b239cc12f0e72023401f874b02022ef23a5c20b020a2d1c638864f1d191ce6105812f046e042c1e48c19177a193c74d42f181fa023c04582490032))) (q (q (ReplayFast.packedGroup 6 0x8a40424f2f807a105479783a89e0b35fc6d480df1e0a078a87ac1f50b5614ac1f58ef90a8943ce26583e6a0830ef41cd418fa082063a878c3d30a9a121a877c03d052543b61068076a1d713f4281870908fd43a61068e76a1cf022c0b1804700920dd2872c0c30839438e09787c0a1c30ef41ce479988ca1e643c550df8c12104286ec1390f81436e332856486ef0ddc0e7827ca01b110c267900ca123424403c47338e6607a27d2c04d1f49389601480751c4a1a02173c14101f5069e17381a687db132c1f650d9806e0e8a86bc9bf086626aa86ac3e703da400a869c77507cd389e7138074a1a316b41f750cf8ef20172866c04b0769432e05d8eac901b20544058425101940de81b80569f4f004c7d350c987b616941f44e2b804638aa863c815085e203a862c01d0345430e01983a28deb1bd437e50c1841e01ea85fc4770c1219ba856c4a506ca1a524c9c0650789263e20e862693173b0477848f9862a0c6c18489d486230c444c188f905f623f24c1c31105fe0c144c1498187b212fc1f34901812e00a485680e0863f0a1c18f890113160c3447c48fb883a0eea188c8fb13020c444c74901863e0c1c1828900863f0a24143899313020c7c47d50b785120a1c85b509fa13e2f6285ec12306891e863d0899b13160bec4c947a18f42263c18389828f430c0418989808e6b1cd43d050bb8b0a0eda85cc1230cce122285bc1230702199c1a150b58b5e4152859c2090f2d42c605f801ea15f144c1dd50ad9cda42ae37f807aa15318441504c7b842a084c63d50a7a14e33141078c86a14f08241028c8e909f2144427842910ad429625f90a387b20fb2850c20d040e082c5e44a1f8b5e157250ec7450f9d28661e988e38c42187c2c7462791c6189c50c842b084e287a50cca1d0862288a313c4330c4e10b450c509f882a2f7a84ec40b2125426e29283db0dcd42662d583ea9b771a246dd50978252104c24e5095821a2f4a849c10d20da42466d38462a11f1dc41f4508d887a0f643b1508b86c2092a844c4c507cd421e034806b035a3632842c02f1fb50496092821d0109420e11b897ca1030b6c0ee4e599cb201ea83fc1170cf141f61008e688f3700cc1df879a9e3f10fc78f507b88163c2a83cc71b0f1541de097808aa0eb04bc74350739c4a0faa838c52b03d141be1f387710e7241b6014810d00e941ae01e83a8a0d31a5434782a90baa18aa833c58520cb06e428d5063889e03da31dc01f1cb606cc16146398c7218ec1ea50618026006c0d2505f8492417609b808ea0b708e40f34de789b60fda319c04b01190eb631983ac8d8b1b141b185871bcd41662bf8690a0af16ac34050558a5e1582829c6370d253a1621e8e84a0a3110c1ea504f8056084c03b504d8b661642825c6890b2941261b28696a08f192423f50458902122421d864920871b9c3d18546a08305ac0d581e4a07f14bc2ae4db5822e36d281ec443095d40ee08b8449090140e675d8e4aa04b008c81250378ef20f9a81ace1f00e140ce01e8070a0630f44817cda508c13e362b2855f0c723e32816ce01033d3d5e0fc81691ead40ae01480ff012e01d437c86fd0eb23ba41d48fcf085602a2814c13901153f46785843d1fa1409e2f58538a04b01dc80cc73920321dc41f3502388fe40862998531081e407e20685f0a03300f437c86fd0eb2387c80c501d82d21b8a57fc02515fd406e06680a8a033015c21583a8a02f0e2413e5015812e10fc37647258e4a1eb2809c76f07c91de637b8778a02304a43ee500f8d1212ca806c66308fd3eae2838faa82ff05a40bf475d8eba1dca7ffce7300923ffa805ce3f0eee0fa2804c0230a8a35f403b50078046401634090039c4a01da79bc0971e6d400609c87dc9fff1f741228e450706073c13a47cd87d21f343b84ffd89ca0eda7fdc4cf09093fe629785929e733ce40704ff7878a36f27f2c2391fc93fd620a84989fcb14ac3b6871b0e623f92399c34d0e653de61ef8f788287050c0454ff389ca17c27f2cfe501b93fc6226844b1fa53fbe27481b302e93fb629586e68ecb1d743b24feb8a561d8a7f4c52b03ea07927f3c52b03c91e6e022879a9fbb00bc7ee4fe5801607927f1c2bd04953f7e7ef80a89fc3121424086090c7217c27efc00700ad3f7608d80809fb70884041476b8ed61d7a7ecc3f908213f5e6e985389fab114c2288fd29f6f0504227808b011e0f5400c82411f6e03ea7e9c4fd0a0617c27e8cda507a13d763898f5c9f9f108c1d44fcd878a0e727e5c41514250046736801091d700dc4754fc9836a13b40ba479b876a1e6c1db4fc7818610826c5c5251b153f162208fc387c21b9a6c8c08b1b2202327e0c70f0f1536461b08d909b0f00c401f8d869f7f10047564fbd800e02a27ddc23701193ee609487c09f6f191456a4fb5888611fa7d9c44101b93ec629681e49f5f011c02482c29f5b00e422984511d820e8a7d5c21b033d3ea63e380fa9f4f006c0d14fa5809e0b0a7d1c09701513e862978d949e7b141c79e4f9f8dd61ba27cec22101093e6e77487149f33081403b4f978c0a0a7a121c2d503b1073612181cc9f2b04e47434f93848e39147434f9189ba12127c7c5331f1b14c42f84f8b8c1e0a8a056c28f01593e260198507043607441d1819f0342184400d806701a20a7a7c3c75d0f093e160fc8e9a9f07) (ReplayFast.packedGroup 6 0x48a628b83baa44f04047735225852205f2911c17109e13b5e2958ed6a44306fc0d1521f898a0fba7fdc4431ff548762928546a4370284370521988820f4219cc3390345426e21f909a9fc70ae47f152179c7e152a79cc4411e7125f64be80daa42b0a1c14581a2a42708dc90741eb85c607aa908d1c90edd483e29581fb1e1d483621f810907a1482e2ce8ceca413169c67752078b4a35ba902c35b049547d629691f4803b00740ce520386c60d5436c520184162bd2364c1410d9203ea8ffce39003d36260fa8d88a3fb08dc31951fb8e4a15227a5cf4b034944ee29287710f5e43e42bc867b227547e633e8a0aa3ef112407b508b8f82422c31951f5847215da8f9c03f0062396a8f8c241011e0d5c13c4f73802a3dca0a1c047028547be21f810708c947b61be8346a3d70f4c2b051e9809236428f3c04b0f8204d46c851e58c42188c8f1c04b0775478609780f6a3bf477c082811118cd477e62281071a0543c62b290f10ac547761ed85a107d932460fc81fd1921476e120813701112d1e21f843d168d47661ed83d91aad475e1ed83d7170947561eb83d916fd030612291a720be14bc2d98593018209e42f483890d25474e10f866d0ac9400e80183e8a3a318841dd51cf843e45027d8c1691f6147362ae83d308fd472e1ef906aa3930f648e3c4410dcd47160cf906104d602327e1c43d0a5a3f0a7a2c1cf1e89470e21f843d18ad4706146828901f146fe0a0808aa37b045c09786c90cf146ee0e980669ecf114c7b351b987a6158a8dbc771214546d6305829ea36741cc03a51b180ee0f6c38151a78272023a7a2c295033d09de7228f448183091429791a71ce6164c13b8279011e03041b282d51af546be1a080e7068d46b68be817ca35719b40918e2c9a9f0f846a751a98cfa22e287fc4e102c13d5e10a90fe9e5f00ac7ab4ae18f822b823aace030ea918562fc861481c307c407040dd820e0372164c6b30591260e1ee8f2e91f323e44c1490181fe2402346c1f30d1944f626b913c8797003c1e54c7b841a31ea3a0c5c10e81469e122904ca34b180c31750b989ba42e275cc1331d7139ee0818e7aa3470cc46fc51a1806e0e72854c2d12151467e05d8e0e9c73188c71c519d8a5a07a245fc8bd110a1acc45f519b86fa09f28ccc44907a9465e26a8d9aa32b112408b84849d4319b475051938b3e15da8c8c43d0931454e32285389c0f381c2c74d758062454a272c4e51ae9463e22184d10901463626483ea9c870efc721436f8dd60dba8c5c3c31c8546262238fd2a30f0f5c8774ea18892047424341d5822a0bac09880f280df01bc0348ea100d501be02180411b02075403751858266113c08a80f4a30708a40415181899a0fda8bfc22d1b7145f6390872aa2f70f6425d83e6a2f3392c37b870f1fbd45de02883c4a2eb1fec216889aa2e7180c3145171881a11ac770516f87b616741f4516d840240961eb90248b230e3421e83dd0dcd12962c8859506ca14dc2528692a2d700f47c15169807a1be43ac8f82a2cf118c1ec90d39b4a434a8b2c7791d29458e01280cd1fbd40e6262906d021a102c81c5161877a0fd278cc033077e0e72078c0f11e31457e6e98f2aa2bb0fe420d515b807e3a1c01983c307e6053c0345159887a3f0a8abc20500f53ce6172852d1e713b160278ec49f070f747c14e0b821a042c5ba47558d2a37cc1ac83448cb318d432c465781fe040c6064615862e150432b45f78bee0b2e165861486df1c0403b42c9859217d4180863506de1d5432b46cf8d9e0b6470551558246452a8a9c1d1034145462ff8628a29f0d8c34a514d86b60bda80ac02d2029120e300896c83cf36a46bf81e703c60f3c24140dd887e03747088078a297199c2425149859e183c0c982a0a28f1814169862e853b0b4c302829ca28b16e46f34df98c2237e28a1c02b03f238a28a0c66d0ac138560918e14876303141d88e0ea27f180c4b6513d8d1604ec25840e1887e0b94070897720b51b0e1b686510d853fd621e8ff4a27712dc258510d805e4432163c25f058e098289cc0291ed544de26283eaa26b05a46c74f9980563e627b6cf6d0ee144ce03b87390ee24322895c443225544c6079808f05d6092a897c04b003d44b64b68164a2571334258512999ea4142893c0350446020a782c43f05ca03840058f04a24b0124125432386da0c8a82dc52d20b5448e02587c1076a04a420984989d4b13541f9457382723a9214dc2d10535126e025877709361ed41e78572a243091475b511f887e038277dcefb08c944761228632a237181471a4f0d80263c323dbc7310f6d44661f888aa8a33139428c511780b63bac05351158ee21ce4889c1f900ed39c600980829b5b36b403c43238ca20c8a1e6c37d1ce10f2e1e5800d079a038417291118e32443e37581e8825b047c10e807e81c30b9408480e08137026c09680f4a21b047c03f40dd820e0372885c4652213369c03c51078a0a13fc2f847b18116023409482370f6115ee839906c89371ddc3b787b50ece126c24b8129082602441dd82370a1a15ea882c14b0f81428e25d90a2a2070e041be85caa20300cc1d050ff8caa149472c50fd85a2034a288c4e30a2143ee19a8674a1f30f6c2ce83ea9cdb0f6c1f442998342067c0b882990be10f4629581ff05ca0f443a18e6d0dd603840059070a1ef)) (q (ReplayFast.packedGroup 6 0x4d2e28583a2a6930a241438a45148e29249a3c29105ca2172826c2450a5e4132713c0291c4d3b6e145828d1db54d1622089828d93113c3645311807e4c4248bc917060e24329a1ce1b1bd108a6114807ea38311248e053419afe447a94acd7d25294cfe2808538a67b199c67f52b5842a4ad299dc0391f994ce61ea9337883a4cd62f39026a6673d04243451b89d6146a998c60f0be11eae00587aaa26f38fc3bb91369b4f369c234532f804646c2996c00100f54cae10991b0a6531e042345327843a3eda992c4f31fed46de84691b6a48708746dc504785a2490a3cac03d019a38aa2a1ce3300720e8c27985010a861c2482346ef8dde1e5427d53238b3a2e9a990c3a51ebd4c7e3248468a63b00a4965531b8cc647328c4c44523111de6038877922dd4c6680c8076a62f15bc7d8531581fe4c2e04b8f2e86ff1c24267847f0db6103434285f084f319941bf8279259e1b7c11f92ef85ba0772953c36f1665467626290731d35448617180faa22740648894d9187be10548b5867d0ebe1e4424b476585c64c2a27bc1f709ed1c362e083f689ef0b9498544f5871a10f411dc76522d5069e32692a68303087408c808481330a440b4802d0e1a1c1439186eb0dc206040be920f233a026404a84f509ee07040e3823b034d361e087865508d12c0e30582a286df44841b78b191b210dbe6c891e515be36445818b1506de07446c885e10bba174c15d8f4d0436141c7c484111ee60df4336924705ee42f2581c36f1b2223ac5418d870b3a14941c68f951b222c3485287710ede1ca48468759238e2c0c7c18aa523c2002417182012339361e1b78d911b0e0f0c57950859f1e4b4a1b7d1211b222c648428d9106de2a0a842c033007e36442f085df0ba60afc16090850a1605d486c801f08223f7404f436f9b222ae40158d911d6e4bbc11b836e9b2300fc9888d90a22b00ac88a89809b2300fc0198d9101153d762208f5d1c2d4c4e0868e9b26074c0c37f53118066396a24ec3df0cfa130420a849ca61f0414860c02b218125de4bb8ee6a5b716f496d4f5b825239a22b4c3a70ad242926c8c03f23b604d47ad80d11b214c363d18544937737540ba8f75077524963c0907a86df14b41b78f0e91ef249447b817b120d26164c2894702f626ea05dc0bb08414c2e0b4919ca6131104080930785ca44460b4852d03ee444477353058522060277ccef9252905fe0fd817ea607369483d530194ca298c16152cd80624b3297fc1f717cd4bf61ed83d9182d4bee07f8c40a5f307e40fe8c8ca58b04bc96252f781fa41ea47dc5ef0bc623ea97ac5330d214b3e10f92ce84f3087c2de82789423284446f8433142d4bce0fc8ab6a5e303ec07a811515a94bbe0fc8ab8a59f16f4967411d8cda0472976cd851f614bae333811ca5ab080496a4def8bba37ba647c201191d037e08580ff167d036e06d80df001607a61e781e8991f07f464752e9812646120e4c1cf03920b0a973c43f08cd06de31d81b70585014e0be800700a6029a5a9c1fd16a54b960fe8cfe8c5b18b43678164a5c70f1c1e48f06a5c3194474252df882a4b76260867d14494b6e33184dd0db540661eb9018a1b7087c86d52d987a6121a647c1f9191d308e0fc8c22a5af07e465752d583f2326a5a9c1f916a54b4e3368562a5a32d640838b3aa1e319b4878529786fe4a5a967c37f04f94b36143828b033949ce1439272a59708048d852c985ca41c400580da84f30dfc13c467b8cf61cec35386ad115545f68be817ea58f04bc07d52c5822a056a961c75920d54b0629c83d4a57f0e241c192bd963a2c847224fc59f8a1dba95dc45507a94ae626e8db4a56f483c65e52b58c9e48727a2c2171e894ace3da92b18eee45ba957d213234d485e90b8700a55b369423352ab8bce19ba954ca5914ae0b0a953c5250b36150a952c4db09094a8e0858d00a543042c684529f8c3e16522e1c3f10b854a761e78460a537193c45b521d8b36487294cc61d0c3e1b7294bc6670db54a56292859d0a893d5e0888f569e9f0b9408281e71e9d4a4e15580d2823b112408e84849f6b13347da529181fe01d2947c5a71d1146c62ce91b08f671d643d98d44a51b03fc7e28f4e8deb071437a8f989613472c01e8b08a5173a445d75289807e46ec7c951f7822e47da8f0c11708924782943c10d250b193472c528398aa39a469a521ba436015a8e3c3dd238d4a062cf8d48a4ff05c400f527d852a0b0a93dc29505c149e60918488a4ef081464d527581fe31ca939c2cd058549c61ec8d6aa4df012c1db926d8c6606e48455263870e05921e8c71707a13a9e9318ea6a4d7033408180a89da713442218ed2a4d30b9482d526785ca194443a52658272024272ece5d0a95498e0099076a4c314ac8e4525f83de32ba92ec2e51009426e75684b4a027131484d859d07b6404a92dd0a524b31d747c152579df20f9292ac6230c3e12ca929c24720be0a1c1668276a4a3082c32a854aa49f08e429681691d9d49363b8917aa4971d8c3d74e9182723a42924c65502121192923c12f20fd49161178346a4873cd414f860b0911490671c83baa37700c406891baa47f10fc1e8523d86aa092a91dc52522b148e617582c2a46f14941ef86e6a46b14941ef8762a4670d6434a5231887e3faa917c66122513c160848f04a45b0f54915c64505e9) (ReplayFast.packedGroup 6 0x36943b884671fe63d42191c481195a3f84615843f06461f8c5e9810d0a96202c3ef824d10de32ec10680791002424437c86ff046a12dc3738da508ce192429f864d102232fc3068689070205948c6c96d0db13f862408cad0fc62f4c0868323049a3f822a5c481195a1f8c5e9810d0fc62f4c191824d0a9630ac7f0cd950a5e08bc0f988008a9710142408cad0fc62f4c2a586f900f22ad4106802119760e8c2978f119fc20f522a5c481195a10fc19187df0fc62f4c4378ab9156e1b9c29183d5231a13cc7f88cbb041a01e43808e3f1e2232fc76584d71946203c2d584590a95463620283a31ca3004c81447e39b960c8e2408cad01fa3944226844f18561f8c5e9811f191a025c8c682f505ca447c38c8751064632fc76584d719461314435518d83e2323285ac4c7225d3ace26b8eb29fc32ae455b8ff08fc7120465680731ca210ec1e980fd049a2ae455b81f300f21be439c87710fc63f84115833d1fe63fc42ae4ff390de16642d885af1946463465f4fe19ca21204656886f15722adc7328cbf1fc216642d8918d19453f8655b8ab907a63fc42af4e65889611341e986890b5e42d42af858f0cbe3fca3f1c86f197608bc29587e30dcd39462408cad01fa39447f08bd303e6399403c8ca30e023bdc1fb8e3f197e16642d88cbb0c9a37a27f0c24d0226047c1ea8c2b191a14bc91582e503e208b44234e65890232b4126807303e639942648ebd197d399642883d50a5e08ba728c0fd049a21bc25b84d709aa32fc65185ad07d61dc439c8e5117a607cc03c4e51823e36e41ea852f045912062b98443049a2f4c0f98481191a08ac1ea85d10a4614dc65d8fe1197e399475c82f31ca230aa7f0cc8d0c9e16a40148e6289031344221824d15722adc0918e2d090219b43338cbb045e32fc2d4885507aa15fc29a8fe107f212b2745ce8b20a121be98b8cb507c232f41ec8ca310de012c31983bd217742ec1fa5171881e45c29a4ce431e063c6298bd0dd10dd4c563e083f309464332979c2d701a521be64c83df197a0f5c65192f307ba32d409c808f0d06050c43752f399320f5c65183dd196a4a4e26a83f6a49f3654615522d820e39d28e0c3db211144be08391ef0f163aec55a807900462d741b781f3190943de2d883f69fb30bd4323922c97d3008c03d44ed807e02420dac1b509da1472507c1ef249d24363018fd891f31b4c3154311862223e4486890305fa2412486c30f0606243205cc0b9141e28043558a36941f1aa43608a0e81731af435d86a3140902de05b80b901152ed65f48103176940d634d8882a05719ec4574f318a6213c2783c2bd252539ee05e80e51e4d2b662d38d0a957b02341b0808a9577141c3df4ab5820e01d2416c401017e027a398c6030c55094e41e883304a620b238dc71b0e623c1a556c201265d2aae10087ca9553012c1db401182d20b9401680970796004473d4a8da19216943b890030e5200160028d8e85cf113c144828d05cd2a2e336927894d300ec11b9264948f047c87b48638522218a47dc1f31581214e145828d225d1f8608b91c08e970a24143821d26c90ec64358861060e22b2149c1131d7d075e15982a726a2148410d81de80b30a4c47d8b1300b20a2c146801f009600ec98885db05660a9c2f7828910a61f840eb935f1e9a3dc49a883b103da10448f08d450e96292c52280df23aa40ac71347e190a60164145828d003e00ec98882870a421f844178aa90e96291c1488a4925e64c54522485380b20a2c146801f00964c4415982b1054e0ad40df85211552214c81292a890a74d6c55e452185160a1c28381a280b30a2c146801f00764c4402c85211b9a3a9c9ab8aab1b962ad45458a4701fa0b9404b8f31206a1c52290c05905160a3400f804b2622176c15385ef056a29045378a671e9a3dc41d8841101a603346a287f9082a29e202cc2a726220acc0bb81d705160a3400f804b00760a1c4298a4114de29a401381c5071a016441786f3052229b4979852114c5214e15382b302ee075c1438ea723062a349a481c510a620bc1488ac690a70e344294a8d95762b645464853804e0a1c41780590de60a445488521812e4072149c8fb16260a2c146801f009617b41598aad052603042909367005607e442980770e021ce4375877115ba4c5c34053679ea629fa149cf53052629fa98bd317162d0a4e0f68aad005601dc37e8e1f05160a3400f804b00760dbc149807114950a4e01580770df21d6438086eb06de0f5c14990050a1a413480c931714b52ab67a9828b051a007c025836f26ce07b410d8a67148e40945565367a6a22ada9b2c37d067d014e004805291f723ec0199363854e0acc15882b525514bce144828d025e045407948fb91f600dc53f4eab9d56097a56cc289050e4d1a47dc03925e623ea554c1f303f22aa247dc8fb00722b0437a8ab691f7004c8148e73056a23ec01080770e721dc43ab83e726c612fc56c536380424c6237ac0cd0de94d86117882a960f08e458345d188863672203c4070ba14d7e01c822526a14d76283822a9557371c8c18aaaa02b0e341eb901490bf217c433830711054d6e52581c515594d660ef81a2a6af00dc11393509f3f3e7c8385355806e396a9a9c40509e64362982c169005a4c129a8c28b050e141c0d2534f8ede4222966c1d125994d361f3875d22d5)))) (q (q (q (ReplayFast.packedGroup 6 0xb227bcc38d1ef13efe0f791349d0313fc74048f985b223e23a5c11f0e95148601c85208f374c443cd4ed38b7a436a09dc13b1da502fe05f8fbe95ef016457b47b187c21ec224dc3e10935402e01291169fbf00947ef4299a42a0a627f9c63f07a93ef637e8e1f1dd23ef402a4fe188163bfc7e0926a9dff131477f4fdd9b9603f40924fb98046406473a4f918f8e12ca7bac4bf1a093db61ee8441252219cc37c848f25853cfe1ee803d0fc712fc3f14f21898211046c84f1b848e417c13b44d389a63412761c52507c2464a75cc38d246d3a9639c8771243d331610081f319890fae1f584051df9395e01f8e571f253a4e2d283db1d1f07cc8014e8182e2144c7984e658b7a198c8f586609ca3008c80147f3819a1fca726c3d7206d049601284c5019a0492708c5eb0a1537862c78e0715f132fe2f585d7082132f61de8ed4997705749798160996b083493b4cad821a442a651c2012625326608890c0991b00ac03b433986720682642c58706c61a4263dc015003201aa638cc7b214d2d76102820d195d28fe55e824a94770d541b08162941b22fc5068a3b147e2d72506c6a30d561a745064a3f8d7a1a9c51f4b5d8d461a6c5044a3f8d6628fa0f5c69b0d4a280a08ccc71193207ac6518119196a456c37b8b5c98e307ac65183bd03d6328c08c8bd2985741b408693028def00f48b587610dee01c25e9d0cd00960edc1fa87c1011a030c7ba906696130de40b24ab98b1206e428d41eb823232d40f58cad22f62c245e98ab91b952c2608c8cb503d632b421e84bf21392ae63b8878303d632b408c92f7196921be72183bf008a3ff49a441eb823232d40f58c2b097e21bc6e68bd3156f03fc71347e3a4b20f9a339c0291c2e384494841eb825e2adc339844907aa148c3f18119196a12fc5ae83ef0ee6387c3b887290fa608dc038800903d6478255bc7e3023232d425f886f06de32147ee8bd300523db41f547e3956e32ec2d38cbf0b561f8a55bc4491b3a32f42d085a5197e1f8e6428ab9156e4ae2339cb5d023232d425f886f269a3262330c6631f21181e9a087808a7f009490d44e5848a3b0a13cc2e320b5049620591788233139413c8ca31d4a0ef464c838d024a2f4c7ca8b5d0046046465e853f197601dc37c8759246e472c21d841309aa393229fc4e5024a2f4c7ca8b5d004614fc03b456fa0420f5229fcf9516ba09e46518ea5077a326401e812517a6008c08c8cbd0df21bf43ac8e1f23962c2402b842b085a13541fb8895115616ec8b944e584f2328c0928bd3040207cc65d9197190909e60928bd31f2a2d7401182790ee21ce473a80fd04064a446154279823232f40928bd31f2a2d7401192cb197621bc86483e707d2477464284b70b3232fc13c8c8d1f6e4be461580771e9e1be411b856f0eb218cc8778c9887db01141db84e500d50496092811f1ca20202191c71b0ed9049601b8dcd0232020c0f68125264e46fc0a086c9009248140474125823232f42968cad191a30ac04b82e5234e420c88f411b8a4a167c90041198646321408c80fd023632b41f68bd30102049400a8c8d020230ac240c13320fd0fb608d8cad023203f41918c8509a2042c646837d02c204cc07f8c2a823704641918c85212a03f4042821d021e323208cc323190a04646f08ca2823312045e98323190a2ae455b8119197614bc11085b31e7e41542e8863907aa181c73292430ce504662408bd30646321429d81190b32169c65f811b195a0fb46dc821d1bba436431c8dd687db36e4262821d191a195426b88ac82371a241918c850886133c08d86db0daa11fc1c291a48237133c2218f2115722adc91786610bd60fe428590d8823312045e98323190a046465f85b710260fb4656812520a2046c6468c2b24563a021f6c52b10de490c646865503fe402c2a3411989022f4c1918c8510de0464656812520a23234291864f03fe151c71f877707d90466437864d09920fac3b887831c3611941e7843f0a8e30ac0f6808503fe046464644818a7e30ac3f18cad090232ec75c8c710df221bc2958fb91d1d1f8e1918c85090232ec75c87e3194631c439c87711fc21be46bf87010dd638fc29f8c2b10de2ae455b844304023c6c2d38cbf0d12133c749812925924a5c6464f1b87d637a425b8f1a9fc321bc2cc85b707da32fa638cc7119753ae67f08eb919453f8664c8481197631c41c68323190a21bc37c87390eb21dc41f483e70b4e12dc65f852b0dce10ec790841307523d4601d8e728a7f120465d820100f21ce43b88eb90a7e328a788c14109613ae61918c851bc316e494947e38b72458229fc86f07d2169c75c8cbe89030c8c642852f0b661204788855c89030c8c64285b30c9214fc10f8c8d090219a432f85ff195a32fc3f18c2b1bc20b9489788710d7621ca3f1c3231f6e3212240c52f249e14fc1918c85043e323424085b30a5e0b942e886390ce61a2403c85930df2152e11b81e68a7f19242408323190a16cc2978ab9156e3cfc40088550c0e0f546ca85d10c7239946158cad0ce632fc89783370d822122240c323190a16cc29781ed20aa19242408cbf25f219b46568d95185644bc25b84c91b36328a240c66525f10c8e55c8ab7090232b43f18bd3021a152c7f08c2b087e0c8c29783d51fe214fc03c81ed0ac6399432490b5197d14fe29786ff0e72) (ReplayFast.packedGroup 6 0xdf403082e90742018c31a91270be918d60fa8bdc80c70a6c031832f1095018617480630742018414d832f02b2212c1be83310666195c893830d0c69195e1868c0c8c6b497c67045f583ea07ec64042e982b20ba222cc35706aa13b2174c07f05360cbc369829b06620ccc186807f00c60e84030829b06620ccc4448809111e0534198832905f20ba42a0845920c635541f98d3906fa0e0426181f319c91166039845885d322c443688210d6217d431a82e9143a196222cc65718c901fe302829b05a201fa031c29b05a2018c302807f870218aa031c06305360cbc0ac86d280c743f43a281590e920e84030829b065e0cc4031807f08b233841008bdc8e930a6c198833306191d1616880d305360dc40a681590e920cbc19883290666019403187451ee6381407992f7059649ca3a2c29b065e44340ac83a100c20cc419986d3061a2d743a2474987020a6a3a2cc0d040e2f3a369c85110ae10bc42645fb86aa18ea2f9c449088a027a248c3ff26650e860ac83a0891b07cc49d43a1a1fa0a6c1988333091242a4197803107420f060e58e0487430a6c198833306520a1c97b814d06e236041c091f7059749541d0406180c24bdc14d8333065e46e4198832902b205341b8838101ee0b2c93983a18c3a188c2468aa116220f041d0445b857e47a222cc37d05350c3622d845880c343f4030829b065e0c34854816f00620682186c29b06660cbc186852f0ac5117608180ff18210f061e0845d01ae203c358881688bb21d4358886a8783207c35888268743205443980d710490dce5ee81ef179d0c3614d8333065e159419881590da643c415b8565029a0e04881856307e60f4c29983c120b212c418680bb101a116c6a942cba37212c2030c2d10596018406942cb85a20b2c1b990a8859743f403283a085370b4441482cb05360dce0e580d285973804165430d891602ec24642cb85a23e5c165830d252e21cc0ac9297085e21aa186c2cb05a20dcc41482b702b2446c1c58699029a117422f85fb061a18d432c87d50f9e1f143a2829f0c1e0ba4248842f126e17dc4a14491829a2092174c34f05d111760ac88ad09220b2e79a889902b23cd444a911b05a20dcc41482b707161a640a692971e6a1174165894113ea0d3c06b830d0c6a38643a487d7053e17cc32c42cba2361174168837310520adc1c58699029a4a5c79a85f5126a1a6422e85f505961f0c3c688690cb30c3432c4935926a25541a780d7061a18d488b8658a237446c0a981591e6a202e40792f91015431e66181f51a0d20a64148f35245205640a9880b0f76431a97cc42f10294b26358869f125d48a6143922905760dd2823cd0703e22f8a56cc44908fd20a60ac80fd24520d5c97b92971e6a0b4414f8e01208e176422d882901e6418c00a80810a1e1234682810b181120a607e904705364a445da445b81fa4b2422d481d821e33fa248c42f1175123656c84911052123440e435d86ba3412979cd0b1a0a130c67f4491891e1244451522985a24bcc9394f4f83fa3d3a71ec04f245138d64948d758d5e1a6c495437385a2034c71e82d1053e176404f860f1c6a0a6c031805f06e635d40c3801e9c7b0b4414f85d305364a5c79a8287029a054c7d680f69c0b05bc0d04bb59c0a2ed408692fa976b38145da46d38da61eea71ac29b1e6a38d43078e3c95b322bc44d8495103d24c66838ad919fd24b630e861f0da924a6494892d0d4624c297bc61f06b249ca979c5d3053d381608581011c0935d61688287053e034c2e98d8102de35d24bcc69b12f14b2622f845d11294b0e1a98ad4a577012404552b9804638a294bc2d106a60a7c2ea8ad488b3116c40784591015116e40b889908b622b2935c025081649aa948c035010149be01f8066a3031104339512b8d8a49ba85dc58704953ed629b83d49d0b19347424ae1807a2bfa362c04b217618ca266c4cd088604e48c091a722562b843628fb48d8f14bc1238245209a37fc04785930d8e15722ffc6291b6217fc2ae52818e523fac11c9277801e3fa2555c7391555496631f868ea1a713148698468a49f1a2c1b084b0a4131f04904808aa49b337c0e28b96a45f1c4c39492c89bb717546ed44e989d205d24f3c9e705f6280a915c5eb0bca115290dd2ad0f51482e29584f587ba13d2277c1750bd6179427792baa413031421052079a160b9463b51e782f604628e3c71b0f591c960bf87251b1115467f8855107a915362a683d4990b135409c8143011e0fdc2578c851d5946fe2c9858f037214728cbc7392499360e1e18d82a32745ac7c3907a9fc3025c21f80251fc145e69a08704a1f313cc77ccef921f1393601e8e4c84930924048513587fa0fec07c512f8dfa3f7e70f8ee91fbd32162f3844b190a12c2257c4af096611346425117943a38626f5c58d1b65275614382cf0585190e1b18642863b1aac51c430b863a0c2c4ea4bc78d961a5249fc48b1c9124ee6f58bc6927324e44d8893b092a270a49cd1171272123449f5117891e12444dc430f85fa0c5c18789da9793341c64781fb1791442e27e8f7c9e130e3401e8f089b27009c6c9406d80660efc022806ca1b72ddc85ac1c5023133160fe8cc483d71a9c0f541d78072075a853c38d238d42562d59280a12316ac90350838b56482a82ac5ab24110dde10b8376a06f47948f342c98692)) (q (ReplayFast.packedGroup 6 0x4b1a139c12920f9088e1118a7f0bb617bc01b82731ea623ac0408287051611e4208428b81ba0fda143c5ed0bb64d2a139c0370bd2176c14482871ea61d2c6e688eb01022bdc67f8aeb0cee2ac4089865505222a5c17289da84470c344758a7e81bb088c56080dd03de0464139822301ba07b415982a703be0672139c22301ba07b447d8f3b14fd088e06e82230b7e1484139828b03f62a12145c0dd044616fc1458272863f29fc145c213162509ce29082230b8216fc06e81ed04e62a140fe831f1a0d09ce11185c10b7e17a42ed828b0cde0a2c29080dd03da1b440ce82730446178c06e81ed05120a1c19f8475044616fc2dc85e90bda4b02145c52101ba07b414482870c1e06741398341040217d20cec28b050e00e40ce460f8a421b4406e45219d9a0372111c60f01ba3b341118af701ba1484368c20114cd148606e81fb15ed0c7e1be85208447088c18f45f583fe29b218fcaf701ba23ac1008a7e844703740f692cd03ad037606e8223063e088c25345e38bd2176c2df85c10ce114862f485db05120a1c1a0833f024619ba12ec4d102723a62111c53b04ba037411185ed0bd2148413486330bc617042fa8b1d15ba29fc1c686d1042e14e456683d5256a10ec91b87a28da314ec29085e30bb617b428580dd04d218cc56e85c1163a0ad4158808d002617a4111869104ba0e8c1cf8e0f07e2469c96f8b0a8beb037411185ed0bd2176c2f788eb1b96142c29c90d907aa11cc20845e395e214ec06e852104d218cc1b7825d0bea0acc15882a7056a178a2fac5ed0bb6086401b850b1ad9148606e8db906de097415982b1054e0ad429085e3a5524cbc53f452195e2088c2f1825d0a4a14ec2cc85ed0bd2148427987cf0a720f5421d8add071a48dc9864521854e176c06e85c10c560dbc1598287238a07742fa8521163917d64e2894b23ce2622290c0dd06de0acc1538287238a077415885e9044617043488521138e26348f3894c8a4303741b782b3054e0a1c8e281dd04ba19f4352828702322c2c26a8984863f16fc589430d80b214ec2f685db0e9229fa12ec223162d03761118b1704460acc15887d5158217d406e82a70566077c290830d0b762c7415885e9044617d406e85bb0d222b0412e811881bb2c4c15882230566092c75b880915821664845808d011e004c094831f0da229fc06e8a53160e36ac3808e3f1c9e3624279880a81bb10fc08382b104460acc1258eb7158203743eb8a5a81bb2b041118dab0e020374375800b1b1e2c5a368c2231582202415882b304963adc845808f063e1b42405c28b050e211412f9221045d1b4615982b1054e0ad409c812f153e2a9c5229301153a2a4c1f0843d071a3e0218fc2b104460acc125908b1d6e17a42f6853910122b0415382b507aa10ec224831f154e29149808a93080236aa18fc8090562088c159824b011e17a42f6853907aa202c221908b1d6e2b0440d85c50da242dc118831f1599206e295881b216e171240dc289050e08c41888a4914da34145638dab101b429c37c480b8892110c0948289050e048c23a814904621e845368d051cd22a42404c2230bda17a429c83d516260ac411182b30496023c0468013010203a421d88088faf1f5c52548098562088c159824b011a004c040808f01fa04a48458ac1162e2b7455187d7871a0f7c7f247d584963ada3e7c3bd15511f1673c8d7d1b151e763b98e6c8eff138c39bc79d0efe13ea2fac22315e2016429d85c688033ae437c425d8446166415982b104723efc125894512a236a42ac8737129e1a8412e42238bea2c4c15385db044616dc98884010bda17a4159874b11d619c40ee850b050e2c7456681190c9e2104432817b1165088e988840105660a9c0ef85e90bb60a2c14482870f8a00d40ce82231cfe2b346e58b010cee044c32a8ae715451f162f685db0e9317bc28590d91b9a1042371c3bd1b79183e29d84a68803100430785b91581183e988840115e22b042cc85ed0bd20acc15885b7048a40043ee86330d2604bc28e85970a46183c52b900715b9183e5378a7914c60e349088680880310042fac53b0b62129e02c8af088030a9c12682b32622077c2008039094d10069888b130bea14ac20045f5854e0acc12681df05160a1c0d184a7861a4d82200d3110b3213cc52b900914fd0cce6d4920e8663047c6e5430da16a4d8a165c5571b710a6e1de912a83372c742618b0a831700a480240d990ca0bec43a40d78dc60364838407f894e2be2030c8ab115a1a6c457405fa1fa0564030829b06620ca419982d1029a0dc41c08ded2292066c03f80d700be0b2a06bc489033645241c9806a80ff01841688ded03364524307829b050e01fc2fa8393008601aa03fc29b00c201fc0ac838105a237b40c5819b22920dc40a6833106520ccc18682cb01ae202a165c28700d631ec0218cb701e64bdc16540d780be1d2440d8897112a21a406b801f0852318c20088928e931d24455801f10d6207c21280d7113610046314749884610bc44f801f105a100620090630a1d1d1607f8c368da74b648a046598d3a24ba32bc12909d90dce1b981f303f2320231acbb303f230821d0cca703f23012030d0fd05360cbc03090a90c220e8414382e90beb0dc46c083c18bc21042174c0310781018614d833106660564186806080c707d449d40618536) (ReplayFast.packedGroup 6 0x2a120c0c1811f6d1b2e1ac8bc6893f1b2c24f44a987fe12a204cc1fb013128662ce913a80a728646d040018002014a54fc02925192a761f08f38952735fc7824a9180524a1a542c3e31c9129e6015932a94df0e3491a47e18fc236d2536c21717d50ca61a982cd06520e2a533c2cf0541298e2958ed11dad296e1558dc094a716ac4e24a49887e3ae2522c00b02f91dae0b481c51e11065e2268fb4830f061c0cb801e886f1dac21b49179772040c5fe49099212241c357890a9223245c17d83131221287621f81031dfd274608a82028f93045409990628f8716ec74e47938b4a42923c6d0791c2d18565cd8e7316d117de4cd8dff0b1d173e2e785f713861a8c4df45f78d521aec4e845cf9392273435289bc89f346846de840509e63974233417982f215042fc85f70f921f0c3c9878d09f2173c30a49f59bca10c421a89ae93b7113c78849d386ae0d5404742c58232086c6a3427f858a05ec13f49cfa34232fc781479f8ab61e7a4e3c47d1bad23e630088f8938b1c0c03c499d9f5e024224fc49f05dd266e2c781b90b252666283855e931b14ac38086f90dd649dc3734989836a007a33fd17d1f7d1236031848d0cfe2f52428c1ff218d2136428884c842310fc08482111cba11924c2c52f11c625563848d9c92a308942b2494f87e20e7a31ac225210903fe5178a310d6627fa056c0ad01fe18d45a4494d8db241240b0492189ba452a436c603225918d6490863510d9251610090048c6b0dbc31a493b915a22ac359887c8cc341cc7cc46359276198431a80ff005203f44a2494b9e3210342078e43008a0efc019844711623b6c7fe85f0928b31cc2d5820d21da250c38083c907b20f5c8748e3f0a8a19242798e2d1c86312a4a1c5ab041a400a4a0cdb122e60e8a49dc0ff187124de1ec8873897e0804714466181fe042c62180fd01fe248431a80290cc221ca49acf6b125f1ce4491c771130119868d5866103da01dc39c8771130231aa330c66d124646e496985650cc214bc2e54923a35607cc03b87390ee2248c4c08aa0924700cc336853b00b22224243866120420e4c8a08e570b9521ce07f8635235619b407e853b00b200a40398a8f186e0f6425f8e2903da2224243902110e5248607f80ad22b62d220ddc51f1be206ec04648438cfa210a47dd1b9090922c63118621076522268c491b88f3b19b433385c4815b18d407f80ad0f3a1bdc2668c6a815b02b4436c0ff18b11e7665e8c4c8c6b043407f8c62815b03fc056810d18c509d651b8a390d662812056c0ff10da31d445881ed021603fc436888903360334014807301fa0f6c13a8c2f263a30ec8d58745097e0f9c3b887730e0e387c038805d000e06fc056863484eb09d4014879d2596341a3cec1ed019a00a47328d0b23ba1dc43b987071c3e01c402e8007037e02b4611427583da03341be88fb0cda47b485e879d04ea090417b85dd0bce17542f28f7c91f700a49658c728f3b06fc8a4805d23a6387c2cc879c916303fc4368c75019a00a403b86fd1c3e01740df87390ee2042c07f886d111246c48ee8c43187249d49678c76911321ac63a40ad9e9a141c20280ad033d21b606680ff0052042c43680771c561ce480c803b0ee2222437a8c4315462a9408c8c4d1c6622c41e987090a0222ce289922291632a945518d9d1dc231cc206928f217231da44cc7091dd922267398981186e110c93288758b160972436c0ff021601cc0f681f310da14bc0608c2f10e718d428392d290db21b425f83d907ce1dcc70f8071007608047398c3a90db08046369001187521ae0148e9290d31694747486586821e84661485190a2266c34d899890a31a9c35089ce909b274c4ce86b313a11b4e33686d2908b3fc46ce4829859a0b540d148278a5607ec2a24825856e0aa40ef44a989524392410d247025e0064044481f85ee0d0a40dc44322a9202e73f8de71e2e004c134808c9013113c07a47d7897610f48b34577877a15da1f6c03307d91f566e990d88f9f10641dd479188960f523bac775125e1ab449047758d4e1afc491476d881a442a28bc639217d0ede8b58f871e15013e0278517076d1d7e77e83e48ebb18241fd84108e973aac7df4749a3fa36ba368d02f0f511b1e2628e288c57042c713460f8a5607fc57a460588f211cc23e8eee8bfb14bc2d991ce89d713ac28e45f58b7e366c12286330d8d00160f980051ed517be2cc83ee8bdb49fc2f845e39bbe0eea2edc5af1d9115de98a8bd28ae30b6431542ef86b22be213fc5fd062609fa169c6051edd039e07382ee835f181416982a0818b03148584183835e060a2b5d2591c0615822b4c1f120b50e9e20a83cf079212fc2b48791092e15ac2b890a50eba0e9a2b4c41507921d7c3ba856889ab13046c8431f8a4a13d2143c52d07be1db20cdcac106de066c56080dd05660ac415382b522c20fdc56e92a9096e03746f384df09aa2c0458e8b0b050e36444c19011162d066e560822300e60acc15882a7056a2bc402c853b2552008c2bb81dd02320c7c64687010dd6484c06e91a704f62c2c1c483d9033638a22bbc2230046016406e82b30072214c72d8add00760f5c10092cb1c46400c58b81bf0b4e09143ee92bf04f51486295850d07b616742bb447580460c3655a828d8dfa0a2e7748289812e49aa143c43b087e10f454f8289051a))) (q (q (ReplayFast.packedGroup 6 0x8147b0802b07ae1ccc87989431e0a4a2c5d04793823208147b0802b07ae1e4c3998e29098a3e546a9479387ae38a42628b968ed700a44a1473387ae3972374c0b117c202c408c86e918161ccc6098d451f2a104c32b8b328e6702c43748c0b14fe2a0c1d2848b082a12fc32b8b33006600fc7438f93026e3f1c068889b00ce13740a88db7183e2f4c43d889f0d4e228a374c0b107ae13141f3876f0ee61d9c70f8d9316663e547438c1302523fd232bc3d71b263ca48354615820e388a2edc11125c1152e29785da890308bc4d1428181622cca128c3d70433083452941e7878a31ea0e0c48109a204cc83180bf1f21035e21e84bb1df6428a058cea71b9a02c2064c5ad1d1102c60648db90162035c10c8cde81af035c08c40c98162318c1eb81c10b560fa43b78771019236e40f68dcb023e03f41c6852b2392079c7ca8d0483cf0b94917865703cd093e1268f1c838302c406b81c083c72cec67041c19dda046206bc0b118c603241b780b119be05dc6dc8dcb023e02c41168d01019200b46dc81ed1b96047c07e80b1071a0a4412781771f2a07a46a987931ab9032601b825103c609340968db911d607b408c8dcb01fa02c41eb802d0a9600f40648c41052201c406686f30de2393438387591f9e02aa064c03d005a0f5c1c6809702d2035c7cf8f090dd21bcc3b8828105ca071c0e086eb00ae45bc56580c90e65152e016838d168a2dd404b816905ca41c47cf8c8d007618520f1c2510162078c61a876b1689078e12880b107ae0e340f1854b0ed6337a2a5cb6916b216ac6b681f5224e0fa42208b750ede2e5408082e50a96469a0f1cb970662078a3b5cae120ad094601b80b1071a09440968fdb1b7223ac6838c65173207b4657803d004a025c17281690dca0c8637483cf221d094601b80b104a230d46328b45230631041908dc718510c860f8802502d20c82128c0b11ab600dc05883d7071a460c12881e30ed62cee6e38c808ed700dc8c181e31b8e322c08082e520661bcc38987291dce248421d8d9d1961078e012803d012e0e340b4876b03c509465b48b75020207c46e38b59005a0a4412781e91d1e0fa20f4c291005a0b946ce905f08763764372885d00760a8c81485d90baa11520f1c6e919861bac17286e503ee07a2058c0b106de02c401b812d11d609446e580fd18da078c0928b3a98db049459f41e3806e078c1288d911b9603f41eb865518da13cc1d1840521a536466e580fd024a2d2a0f1cf53016302c40f182511b213a4e29192009b23371c1eb9127188636446394da1821e0492058c0b103c70f5c0f18c38816309446d08ebf01fa3e540588c6a9b4309446d08fdd1675368601683311b7207b45a48f1118863a4c6c94321838a0c846c9425187ae078e6d0908882fb05a4016809705ca447c14887190e461bac0be825103c53ce6016901c9e3b0cc48bf4f1786de2e5a372c101012e05a417286e50e2a3b9a788d0b518711f8e1eb87e29e0b17445cf4f018caa4a7490044e389c6415a611c10918453bfe2db904a89c716ac3b8852b1c36362476b81f50ca61dbc3ac87710e52138c8c34eed9b8e356a1c2c3f907093b6e2978f588ec71bcc38380aa81af05a40fd852b0e52035c3b1428385061cca768c2391fd1088611080c09d930a440554eab805e00fc8438eb69d2705a4190c3210de536664718d9907a93a3e5cd85a516d1399610d8f4d0a0e103481085630cb60e12363c3d70d8d397625f8e289c47169c7114e57902e2c0c4014e23899246ca710c63908a9380622284471fa63d62546c1f3151937961b28dc189562f4a0c5c5ab03e6062a6dac771000b1ce4394800498db14ac0fb8c6c9b431dc43c18a1c9b2316ac6be497d85ca25f26bed1370c1d35b62d58feb211d25f604b897c99cb191c17a474d887a12ec232472d9f7e1cb46d28a1c8e3f0f2c9064657846e195a190c71f2449093e17281690ee21dbc38f874d03ce05f41278320996f3efc646c6eb256131ee719839f073a140444c4c6da3f64c12617cee90155308e296843f05ca1c6c14346218c424a7a610c02722251cde1e291a089c7138c39b818e981b141c2b2473382d207ec2958733241d299e2628a6695ff008c0f9931894cf0334726474b807a2bfc34042f182220bc2370c6550a8e1cf492b46d5878a20d2343c5a5073308e40e281ef0e950e160d0819f02e218442f8428587ba0e3429682392496353a141c283050a1b821bfc61114cd06c60d88dfe80df12dc29d80590b7a198c27e8503125a1c2423f840d1fa60dfc810856103da121407e8399072601e425f892d07121b7c36d862f0d0e0ab40378f41173e008c80c90cd1a450dfe496837f070a1a1431786d497d3183478e42118caa08425eec57b078e424a511ca230d4e28925ebcd0d0972343a3ebc6a10d4e22ea058c40b0fad02ae058800301552f5619a823097a72be47f98692978f00a4056807a8a43012c31982370a420eea5d9d0b519cd2d761c086de963b008c7108be8962f4b5c6064b13a3461b62588c2af23692c1e1728c32960332440fb8bd695eb4244573d08319d52b3630e861f0dad2b1e15682bd03bd2ad675680c309612ac610a8f00954f0d8c85d492183e249a240dc1231241133e267881a850f0e341434aa5808a0ed2551c36f16ed0c2e18b830a9543040c7f04a858d32) (ReplayFast.packedGroup 6 0x1ce43b88681128a16ac5b64945831609445d347e38a0e1f8a3ecc7d901621f2c10080b08fb3062c058825122722dba128c18b159507467dc80b083170dbc0c5825103a202c4014810d015a042c6618cdf0892206c82a894484a3094456081d10cae1f6439c8771158600fc814928919ce420c85247d98fb202c2128c1d104a202c20c5c1d1031602c2434c12306e2057a0e8c36f03a221a467548a3821a356a374c111198507461b781d10dd2159c02c80b10cae0f8c28388691146042c0568cc3023a172c3f148a38cae3d3428380b11c4a2b0c2cc85a120423d6467748698dd202c41eb8a8c83a3016432b80310162228c07e886903a2086c7d585071e9a184478682e9082217841fd80ad226a026c7c48de3247121a645186e901620f5c014810d10d2337a451c0510162228c81c8f1691471ba40588e250b4a228a374c36f0dd129de81c80b08dd301643748d6f00b21ba402c8657162a4a22399c10d25451ba653b865701621ba42838f4d0e6638049504a7787ae195c05886e90a0e3d343998ced1e9a141c0f989c5163216642d690211eb235ca399c0b107ae14bc6ce907508e202b457046e981621ba453b87328dd3195c7a68405016229dc71181f30dd241d48ef46e980f23aec6ae86e91c95388e53b86571c03141c11282e91b2700fc51fca3f011929de53b8656964f07cc4e24a77a512177453b4ae18aba158c2cc81ed1389264e2708e491325244e3ba891294ef4a246ce8f950bc241d422a4a6588220fec6ce4a43821627124a8c83b04aa21f23f1c66d12a1138e01c81e683c3141c2b140b18fc6138c0f080b12002304a3f1c1e109c63d443f14a418b5e3b6a3d9ce3300720e8c911901e89c71ecc52083a507c6138c32b8051007207840588ae120ae2b0453581e69483195c0588a4323e62902521c1e10f66138c1d2865701620f5c1f1838d14863e549449075167229ac53284411ad9290e01c8a4303cd1ece2718657074a0f8c53b80511ebe1eca53bc05909c607841d2865701620f8c53b8b271e9a17448ae8b39082a12fc6ce846b11352ce653d9288965f19446834a75885a2232271c0b114ea302c0588be1074a195c1f18051078a3dc459781e10ace05dc2714b2f8162306a593c3c51ee22cd253ac0b103c2195c5978a7515822bd65359289164d29d62d580b10cae078453a83d7071a0fa43b88af5007e3a1c83a824720be46ec09a923126012bd62d583e915ea1dc2597c1e1074a195c05883e300b229dc7b883c515064a2253bcb35150e4a2253aca7714ea2cba57ace1b0a5635b40fa8af51db210ec75e8b38965f4a245974c87887e49220f0c0b103c2307257acb2f211a2cc24e8c0091da11ece05883d7166a00f437b8071182a1ecc37843a7822a0bb407b41e183c227441d380b106de306c599859d190d0e9e1f185c713a202c41d28af5190e2ccc7ca8c13074e10545df889d017e491a643c0b107ae1a043b7875920d6104c6a28c8693a302c41eb838d1836302c2ce83e920261dc43b78bbf1c36183c7e18beb13a2304a6c8c40d1e9932de00a90c4967714c491141e1967607820d2c1a5158e275259dc0511597195c140c3e326410786140836f1f2a2b2c05883e3074a30745f08c130b4a0782565c0b115962cec1404acb816232dc5658c1c996f02c46054993932636dc8ba88aa838346ac08b81c099630dbc5af4c8b8ee21ce46bb4a678cc613748f5892d20461582363cd451c1e403208ec4dd023909261b28248890f2224243465781621b1c32b8119004e322c5338c0a9917322c32b803d07ae01c4378875920d6104c6a24c8b8cae1b1c0588c879e7e304a641c097020202ba640c4432002469c12e83d504824bd2610c4432002050c6a2825d18420f52620c4d721cd3086756863f204d2ec622383d496b3138445446578cae1b1c05892a68d8f04645ac81f90cae00ac36390251e2d2d660fc802b07ae38a45ac8657074a409425b824d033612fc265836f14b22e7c5d581391a8a40348cf90e696b307e432b902503f200ac03b86f907ae38a425b838d06de29645d38a790fc22ea45a4900124c22e7a5a8c4cb17611de6224881a874f0f5c1c684bf074e3f141f346e99aba3e5425d8d668caf02c432b86e917c11cce81c8ce28dd3195c3748ced0cae228c32b8b590e6630846418b51007a008c80c807509a21de4056810b190e04746614c218cae2d646108b6c8e672d6432b87331e7e2d425acc65716b23e546734b5982321cce01581f90e65195e32b8119040a00ac5ac85a520092d6632b8119040a3d8401586e917521ccc7ca8d668caf2d6408c83a50dd202c41f18c410b4a32dc60d865716663e5460981e1882a12fc6408c1f0b9619f444e81e11171320626e86631136457420d844508fd195e2d280b1007a195c92d84131a8a304a636c415113931060588c1c96b3046437480b1181602c41eb84c507ce1dc43948fbf18392b2e1d38aca96773e546094acb87ae13141f3876f071a4562529c61108211e4e79491ca8dd31ba43c98ac1023200ac4518ac314a633ac29785d107aa339c22384450e663f4c0f6820f25a6330a529c02b0426401439990551d22339a451d03919bd1e4e37483d7023200ac7cc82050e721dc43c988a32622401439990f3128616647ca8b0d1aca35a42978e011b39228e7cc87390ee2)) (q (ReplayFast.packedGroup 6 0x30608c892b00a603245c080c1019206c2060c0c1019224ac8f28d9d223a17442238445173e0f64015853b00b22db47e982051482400c2d68baa819309440648af884a30304064825b23ca44746ce8447088a094429d805917c23f4c5208c1f0986033486790d084b7032406085d11825032606480c100a6096c1ec85b31b3a009c22284470a76016456f8ccd1fa6081425590028b670f6401385fd15563972255c5ad1b31096e06480c100a6174469140c984b6030488e852f07aa17442238445161a14ec02c8ce71f323f4c39c8a410ee203246b4425b87b2009c67040c1823224ac6f18b970ee6445449580c10ee6378c2558d530c6608dc1b98e790e02393c2d984b704b6493466f8e011abd096e01585af0d12276c631924d19be3d3c12d8d0106ce199436d45b38c6608dc2f744ab8b66354c1228d9d0fa612ac7fc4e018b5a36ba6f1d0390ee517be015816903f239e471485ef0e011dce6058de30362030488e917b0ee6387c1288e949bc706c429783d51826113c68ccaa1177d32b620984968bdf0f24791454b8b0a0eea0d8c92b1665030657c81b100a624ac5be80c10dea3322060c02b0a5e16cc122859307aa03047008d18818312fc1ec90d5018106c657c81b10a96131429d805900a614bc56f8ccd1a463e644228fa10dfe1ce46268da50ee247bc32485ef0ab9152e6f18af88993081471441b19c0e091429d805900a6152c26485b30a5e0f5406081b1087615740f68cac9c0f10f425d853b00b207e42d9852f03621574656c64919593806255808e8a97348c2a58d2e9bef24bc7cc4de389760f648a14acb82521e5a495c24706de14bc1ea8acb12551b5e96788e50dad36665208d2e95572aac5e581fd19112aae0fc92fe87ff2aac22a83ff1c79365e115856486430a44085832099c307e472e41d980da0764156841c961312ec21e8efd21452bfe0298d1095f3014c5fa4ae1877e3c94730804f1b19287604b8a1c8ebf10f4087875e9597091c82f90751f2a00fc7439311006604d445181230be6007c0ba84e90bbe430c13b8d8122e22c22495c52f07aa41d47ca803f1d0e00cc09a88a30be6007c27490c308e22ef449546578bce027a204c6570745101e2048406943b181c50e4a458546184428190c2925708ac2b147338c7237da201c6a712550c8652280ae805b00b40b482e503ee1b9404b8320832b02b4985405388060884201852f0b6606548e78052832b014c39980b118b22b2c5da8127080616cc1228ff9032a02c492e8cfe959714bc8288403049a066c1d285b3048a3fe46ce852f036229042ae8bd308e20d941d18013012114fe220853e8e6711246ce4403880602c439991f315e64a22399c40300a636747438135048e417c01f8033262217cc00f817509d2177c8618e451b0218148b88e1c8dab02b448d4403880605dc05883a503b607a436a44038162100c9908b568a7f0b94480440380a602c41d2852f1ebe1bdc8288ca083a3065c6cc4075823e33fa029c0b11a6e014c297853b01620e341d281d10336335c2d98f3d01820dbc6ce81b10232087c5c6843b0aba00ac01e87330c9201d40b486f90dfa1bfc70f8da50a7e119a0d8c5b3048a3fe429788e31b3a413442281e70362139457c4053849a14ec05883a503a201cc565868102323e6437e86ff1c3e36940298b8d03d206a2029cd9d087634dc29780532186157c2ae8405045619243328461098e352a029d311007e00cc6ce84fd15c2014c20146818a5e1a046ce4ae18a5e367498888e30bee19047f88fd508a92b2e2d7853b03a214bc1ea80b11a9634dc21d84c72139010e15e82ab0086027c31d4aab88aa13bc201c403003d1f663ec8a779e563d323a5c451056e436432bd0df0ab90ade7ea83d483a3074432b8245056e16e4046808f00261d2c04087e182960fda3a5c36f166a1bdc8008c148caf074415b8c1b0cae0cc41d28d071d4e3b2c82f8c850cea37643a58b990dee35523a5c74b175e499c5a5474b8dee359232bcf3b0786462c75581911dc50ade0588d468503436c66141e985022e320e8c1d1044217d415b41d18a5e0e943f08d9d03a216c432b8d9d0a5e16c43a541d181620e341988cff03a23a9c08c81e918b12516281855b0546089a32bc65721b1089e420882f060e20c20e8c22703a1228e277801f0806027a3f0c52f056e16c46ce86810fc2365c115852f0b621f842ae8d9722b6367434081db0cd6199419a811917c22ccc60f81c5107a20cc31486bd107d1f8629785b11b3a0e943a5c5f703ce1d2a3aec25116651d2e3e1929315f11a062838f4d0caf1d742ae42b781623002140d0b519ad094685a8be083cf0adc6ff8e0683a3062c6dc8c02831700e47a6852f1e5a2992058c0b10d0245b40c580b104a21d2c0f381d1021602b46838449103635bc2d08d7083cf29dc6ad418b9556016453b8681031602c432b83e3074a0a043f080ad03ce228c122882083cf00e46708ac503cd1f8601183d71c4e33ac6ad8b15096e40043f089451ac91d2e3a586809147228c0584aab81622bfc34049459eda31ca3ecc52f044a26620e8c1d10d032b2c55589450a761a040c583d7074a1f641f3916f097e30845d14acb95561a04126819b0cae062c1d28a5907c6138a555c7d907ae0f9c34084c51e2d1f663b88945155602c2340c18b0fb2) (q (ReplayFast.packedGroup 6 0x6d41ab865b0cda2c443d9435780a6013403b853b0626018419485591e9a0d9c0cf860b14c90d4e1fd83d4865314ec029804d0626018403b8f4d1b3a18e423887d886270164567406180c23e54189430b94a632da0f0c13921350186030836710b90186030807706260134029852f03c200fc6ce8447061615740468df115be1eca185c4ff0a0a155c4c241e180ee14bc0f0406180ee0d9c02680530a5e3d342ae917309c239246978061061624ea18ccbd90dd2332218bc0ad17e2040c5db431590ae216434d885a862701341e286b486170bbc2bf42ff852a0d02026c53b094e01dc02691e51c6601dc0268e8112a9013603b8e4700990b2e86b88d681d728bc0758a3080bf017c16586b70d7a22ea165c8810d5e220a026c2cb00ee01341128e810a5e0d9c2af856301ba19ac32e879123ca17c216cc7bb1b6e067a165c2d900ee01341128e810a5e36748f2845108a6075c7b3910705950b6603b804d044a14bc1b385630cba21846ce42d38e7619ec81586bf11790b2622e82c881eb04bc07a42c9815a2f12128c817102a1abc409418d916a22e434d88b6830721f445486ab115d05e635d86a91179013603b8dc70099054e7ba8cfe829b0c4467f40f990fe21c418088b6809b01dc283804c803b005400e40f181e203e418a830910cd03e642382ff109103c6402880105fa201a077c8f511fe096447e40eb8d3628ca026c88d00ee197c026863914ed01fe2d9807f0d7a1aac45e40c9863233fa03fc8b50d4e22e2026c52f00fe049c02680ed07a9013603f81270192197c0268db7104a370c03b852f0ac614bc0c68d9501b22f4c3eb8d0a80ff032432f804d1b6e370c03b853b01d61f5c3e3807f176a0b22075cd0b061603ac4038817031a0c4c401407f9b6e20946e1807700fe03dc83191b917a606343eb80d91a1503ae685830b100e205c18b880080ff01dc2978563104a370c0c68d9d01b203bc6e08d0b030638dc3eb405f916e22d4359887e809b032432f8077108a01344b9873300fe054c0a6815906d60ae41ac835300be094465b80f280ff197c026897300fe049c4228d9d01da14bc6ca807723ca013432f815501d63cd47a640eb9f4e203c30985830bc501fe02680770192197c03f91b9033e3dcc1698179176a03d407c814f02661f1c3d0830b0ffd01fe026865f0a7601fc5da8973059233946ce407f8cbe14bc6ca90ff1b3a01dc8f2804d0cbe075c09880f101de370403f82d11f4a061a03fc65f009a053c4b98810809b211403b84a1009a1564816404d894201dc064865f00fe049c0a480eb009a15c43018f4c81d746e40cf8f73065203ea026c0770cbe128403f812702ae14bc6ce8d9501da114417782d901d637e4026898e85b3197c1d8407f894201dc064865f00fe057416c8d9d19ca127c6df825085b3228c22784e080ff01dc064865f108a0d5c0a8838b059a0b647d38d9d01e201fc408c25102660ec64088e490761204668592f300c109465da82508943197c250881102c6049c297888e9023049c297885e8fff330c68592f312a220ca0bcc8070ffe204440b881510021acc0bc44a182ca056c32f8d9d09421382399c5590e66067a452d03917c1211632f8077108a40fa451c0f501ee0ca465b488f9b2a1382446ce4700ed218622a83fb1e99197e03b8e470cbd217e07483d48cbf21742d7865e90bb14bc50f48458c721f6232fc6390a5e0f5403b8e8111c61f6432f81d71b463d3235acf7100ed03ae297818701d60f52309c0dd1d0214bc3098f6707a903fe07f86b5146a1af450146b58d6e1ad43578a0090831a7435a8a0490332444481890b060224123ebc8bf0fae40d44404251900a205440b825110310b264028815102e0b244034833938226fc35989948e9f1d3c4bc8974905f0d945e944b58832112c1dd8583096901fe2c1807f0775203e06c882e8d43223c446869b112109d640b92c9101d07ae13a81eb146a1a8450048318c464742417cd0b0f4319ec45f477391b2272421689b48e97132c2628d5e8bfb17f44f389f68bfb17f4189830713dd17f64eb830113b916ce43f88810d46221206cc85f01b20c04189885c86cf141c03b430f8172373c51786a713fd0c2e085810f1821088611087a10616278418189f084430d9c18787a081933cf403bc07701922bfa03bc0771b9a0882255c7d50e5e4362110d0dd009601dc9aa80370441032603b8dcd01910ffe2058b08859719ac2b142278c8e2b52064c0c90231088675382ca819301dc52380c882f745941f740c9819205ec03b853b00b224ac0298adf108a3fda064c17b1256014c5c0807702f624ac02983ff1b3a33dc1108ccd038a33940ed8dcb1b7220c44a280c921b220cc1fd91a308aa18e411343ff9d4e01da165d1e50096367478d8247055a228a12dc7231dd20002128c69b240d05ee86e8077006e012c0bd8d9d07fe094416587d484a301dc6ce817b009600dc1ff864123ca14ec02c852f1336228c1568f1a82f724ac128825b03b616bc03b8d9d08a2113c6dc855721b2392427084110c2205ea12dc0770a76016429788e30e9636720bdc861107605ec45242519ea601de03b811881830b8c3e440778182014c03b8d1083631a642704077818201dc60040c985f60c044178b03108101de49580c103f22e34495911d018207a40158f4300ed) (ReplayFast.packedGroup 6 0x130c118406187a2150c020865d0d4e2fbc10680608d4f10540fa89b48cbb0f4460081ed0261184e88482f0833b0e4c309865d0d4e07b4106820b033a301c53984c319fd1a9e1c985090a0213cc6368d17159e2fbc56984dd0e1240ec23f8649242e2f1a32ec65d03ea215232ec1ed18da01860308bee8c27019447281910ee608343578bee808300cc8ae842100820e8c285d15d082607d428586a68a870f442c385430cba184a35dc4151a211ade26e866716b91ad64d688d9084e26d232ed15d2185150e05d839305d6106c2c383d10a86352c68890b9082a08d44da454387a20bac20d85430cba161c09846b39a221abe20a88e9145210cc50d42eb8bb2384205dc3d10d5e02ec175465d8cba105450d46af806601a2309c6131a210bae7e58d1082634c4c69b40f782620bac07b406d808a0efc7218f19076a21bc71c8ddf00d918be78c8e431b72398431783288d572ae41dd46a9985634da317c19115c1142e20d85d90bd6142c05d8421055a03143178189139210cc46c46a7935a286c0c491fe829b0cfc0a646a5a2d614ac17284410e361d82042c2891f8241ea03ac1ed041601d404246a38b3e14943f491588d0345a46d5467b882a324a034c03f00d1150e2a18d0c8cbb102c5fe4613882a08bc4da4587840e08345e6454397de32d498943d199ce359469f85430b0e449c682820b0b5602c469191271a0a3a9c6e68dcb0fd218cc3e08c6b1aa603f411b8129087e0f422c3cd3f0c26076c2d58b9f176620f22a1c65d1a7e184c6098b9f1b561ce43b887011c7e008c10680b11a462c2c58680390b56161c90f894307de354c1e484b71c6631ec2a183930cd7103432fc89919ea22ca32ec61318262e7c320c6f50231184e69f80b10f36348a036c18500d915c61df85708b0f359c9978b9e8b0735f468243139ba60c4a2b8c5ab111515ae7f1899c8acb3a946d5450d815e3f0423344c38cce38cc01c8381103642e426e8447088a1c2436f8ec102e212f68a38dd10345116e33b8dd71be90c7679d86390f3e375c86c41cd9c7e3b5a0cbc24d0336086c71981cc830701340c18505032e0b1633e82c4832f013402f8d488307013434c81971c0613040c141cd8a0e36447c641838b0e060a0cbcf53009a073433e8197058b13042614197832e09340cd805f0d320134579845a832f073433e8699009a065c72484c2832f073433e805f009a14ec69b8c01087a12f418e821f058a065c67f431d8d3215ac2b2831d1472140c3578571146d07360e684c111510736026805f15fa09340cd8699039a116e1d09173098203fc919845a874343ac8e641cd80be01346028d3b0b0610f40e6821f043633fc65381978056065a0e6c699009a15ac2b2831d0a0e140c2b883a10b9d06c672183291e31017e026869900be380c32091a90a1a02c4026805f039a06c423b8f191a590736286804d00be19040e681b108ee3d340ed8ced093e20f2286c6410a19017e02686410d32184c02f818c8c83073402685048b5f140c2ae41cd839a19f42d746138d3201348b98db10bfe18c4314894121860e6c15682ab0bb2004c1e2841d0a360eea261c699146648cc70184c28b5f168434c804d0b5e380c45c45af809a168434c85af1172017e919805e8b5f41a445c425b804e096a261d06901fd117622e8c9117d9116e457869d11590c7622d831d140507362d783d9098602c47a9853b00b201346848b19183a34b40e68ba9004607f471445af809a16bc34c84c309c2184a312c0ad181e040c5e146138d32013410f856b06fa060a002c23903e6001475a45f1a4b21a3c32083d48a1b130c454449b809619f41ec84c30ede17c424d8767046e14343e99097077513b6104810500f61c04375892081b704140fe82e51e9e01ec11b87010df213b43758d7f0252036a305d1bb08b115e611c8578850b168c1424603a386110462a45f18096168426183e10cfa1ddc3b7849b0f6a1d9c2868d4f07760f3c65645e3882a28b22d9c695229e04dc276445988b20e2a12dc29103ee110437282e502023b9c38c825b0e2915e629685791f7d16be34c866d239e048c10f837d23da49643dd8a0c8af31edc2bc41978ca2065a282c5050b5e335a165c9f505950c6e0f99312861311dc7a64305861223fc4c3830513210c262d9831b061227622d9c90f0606241a187c6a7132d02e605c830f0b661afc3568a3c8b670c3c05c8a0b0d4a281a2d7c5a31a9103de08a80f68b0f1b3c0bc45839a7612f46a1457f9c9213841874403924e100c48a455f84363032282c5ad0b4233b227fc22707a9129e8b98f4c82f3129c0bc88b50d4a22e2253c8af11561a8c45444a186de364a24fd0b51751117617c8b0085b336c416c445b8d6e2102189c62317d10ace159831287db47cc94443b189fe2cea1b5c57f0b6a161c6f2808e86cf0f6c50c43598a762142031c53b00c50d5e0268f7686530e4c1f64313857a116a0c5c6251c6901de86e8c8480c34c4c68640538d821aa4442404d8a76014c026831300ee01840c585af0cc61a020cfcd7b0b29065e08887988317067c29d8053009a0c4c0308077032e17443ec8559031506d615782bf03bd067e29d8053009a0c4c03080771e9a067c2388d9c833f01dc0cf804d1ee23d348ae8992833f0d9c29d8053009a0c4c03080770a5e0ca42ac819f1576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc416143a1812e181c23341e3822a05820bec3a10c5e05f403083a1005e020c0f68ebf023e03f45de8293009a14ec3018cc30d7e078c66e8ce3186a110498346cf85ca25da35fccc30d7e33346118c388d7f287461e460380c2013420f817d07423afc08f8bbd1b8e291435f86030b4a02c4679886319291afe0178dc71d7e047c522808303da03f414986bf0d9e02c4644872d187d1b3e2d286e90d821b3c1e587eb05223092351c4c50d451ba62d2838d0a5a308c8db8c6a8d7f3afc08f82930d7e3422367c52d0472283c7678c97184a002c54e46c1887e10f462546bf8162287462846038162347a0bec06107423afc08f80fd177a371c149804d19fe05f466d8cd518fe30cc5838603222105f6030804d07423afc08f8cff005e020c0f68bbd1b8e0a4c522817d1a6e1aa63158c5882fb34ec62e8ca702fa218a315c09701c10e86030804d03620e840ce8c010743018429d862b00b21aa435f8cef09ba198c0368a67125a0e8235fc04d036214ec02c80b1009a107c35f8d271a52299c01481ed22651afe0588d2f1a5a00a426e8663097e16948d9919501591aa6315806101621aa40388d228d5302c40388c2b1a3518ae315806115e2352c57984dd0cc601b453383a1874240849ae8f588c571aa469f4071877e3c64721850300e210421e8c02b22ad03161a18345044a0a82030c061008233aa05dc061008233bc1e880bb19b2066c25f8be307b203143158cc28177018405d46af99b202c4667467b83124362030c061008233bc1e886af0d7e19ec6e681d88cf70f646e683311d4e33246618dcb186a0e3433d46bf87a201040308cef08ae076435784bb07b202c484487710f060cc47538cc3190e30c235ec0b118f91aee0588ccc8d5f1abc5b38dcd1b96334c07e811320f630cc14587848d5f2ef46698331052618bc6618c33198e130e1c683dd241903163338381159a130c06246a78f1a41ea030c3d100c201046778be100da30ac66f43199f36385a030c04107a2018466b8be104020f6425f92b916d9018666b80611986066c058831917b212fc4a58f191c86103420784f303fe29ac77c8ee117c90c661ec8cc3097e18aa05ac4dd022e04bc923815d02c20e1c05a406186320182351c40b0ebd0c665f08cc30632337a178c111087a1e6c66384b905e21e043c587591d764cb47c1406197b608046618cd3087a12e40304319840210f425d806081af02c46618cc90632195406b467b81fa486232ec23521422152309c22f1af20d1224cc063045e24f2247c063045e04a483f91f7091e37cc4e684950931123e094907f09ba26f424784999c7226d211dc3dd04750cde24c84130a4101d64978e7880830cdc03a80410b1702c46954337866e373403a83371ae207660ec8f1c866f1e6c19b44938096422c93692411d890cde03a8c1b008201d41e88ba7004624d2108c33701e502ee1e88c1b1856356a03ac07504220f440208f1d006e372c6dc80bb09250f062e983c0892716ac1ec87e9113a12fc84c88a90ee2052c41184931fd50fae1f590d8842301d41088f1c8ae349449a98f00842301d402085ab07a2372c8828dcd1152076449f419d81622fd203ac04100ea16ac117848d10a901d61e8804100ea15c4108819c8a8716ac852877107b2162c2a1928117f1162e1f68a710a870e347f5419d8b5602c45fd84bf214a1dbc53883ed11522fe426e86a317e101d603a8c1f07a20844020407580820f440ce82110b56076c03a883c8a833f1c904453d885a284a0cec0410b560f4429e84dd033a12fc0fa8231137914f602083d10a7a12dc2a08c0b07b216ac25b90990ee210f43f48fea8a830f6464590988a7b01041e8821118160f642d584bb087a1fb46b6421187b21daa03ad0b5166501c61fc8aa480db137409183810d6e21b485c40419a8e0f44020806d171a01c41088dcd224e33fc03a8d37103a3a9c31987c118b208dc09487170e3d01c65c68c011b561be43ac807122d63442038cb8d180236ac37e8e1f0e021bac106852b171a18cc11b87b900e1084637b8d1083b3449c01c8ea70096372c6dc86330f822af48828149026a07640c4801f1c72027c1dd85e71bd621da0ecc7d5095621dc2c58696833b42dc1c084dd2532130a036c04107a2352c78e8119040e07a40ed806d018a08d441540c587021adc3338123228e4912036cc010232081c098404f8522327a020c3d1008242546a58af307da013a030c1110c25013e78e909500da01141df804f00c20ed2036c119180200ac1038af315e24254688806d1a6e1374062819d1f2618140689262833b137420a8119040e2bcc57890b9046a26a44d884311f26034446a40c5a2ba106c17590c280db12e4036907518b101b6083807b0df21bfc2c88da50a7a47ba020c06d0081018603083f905d64402030c50f03b1010601983d10082372c1498bbd023e36e467f80b303da018405d8c6d1a1a1c7c62340bba2ba108486c818901890186030819d21b2374c6eb86bb0175067667f84f31bba02ec33d84151a1a2f5c1088c46817733fc7898a2a80c3457420d82eb21b101061e880bb0a8601040ce8061218619742a084151a2e2fbc26e820d137a10a421589c9227e23622a0ca27136a1504106820b14564cf4603465d8a8601843538d17159e2b4c32e46a787a2150c0208c6c8cbb) (ReplayFast.packedGroup 6 0x36b20e5c0b11a4505f64a5881a81d7048c33384dd232a03aa06dc0d70662300466b8f9501ae0114032838102fa171c33280db024642e440d84dd1d0e103c2238165209246320bec03f01ae0114032838101b6048c33390b909ba02340b2913f1ca5054e7f68c6081d7184c11786d9035e0d1a04dc779022a0e043328f4d0a0e08941e082e923720d1c07b809b24f9036e7ca907503e63a1c09480db1a6a315c8e1879681b73e5483a8e87025207cc989928281af035c022806509ba03ac2e38663232a054c6618bbd01b62f820bac5190a3e26241d182bd1e4d036e01480db1871054e0ba80d7008a019426e80eb0b8e198c8ca879b1f2a107c5de817d01622f9c61f8153156d05f60ba80d7008a019426e80eb0b8e198c8ca879b1f2a107c5de8599039605f45fc8bf3176e04c60808130839702c40baccd719fe035c022806509ba03ac2e38663232a2ef460080ad1f2a34fc6a48c590263248422086ce81d7011406b8065177a00fc01980dd00a2013483a808d1d0e1604094813507aa10ec2f9801f02620fb40758cc315ea2b147358a8e81d7035c5de804d20ea3a1c0948045007e02342c083d508760fb40ba879b01ba166407180eb0f9a0fb47ca8a870a862ce20baccff14e62afc8598a9a82633a1c09a824720be13740ba84e90bbe430c6c083750c0a059206bcf950f3601142cc80d7083e04c466b81cb05263cec0f686bf19bd072e66f8cc30d462f7c0fe919c82631e6c7ca804501ae171c20f85990262372c1498dc71e7603f4522855721b2374c17a81cb0486341411a8d008487090c124c0b11a35090e11a80b1143a312a11ac4bb087a0faa0e5ccff1a6e1aa462e9347194d04c63cd8f95008a035c20f813103962fac81c8d00839716640be81cb02fa304c08783fe839702c45f841319f2a33fc6008d3f041204c206bc04500ca3e543cd8599009a072c11a8cc30d5e035c7ca8cd317b633540ff82f0846b01340228065039608c483a80eb176a049c40041cb9d0e00fc0468dcb063a45fc0a4814b07da06c630e8e5281af02c406b8cca82fb08245214179a152111c40f413b8522042c05340ff8caa1b4490040eb83ea331482340b986ea1b62052ce3f0c1d019e33e857880cb173402685ca808b011402681b100ca33340588cd700cb019c01f91bb008a05f434c84a71f2a01342d9850500ca01fc3f1845880cf011402680671f2a1d5c0be805f0a0a3e5434c80b100ca132c64b8bbd0cc20672033c045009a05f434c8505014a019c3f18cff06da00fc305887e80cf0114052803302fa1a644a0804d0a0a00fc7ca85b302f2063403f866d14b605641218066814b0114026817d0a0a1a64032cf951c922d62022c79b00ca01142c540659a8e0116022862f00ca1aec66b406580ca01145de817d0d32449c33a862f1b9616a405c88b70c9a029205cc5a919fe193c1b68a0902ae34dc2638a30808b019411a80b9158203ac78c8e43077e01147928e610652072c1da86231bbe04ec6c040eb81d602e435d40eb99ae02e605c864902fa16a4019869900ca25047ca82ef031902e605c817d00661a6403289410f363e5417780eb033a16a41068481116d03ae032803f237605f434c8f9505de00cc4a0845900fd02e60be85a9046a00cc34c8065128202e4324864f19fe048c716824901d600fc1778a0d02a2022a05cc79b01fe05f411a80650172300434c8f9505de00fc019894107ca16a410683cf08ee0e8c28588b5061e0cd40ac86b4861f1a647ca82ef0246100c187832d23c202b2240c855066a01fa1e7c73b137902e60be806500661a644a080ff07ca12dc7ca82ef01720cd40fa85ce85df187c1f685b281ff019411a803302fa1a644a085a9116e38cc33886370c7a33fc1b68c01007e47848dd8459017211ec056891481d71a6424280ff05de03aa124c6490d3212dc35886b90d3e121450382ef147908d60be82350492193466f424982fa1a6412485a7116e0f3c11a86bb0493335c11ac17d0d3209242d484cb04690f3e78c833d8c12374c337424982fa09243268d3684930f3c0be85a90d320f948a881f5007e3e5472484e1137a43ec19e857f0c5a09242d943e58b5222da1e7c17d0b521c62032cf1d00c90dfe370873d079e3bec1f240a58b4e02c4399406580ca2f843cd80a500ca1af40be80a500ca169c058904f0e721dc48528f95199508d67ca8b58814b019466b40a38dfe36940868e7c80cb21bc051819d00c9028e032817d02323e6439c87710b523a22032cc01023205f42d48481077e1c5c69b80a301a208d4091803300ca0e8c1758ded2196463c6888d3f082a279450d80a5123901960be85a909021c5c69b80a300ca08d40918393215223dc0568f95025e34fc2478498846b16a432e40a3890200cc0be86990e2e0efc69b89410b5208d409180a30d3225041d182eb231e106c3598d3e814700cc1df85a91a2200fc7ca806722ba34fc1bf841511d22794051891c846b161c2d48cff046a193c46c89c9139610d421989bd08ee26b2240c58702fa16a4240473b866a02e238bc58702fa16a438b8c008c5b1a6431690fb20a602e2399c8b70c9e33ca396c10d0c9a3a6c54886ff079e4ab238cc69919fe19d494d4717898e2a441e7909c861f0c3c4e6417d9f2a05f2374c0b11a59181e2d58603881613145ee437186f2)) (q (ReplayFast.packedGroup 6 0xc76058903917b1076605081d885333b0414c41d9863a0f8c026804b23ca115c0cd88a5006e3a9c86e8f1d1e3618cc3e08db901020ab40a4832d077616242c2858d07aa076403084ab1b6215fa196c0371c72107400f83f90cf50c8e5f2849b17bd06de7f1804b23ca06da18ec19b114a00dc86e830e86232094772430f8096090e8f286330f822af409a81b7a11649b415583bb1c7206da0e4c49b0175036e1f185990b4e0182050c0a101b606060588b8081f3041c21f80f881cf2d2408e8b7681b7028402580db1b7200dc4758f531ce607b410e8081154603f426280e501ce19541bf93231751039e5d683db01cd039601b80810f82012c73988eb01c9036e05080da828305043e040a5814a1e2207cc52d03fa0b941e5832281e31ce45e340eb9e9a2d82073cd071696090c5af40dba0722cca050c4570142159c06d804b01d636e401b88eb1ea6087431987c1010209a413380e7061e03c4072c18101ca072400f40f181e2167407c87e92026310a078c3db1a0e31cc121811881d7028406d819b01d603c204dc645013503ae0cd80eb01b50c0619f82d102c903ae86e9037055a115c2b390e30c660bbc20e85eb0bce1f0425480eb0a764b02177c04b0776419455c82b7a4560f52075c56721ba40dc3e08129055a0f6c2098e39083a17ac1fc82b705de0434075908885df115c86e9037009618cc15582ad07c63d3483289bb1552007c1cb8ed31c9241ba15bd0dd0ace012c8ed9037055a10742f3869707f217ac2ec87c1095238e422b90e30c660aac1be83e3056e3d341ea90651376148c554801f072e3b4c72484e10c5222bc45387e705a615b48db8d68852f0f547a682a305270c442a9881881d71dc43b787390ece39d40758c1482fb140c0be423f95aa191427f4235855a0aac4dd41c9809618cc3e0823f027a26ea078d0e30096476c6ec9037070643741ed8457176a049c3ef80f11a0a3f0c9a740f1900e201415680f105f60c044018e57102e0a5c0c3821b0cae19da06dc0db071a0bbc1ba829281b70bbc7538db9043a07b4475829301b60f6c0e4832d0f4636a411a42ef8526167406d83db05de036c1a3831c86eb36e40f6833111d6167429283db236e160c8d3823702323ec43c3832c846b00dc04080fd255e08d2196c59d0a4a0f8c9928544846b0f6c11a8d05023a312a11ac59d07b612ec87c82348527115c1f1832d11d63d4c1e28292865b0cb41f180db18360f147b8834707b60cd48d3824103c22fac08c8243177d0d1e19a8139011600648c28d18866b14b427a8c12865b0c747a98d2a863b036c5fa42f58a5a13d20f0c139011600640a1844f0d924bc43e385e703c10ade5508bc08527273c6de41c9979636e4753833103da0a4c612417d9f1e0ada06dc0db20d9028622b80a1207207240be831d05d318cc11f90e30f824374025803711d6372c277801f105a39ec1dd8f4921b105f60be8c1d066223ac7538dcb01fa2a846168c6f188a469c1488237241e102c0668c2f0e5505f61ec82f51b720cc47538dcb03da03f4174838d154210f41ec8c451fda19540be42e985d2314217ad20b17f106c61c681b0839340e40e490dd05ea305c7a98d6a85eb438c19688eb05e90cb6871831d1b720cc47a981ed1a0e31e466083298796096a18ed0e305eb2a845e141c9a07202c45fc8f531a6103ae1ec84bb232102860cd81c905ea028447587dd025e44745fa8bbf15060f5c08e8a6d1ffd02861f1819b03920bd43ee812f025239cc01d9001223a013422b811901d636e41988dcb03da03f40a5814702920c3c19480a11a46405463540a1804e0f6425d843d063a0282194c2470b6e139497786de863b0f8c08e8d0b078a24c432684f88637047467b40a19886313432a838d0a561bb447780a1206103ae5fa8bbf01d6304a17ac3e3009a0bd44758c1a85eb1f740978e730076400488e83e3009a0bd2187c639138e377486c42f5983604646958d6518e60cc4013838d087a1b9468341c98fba04bc73980472002417c88e824505ea0c3c18d85b709ca18840e4431b804602c46918c4d1a5e0f6430a430f81620f8c02692d51cf21ce43b889811a450bd605887dd025e400488e83e3009a3494627919724590bc61f18d0b00be3412177cd7d17d50ba638f8cfa85271c7c6444243887e14b427b81f70dd60f2c3a141b18a5608ea00ec80920c6027400e8f7305da4cc20bec7810e9904760ff871e81d710fc25d898281b71ce43b891c081af438c8a686328137191c1ea40718702199c40d84dd0db2187c384404594921be2021c79b01b6035c198819d01b6035c02280650b3203ac2e3804300e246ac08e817d005202b420f80b1199612fc8d94071808a010c07585c701b6166403880b10c063322021c04500ca035c07585c70066026c85c811d081a00fc0468abd09420afc021409b808a03ac2e380711f2a036c058804501d6171c03280d7066203742cc841f0362026c18b8b26836302c40d884bf1a4506c6058857b0cc23252075c0db008a019406b859901d606c4121860319bd06c61c0866709ba00fc1f681b10119090e3cd80db016203ac7ca83ed15ae0c6c56d40eb81ae0cc40228065009a03ac43782430d76036a075c38101d5090e06d80b1009a32d402280d7066200cc2cc803f20ea08bc0468e87062e200411b814715ca) (ReplayFast.packedGroup 6 0xcde12481191bee359a191c009216a459486442b987322a345e742a18046132214fc4c506e90a6612690b503b620f2124c5a51839072e39c8daa839309341f185990b5a010203ec04b23ca01f431987c121162af40a18e7b055618ea06dc21f07da19942de86d71da502862628248813b090482e405385ca07fc971400980a600245b64015802a06da004c0091b9a0282031c03721ba124a004c0530142002435d83e323ca01340cd806317c6036c71980bb19d226043b887391cea027405640db87c601340318be3091a39e40e08739124633a2031d1e503362f840318e330176080406d409da48e112404e40db87c6013406d8e330046066c73c90030e020f2471f854509e6072c1e984470e12144c3d9406397c20f8c02680631cf21ce43b881c101b60fa41ec8ce68383110c43a86328177479402590510c6644a42c487ce8013014c0e0800907c602c45ec8cd1155a3d7c66740098336014c05081c1017a002405d81c8817b47940258e3300723d346c890211efa0f5493f85f3055a0ae405e856a83930f8c6788ae70b8e33a40e48e6c817700e48f2804b1c66066c221863307aa2ae41dd841906223e3c5f18cf115ce008c1ed900303da331414c81230c7238b2004c05307c614ec84185c7001202ec14f8aad19d90a7e5f2832322dd002605084430c660f5411b8523053e008c066820119f238ac38080091e450a7e0298be083830284029829f054202c45ec8cd1199e0f6c01180b118fa07046708cca838346ac66181c100ea30c2150c2a119da0f6c5f080230232338467342a1853e066c1c28cea853f33b45f08a790231065e1c8838f0ddd0606091918e8143014c0508cde80a7014c0cb818080eb01d49874197832e028402982359b9a2e5a0cbd11d032d027604e8ee0832f066c0508053172e0a7c599804b23ca438c86e9037032e08d415686330f820e5c11b8129079e2d4c5e387010dd60a845d18e6916990a867d88118853f2ccc14f804b21c643740458b4b17420d740948e6903f232c214fcb33263a012c87190dd01162d341398ba2853b085477a4249897e2e52029c0a100a60a7414f824911d60f8c7fb804d0336372c39b86050bbe3c0a14fd11d053b014c050829d053e37347a98db9043a341c4758d1d195e0e3401e8ea7005a319214fcdcd11d604647538db9043a02c468f8cf31892323427b429d80a6073e6e682e8833b285c29e88de80a7014c050819b0339072e011820119f23a3439c86490ee23a7c777419d87c644741e28e730026091c88e80b104920e741cf840f081a37fc0ce8adf19e9067682f87dd048a0f5467e85970b6e370203acd8509ed014e050819b00a609240ce83e300ea3d7c0e780b1039626043b887391cf239d40f68aab01fa19b41be91ed05420d1203ac0b100460f8c610841f00ea34c44398d2680eb0f8c61080b1078a01d413184f3053a26043b8873911c234aa14ec0b11a4a08041af4075816201d464d92d5265d01d661080b1053a4b5403a429d816229e469242979e721d6a0e7c1430d8e320206bd16b00df105421b40538142066c14b834721ba073c06b91e5032e008c025903721c618cc3e082ad070608d411b8129072e0f3c14e845d053e0e24801806f0be2014c6b9429f878e0f643398c6e853b008c1f183db071201bc1f292f30b423d3c63b40d780460f5c025903706ba18cc3e082ad07060cdc1dd829f157241941ea85e501ae0a721ebc3db24e10a7e1bf8e28853b07b46478123217a11b418041cfa1ba0a7460d41979c6636440cb821b0a0e073c8e28635053d0a7614e8c1c879f087c3368123090d0e5e025840d013e107400f83952199073e01c81cf1cc90a761e58c13053a0f5c60f849b07dd0a762de806d053a2faa1c4c3cf07cd0e1622183d523ca4084298844323ca012c31987c115720eec20c84a31efa19a423f4347852e066c29d834721ba0d7486e853b206e18cc3e082ad046e0cdc1c282011cf21c0437592b6870b4acc2904347a1ba0d1c29d835d8072012c81b86330f820ab419b83bb1baa2ae400f85f307a90d1e86e9037055a30742ce8633046e1f0429d83370a421ebc3da87290eee42949078bd0866f12a499c42ef87b238a214bc19b066e437460590e30f8204a414b83471aaa460463242978c6608dc81b838305560ab487190dd1816012c1c284ef05de20b400f863321c60bbc20987c1025208dc8ec841d095217642f385eb07f2035c8328aa9072e0a5c2f78cab1eba30a214bc3e31c9212fc7698d0506ba049c14b43859ac232bc58b92ed1cf10d1e2838f4d043600e48f2903721c618cc0e782ef1ba60e1219bc33700460d1c86e89371aad0d1e5568337981e43748718c09177611043e08129181216741ed8347214a1ddc3b787b50ece0cda1afd2951cf10a7633185bd0abe0e2426e86db0dbe0d7c14e85fc87af166402fc3e31826017c60f42a1854202b2176c3d711f50a8675082ed081e103415082af1fa642121f6c35f0eaa19941a2406f896e198c2de806f1eb224b4810931a87d7158c4188f8e87cb0fa41e7c7710e720f3a1ebc485091222241c988b0879f02b473a43cb897e304a1dac09702020a44805437f897e35921bac4bf1aa90d1e25f8e5483b30d6c11f40a1814207645b641e1a30a078218ece0f1315076605081d9063a02c47538aa11861))) (q (q (ReplayFast.packedGroup 6 0x37a0cbc17b032e002412680590a760f8c0e484cb040f171c03041c98012028402c81390c6608dc0e48d77015a1ce422783668393002410c8058832f02ec5d4417b8012028402c820d0f96002402c85ab1d05049625884b308960492050c17b017602c459580b10176065c2628331016202ec02c80090b5614ec1f18b73016602820cbcdcd16f905ee02580bb166640a45cf8235017612fc1ec80a106622dda0b5cfbf02310496226831c817702ec1148009016201642d58bf5041a008c6d58739200646c43b883d91cee34b4744921f1a4619246978edf1a3502ee00480590b56479409280bb041a008c6d5900323621c0437e8739079239dc71f8ee90ee219242a283ef09e612dc8ca817b007238cc7788853080a103432f802318ea03340568fa2817708a453f812523ca002402c81971c6605ac05d8c1307960f6487a84f30cd63bc20b5c19702ee08a400480b100b216ac0b58c1c832f08a40928059001216ac126853b07c6076c85a8119040e072415c822f00ca3a4426e83cb128d0496092817b0072214c00480590b5636ac39c877107de008c10690031cee19243808e4f07b246c43a5819705da354c3198ea905410bb602c80090b5615940924197a43e35720bdc059001216ac85a8749023104961148c0b02f6049460e800900b216ac90f87711c3605dc53e8a8114fe07d42958ed70c1e362476c86490ca6192c5f58c1f07020a846098197236d0a868f2804b0c6604e4759868909ae3af472984b509661134486898a824b002402c85ab243e1ddc3da87710e52386c2628177024905ee00490b502f508a615080b115ba2b7c1f182ed0452138c1f182a11fee13cc00480590b5642d408c80270e490bb61508009016201642d5853b07c63a9c19880b305d90bc60128ef300b90a866e682a123ca08a402593551e360ab46dc863321ba002402c85ab049a14ec1f1830f065a2a1485783bb20ce0182150c059001214ec12742299b9a08a402c80b105420f6c753833105db346c18d8c4c85431ba4114c009049a018c0e4417b801201642d5817a8393016429d800907c609342e385ab053106e633e87ee82d70f6c0b590c8836f374c208853906a505ae3b887771c361ca43da80c59b123b5c2fc8ed1018a47d2092c3db0162016400485ab21ea08e476b8fe923ea194c062c16b00bd02f67aa8fa68143016400485ab21321dc43c18e1b0ae1017e3bf851080b302c402f8b8100b2373405e4059818a028400480b100be2fdc05e8ae300b20f8c43584e31a61031605080090162017c5fb86f5193502f6058805f0142347406280b1154202f2062c0b100be02845fb90391a3902f67538c4e814302f46e680a0817b0f8c02680b100be34b4004805f07c63d7c05e40a18162017c1f1804d018a347c05083e3009a02c41988da119f503160628dc701410316050805f0012169405880c507323252062c03701621a1c092810f01fa08a464440a187c6017c7af83e3009a0024058805f018a107c0508d271a3e32745fc84bb0541028602f80c50012169405880a10d0e325464b8db5214503161f1804d001202c402f80c51a3e2fe41f1804d016232742628e6f14d217ba062c00900be02f605885a510d602861cc8bca80fb2ae41ea405f80fa017c5d3407d814201641f1804d0012093401b804b23ca372c3198abd1b7206dc2a8807d21b1028602f8059174e02840dc804b01420f8c02680391e9a141c004824d017a18cc1888cbf20ca0eec20c830b1d8a422a050c0a1070a0f8c004824d039219b40258123011a01340258fe3018a0eec248841c83930f8c02691e50142072400483850646012c1768633089208dc1ea829f20422ae41dd8e39068e00848018b3285db0024191804b07c601347dd81c9053e0bb2050c00906460bc4050432383e607bc59240a181420f8c02681c916663a0c3e54303a28e189a178c3e3009a07240048633046e0a7c0a082f103e62cca178cb33138a400c01592d085db2ccc06fc0df13890a7e0e4800907b62cdc5b0849f1b5d072600485a51751017e1768dcd00b2002417690dd00be07241788303053e0c3e02591e51e36372c3198db9055a4414196854b11510c0e126803709250bc602f8009049e0bb602f800921ba0bb2177c0391c66012c8f285850b020eec1ea8e3924fe1c22176cc1b1aca0dfc01181f305dd0ae6126848d045e42d40ed894884930934246822f216a3d1a02fc05921ba017c004824d07c6013412440919fc60242124c037061d017e86e805f03730f8c004824d009a00e4249405fa1ba016419183e3009a012c8f28009049a06e415c824900be0f6497e86f5197109263208248857309348ec8373181e0cdc72841b987c6013402591e5001209341ed85a50572017e02f9021081e10341ea870908d611c423984fd05da1574115910303720eec28784a902bd06e68f2902107aa112420787091f92031428a83970fa60ab4722405f801209340ed90b5009606e41dd8e39248e02341f1804d1fc610742ec85e7088a45341ea82f1096e13741c485cb00bd0bc623f8a8b0cc615342a982a305e2255c4a4830312a50d1e1d18fef003d06e61f18009049a18cc062c04d157241946d981b90bae0d5c125920504560aa41aa866d0246031215cc5a507b60ae2191d0dd0646002485a83e3009a0cdc0bdc4c502f5) (ReplayFast.packedGroup 6 0xed4171800b089e02bc07d82fb0f4a0c2a107cf4d080a008c08880cd03fa44bc03d40798816363c00585aa800708e407080031e9d01d6270804300ea0fbc24283ed054201e42678ea707b6065e04b9179051101e60e28c990e021bf43918ee90816083a03ac4e100ea090c03c84e100860c9c22c8481065a0d5475381c5007a065c1e4432780f21384021832709620c74753862b07690c9e2708027064e3a9c1dc8399072e00f406681c51d2e3efa193c29f06ae0714066840b064e3bac2a543b989ee0a2c395407989c201e4121c2ed05720c4c753862b07b101e6270804300f212c475390dd076a4c2420840798096138403c90dd26aa00dc121407982d207dc013829f038a3efc14891ac80eb1384021807900ea0ee4240832d06aa07147df8e2f03510ee664c87010dd63efc2be86fb06a501e60fe804305da0c4c1878111004601e438086fd0dd63ba46c780cd0f5501d603984e100ea1204064868c80eb012c0fe852d19321c0403a86eb1f7e3c3c1cb82371ed1003e0f9802307c210f47c08f6b001e0ee2321c52b2085014e029811c8a330ed428c852b03fe1c6c3d685488c7b083431e412182424a42320c62f072118f62d4872c8c6f2d3c3278b3e8bef29d444341e78b1614bc2fb81e717a518d68b98db121b107260e49160802336e419881ed00221382059c40b016518be2cc85a900c110d641d883f085e10a421a88371072467c3f8430d861a0f8a316c475072d185620285a68c271934263860b821a102c6d38e9a8c0f176495540a3a0da193426380a28afb010c18e44118086100a1d9c64d14c507360e6878881e303c43ad41c981ba1b8c1de91a10c1a00dc20881c907f615f41d946039342234421689a48b5f0fec2d745f99c420f522d7d0df0b5e10422faccbf036d134e2698b2e8afb15f41ea45ef85ca1382190c6390641134e32a864d09a5173e65f8fd68b9b193c72c41c9877a43840e4839e8b9736c48b9839a8b833e2c151861121b1134e2698d0a817723ac11440a5814a02ea2d9c783263e0d022d8cdc7045116b614483ca858b159c162446188161182020c5991c1a01022d5c10f0b4d118608d86552435026604c80aa88b7102c23042ef85120f62062c59f01890a6606e82ee83c3014414c414182820782180c379060101c685b8070864300e422d423b871a08ea107c20f0641169e012901a8b4b0f747fa4041849a01020c1c48b030516861e98de08b3b360c02642b385560aca2cbc5f50099163687b804c8b1716c402642839b520a0a190c0290641161e20788988b0b00e463d430b87fa0c2a2c1c6390cdd15fe8b98db11de115ee26381ea8af3328c201457198560e222b5c40b098e1934230400da0f61e043c2800d1f850e9e22983a68acb195408784670f021e14373800d9dd200340544461887e0a247e084608ac71b7432186de80df45ac20580cd097201ba2a8c76300b50c9697383b48267102c08684e10aa2083c14887010dfa4c4c3a88ee90a96320c05780cd076a024c24d8403089e195409991210649154606490c109c1152e0648ec909c1150e324921c827700ac09d453d9dd2320a29cc7bd0a6328341108d0a89b31364975414d8b7e4582004c0090299013e004804e8193002406441e9801207a2290c009238514660048f148a2b002448b451380122072288c00925c9143e0048a988a1b002454a450b8012293a27fc0091a9913e60048d4889df002452844e580122a6a271c00915f513860048cfe899f002460244cb8012300a264c00915d913160048ad0897f002456744bb80122aba25ac009156512c60048b2c895700245dc44a38012301a250c00915dd127e0048d46893700245c7449980123292248c0091a25123e0048d40890f002466c44858012336a240c00919a511760048abe88b300245fe444b801234e221bc00915d510660048d3c8827002469a440780122ffa201c00917150ffe0048d4287df00245c843ed801234ea1f4c0091aa10f9e0048cd487cb002462c43e38012316a1edc00918b90f660048c2687af002454b43cb8012315a1e4c00918a90f1e0048c5e876b00245a143998012311a1cbc00918650e460048cd6871f00245c64389801234fa1c2c0091a950dfe0048af286eb002468a43738012343a1b3c00916f50d7e0048c9286bb0024688435780122fba1aac0091a190d4e0048cc6868f002456943378012345a196c00917110c8e0048b92863b00245b3431b80123282189c00918fd0c460048ca8861f00245ab42ed8012327a15cc00917990a860048ca6853f00245ed4235801229ca114c009180108662e08e9c839332fc18941c1977a39fc01a8b5e832f03341da417b801234da06fd20501f5036e0148f4e8177102c6c340b3852210fc04b850c8163101c3ed400987c60024050c36f0085016606d84e0801302ec02c80090b5614ec1f180b101be05ec0cb8a4b149a02cc8ea80a116fa3a2c0c0419782f60f6405d8b9f032e070406f419781762e5c050c0090142181c02c417b801201642d58703001202846bb805881bf05ec00480a100e602ec12680590a76037c1ed83d923ae2e8c5a88633098a08dc5cd825d0886133c345868507aa08c41258ee50a720a7c0d984e70f7d037e0bd8009014202c402c820d017616ac0cb84bf098a132c5bf8b7d170e351426780bf248e)) (q (ReplayFast.packedGroup 6 0x6000817a803b00b4008c33109c10036220823a800300347538001001a0ba47a9836f066223ac27085130022195400e83b507b61434287839907b20334205838d007a0a4404c401d887e102c1d0401189360f8c2488499007a0042006c00106de016402f837d008a438c0978115258a080c063800d0996133c2588407063e0d5a006c093083e003427f8ca307fd0036086840b00460e9c03a800d00f2306421d86fd01ee0074978404586fa09340cd836f00c6469c09c90dd257608dc1208045099e12c42558357087e02cc1444045821a025424d83ef076a0d9c0148045183102560868023012a13fc1ed828d183102562058023012a0f8c1008c190e021bf43758ee91fce002c2d3409580460a24057870b03da42aa031c36f00c612c42558515010a101a031c36f00c6024e2bc849a80c7043429080630126123c1b985ad0e0a3ae41ff4093881641ec1db878505160e62031c023021a1f04094809308160334989800d040213fa02cc05f06fa018c0978115012a0162031c05f04520dbc031838f205200ec8d3824102724aec86e810d06de03041ed8375012e0e341e28f2f1ee20a82060c10d043e0df4126819b07ca02be205843f05121c143858ee90e1e35fc37f8785050e3b9c5e38467068e0b8c0fc864904ee0d0414a835e80c704341b780af02521f0420f806307de100c1b3840b0a5a000a031c06307fe464c1ba40638a42018c2d6837301671c3c14340af815e0fbc1da840320f614b41f08f32815f148404980630d4e0f6a049c5210b5a0c641e540638046024a02fc36f09c2017c871809500c612c41ab806f080d02568d39029048200640a0406383fa4c4c1c4405f819213841b7812700be12c40cb84aa80bf0dbc02f91a70272050c11b8cbb012a12dc26b802303fa3d3c1e386510c15017e02f841f03fa018c98983fe80c707f407c93130795017e1b790dd0c6608dc04a802300be018a04ac0db0769017e011805f0127102c066800c80f30dcc1c6815280eb123c17a849080c73d3c1ed405f9e9e0f2a02cc05902c1000e1c68fd0800305ec0008003066208a202ac6f7080d001619884ca8007000c0008043000a126c18e83ef041a3a6c989870108061bac09c8055076a09e43e44055841a3a6c37e8ee90df235fc3808e4f26261494086859f1c8200a472c840b087e025c4808f1f1d7202a4057834f06ce032c3e9812b046e1c7412f82610e7e09fa002c023000a121424380cd08160434316800d18320f9c37e9185003b3ba404985a6800b001427f8dab0816043461586fd07fe3ba414485a725d20f6a002c01d02ee008c17c805501aa017c292859f041a36ac73187010ca6192c71f86eb1b1608e47f4800520b605b41a48e1909f61d4c3a3405f985641b40f9848f0e021f24375827880ab00ac6d586fd1dd21c04375840b021a018a015c0230619007600e8313090e084c205810d26263a6c1f386fd1dd20a242d392e9072d0076011801d09fe0a846d581c5019a102c0868fbc803b007411c820d1b561c0471f8d8b0dfa3ba43da8e4f0a4a008c2cf8e630c9a192c32986fb04c20b1c12f81c3038a017c25d84b50aea3b0c205810d0b4e0d2c30b8095054900767bf8498800700040018a470451000e021800307de0334205810d225e41b2001c001000608940158ac10afa117401180cd081604347a68cbf001a0f9c09c8055072e045400e9185037e024c178405581aa18b2015c2250a0e3d3401c8405021a00a4296823903e63a6c38086fd0dd63ba40f2800b02ce3d2a001c00100060c4c2be802b019a102c0868055072e07e40068e9b07ce1c043e486eb0ec90156144870b0dfe3e12001c0010086000c7bf830e800707cc73c87010dfa1bac7748fbf001e416c17780c106350006001800100aa05ea031c5a700163b4202ac4e100aa01d424284cf09fe3a9c1ed806301c6047203ac4e100aa010c03a829f0afa121c75380cd08160094292839700c610fc1a983df0ac901d627080750caa046c3d48da500f212c4753840b021e0c9203cc4e102361e9c77487a31b52082c03c407589963a9c31583e280ab1384021811100ea0fbc24284ff0caa36ac01c86fd0dfe3ba46d2840b18561bec14485ab08ce0ffc1ba83db012610ec09c80550c6501d6270811100ea15f4243840b053a080432a86fd0dfe4c4c3058ee91b4a0f9c25b82890b56119c09c8397012610ec7d489da80eb1384088804303e601d424d85250caa167c72f40759cf21c0437e8e3f1dd2046c01c840b26261bec14485ab091e12441f18093027218cc22780559d8a037a000c4e10086000403a805507de0a8426784ff004a3a9c32a810f01660f6a03acf1d08b101562708055053e0c4c2be84871d4e009c087865501660e5a02ac0431e3a138426582b90962046c066840b0f4e3ba42a5400189c2010c0398c7100520324000807502660a82000c02909020cb4176804f00f6071406687010dfa1c8c70f8ee90002015203ac073019200a463884e1008601ec3808e3f00ea046c099831280eb00a403981330931000e03a85b11b8e1384021800309020cb410480c9041d000e27080430222000c1f784850412083e73c86fd1c3e3ba47a6840522c5000e27081110086083c18e8209081600a403d93130e021bf42018e4f0dd63ba409c85071e9a08e400185691b1e) (ReplayFast.packedGroup 6 0x4ac38441738a9a11fa095c1290baa19a4179848908fe46e40a48147087607b409583030bf904ae3cb84c1169d03ae207840d02563df40b98f30800703ac001848b0f8615dc2a081f90ace025410985f11bce136c2df92df19dd07e60fc8b6916e2162c6f3400381d6122c22b800303f22dc4107c20f1b3907e62cb8ba880070f842b380eb09161f0c10b85f10aee084c12181f91e9a14b4202800283f307e408c42438916150420a8b6d0ace0acc10f85bf0a3e26cc4dc856d1369084e2bb8b8081d70934109824304a6065c21e87c3042e0f540568523053603ac1f0868d04be3d342028b81000702b4001425f96c60a145aa40eb815a2d345c2838d07ba429c7e886f9080a0f44075425389b63852121c21309161f0c12191610a82122c5d48bab1702168c33e80b3882a02ca121c213042e122c3e185f1087615dc2a08ba917562e041f0867d082a130424b92dd0f1e0fc439c8f71023202b41e842238cfa07f62cc81fc842f036459942139b3a162c2458de7041f48ac0b6c58b0f86091c8b0816c84170af40238a3e84133e747ed814b1d45080e26087b083eb10540fa41cd9d7224920a2c691028a07320fec8af11220fc445c41f59ef6125a0f2c41106de100a0cfcd0b046239fc6af8d2f1ad235c42618c76823b0b9408e4179804a03342a841339d9600e403b905f17a6091c099921515063c6a099c1df044609142dc819e81d30e4c023801b0072014407490fd01a60b6c0d140e9872600e4765807720be091c028817907e216e409983fb038a05940b1847301d2374c22a41c5803620a41c581df1e1a0cbc7d341798726006c765857f0072417c03b8bd3077a091c02883f71bce32fc6e983c10a3a46fc2ca852f048a42fc0bc8a0d1052494c9ac41799d96307a099c393080a006c01c8ecb00ee0ef41fb80dd0d0604a40978bbf026603f40b288291e362a245388a7b09824d12099c0970b4e1c146bf8fb3182503c60568e588127048c26d85c50f3a206c7fd8381088e02a44a64045a37a01140498cc2816f4aec047923d02c1024e11781ed012502a60918e6702ca25cc89f90b88127048c26d8de71c66024c4b68e6702c9024e26d915b197a048c2668de70b322f842a080930a5602a461b8b6b0e8a2f1c04b8e410dfa13cc77486151de102a60548c311cd204a40ae80b7197502a61c683dd01522cf42208029015a054a054c0f122d5024e6678c3b19d22dbc20a802322d61d6c0568097019a1c1c054891b085e247a022c4db099a379c2cc91bd0e82451413482710be202340478633002600ec09b8941038a07940918217079a05e40998d65012634c469980ad0cfa0112049c38d1f061d6c08c809318e504ce32481ed026505e609184db254a05e493c41e5846634146858e33098207ac31c8670838b0b4c60f41c398263c845fa41339bd21eb475d8bc681b303640268dcd000104368f2856e81b33a9c08690d91b7200dc04080d90a9e16ec1ea847307f6374c0e140d9806e02046dc810d21b204cc6e3802d05f217047ec80d907ed04ce2a9855908fa04ca0b9c01b02e628fa086cdc7005a0be42e08db90aae0fdc01b80810ab63a9c7ec80d982ae0362016c03723061384086802d0f86342a086c0371d0e3adc2ce83c3021900b634c84e11b7200dc0408dc71ea6076c14081c503ca3414016858b0a9e15642ab85f107aa43646de847322e60fc468184b90e9d00b60f284e11b8e00dc7a9828103b61a6404083f702ae00b431a807f03e30d8c5e941e589c21a6403b41c589c21a640e280771a0907167a98cc30ace371c0e241cd86c6023a0e2c11900ce34220e1cea700ee11520cbc095173505b628e85a082cf256c34f8958826716bc1ea406383e6018a095c60d0ed904968f28346823f07f40f8829e823b14ac307843f238d046e29d862e80cf0f842d1806682230a7c0fa84ca821b00fc1b783611dca01aa07cc0f911aa26dc21989a881f303e4469842d135d03e6213842511b503964d889ab084e109446b8973137d037e323914c81b708c449c40d593f627f421284271402120c46e40cb8a0a013424f85a90721032643c8881084a21ea063c893113e10cc3fc40b18162225c21687f68163109c21287fc80a7159c000400b8016032424d400b865a002c02985790961014e6e58053023e1382029cdcb01fa100c21e865500a6119c2028ea721b213cc28c40539b9603f420187890f0238fc3758d7f0a56014c2c883b506ce372c29d87c101ca03a418e862f1d260f52051c07b07ba105425c843d0df21bfc3b385911b4a169424b85270a523c2c742846506a202c41d6400b80020cb4026849b0816002c800831d01460c8c32684c70b52013424d8dcb01fa073423440a38d12002c02684ef0a16050c09c87c109ae049478e400b865a12c4051800b0645028e02680a30935002e2588029065a0434205804d093613bc28580cb063a083474d87010dfa1bac77491a7046e3fa400580a90272031c62040cb848e091477f911d09d636ea064c04d00010306479869b11e102ce2f88a2c815f2e7419684c100ee2e5204cc3f1142902565cb856722b60002049c0971e7101e62f3844d00f22ad42564079889a3fca03ac5a323f1017e292805e80c70804243405f8b36353a02cc6190c360eac26240458eea2462021c04307dd00b6129827b1985)))) (q (q (q (ReplayFast.packedGroup 6 0x16a45d340af805615dc09c8405000602bc6f380df00062e9c5c08b97071a0f7421e83b2815f00ac2bb915d20be2f4c8b981390166000c06e80af174e2e045cf838d07ba10540a08b97087a038a0a0ca59027246f426d86050da902be09c802b096e131c26080af14aa46f4207840d0c0a33d405683d508e209d206fcba10c7a2e52059c021000608040f98b6e80bf07b417f848c8043000c5d3805f0042002c0ce8ba8812b00ac5cf405f80562e7c01a8b330042328c04a4021806a2ccc0b08245028202cc0d4852b04da09a4015914f046e166410081c100be16643dd915122e62504244847f15b2004c01080fd0876037c0458e59068204a43cb8636838305841228141000602cc0d4826d04d2166401585c30b96453c11b805f84022eac5cf805f109a1ebc3249342835305841228ba882c32084319808d008e05840d480b30b72050401585f109b610845cf8bab25be2e020d4c0b30b722ea20b0c02b006a12c420183b506ce11040b083ef04022b2c3ee41618056100c1ee838d088200d4258814102fa149433e8eb914de1e8c3c792b509c2048c1be849d0252058425b81f482831d041c740b3871e00ac5cf8741005615dc2a0814117022ea45d5867d0b3602ca0a0c3f70aee09340cd82b30e8209147398621011e004c0a041a581360bda0cec245011e44742dc802b1d9620bc0ec859283330c242af400380060e3a0c0c67d0982270a0bbc6391b3d04e601a8b32824306748ae8a1081cf0c741c68180817f08fc09f835b011d00d601a80e7017e048406c8b6e824304841048d9a82430484073880b1731048622b800b01ce03646e5857702422eb42dc87e10fb9048607380d9006a36e410e812103da2e0c6118ea71695039e6e68177032e36e409c821d00563a9c0e780e6830315dc5b241779b9a002c6dc81ed006a05dc2cc85b90b6a0a6c5b28b6919de14ac32685470f4616440158b6a82ef00d45b68dcd001600dc1fb808102961f720a0c4a522e237fc1d14139806a2db2090caa3198500d606c8035017f37340054035805602fc01a8ecb02422d7c0e08ba1175e3a9c89392911b8a2e6425c8b4b1a0e03f40f6840b152619449944121806a3b2c12781212522449c0898fd90cea04e45a28b9d015e2dd4172864f06da27dc0ab89f08273093c0908035224e4a44089802b0392039e5c08b9f07ba039a01ac24d1e3a3a9c015912702424a4401a819701fa2d1c09c814116f234140e68b7282832d1c0a08461169905062308ba309862e1209ccd07169618ac5d640bf81b205dc127407782460c02015c02b017e01da071c64d0c8500ae86e802b0002038c6a280bf0056050c763814481c700ac12e8000817f02fc0cd824d0562050205fc4d7027200ac05f80011d321a1422180e324aa43740a190e71d5a467c2f5900d258104463c981a881c700ac05f813909ae40f400040bf8272135c86e8143234e02fc92783631d6102fe26b813924aa4aec87391a7005602fc088824a817f40a400981430f86437405f919f1d5a0bac1d140bf81c602fc86e81431d5e44f410c8141a34e04e495d802b049502fe07181410272135c92a803903023a64719868521ba0fe405f8e0f056a011c2f64181805600020a0c13909ae00ac01c8f4d0002110c74c83a307aa1a1499f40e38222038c814411189ae04e481e802b0e1a0002071c4d7027212cc345802b224a469a015cf95027240a4009804b008e090c7e68e0f04a6038c015818101b23e5481480130096400478e82431f9a0f0478d8cbf008e383c8d38139022223b42578e3b03a218343088fa681c700ac12180d92052012c07141118056372c0aa8157205203640258f950026400478e82431f9a06041e080831e3618d41e2839f03320644170402b830240a4025801920023e541308077001600ac82f81408057013403181110056121c14f861319dd00ae01581a5095615ac25141a5834a018c011822304250446088845884c340a4023804b02720da212fc2d513aa0882111c5a90445094e26b900e84873bdc03b42238a564a1210bc0231cf21c0437e8e4f1c3e098456480568303351426885d1088640a4023804b02723ab470785d9030237ec23f402b8056132a109c419094611d41e341a5815a1452088c79506a9018e0318110834306940d040e3897e0e3457b82e707ae066c2b98331086e138428980e3247d00d601a88eb0925083e0568c1883b30acc82f85b9048a14dc29a86930a3a16520eac3d320ee04bc00c808f01f60d6c978417d81420c8a0b3c1670d721ab44bf4173871a0f747e840f59ba61cba001c0030f8601dc5cf4017805213b2001c00320ee04bc00c808f002e03d407d811503b1005e3e185770916000c8de90770026005c10b817314b211440fc83a314ae05f20b9d1bd032e04bc0479077009200643e185bf02e62ddc0ea824a83f30f4c8de85ae802f162c2978d9d03ce114420440038916005c10780170aee1f0c0018217032e2ddc0b983f7096e2eac21e85db0f021d9c5d483e10cfa125c20a8b8082e716fc2cc8bab0972176c3c4877d175219f43618b6c802f122c2bb85410f86000c6f384db0b1617c40b9801716e6342c96f8b7882e7298452e812b8982088a00bc48b0f86379c2c582170aee06ec2df80dd09b6150400180eb02e6111c2228fd30746004c00b808b1e62) (ReplayFast.packedGroup 6 0x641ed85b7078d00761ee80f704520dbc001803d071a166400c802700b21e046e58dcd003a03f474283c880b307ec0b4852b06de000c1268da90eb23c3c838834d21de06ac0c787350479009e41387a306660f741b78003007a0e341d28027049a1e8c3d387590e42016487783a902fe06ac20b81c7050504560ff811c81ef03dc475801907ca03b407b80371cfe04b427080fb005600641b780031b9636e407e81ed0b82013c29080ff8caa14ac172871b0f5a1e2c2a4935308cd013e20982ed009e1f9412d40fb805600641b7800307c6123c24c844b03ee0ca207bc0f706ae0dbc001802b080e45ac3ad83dd003212ac220838d01da3fac26540f781da132c00c84ab046a09340cd911d0f8218cc15984cf0252391411b852500560e0c2038441000203dc07d84a30ac60b7c16e806d02ca405c27080fd03da25f207dc525009619f42cd820281ef00ac2038525009612dc26e84a30cfa166c3d840f38d2e18fc5d840ed81b208a200cd1bd003204bc3ee800081cb05dc50640838116023c00982690105038e7a281188033086400c40df9186230421288c4817f0b0c5828b0f00de2b8a00cc019048a04bc0474019a37a039406f802b0d2a038c07b80190ba61774337812f011e09b430e87d6803303fc15980e501ba037c161802b0aee150407b91bd0d2a038c07684c11d4e04bc1c1808f04d204541f88019258a19d405f87d7228e45cc16c82211792267c4d0842711a1006606f80e300561a5407291bd01ee03b40979077003213041c1811501f6114c1f8808f04d2004c168815501e6089c8f690bf07390456097809502c619d44b981ea81db00ac8de8d5301ca04bc047826920ee00641c1802b01ee46f406f869501c604541f880fb0272056c96280ed0cea341426989f9134e0bf44f9413981be04bc83b801901ca03ec22983f1011e09a400991bd05a20554079822723da38241cf4115825e02540b1867512e615ea07bc577237a03da081c04b266e0eea04cc67d082a026496f40ff808e04f404540e5849a066c097808b0032004c1fb80e501fe19e423c83a281ff0394097808f01160fdc00d801300320acc3e0851f01be00ac34a80e3074645cc07d83d308a613c485f80ff01e604540ab8155036e0f04308827705c2099429840ff825e022c1fb80e50026037c01587c10746038c00c80fb08a642fc8b9822706fa03fa07dc0fb01364bc2072c0e3025e022c00c80e51b620fdc06f802b0d2a0fd41ea919908a60e4c753810301e604540ab8675002a2c847d68f8b046614e2081c02b025e022c071801901ca46643e083d51b62037c113837d0206175c2c180fe820700ac097808b01c60064072919907aa037c113837d258a11446d880470f820dbc06982af02ee03fe00a80f7805635a41b7800301cf357c0378d2e81cb0f4c273915301f5038e097802b01be366c2df824d0116006400980e3017e03cc07d819b0f86114c22483d30bfe055c0fc83a31faa37f400a8b2081c7087c045804701be16fc15980e506ee37bc07140e58b7e087c07285610a660752072c5bf01160dbc10f80190566039413e908125890396195821081c707544cc40df848204fc04740db8a0e076a061c3f704d609bc738808c816f023c13282e081670fc405991190846225a059c42508522252057c423119502a60d28340806b33141ac9046804308343e2401597a62832005cabd0c760232001c003172e00ac5cf813901664c4a001c0a9071e04e4059802b0042000c01a800b237a379c05780b7025200545a58bad0126005c6834015827202b401480b300f61be46bf80151c2e2d341f08239131902de6f384db011e4aec05b9209154e048c06d40af827202cc010800316de14ac5b880e7153e2cf2005d1bd005600845b58003174202a45d1859f0a4a04e4059800b015a1a340578e40815300ac0548b9e815f13cc7788b5a815300ac1c78003197a1504057905f17a604e48de80ad1bce136c059800b004200d406180a9027202cc0018baf170e2f1c295880c8153130407282310152048c93c8bd51225030e1c78de70b32136c8de81390166002c0018b4116962d3c1c683dd0a562ac48228123167d02be1c785b51bce0e3a04ac12f03c500562208b48801702bc5d48003174e04e406f820d0016025400a80df0e021be4375875913a23e0a005c139001646f45e340918876100200ac02b002a2dfc1b3800b237a2d042208de700062e0c0578b850a4a04e406f820d0b3e10140108093005202b45e3890116e6396437e83070a79005609c800b01be02bc015802100060244285849b08060fbc08d804b041a149406180610d3219f42608ab10be228cc27087ef08d6023454f83b5248e03dc00a40c38042000c05785c6812302bc015802100960ef486683f9083a030c048400b806a02bc0a08b3700562cc41f08197087a037c0018b350b3e14940058405004212e407f8b2901c62c8c08a816081c700ac01a8b31097210f4081846302e61e040718b2a828302bc0a080ad01fa00847058161a0ee04bc00c8049226105060018ba701be08340578197080a00a403d86ff1b4a3c2c04a40e38ece0ef489140af871e02bc06fc02116d902be7658139016600ac0578ba514be298478d82ad01be46f426d8605169e3d6c65d40df80562e9409c80b326262e72057c003015e)) (q (ReplayFast.packedGroup 6 0x400882190056165c00c8d691a1632cc63493091ac5009e00c800500e6049c000800d043202b46cd836f000618e479591511bfa0e8c009808b029e0112008c001001a0864126819b0b7e3d342af801122bd00762bb8000802300040068d9b0b7e06647a6821b23e20acc1bb83c104ed0006015800080131a740604001801a165c000806d23ca012c00e8011071209340cd8005003240dc8ed80770c661f04156838301e6069401392db00fa0eec6ea8ab920ca007c1ea85d7072a18a41e784e10546041404188190012156423681830709020e23781470c4d01f60068597000209340cd806d206e0e0c02591db01e64b6c00c81a5055a1f0431991e5003a004400284a91e8210741ea83cf0bb2138428882a30c5204141498147220a0b8413282ca80db0e2400e8441002200342cb8001000a00641b7800300fa0a841af916b09aa1d6c18880ad0e2616f4773806d0bdd01f61c4801d06de000c1ae8097071a00f414b916a80ef433455486330f8212a403e4011801a165c000824d03360dbc7af8f4d1b22141c719821b0096043423883ea801b0034008805980560e22022c0cd01bd007600c83e4802302dc00282010022003400e8045012e01641b78003019a001400c80ad06ea000422080b700462f1c48087010dfa0b8c71f8ee90b4e029c202828f26760d7c09d84e106fa048c85c83430a860cda00ec011003a02da02cc011000a02dc13987dc808b1f040948011000a41f405b4027809617cc71c86ab07a90046006801900220e64013848b000a447431983db046e02b402c4011804e004405b4027803200341b780030916009c1cc916b0eb61ce400c80b7000a0dbc0018023041d009e88e843b07aa09340cd903705660ab428d8102801b020c013819d005608642f88577016e00641b78003008a14940428d6900ee13d400640778032001403982c91ad201dc6904085896e00ac06180bb0109030e2cd8525096e15dc2a0800500e6006433e80c3062e346c3608e850f621e243c080131c7e45640d387ef09e6253a061c67d0132178a041c0270aee067405b80450a4a0fdc10c802b010635a404284c70177193400c836f0006116c63540858056354a041c5f10a8200641b780030106021496f800d801a31a2042c5f102563482041c00500e600641b7800309ea0c5c03bc36f000613d400c8085189901160138577033a00ac05b800500e600641b780030c4a01146288d1f010a349a022c52b1ace00641b7800309ea00346334027804e15dc0ce8d2d016e06740138045087600ac295836f000608ec6b340459bce166410c8577005600141b7800300460f542918d2d008a01dc10a8083001a04142e68d688107006463a407780320dbc00180bb188901161ea85231bce16641b78003000a008c00c8123254a192410080f0804f02dc2928de70b3208642bb8027008a00ac002836f0006008c00c821500ee39643278c530a7e35a203bc10b000901160138019013a069426d819d005608642f88577049a066c15980b7000a01cc10080450106060456d80771a09020e5748d0b00ef01dc13b4027833a02dc1b78003007a0e342928de70b32086404e80830476009a041c36f000600f41c685251bce166410c8577013a00640138441010631da013c24d033600ac1598005003235a46358b0d015a2ac46ac802704ee341427980e28177003468240b7816e15dc24f40b7816e00ac6b240b7816e1104002836f000602ec0ce849122d61d6c3898f630fb902ee6b7849f091602dc002836f000602ec04e821917a634cc260867d03fa379c68e80bf820e021205dc36f000645ac3ad80b708823de205bc01918e5020e3a0848b098219f420a85410be2136c51240598a5a0dbc0018005004600641e583e307c2080460c81530e021bac709404f8a42104c22083c8804f001400c8194800b00140ce8027000a006402780d900b202749218219034a341c33a80bb070602fc05b82d1103205540a3808307ed02de05d8383000a013c10c924311d602dc06186350b820b8205bc0bb009e00141c18219248623ac6e58db90c6a17040a580b6817f341c087810118c902ee04e824d03360164027802b01b2009c159836f000640dc05f82c104ed0166002880b009f009c60d802b009d014e0c589290cb2249a027c0051b36136c1b7800300a6013c60b8bf900de303a029c14d0009013e5fa800500320dbc001804f18122eec22084d504323042027c36f066a000a013c0050432013c013819d0aee00ac00c836f000630740e18bbe809f001460f80278a760274126819b056623ac4059243043200dc6e58db90c6a1704013804f04d2099413383f702aa0b8413b85d30bbe0f049a5404f84320acc04781490296051c06182e12579009e10c9243101619d404e824d033600ac1598027011a023c02381490296051c06182e104ee17841e0898e804f09a41338014803b1104008c36f0362000a002c229017603b46e6801101f600142704011817608a46e680f70b32006400e83d905da013c008401d845203dc00e8dcd004d013e0848114804f166400c8dcb1b720cc407e81ed04d213843198355023a0e6200ec2291b9a014c07b8229005602ec2cc801906de000c00e804f0795007607b822906de000c05d8599003a009c027c02b1b960cc46e680fd09c2170408a804e804f) (ReplayFast.packedGroup 6 0x462c00581b50c3e18742ee83bd07ee00340018b2115be2c642dd8b15001e2a0c6e59127138e2c4c041400f8c3e188c03e8dab012212b2005c00107e600341fb83bd037603748c58003001603642dd807300f20114778801901d6307c6b98d5f0056003c6b44045800216ec00181db216a011460f8d2f1ae620ec21a8111085645cc4b984231191011601580010006076c2a090b50b7604640228c1d17ea02646094045808a20ec21a85591b7e059a03cc001001a0fcc1de83f7001616ec0398cef19da333401585410132339a039c5f100f2051200cc00100160fcc00683f7077a06ec06e8ef101d616ec253803923160064041830b00da061c2ac80490f42274c0e2406d800201ca00cc001001a0fdc005806d0b76129c01c918b104a005400c89d5038a4184040c5590f410116102882a804f383c0a1915c8027004c466401b886210ac4b34013815e2322005c00107e6462c005800d07ee171400d8013006e0e5455e808b147e12341178f070596399c3668027228e00ea013c23f0089006e000800d00da0fcc8c5800b07ee17141de83a31c1e006c1168db9006a009c154823f109e01160008035045a000c8a38e670d9a09244324027a34a213a00dc001001a01b41f983bd0746383c005801b0116023451f81b30556007c8d28e7b0102011200dc001001a002c1fb85c52316000c024802705520dec125808f00360214246822f007642a43f9408580023c7201dd1af0151009e000806d07ee171406e91a50586006c4e9809c803700043ce86090be9002e000800d07ee171406e80391de200ec00d806d004e469404180850016012478682c3065e0cec04ed2030db20d94047408586160ff426c809e810700040d18fa702de28fa013c00105560a547d38a3e8037000401d8ef100720fcc00683f7077a06ec06e801b00da009c040823100e738147868a3e804f009c05e8abc80db000410540278586012495d81bd1cf618ea00dc00100763bc401c800d07e60ef48c58003055a0aac7078a3f00363e9c25e82d1004d00ee0008ef107e60ef48c58ac71ba2383c00a8dc92316000c013c0cd004d00660008015001a28fa00ac049035a0232006c0012316000c015800d002a0fcc82f83f7048e037403681bf03b62b1c0da8dc913aa077c77888ed05aa04bc0b280fd0c0a374c39783d50b02023401d801920c101b6000800d07ee03742c6801500da00e477880731e36020c3888f3504623b741668f7320ee49fc0b28587024d01ce000806d001a15dc2c6802b2316000c16082af00e601f4561408380da00e4765800d0afe3bc41fb80dd0b1a417c0158f1b052a0de40d18fa7012a49ec0b8808b011a06940a385870b020d0c30385f880fb2b7c58a8681161901ce00a918b026501b6000800d0b1a0054246802b001a15dc7658015231615042c6806d0002163482f8003228e25cc6df915102c604bc0d28249045e2192036c001045e213a02dc82f03e2023a022c22f091a213a013c7fd0ff610a43fc401d81ae34ba00ac0011b9643640068e3107ee45cc1b58db90dc600dc06c802b1e3a044c6e6833106421f54397868302921e840cf400d800200ac8c58003001a03646de86e321b2372c1f884791e3a0cc40ab905f1d9615fc1908bd3141a039c6b4401180de339a006c001001a03f4015918b0006136c0ab910520be3b2c0a5824717a6022c009801b00760e7c1d183f122e600446e98cbf078246fc28b81d5141a049c6778015067206840df801983da2c7407440158492000a006c4df005600341f8839f0736004c046858107aa11ac6e990770e5d0036015800d1de241041d1801309b6000455e8bd30116150483b8151029e069400a91bf0a5e08bc2468801176a03e40d7833e802b14d415b400d801a17742f485e50b0e374a006c0010022145c015918b09b60fd482f824722c232fc1e0839522e62f4c8df81d500320034000905f034a091c78d82ad002a08c414a83710685005600082ad034a068400d808b02a200541a28cef0592342c01a825f01dd0066000822f091a200418a82c880233674297846b0b5d003615381df2429001e000822e800b083473481291d0e022c0478003007608dc10b400180020064006809d034a004422b8005015a366c25b85bf06de000c0118073019a102c00381270296055c10f808b233600ec0df805b02f21bcc14785b2800f0044205836f00060334000809d049a066c22b8005003202b400682b30b7e366c01180270b4e001c0228e1f00b606fc00e878b1d763a6c0f6827d0706056413b83c11181007600680010022102c1b78003019a366c25b80450ed210e40158597043217c40028019015a16fc785801d08d101161b78003019a00442058005003202b401380ab051e000400682190056366c25b86fd0f0a3a6c785846903da35a4324865123da3412013c01108160dbc00180cd005600340008597043217c40028019015a366c25b85bf1dd21c1c3c2877b1e1611a421c801d9aea35a2008c001001a366c26d8001001a366c013837d003202740d2821f0b7e466c1b782b300220774167833f0296022c01d81bf005600140018023019a016c37887591aa60dbc001801d22d6346a013c02b001a00042cb82190be2006404e81a5003a150400280ad0b7e01cc0938027008a014c6df87bb0bfe0a4c6804045801a))) (q (q (ReplayFast.packedGroup 6 0xdb4267802b00ea101a017c02f1cfd00664e9838704ed003e0188068800300640158dcd001600dc753833109c24a4407e817b0002003c1e584b9014900de005801115ee138c01b802b06623a9c6e68019009e13841f1844b05ca025c91380e10e2a13fc7748f1b051201a60548068814f2ae48f14069814e02aa031cecd0016018a003c191000d004e15582a90025014602880d2800701a4001406b80d6000a055d26f000502a60688002814f074c00140a3877e000a050c0cf000500ce0198002805f00bc00140318062000a01fc03f000502767df80c4808b0144022402380460042007c1ff001d026e24582c4813307bc33f40098c92002204ac0a12675024e0b58010812341d405a408f826e21a2020c041002102160f98010810747cc0eb406b807e01aa000c0010021020601581e480ff012c8574045804a002c03d86fd1c3e3f7c02e84051e9a0112008c00b002101be037849e80db013403140238142000c011802b00da398a03ec1cb0de50006000811a80f3000408f40638002018a039c001040d01be000864080870004021406d800218ba032c001247901860008d9680bf0004030405b8002032a022c00103d100ee0008aa6806b00046c6402180023f8a00ec00100c9006e00085c6802b00042e440138002092a008c00107210036000822a801700342bb800b1b9603f46dc81ed1b9a3a9c198802b22b6000c0088d1b19ee003c6264011802234046a986a518c500460378c6b1a0a003e21f80fe801b00ac2bb915b0016373406c80031ab635940378d2a80170004015800d07e6137c02d80130d8a002c123854120be00446d88ed522b6000c007801b002a1d7460f85090b061a8200dc00103b6064c3938dc903be142430182d50b0600d401d805f258a023c04d914c802b00ac4b0896512be1094216895d118e0cf40a7896312661a6c24a8d6880270004008800d07e6137c2e283f480230004015800d07e6137c02d800b07ea36c48ad8003001e14ec06d8555003625844b289630d36307a006c0010056456c001800f001600540068be3002213f40b68d9c801b0004005915b0006003c00a801b00560ef42a083931836036c28187c3001a079c022400d801a0fc4009401b80021d742838c1a802b0004005915b0006003c00a875d0a1214ec015801d1b62016c60f801b0042136c1f885830319008600e800b1b620ef40158541072601cc1fb401d8002456c001800f17c2137c1fb8ecb0016456c001800f002a0ef45fa802b0a820e4c2798c1d182610548b5875b1c36362c12a807311f221ea00dc0010b522f8200ac00100560ef42a0800b0726456c001800f00f201b400a8e371b92427c063401392d625c42138425119e25b44bd400d91ce18044b68013003600344b4400f801e01440058021003a141c85a806c804300ac2bb854100a2002c76a84db1bce0e4c06e807300da18746d886010d9a42d43e8847e803b00ac2bb854100a2002c03690b50072142400e839300420fdc039896d00fa22543fb842b112501f603e8423084e1fea03ec89b08621fe2039c0b31136224c217889e8043002c2bb805100da42d401c801d07261424015854109e6137c1f88db100b6160c03980211a5d01ce3eb818d02b2055c2d480b104a201cc6ad4021804635c46b48b1f1636357c1068021082a028c039c89308be228200ec02b0aee150400583f3073a12dc26f8405067a36c402d86a10bee00746b4406d800200ac2bb8541001601b40398835002a23946e485f70fe901ce000802b0aee1504005839300f200544728dc903be0b5431380b101920fc412b889c80db00ac2bb8541001601b41c9807300f320e441b8423084e109441d87f1107e137c4b940738002005439388e51b9203e2036c001106a1c9c425400f801e0004765802b19de01b42608ce680db00042bb8ccd000215dc005802b0a823b2c02d8db103ce33bc036807307e60e4c000862700562b045618ce71e36105416b8a2301a901ce000802b09b6339c9058cde80db0004675400f801e004600080110f8633aa008c001005615dc2a0801119ce0004015805b19de333400084d525be10f426d8cde80230004676400f800233b4000853b0046002c2798525001e379c04991bd0b32330c10085450f5a3aec03d81051871003e000802b0aee002c279800f09be0fdc2cc8cdf0002149401580231eae330c1c08095002213d405f8c3080230004673400f800214ec67785c500b6003c0d387a319ce166c0dc923a801f000466f400d884e25ba005c00f001a3bc4005802b002203646e584791d4e173c07a83d4802300ac008800f04c600342bb8ef1004e002c1f880392316000c26f857f0be201b403f8d731a5e307c03984151ad101ce44e887b04b20442036c00109be05444e9808b25760712007c00f002315dc005918b0002333400184db0056004466f400f8002462c00190b503b6003c00685771a5a002c01584df0be2348c4218d2e801f462c0018119001a00f400780191cde011660e859f0b46306c3e18c1e8033000406c8f1c801f0004005918b0006076c85a883507e20782005c0012316000c1f983bd001618740da800f003242d421a401980022b0a007c0012316002c0da861f0c3a0afc15d83f7001a00e400786990b8a28fc03681c50101003e000800b15860004778803907e6) (ReplayFast.packedGroup 5 0x18cc6e6800b000a000c008802b001e0034003800b083e000c0048025019a005c00c803d0dee015c03e848e8033000c005800909220dd46d587011c7e1ed4375809c801b00ac00640078016001c001400f89921bdc25f4007a2ee1612002c005001637340018011045203346d586fd1c3e42d402e40058012002c24f4003806600fc72d802f005600240058011010201bc00383a3081e000c00e801b09ba0244123808b011a00ec09a858107aa11cc2388005017200648964005846a138c00284e48007000c05180070746009c207840d00560024005806f010200fc72d802f00be1a6400791bd011602340f88129026a027c4c4858f0a4633d411a812509ca02b41c683dd1e6d003e34c8081005600fc021809b001e42b48a78088801f19f4516841506b9001e00180a300560024005806f072602546ed82eb0836003c00d8073000e1a644a0400f80120bac01f8247237a022c2748135013e007a003c699010200ac021868f0cfa28f451684251441000e0158009001601bc017839d073e01ac001840d001e001c03189a2801f0284005803f0012007400d8091048e027c0c28034801b049437b84a08013003c06c800d00220024005801d0cc613748ca80cd015a00c4022400f801600b4004858b0086007404880d9001a003c0148085015a01ec38086eb0125003e004858b010200fc021801d012200cc0ba8011001e3d3471983b1234a01c4270813107c900c606c81f3001900b60518076802f01541ab400d801608a2004c00b001a013400482f9005a00ac00b87e30061005e0068385009a00ac006801724660024091866d06f218c402991bd015900c600884a3080e133c03382b8802f00dc0048123001a013400882f9005a19b401892d90da615741128db109e6283400b817c806f00ac006804d0be100c6004800d0cda45cc5068384802f128c1f48311216a00a404c400d809a0024336800d00561adc85c881b09ba44fc22386db011e1a5a006c3810013379c02c800b09c2036400b848b001a00c47b880611f1608a408c84dd02160a441c28db1121211e4004403181b200dc1bf8030806f005c01b84e10916003428383931f160026026801109ba0e1402d836d02320a444f189df13d227ac027815908660022027c9df0d9627b201bc0d90c3a00c426e8db0806300342ae80611de2020c8104017801a002c008804d01b2138427c8229232a005c1f2400d801a198c018802b070a060c1c4403187ee0036331800d1bce0e12006cde70cb6198c2368d9d00561a3c23d84770cd2036427080791e9a0a8c00680312586016c1824031802213841b68031021623f2018c4e10022)) (q (ReplayFast.packedGroup 3 0x1401c840d002a11e408b80130042014404f8a3b0c7500560058007001200ac0208011002e137423b801500be453c00987310319005e206800f0006002c003800d0022001401c80130042014400b809f0c7617ec09b815e802f04bc0ae400f8016001402580950022021c0248047000e000c032801300a2058c23c815a800f002c002802b0006005c025800f000d005e00280390016000c72d8017000f00340034017800a00e472d8dcd001601b40088e33005600248f282990b0a01bc02f86990afe07c400b8e39075e49fc00f858f0b0e148c1d1818913922734114869b0046127a00bd1e523c601fc2c48f648023) (q (ReplayFast.packedGroup 2 0x1c00a8005081a004c010841d00a2029c0048041000645dc00d91a50241001600a80050072003c72d80030016001c00680110056002404a83a30a0236cc00d807323c61a6471c914f1b623b14032933501c900560028039001e396c001800b001a38cc00a83a30a023d9200ac00f0006002c003800d0022) (ReplayFast.packedGroup 1 0x1600ac00185710001000e001817a800308a406c8000800700ac001800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29677 : (runProg 6 (evenMask 217) (s29677,get4 s29677 0) p29677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h71 h72 h74 h80 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4753 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1105 21),Z5735,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2106 121),(R (R Z7012 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4856 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6087 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2377 u102 102),Z7506,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3234⟩,⟨⟨(R u10 Z677 10),Z5100,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1504,(R (R Z6658 u52 52) u116 116),Z1504,Z1504⟩,⟨(R u98 Z2577 98),(R (R Z7719 u52 52) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3378⟩,⟨⟨Z908,Z5431,Z908,Z908⟩,⟨(R u80 Z1648 80),(R (R Z6852 u52 52) u116 116),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2836,Z3742⟩⟩,⟨⟨⟨Z35,(R (R Z4778 u8 8) u72 72),Z35,Z35⟩,⟨Z1137,Z5813,Z1137,Z1137⟩,⟨(R Z2221 u108 108),Z7308,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z463 10),(R (R Z4881 u8 8) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1357 u74 74),Z6276,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2412,Z7541,Z2412,Z2412⟩,Z3268⟩,⟨⟨(R u80 Z712 80),Z5175,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1521,(R (R Z6700 u52 52) u116 116),Z1521,Z1521⟩,⟨Z2646,Z7786,Z2646,Z2646⟩,Z3491⟩,⟨⟨Z932,(R Z5465 u36 36),Z932,Z932⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6875,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2867,Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4797 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u71 Z1182 71),Z5954,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z2291 37),Z7347,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z555 91),Z4912,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),(R (R Z6478 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),Z7564,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3284⟩,⟨⟨(R u71 Z765 71),Z5282,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1548,Z6770,Z1548,Z1548⟩,⟨Z2771,Z7809,Z2771,Z2771⟩,Z3574⟩,⟨⟨Z992,Z5492,Z992,Z992⟩,⟨Z1851,Z6929,Z1851,Z1851⟩,Z2905,Z3854⟩⟩,⟨⟨⟨Z181,(R (R Z4831 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1225 u8 8),Z6028,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2350 u38 38),Z7383,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3196⟩,⟨⟨(R Z643 u5 5),Z5021,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1446,Z6590,Z1446,Z1446⟩,⟨(R Z2482 u108 108),Z7675,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3317⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5379 u36 36),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u91 Z1596 91),Z6804,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2803 u102 102),Z7840,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3651⟩,⟨⟨(R Z1041 u116 116),Z5606,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1972 37),(R (R Z6978 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2937 121),(R (R Z3987 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1109,Z5748,Z1109,Z1109⟩,⟨(R u44 Z2129 44),Z7022,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6100,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2381 u102 102),Z7513,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3245⟩,⟨⟨Z681,Z5124,Z681,Z681⟩,⟨Z1508,Z6668,Z1508,Z1508⟩,⟨(R u98 Z2587 98),(R (R Z7728 u52 52) u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3415⟩,⟨⟨Z916,Z5440,Z916,Z916⟩,⟨(R u80 Z1652 80),Z6857,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2845,Z3747⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4783 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1141,Z5832,Z1141,Z1141⟩,⟨(R u44 Z2229 44),Z7314,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u10 Z481 10),(R (R Z4885 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1379 91),Z6354,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2421,Z7545,Z2421,Z2421⟩,Z3272⟩,⟨⟨Z724,Z5188,Z724,Z724⟩,⟨Z1527,Z6720,Z1527,Z1527⟩,⟨(R u37 Z2708 37),Z7790,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3519⟩,⟨⟨(R u27 Z945 27),Z5473,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1787 u36 36),(R (R Z6879 u52 52) u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2874,Z3814⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4802 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1194 71),Z5986,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z2311 101),Z7364,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3158⟩,⟨⟨(R u10 Z567 10),Z4943,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1401 27),Z6500,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2449,Z7654,Z2449,Z2449⟩,Z3299⟩,⟨⟨(R u80 Z806 80),Z5323,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1554 27),(R (R Z6775 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2778 u38 38),(R (R Z7813 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3596⟩,⟨⟨Z1016,Z5503,Z1016,Z1016⟩,⟨(R u37 Z1880 37),Z6948,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2909,Z3862⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4840 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1231,Z6054,Z1231,Z1231⟩,⟨(R Z2355 u38 38),Z7387,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3201⟩,⟨⟨Z648,Z5032,Z648,Z648⟩,⟨Z1470,Z6600,Z1470,Z1470⟩,⟨(R u121 Z2523 121),Z7679,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3325⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5383,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1608,Z6823,Z1608,Z1608⟩,⟨Z2807,(R (R Z7845 u52 52) u116 116),Z2807,Z2807⟩,Z3666⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5647,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6986,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2941 121),(R (R Z4035 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4762 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1113,(R Z5757 u36 36),Z1113,Z1113⟩,⟨(R (R Z2166 u74 74) u108 108),Z7026,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u10 Z1324 10),Z6250,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2392,Z7520,Z2392,Z2392⟩,Z3259⟩,⟨⟨Z691,Z5136,Z691,Z691⟩,⟨Z1512,Z6688,Z1512,Z1512⟩,⟨(R Z2618 u52 52),(R (R Z7772 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3441⟩,⟨⟨Z922,Z5450,Z922,Z922⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6861,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2855 u103 103),Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4787 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u85 85),Z5848,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2236 44),Z7334,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u10 Z485 10),(R (R Z4891 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1383 91),Z6370,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2432 u103 103),Z7555,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3276⟩,⟨⟨(R u80 Z753 80),Z5192,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1538,Z6726,Z1538,Z1538⟩,⟨(R u101 Z2732 101),Z7794,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3525⟩,⟨⟨(R u91 Z971 91),Z5481,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1800,Z6883,Z1800,Z1800⟩,Z2888,Z3822⟩⟩,⟨⟨⟨Z141,(R (R Z4806 u8 8) u72 72),Z141,Z141⟩,⟨Z1208,Z6000,Z1208,Z1208⟩,⟨(R u101 Z2320 101),Z7368,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3174⟩,⟨⟨(R u80 Z608 80),(R Z4956 u36 36),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1423 91),Z6571,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u80 Z2465 80),Z7658,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3305⟩,⟨⟨(R u80 Z813 80),Z5339,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1572 27),Z6794,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2786,Z7817,Z2786,Z2786⟩,Z3603⟩,⟨⟨Z1027,Z5507,Z1027,Z1027⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6954,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2929 57),Z3874⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4845 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1242,Z6068,Z1242,Z1242⟩,⟨Z2361,Z7391,Z2361,Z2361⟩,Z3206⟩,⟨⟨Z660,Z5051,Z660,Z660⟩,⟨(R Z1495 u85 85),(R (R Z6614 u52 52) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2537 u97 97),Z7685,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3351⟩,⟨⟨(R u65 Z866 65),Z5393,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1635 80),Z6827,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2817,(R (R Z7850 u52 52) u116 116),Z2817,Z2817⟩,Z3690⟩,⟨⟨(R u21 Z1097 21),Z5661,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2054,Z7003,Z2054,Z2054⟩,(R u121 Z2945 121),(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4767 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,Z5789,Z1133,Z1133⟩,⟨Z2207,Z7030,Z2207,Z2207⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4874 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1351,Z6263,Z1351,Z1351⟩,⟨Z2404,(R (R Z7535 u52 52) u116 116),Z2404,Z2404⟩,Z3264⟩,⟨⟨Z705,Z5147,Z705,Z705⟩,⟨Z1516,(R (R Z6696 u52 52) u116 116),Z1516,Z1516⟩,⟨(R Z2641 u116 116),Z7782,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3447⟩,⟨⟨Z927,Z5461,Z927,Z927⟩,⟨(R u98 Z1758 98),Z6871,(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2859,Z3778⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4791 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 Z1152 21),Z5852,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7339 u52 52) u116 116),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4900 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2436 44),Z7559,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3280⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z5214,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨Z1543,Z6730,Z1543,Z1543⟩,⟨(R Z2748 u85 85),Z7805,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3546⟩,⟨⟨(R u91 Z980 91),Z5487,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1815 u97 97),Z6924,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2895,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4811 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1219,(R (R Z6016 u52 52) u116 116),Z1219,Z1219⟩,⟨Z2341,(R (R Z7373 u52 52) u116 116),Z2341,Z2341⟩,Z3181⟩,⟨⟨Z637,Z4962,Z637,Z637⟩,⟨(R u91 Z1427 91),Z6582,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2475,Z7664,Z2475,Z2475⟩,Z3313⟩,⟨⟨(R u80 Z822 80),Z5371,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1586 91),Z6800,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2794,Z7836,Z2794,Z2794⟩,Z3642⟩,⟨⟨(R Z1037 u116 116),Z5594,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1960 37),Z6973,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2933 121),Z3881⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4850 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1251 u72 72),Z6082,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2368,Z7395,Z2368,Z2368⟩,Z3210⟩,⟨⟨(R Z669 u69 69),Z5089,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1500,Z6619,Z1500,Z1500⟩,⟨(R Z2563 u52 52),Z7702,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3372⟩,⟨⟨Z896,Z5402,Z896,Z896⟩,⟨(R u80 Z1644 80),Z6837,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2830,Z3696⟩,⟨⟨(R u21 Z1101 21),(R Z5715 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2093 121),Z7007,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2951 57),(R (R Z4743 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4755 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,Z5736,Z1106,Z1106⟩,⟨(R u121 Z2109 121),Z7013,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4857 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6088 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2378,Z7507,Z2378,Z2378⟩,Z3236⟩,⟨⟨(R u10 Z678 10),Z5115,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1505,(R (R Z6660 u52 52) u116 116),Z1505,Z1505⟩,⟨(R u98 Z2584 98),Z7721,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3380⟩,⟨⟨Z910,Z5432,Z910,Z910⟩,⟨(R u80 Z1649 80),Z6853,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2837,Z3743⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4780 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z5820,Z1138,Z1138⟩,⟨(R u44 Z2224 44),Z7309,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z471 10),(R (R Z4882 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1358 u74 74),(R (R Z6278 u52 52) u116 116),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2415,(R (R Z7542 u52 52) u116 116),Z2415,Z2415⟩,Z3269⟩,⟨⟨(R u80 Z713 80),Z5177,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1524,Z6715,Z1524,Z1524⟩,⟨Z2700,(R (R Z7787 u52 52) u116 116),Z2700,Z2700⟩,Z3495⟩,⟨⟨Z933,(R Z5469 u36 36),Z933,Z933⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6876,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2868,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4798 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,Z5956,Z1183,Z1183⟩,⟨(R u101 Z2304 101),(R (R Z7349 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),Z4913,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),(R (R Z6480 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2443,(R (R Z7639 u52 52) u116 116),Z2443,Z2443⟩,Z3288⟩,⟨⟨(R u71 Z768 71),Z5292,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1549,Z6771,Z1549,Z1549⟩,⟨(R Z2774 u38 38),Z7810,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3575⟩,⟨⟨Z995,Z5493,Z995,Z995⟩,⟨(R u98 Z1857 98),Z6930,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2906 u116 116),Z3859⟩⟩,⟨⟨⟨Z182,(R (R Z4834 u8 8) u72 72),Z182,Z182⟩,⟨(R Z1227 u8 8),Z6038,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2351 u38 38),(R (R Z7384 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3198⟩,⟨⟨(R Z644 u5 5),Z5022,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1447,Z6592,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z7676,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3319⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5380 u36 36),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u91 Z1597 91),Z6805,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2804 u102 102),Z7842,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3661⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5621,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2011,Z6979,Z2011,Z2011⟩,(R u121 Z2938 121),(R (R Z3991 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4759 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,Z5749,Z1110,Z1110⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7023 u52 52) u116 116),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R Z4864 u8 8) u36 36) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6238,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,Z7516,Z2382,Z2382⟩,Z3247⟩,⟨⟨(R u10 Z688 10),Z5125,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1509,(R (R Z6674 u52 52) u116 116),Z1509,Z1509⟩,⟨(R Z2589 u116 116),(R (R Z7729 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3417⟩,⟨⟨Z918,Z5441,Z918,Z918⟩,⟨Z1654,Z6858,Z1654,Z1654⟩,Z2847,Z3749⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4784 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u85 85),Z5833,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2230 44),(R (R Z7316 u52 52) u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u10 Z482 10),(R (R Z4886 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1380 91),Z6358,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2424,Z7552,Z2424,Z2424⟩,Z3273⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z5189,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1530,Z6722,Z1530,Z1530⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7791 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3521⟩,⟨⟨(R u27 Z954 27),Z5474,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1788 u36 36),(R (R Z6880 u52 52) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2875,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1196 u85 85),Z5994,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2313 101),Z7365,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3166⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4944,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u27 Z1403 27),Z6511,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2452 44),Z7655,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3300⟩,⟨⟨(R u80 Z807 80),Z5324,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1560 27),Z6776,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2779 u38 38),(R (R Z7814 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3598⟩,⟨⟨Z1018,Z5504,Z1018,Z1018⟩,⟨(R u37 Z1882 37),Z6950,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2910 u116 116),Z3866⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4842 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1234,Z6056,Z1234,Z1234⟩,⟨Z2356,(R (R Z7388 u52 52) u116 116),Z2356,Z2356⟩,Z3202⟩,⟨⟨Z651,Z5033,Z651,Z651⟩,⟨Z1476,Z6606,Z1476,Z1476⟩,⟨(R u121 Z2525 121),(R (R Z7682 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3326⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5386,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1617,Z6824,Z1617,Z1617⟩,⟨Z2808,Z7846,Z2808,Z2808⟩,Z3668⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5648,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6988 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2942 121),Z4455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4764 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z5764 u36 36),Z1114,Z1114⟩,⟨Z2170,(R (R Z7027 u52 52) u116 116),Z2170,Z2170⟩,Z2998⟩,⟨⟨Z406,(R (R Z4868 u8 8) u72 72),Z406,Z406⟩,⟨Z1329,Z6258,Z1329,Z1329⟩,⟨Z2395,Z7531,Z2395,Z2395⟩,Z3260⟩,⟨⟨(R u80 Z699 80),Z5141,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1513,(R (R Z6690 u52 52) u116 116),Z1513,Z1513⟩,⟨Z2632,Z7773,Z2632,Z2632⟩,Z3443⟩,⟨⟨Z924,Z5452,Z924,Z924⟩,⟨(R u98 Z1752 98),Z6862,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2856 u103 103),Z3756⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4788 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1146 u85 85),Z5849,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2239 44),Z7335,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z524 27),(R (R Z4892 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1384 91),Z6371,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2433 u103 103),Z7556,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3277⟩,⟨⟨(R u80 Z754 80),(R Z5198 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1539,(R (R Z6727 u52 52) u116 116),Z1539,Z1539⟩,⟨(R u101 Z2734 101),Z7795,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3539⟩,⟨⟨(R u91 Z973 91),Z5483,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6920,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2889,Z3823⟩⟩,⟨⟨⟨Z149,(R (R Z4808 u8 8) u72 72),Z149,Z149⟩,⟨Z1210,Z6006,Z1210,Z1210⟩,⟨(R u101 Z2322 101),Z7369,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3175⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4957,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),Z6572,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2469,Z7661,Z2469,Z2469⟩,Z3308⟩,⟨⟨(R u80 Z815 80),Z5348,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1580 91),Z6795,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2788,(R (R Z7833 u52 52) u116 116),Z2788,Z2788⟩,Z3613⟩,⟨⟨Z1029,Z5508,Z1029,Z1029⟩,⟨(R u101 Z1901 101),(R (R Z6955 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2930 121),Z3875⟩⟩,⟨⟨⟨Z247,(R (R Z4846 u8 8) u72 72),Z247,Z247⟩,⟨Z1245,Z6072,Z1245,Z1245⟩,⟨Z2362,(R (R Z7392 u52 52) u116 116),Z2362,Z2362⟩,Z3207⟩,⟨⟨(R Z665 u69 69),Z5052,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1496,(R (R Z6616 u52 52) u116 116),Z1496,Z1496⟩,⟨Z2541,Z7699,Z2541,Z2541⟩,Z3352⟩,⟨⟨(R u65 Z872 65),Z5394,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u80 Z1640 80),Z6830,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2827,(R (R Z7851 u52 52) u116 116),Z2827,Z2827⟩,Z3691⟩,⟨⟨(R u21 Z1098 21),(R Z5670 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7004,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,Z2946,(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4775 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,Z5792,Z1134,Z1134⟩,⟨(R Z2217 u108 108),(R (R Z7031 u52 52) u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4876 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1354 u74 74),Z6264,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2406,Z7536,Z2406,Z2406⟩,Z3265⟩,⟨⟨Z706,Z5165,Z706,Z706⟩,⟨Z1517,(R (R Z6697 u52 52) u116 116),Z1517,Z1517⟩,⟨(R Z2642 u116 116),(R (R Z7783 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3449⟩,⟨⟨Z929,Z5462,Z929,Z929⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6872,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z2861,Z3780⟩⟩,⟨⟨⟨Z88,(R (R Z4792 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1163 21),Z5869,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2276,Z7340,Z2276,Z2276⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4901 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),Z6450,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2437,(R (R Z7561 u52 52) u116 116),Z2437,Z2437⟩,Z3281⟩,⟨⟨(R u80 Z760 80),Z5215,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1544,Z6765,Z1544,Z1544⟩,⟨Z2753,Z7806,Z2753,Z2753⟩,Z3550⟩,⟨⟨(R u91 Z982 91),Z5488,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6926,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2899,Z3833⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4812 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1222 u8 8),Z6022,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2342,Z7374,Z2342,Z2342⟩,Z3192⟩,⟨⟨(R Z639 u5 5),Z4963,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),Z6584,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u80 Z2476 80),Z7665,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3314⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5372,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1590 91),Z6801,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2797,(R (R Z7837 u52 52) u116 116),Z2797,Z2797⟩,Z3644⟩,⟨⟨(R Z1038 u116 116),Z5596,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1961 37),Z6974,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2934 121),Z3883⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4851 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1252 u72 72),Z6084,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2371,Z7501,Z2371,Z2371⟩,Z3211⟩,⟨⟨(R Z670 u69 69),Z5090,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,Z6620,Z1501,Z1501⟩,⟨(R (R Z2565 u34 34) u52 52),Z7703,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3373⟩,⟨⟨Z898,Z5412,Z898,Z898⟩,⟨Z1645,Z6848,Z1645,Z1645⟩,Z2831,Z3726⟩,⟨⟨(R u21 Z1102 21),Z5718,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2096 121),Z7008,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2952 57),(R (R Z4744 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4756 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,Z5737,Z1107,Z1107⟩,⟨Z2117,Z7014,Z2117,Z2117⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4858 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6090,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u102 102),(R (R Z7508 u52 52) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3240⟩,⟨⟨Z679,Z5116,Z679,Z679⟩,⟨Z1506,Z6664,Z1506,Z1506⟩,⟨Z2585,(R (R Z7723 u52 52) u116 116),Z2585,Z2585⟩,Z3412⟩,⟨⟨Z913,Z5436,Z913,Z913⟩,⟨Z1650,Z6854,Z1650,Z1650⟩,Z2839,Z3745⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4781 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1139,Z5822,Z1139,Z1139⟩,⟨(R u44 Z2226 44),Z7311,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3052⟩,⟨⟨(R u10 Z478 10),(R (R Z4883 u8 8) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1377 27),(R (R Z6280 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,Z7543,Z2418,Z2418⟩,Z3270⟩,⟨⟨Z717,Z5179,Z717,Z717⟩,⟨Z1525,Z6717,Z1525,Z1525⟩,⟨(R u37 Z2703 37),Z7788,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3496⟩,⟨⟨Z934,(R Z5470 u36 36),Z934,Z934⟩,⟨Z1765,Z6877,Z1765,Z1765⟩,Z2869,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4799 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u71 Z1184 71),Z5966,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z2307 101),Z7351,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z558 91),Z4918,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),Z6484,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2446 44),Z7640,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3292⟩,⟨⟨(R u71 Z770 71),Z5313,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1550,Z6773,Z1550,Z1550⟩,⟨(R Z2776 u38 38),Z7811,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3589⟩,⟨⟨Z1001,Z5496,Z1001,Z1001⟩,⟨(R (R Z1869 u108 108) u116 116),Z6931,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R Z2907 u116 116),Z3860⟩⟩,⟨⟨⟨Z187,(R (R Z4836 u8 8) u72 72),Z187,Z187⟩,⟨Z1228,Z6040,Z1228,Z1228⟩,⟨(R Z2353 u38 38),Z7385,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3199⟩,⟨⟨Z645,Z5026,Z645,Z645⟩,⟨(R u21 Z1455 21),Z6594,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2516 121),Z7677,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3321⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z5381 u36 36),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u91 Z1598 91),Z6820,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2805 u102 102),(R (R Z7843 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3663⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5628,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6980,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2939 121),(R (R Z3999 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4760 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,Z5750,Z1111,Z1111⟩,⟨(R u98 Z2148 98),Z7024,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6246,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2388,(R (R Z7518 u52 52) u116 116),Z2388,Z2388⟩,Z3257⟩,⟨⟨(R u10 Z689 10),Z5127,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1510,(R (R Z6676 u52 52) u116 116),Z1510,Z1510⟩,⟨Z2594,Z7770,Z2594,Z2594⟩,Z3418⟩,⟨⟨Z920,Z5442,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6859 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2850,Z3750⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4785 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1143 u85 85),Z5834,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2233 44),Z7318,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u10 Z483 10),(R (R Z4887 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1381 91),Z6366,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2429 u103 103),(R (R Z7553 u52 52) u116 116),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3274⟩,⟨⟨(R u80 Z751 80),Z5190,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1535,Z6723,Z1535,Z1535⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7792 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3522⟩,⟨⟨(R u91 Z967 91),Z5477,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1791,Z6881,Z1791,Z1791⟩,Z2879,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4804 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,Z5996,Z1201,Z1201⟩,⟨(R u101 Z2316 101),(R (R Z7366 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3172⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4945,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1421 91),(R (R Z6518 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2463,(R (R Z7656 u52 52) u116 116),Z2463,Z2463⟩,Z3301⟩,⟨⟨(R u80 Z809 80),Z5326,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u27 Z1564 27),Z6777,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2781,Z7815,Z2781,Z2781⟩,Z3599⟩,⟨⟨Z1021,Z5505,Z1021,Z1021⟩,⟨(R u37 Z1883 37),Z6951,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2911 u116 116),Z3868⟩⟩,⟨⟨⟨Z191,(R (R Z4843 u8 8) u72 72),Z191,Z191⟩,⟨Z1236,Z6058,Z1236,Z1236⟩,⟨Z2358,Z7389,Z2358,Z2358⟩,Z3204⟩,⟨⟨Z654,Z5039,Z654,Z654⟩,⟨Z1483,Z6610,Z1483,Z1483⟩,⟨(R u121 Z2529 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3327⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5387,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1621,(R (R Z6825 u52 52) u116 116),Z1621,Z1621⟩,⟨Z2811,Z7847,Z2811,Z2811⟩,Z3670⟩,⟨⟨Z1095,Z5649,Z1095,Z1095⟩,⟨(R (R Z2036 u8 8) u36 36),Z6990,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2943 121),Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4765 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R Z5767 u36 36),Z1115,Z1115⟩,⟨(R u44 Z2175 44),Z7028,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4869 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1344,Z6261,Z1344,Z1344⟩,⟨Z2401,Z7533,Z2401,Z2401⟩,Z3262⟩,⟨⟨(R u80 Z700 80),Z5144,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1514,(R (R Z6692 u52 52) u116 116),Z1514,Z1514⟩,⟨Z2636,Z7774,Z2636,Z2636⟩,Z3445⟩,⟨⟨Z925,Z5457,Z925,Z925⟩,⟨(R u98 Z1753 98),Z6869,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2857 u103 103),Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1147,Z5850,Z1147,Z1147⟩,⟨(R u44 Z2242 44),Z7337,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z541 91),(R (R Z4898 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),Z6378,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2434 u103 103),(R (R Z7557 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3278⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5199,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨Z1541,Z6728,Z1541,Z1541⟩,⟨(R u101 Z2738 101),Z7803,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3543⟩,⟨⟨(R u91 Z977 91),Z5484,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6921,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2893,Z3824⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4809 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1212,Z6012,Z1212,Z1212⟩,⟨Z2325,Z7371,Z2325,Z2325⟩,Z3178⟩,⟨⟨Z618,Z4958,Z618,Z618⟩,⟨(R u91 Z1425 91),Z6578,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u80 Z2470 80),Z7662,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3311⟩,⟨⟨(R u80 Z816 80),Z5354,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1584 91),Z6797,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2790,Z7834,Z2790,Z2790⟩,Z3619⟩,⟨⟨Z1032,Z5587,Z1032,Z1032⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6956,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2931 121),Z3876⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4847 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1248 u72 72),Z6078,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2365,(R (R Z7393 u52 52) u116 116),Z2365,Z2365⟩,Z3208⟩,⟨⟨(R Z666 u69 69),Z5073,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1498 u85 85),Z6617,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2548,Z7700,Z2548,Z2548⟩,Z3353⟩,⟨⟨(R Z878 u85 85),Z5400,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u80 Z1642 80),Z6833,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2828,Z3692⟩,⟨⟨(R u21 Z1099 21),Z5677,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R Z7005 u52 52) u116 116),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u57 Z2947 57),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4776 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z5793,Z1135,Z1135⟩,⟨(R Z2219 u108 108),(R (R Z7032 u52 52) u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4879 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z6270,Z1355,Z1355⟩,⟨Z2407,Z7537,Z2407,Z2407⟩,Z3266⟩,⟨⟨Z707,Z5168,Z707,Z707⟩,⟨Z1518,(R (R Z6698 u52 52) u116 116),Z1518,Z1518⟩,⟨(R Z2644 u116 116),Z7784,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3463⟩,⟨⟨Z930,Z5463,Z930,Z930⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6873,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,Z2862,Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4795 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1173 u7 7),Z5870,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z2278 37),Z7341,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4902 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),Z6458,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,(R (R Z7562 u52 52) u116 116),Z2438,Z2438⟩,Z3282⟩,⟨⟨(R u71 Z761 71),Z5218,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1546,Z6767,Z1546,Z1546⟩,⟨Z2755,Z7807,Z2755,Z2755⟩,Z3551⟩,⟨⟨Z985,Z5490,Z985,Z985⟩,⟨(R u98 Z1845 98),Z6927,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2900,Z3835⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4826 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1223,Z6024,Z1223,Z1223⟩,⟨Z2345,Z7375,Z2345,Z2345⟩,Z3193⟩,⟨⟨(R Z640 u5 5),Z5005,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),(R (R Z6586 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u80 Z2477 80),Z7673,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3315⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R Z5373 u36 36),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u91 Z1591 91),(R (R Z6802 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2800 u102 102),(R (R Z7838 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3645⟩,⟨⟨(R Z1039 u116 116),Z5601,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1969 37),Z6976,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2935 121),Z3891⟩⟩,⟨⟨⟨Z290,(R (R Z4852 u8 8) u72 72),Z290,Z290⟩,⟨(R Z1253 u72 72),(R (R Z6085 u52 52) u116 116),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2374,Z7503,Z2374,Z2374⟩,Z3219⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨Z1502,Z6624,Z1502,Z1502⟩,⟨(R u98 Z2573 98),Z7704,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3375⟩,⟨⟨Z904,Z5415,Z904,Z904⟩,⟨(R u80 Z1646 80),Z6850,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2833,Z3727⟩,⟨⟨(R u21 Z1103 21),Z5725,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2100 121),Z7010,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2953 57),(R (R Z4748 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4757 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,Z5747,Z1108,Z1108⟩,⟨(R u44 Z2118 44),Z7015,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z343 71),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6092,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2380 u102 102),Z7509,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3241⟩,⟨⟨Z680,Z5123,Z680,Z680⟩,⟨Z1507,Z6666,Z1507,Z1507⟩,⟨(R u98 Z2586 98),(R (R Z7727 u52 52) u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3413⟩,⟨⟨Z914,Z5439,Z914,Z914⟩,⟨(R u80 Z1651 80),Z6855,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2841,Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4782 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,Z5824,Z1140,Z1140⟩,⟨(R u44 Z2227 44),Z7312,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u10 Z480 10),(R (R Z4884 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1378 91),Z6286,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2420,Z7544,Z2420,Z2420⟩,Z3271⟩,⟨⟨(R Z722 u74 74),Z5187,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1526,Z6719,Z1526,Z1526⟩,⟨(R u37 Z2706 37),Z7789,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3517⟩,⟨⟨Z935,(R Z5471 u36 36),Z935,Z935⟩,⟨(R Z1786 u36 36),(R (R Z6878 u52 52) u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2873,Z3813⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4801 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1193 71),Z5974,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z2310 101),Z7362,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z565,(R Z4942 u36 36),Z565,Z565⟩,⟨(R u27 Z1399 27),Z6498,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2447 44),Z7652,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3293⟩,⟨⟨(R u80 Z804 80),Z5320,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1552,Z6774,Z1552,Z1552⟩,⟨(R Z2777 u38 38),(R (R Z7812 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3593⟩,⟨⟨Z1003,Z5498,Z1003,Z1003⟩,⟨(R u37 Z1879 37),Z6947,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2908 u116 116),Z3861⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4838 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1229,Z6046,Z1229,Z1229⟩,⟨(R Z2354 u38 38),Z7386,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3200⟩,⟨⟨Z647,Z5029,Z647,Z647⟩,⟨(R u21 Z1456 21),Z6596,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2519 121),(R (R Z7678 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3323⟩,⟨⟨Z830,Z5382,Z830,Z830⟩,⟨Z1606,Z6821,Z1606,Z1606⟩,⟨Z2806,(R (R Z7844 u52 52) u116 116),Z2806,Z2806⟩,Z3665⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5636,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6983,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2940 121),(R (R Z4023 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4761 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,Z5751,Z1112,Z1112⟩,⟨(R u98 Z2160 98),Z7025,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1307,Z6248,Z1307,Z1307⟩,⟨Z2389,Z7519,Z2389,Z2389⟩,Z3258⟩,⟨⟨(R u10 Z690 10),Z5134,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1511,Z6680,Z1511,Z1511⟩,⟨(R Z2616 u52 52),Z7771,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3420⟩,⟨⟨Z921,Z5443,Z921,Z921⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6860,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2853 u103 103),Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4786 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u85 85),Z5847,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2235 44),Z7332,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u10 Z484 10),(R (R Z4888 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1382 91),Z6369,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2430 u103 103),Z7554,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3275⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5191,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1537,Z6725,Z1537,Z1537⟩,⟨(R u101 Z2729 101),(R (R Z7793 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3524⟩,⟨⟨(R u91 Z970 91),Z5478,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1799,Z6882,Z1799,Z1799⟩,Z2887,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4805 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,Z5998,Z1206,Z1206⟩,⟨(R u101 Z2317 101),Z7367,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3173⟩,⟨⟨(R u80 Z596 80),Z4948,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1422 91),Z6570,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2464,Z7657,Z2464,Z2464⟩,Z3303⟩,⟨⟨(R u80 Z810 80),Z5338,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u27 Z1565 27),Z6778,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2783,Z7816,Z2783,Z2783⟩,Z3602⟩,⟨⟨Z1026,Z5506,Z1026,Z1026⟩,⟨(R u37 Z1885 37),Z6953,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2923 57),Z3873⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4844 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1240,Z6066,Z1240,Z1240⟩,⟨Z2359,Z7390,Z2359,Z2359⟩,Z3205⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨(R Z1494 u85 85),Z6612,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2532 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3341⟩,⟨⟨(R u65 Z859 65),Z5390,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1629 u16 16),Z6826,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2813,(R (R Z7849 u52 52) u116 116),Z2813,Z2813⟩,Z3689⟩,⟨⟨(R u21 Z1096 21),Z5656,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7001,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2944 121),Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4766 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,(R Z5783 u36 36),Z1132,Z1132⟩,⟨Z2188,Z7029,Z2188,Z2188⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4873 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1348,Z6262,Z1348,Z1348⟩,⟨Z2403,Z7534,Z2403,Z2403⟩,Z3263⟩,⟨⟨(R u80 Z701 80),Z5146,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1515,(R (R Z6694 u52 52) u116 116),Z1515,Z1515⟩,⟨Z2639,Z7775,Z2639,Z2639⟩,Z3446⟩,⟨⟨Z926,Z5460,Z926,Z926⟩,⟨(R u98 Z1754 98),(R (R Z6870 u52 52) u116 116),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2858 u103 103),Z3776⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4790 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1148,Z5851,Z1148,Z1148⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7338,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4899 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R (R Z6386 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,Z7558,Z2435,Z2435⟩,Z3279⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5201,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨Z1542,Z6729,Z1542,Z1542⟩,⟨(R u101 Z2740 101),(R (R Z7804 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3545⟩,⟨⟨(R u91 Z979 91),Z5485,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6923,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2894,Z3825⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4810 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1216,(R (R Z6014 u52 52) u116 116),Z1216,Z1216⟩,⟨Z2329,Z7372,Z2329,Z2329⟩,Z3180⟩,⟨⟨Z621,Z4959,Z621,Z621⟩,⟨(R u91 Z1426 91),Z6580,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u80 Z2471 80),(R (R Z7663 u52 52) u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3312⟩,⟨⟨(R u80 Z819 80),Z5359,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1585 91),Z6798,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2792,Z7835,Z2792,Z2792⟩,Z3620⟩,⟨⟨Z1036,Z5591,Z1036,Z1036⟩,⟨(R u37 Z1959 37),Z6957,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2932 121),Z3879⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4848 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1250 u72 72),Z6080,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2367,(R (R Z7394 u52 52) u116 116),Z2367,Z2367⟩,Z3209⟩,⟨⟨(R Z668 u69 69),Z5084,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1499 u85 85),Z6618,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2559,(R (R Z7701 u52 52) u116 116),Z2559,Z2559⟩,Z3359⟩,⟨⟨Z883,Z5401,Z883,Z883⟩,⟨Z1643,(R (R Z6835 u52 52) u116 116),Z1643,Z1643⟩,Z2829,Z3694⟩,⟨⟨(R u21 Z1100 21),Z5691,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7006,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u57 Z2948 57),(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4777 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1136,Z5799,Z1136,Z1136⟩,⟨(R Z2220 u108 108),(R (R Z7033 u52 52) u116 116),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4880 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1356 u74 74),Z6274,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2411,Z7540,Z2411,Z2411⟩,Z3267⟩,⟨⟨(R u80 Z711 80),Z5169,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1519,(R (R Z6699 u52 52) u116 116),Z1519,Z1519⟩,⟨(R Z2645 u116 116),Z7785,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3489⟩,⟨⟨Z931,(R Z5464 u36 36),Z931,Z931⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6874 u52 52) u116 116),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,Z2863,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4796 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1180 71),Z5871,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z2285 37),Z7344,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4903 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),Z6464,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2440 44),(R (R Z7563 u52 52) u116 116),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3283⟩,⟨⟨(R u71 Z764 71),Z5221,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1547,Z6768,Z1547,Z1547⟩,⟨Z2758,(R (R Z7808 u52 52) u116 116),Z2758,Z2758⟩,Z3566⟩,⟨⟨Z989,Z5491,Z989,Z989⟩,⟨(R u98 Z1848 98),(R (R Z6928 u52 52) u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2901,Z3837⟩⟩,⟨⟨⟨Z176,(R (R Z4827 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1224 u8 8),Z6026,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2348,Z7376,Z2348,Z2348⟩,Z3195⟩,⟨⟨(R Z642 u5 5),(R Z5017 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),(R (R Z6588 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u80 Z2481 80),(R (R Z7674 u52 52) u116 116),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3316⟩,⟨⟨(R u80 Z826 80),(R Z5374 u36 36),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u91 Z1592 91),Z6803,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2802 u102 102),(R (R Z7839 u52 52) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3647⟩,⟨⟨(R Z1040 u116 116),Z5604,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1970 37),Z6977,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2936 121),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4855 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6086 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2376 u102 102),Z7504,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3233⟩,⟨⟨(R u10 Z676 10),Z5098,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1503,Z6626,Z1503,Z1503⟩,⟨Z2574,(R (R Z7708 u52 52) u116 116),Z2574,Z2574⟩,Z3376⟩,⟨⟨Z906,Z5417,Z906,Z906⟩,⟨Z1647,Z6851,Z1647,Z1647⟩,Z2834,Z3729⟩,⟨⟨(R u21 Z1104 21),Z5734,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2102 121),Z7011,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2973 121),(R (R Z4752 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29677 ok29677)
