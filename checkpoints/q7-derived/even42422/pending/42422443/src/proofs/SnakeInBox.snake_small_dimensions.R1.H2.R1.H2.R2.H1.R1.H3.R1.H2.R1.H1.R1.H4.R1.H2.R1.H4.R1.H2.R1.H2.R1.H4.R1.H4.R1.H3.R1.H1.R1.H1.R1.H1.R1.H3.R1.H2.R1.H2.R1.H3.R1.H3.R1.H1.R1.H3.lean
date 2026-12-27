import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s20362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486276978811053899804) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 8707854084876131860516) (lf 33538124849165) (lf 33538124849165)) (lf 14832853147) (lf 8658034753)) (node (node (lf 85771370446980) (lf 9150593984532266614870) (lf 85771370446980) (lf 85771370446980)) (lf 1564823) (lf 123710025113761) (lf 3424565)) (node (node (lf 4093911069) (lf 7674584199774221926408) (lf 4093911069) (lf 4093911069)) (lf 12819325103) (lf 8523735087) (lf 12886040640)) (node (node (lf 1017911383462019235) (lf 129753378816036) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1794187) (lf 8523833403) (lf 138550008840236))) (node (node (node (lf 1335443) (lf 1035937875927810076) (lf 1335443) (lf 1335443)) (lf 1062952877763625100) (lf 121510733455517) (lf 3195139)) (node (node (lf 10268893331) (lf 16577200160) (lf 10268893331) (lf 10268893331)) (lf 16711622825) (lf 1053968771944571042) (lf 3195211)) (node (node (lf 121506840682637) (lf 129751768203276) (lf 121506840682637) (lf 121506840682637)) (lf 106115557105825) (lf 8657952817) (lf 109962438205480)) (node (node (lf 8412526040113556504708) (lf 130854501072956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1712209) (lf 114852675792889672658419772) (lf 15034024032))) (node (node (node (lf 1543577607) (lf 9150593959243499175976) (lf 1543577607) (lf 1543577607)) (lf 4362477609) (lf 69825364418639) (lf 3178773)) (node (node (lf 101715631349897) (lf 15973376110) (lf 101715631349897) (lf 101715631349897)) (lf 33539064504365) (lf 1108012517094375590) (lf 3277149)) (node (node (lf 122608365609119) (lf 8117459182130410602508) (lf 122608365609119) (lf 122608365609119)) (lf 15369674885) (lf 2056371) (lf 86871619387416)) (node (node (lf 3825541129) (lf 140752253354076) (lf 3825541129) (lf 3825541129)) (lf 14832804051) (lf 9445872513899808129212) (lf 6641584554839210524696))) (node (node (node (lf 110512261111943) (lf 9150449853951027707962) (lf 110512261111943) (lf 110512261111943)) (lf 93091568025198314593337380) (lf 6510338081) (lf 3244321)) (node (node (lf 8043492070650799079562) (lf 84671522357256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 7084401006900703232156) (lf 909419) (lf 3219847)) (node (node (lf 10625756967207516209176) (lf 90170691190816) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1035945575865442438) (lf 16443547829) (lf 136349911810076)) (node (node (lf 1342130966965354530) (lf 9445624763136495632410) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 6510272537) (lf 9408965512754617893054) (lf 9150422813661565763608)))) (node (node (node (node (lf 286739) (lf 7084360458003596869660) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 8707854091473201627184) (lf 103915728511141) (lf 103915728511141)) (lf 14698569883) (lf 141304359002337)) (node (node (lf 1204243) (lf 9372063005305799114848) (lf 1204243) (lf 1204243)) (lf 2023575) (lf 141302345474209) (lf 3277117)) (node (node (lf 51131384602653) (lf 8707854069482969071624) (lf 51131384602653) (lf 51131384602653)) (lf 17114325167) (lf 1144045712696983726) (lf 16644137080)) (node (node (lf 88255274414894044026257412) (lf 108863462883376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5436465223) (lf 16980598971) (lf 105565196386356))) (node (node (node (lf 73733) (lf 9150620974244193681436) (lf 73733) (lf 73733)) (lf 131403519221927) (lf 139103322218653) (lf 3178761)) (node (node (lf 14429642899) (lf 13289021510) (lf 14429642899) (lf 14429642899)) (lf 4228341787) (lf 130307497681061) (lf 3178833)) (node (node (lf 990879889489084556) (lf 6936669403027247153164) (lf 990879889489084556) (lf 990879889489084556)) (lf 141300197695649) (lf 8657936465) (lf 109963243511860)) (node (node (lf 11745435815) (lf 122059079008326) (lf 11745435815) (lf 11745435815)) (lf 14027440328) (lf 139105067180253) (lf 123159664394326))) (node (node (node (lf 11208302727) (lf 9298023798844391161900) (lf 11208302727) (lf 11208302727)) (lf 105564995961004) (lf 9371954918371161194702) (lf 3293461)) (node (node (lf 101165338640520) (lf 17181892736) (lf 101165338640520) (lf 101165338640520)) (lf 68723839311925) (lf 8121016421) (lf 3244383)) (node (node (lf 999903581619609750) (lf 9445723834631716569100) (lf 999903581619609750) (lf 999903581619609750)) (lf 15302557828) (lf 9224480056518695862450) (lf 13423018008)) (node (node (lf 97318121808009) (lf 130857722298476) (lf 97318121808009) (lf 97318121808009)) (lf 6376054855) (lf 115457138711704186634616894) (lf 7822194189957278826520))) (node (node (node (lf 900812293645844612) (lf 1144024269400817728) (lf 900812293645844612) (lf 900812293645844612)) (lf 1098979476296319140) (lf 8657838173) (lf 3227941)) (node (node (lf 1286173) (lf 103363220307976) (lf 1286173) (lf 1286173)) (lf 9298010295745849426076) (lf 16040943843) (lf 3539325)) (node (node (lf 123705863938201) (lf 114359947362336) (lf 123705863938201) (lf 123705863938201)) (lf 14027399305) (lf 2040055) (lf 98967321215016)) (node (node (lf 3288702989) (lf 8191093047033168429088) (lf 3288702989) (lf 3288702989)) (lf 8120868889) (lf 70927023841345) (lf 1035937875659374616)))) (node (node (node (node (lf 1106053) (lf 9297969746852769595420) (lf 1106053) (lf 1106053)) (node (lf 130304812916909) (lf 9445669823322025230406) (lf 130304812916909) (lf 130304812916909)) (lf 12839366271999406669852) (lf 141304224555201)) (node (node (lf 14161207443) (lf 16577003528) (lf 14161207443) (lf 14161207443)) (lf 12953526453) (lf 1153045214564843680) (lf 3522881)) (node (node (lf 51131384569869) (lf 87970325725196) (lf 51131384569869) (lf 51131384569869)) (lf 70922862567473) (lf 9372022478413690945710) (lf 837753098071392280)) (node (node (lf 95119098552453) (lf 129754184122416) (lf 95119098552453) (lf 95119098552453)) (lf 7449731143) (lf 16846250171) (lf 105565599039546))) (node (node (node (lf 303109) (lf 1026930677478359080) (lf 303109) (lf 303109)) (lf 130854635831471) (lf 1135030266232520860) (lf 3293449)) (node (node (lf 1253401) (lf 13959618640) (lf 1253401) (lf 1253401)) (lf 855787295844221082) (lf 15906676901) (lf 3342673)) (node (node (lf 990895282853224588) (lf 7674566187574735667212) (lf 990895282853224588) (lf 990895282853224588)) (lf 9445602264933595545760) (lf 663601) (lf 1116998270033264704)) (node (node (lf 15503581351) (lf 120960238452816) (lf 15503581351) (lf 15503581351)) (lf 14698586323) (lf 141304224719069) (lf 136354743648356))) (node (node (node (lf 891803995751907463) (lf 9150539918246993887276) (lf 891803995751907463) (lf 891803995751907463)) (lf 483379) (lf 9371954918370892693662) (lf 3244315)) (node (node (lf 10404224882845128286226) (lf 806241101328810020) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 95509714830349899516968988) (lf 8121016361) (lf 3514795)) (node (node (lf 35736342749213) (lf 103364428267546) (lf 35736342749213) (lf 35736342749213)) (lf 12027736546106338197510) (lf 16980582645) (lf 139648178307096)) (node (node (lf 828759099802173604) (lf 7674566195271317061658) (lf 828759099802173604) (lf 828759099802173604)) (lf 1108007568553951430) (lf 141304358887615) (lf 9297933715856727310360))) (node (node (node (lf 1155211) (lf 9298276011418640646208) (lf 1155211) (lf 1155211)) (lf 1564857) (lf 70925010313249) (lf 3309863)) (node (node (lf 51129505521691) (lf 122054918258696) (lf 51129505521691) (lf 51129505521691)) (lf 4362592287) (lf 13429788191944845590572) (lf 10201686040)) (node (node (lf 1008894837821505688) (lf 130852622024736) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 745539) (lf 1056889) (lf 123156577386536)) (node (node (lf 4094009357) (lf 9445669802431304302624) (lf 4094009357) (lf 4094009357)) (lf 1549304248956256280) (lf 8658083905) (lf 8486511163792654336024)))) (node (node (node (node (lf 1138823) (lf 8265006121918684200988) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 9445732879214366670928) (lf 130303739076749) (lf 130303739076749)) (lf 123709890978005) (lf 1157564759124213952)) (node (node (lf 10182981046451145162756) (lf 936847138179645452) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 12953526441) (lf 15369789603) (lf 3227975)) (node (node (lf 103914386186381) (lf 108861046964236) (lf 103914386186381) (lf 103914386186381)) (lf 96718788228421268288241696) (lf 7449976881) (lf 109961632899100)) (node (node (lf 6641602578041397330052) (lf 114361826410556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16040730831) (lf 70926889492573) (lf 136352327729216))) (node (node (node (lf 11074117765) (lf 8265096200508301541416) (lf 11074117765) (lf 11074117765)) (lf 3288719401) (lf 53332690034775) (lf 3244301)) (node (node (lf 270361) (lf 16577708126) (lf 270361) (lf 270361)) (lf 1548349) (lf 131407143526599) (lf 3342681)) (node (node (lf 88521357615255) (lf 7674584201973245181964) (lf 88521357615255) (lf 88521357615255)) (lf 581699) (lf 2007219) (lf 1117010364661170262)) (node (node (lf 26940786647049) (lf 140751448047696) (lf 26940786647049) (lf 26940786647049)) (lf 14698569875) (lf 141304224522429) (lf 6346382606463792283672))) (node (node (node (lf 1188963496369373188) (lf 1035937877538422836) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1466531) (lf 70925010329693) (lf 3440927)) (node (node (lf 102815008792731) (lf 1153035865829670992) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 991273) (lf 3285391)) (node (node (lf 53330676293663) (lf 122056126218266) (lf 53330676293663) (lf 53330676293663)) (lf 1035945575865450695) (lf 16980549861) (lf 102265050841116)) (node (node (lf 828759099802157192) (lf 7674638252865355120666) (lf 828759099802157192) (lf 828759099802157192)) (lf 6510272597) (lf 9445881521099734106334) (lf 7084360455804573614104))) (node (node (node (lf 147337511018500) (lf 1035951073020133472) (lf 147337511018500) (lf 147337511018500)) (lf 1564851) (lf 123710025212113) (lf 3309867)) (node (node (lf 33537051025421) (lf 8117261021547782684680) (lf 33537051025421) (lf 33537051025421)) (lf 12953575611) (lf 138554371817644) (lf 11275427880)) (node (node (lf 1335331) (lf 108862657576996) (lf 1335331) (lf 1335331)) (lf 1794255) (lf 136905708437688) (lf 138549740404776)) (node (node (lf 26941055082509) (lf 7305757420083579682852) (lf 26941055082509) (lf 26941055082509)) (lf 6376087579) (lf 8658067553) (lf 6862945485923151052828))))) (node (node (node (node (node (lf 155653) (lf 9371720694350722990108) (lf 155653) (lf 155653)) (node (lf 59927477723173) (lf 8781650068370359042084) (lf 59927477723173) (lf 59927477723173)) (lf 14967070931) (lf 70926620958785)) (node (node (lf 94567463469188) (lf 9371954913417183887446) (lf 94567463469188) (lf 94567463469188)) (lf 2023615) (lf 141302345490593) (lf 3424567)) (node (node (lf 6241394717) (lf 8781388844198808289288) (lf 6241394717) (lf 6241394717)) (lf 12819325087) (lf 140203773485287) (lf 15033524320)) (node (node (lf 1351717) (lf 130852890460196) (lf 1351717) (lf 1351717)) (lf 1925259) (lf 17114833147) (lf 139649520484396))) (node (node (node (lf 729663413244969092) (lf 9150548916650155622428) (lf 729663413244969092) (lf 729663413244969092)) (lf 1433647) (lf 139103053766813) (lf 3227907)) (node (node (lf 10671562903) (lf 12013830180) (lf 10671562903) (lf 10671562903)) (lf 16711622809) (lf 1876069) (lf 3244363)) (node (node (lf 121508719763613) (lf 130851279847436) (lf 121508719763613) (lf 121508719763613)) (lf 141300197728433) (lf 1056877) (lf 1008898684836642856)) (node (node (lf 8412526040113757855876) (lf 140750105870396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 184724396580942) (lf 114852675792889672658288700) (lf 15302459492))) (node (node (node (lf 2617319431) (lf 8486529186987256873000) (lf 2617319431) (lf 2617319431)) (lf 106114751766697) (lf 105784551419033653416149022) (lf 3195157)) (node (node (lf 828750302635278472) (lf 15972884590) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723570860085) (lf 1108016365720617126) (lf 3293533)) (node (node (lf 855771900802187414) (lf 8191246158425383026700) (lf 855771900802187414) (lf 855771900802187414)) (lf 15302557896) (lf 1859795) (lf 92369177608216)) (node (node (lf 97318121824421) (lf 129757271130206) (lf 97318121824421) (lf 97318121824421)) (lf 16443482325) (lf 9335178535360133824700) (lf 7084306412609045069848))) (node (node (node (lf 110512261243017) (lf 963880284305670208) (lf 110512261243017) (lf 110512261243017)) (lf 103916265447589) (lf 53332689952801) (lf 3277089)) (node (node (lf 8043618172539944263818) (lf 87970057289736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 9298023808194401697964) (lf 16040960235) (lf 3375485)) (node (node (lf 88521357631641) (lf 96767761055776) (lf 88521357631641) (lf 88521357631641)) (lf 14027399367) (lf 16443416757) (lf 138548935098396)) (node (node (lf 1417261) (lf 9445669799132769419290) (lf 1417261) (lf 1417261)) (lf 8120885273) (lf 2105473) (lf 9297996766251510611992)))) (node (node (node (node (lf 548883) (lf 7896017197248293535772) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 8781641067768174051376) (lf 97318390243469) (lf 97318390243469)) (lf 16846119067) (lf 141304359002305)) (node (node (lf 188435) (lf 9150621013826612281444) (lf 188435) (lf 188435)) (lf 9076653869361316282518) (lf 141302345375905) (lf 3309885)) (node (node (lf 4093878285) (lf 8781641045777941495816) (lf 4093878285) (lf 4093878285)) (lf 17114325151) (lf 1076488969238724782) (lf 16912572540)) (node (node (lf 88255274414894044227608580) (lf 114361021104176) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6376005711) (lf 17114816747) (lf 123157382692916))) (node (node (node (lf 2483101701) (lf 9372062967922403770396) (lf 2483101701) (lf 2483101701)) (lf 131404458762415) (lf 139103053717661) (lf 3211529)) (node (node (lf 14429708439) (lf 16577511494) (lf 14429708439) (lf 14429708439)) (lf 94905178124558541550665754) (lf 15369789605) (lf 3211601)) (node (node (lf 990895282853224602) (lf 7674539165976971395084) (lf 990895282853224602) (lf 990895282853224602)) (lf 141300197630113) (lf 8657936433) (lf 1116991672963498036)) (node (node (lf 11342766215) (lf 129755660517446) (lf 11342766215) (lf 11342766215)) (lf 15034097870) (lf 139105067180221) (lf 136353804124246))) (node (node (node (lf 13355786375) (lf 1035937877001551916) (lf 13355786375) (lf 13355786375)) (lf 105564995961000) (lf 8265145767599913156766) (lf 3326229)) (node (node (lf 828750302635278472) (lf 936847139119169562) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723839311917) (lf 6913040425) (lf 3277151)) (node (node (lf 999903581552459926) (lf 87971265249306) (lf 999903581552459926) (lf 999903581552459926)) (lf 1630279) (lf 8389599349) (lf 117657945423896)) (node (node (lf 101716168319113) (lf 140753327095916) (lf 101716168319113) (lf 101716168319113)) (lf 122609976631495) (lf 141304358985967) (lf 8264916047727113371672))) (node (node (node (lf 7379454317793297612932) (lf 8265105220901695832128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1098981675319574692) (lf 6510321697) (lf 3260709)) (node (node (lf 2214830107) (lf 108860778528776) (lf 2214830107) (lf 2214830107)) (lf 9298023808193998979228) (lf 16846282987) (lf 3383707)) (node (node (lf 123708011454621) (lf 120957017227296) (lf 123708011454621) (lf 123708011454621)) (lf 114362699792520) (lf 2089207) (lf 102265856147496)) (node (node (lf 4094009381) (lf 7674638256163890004000) (lf 4094009381) (lf 4094009381)) (lf 8120967193) (lf 8658083961) (lf 1144024266716463128)))) (node (node (node (node (lf 1138821) (lf 9371756723147742019612) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 8191345269503022563398) (lf 130304007577741) (lf 130304007577741)) (lf 12839492374438441861148) (lf 141303956119745)) (node (node (lf 14161240211) (lf 12013633548) (lf 14161240211) (lf 14161240211)) (lf 12416622761) (lf 1153045214430625952) (lf 3547567)) (node (node (lf 88521223397517) (lf 90169349013516) (lf 88521223397517) (lf 88521223397517)) (lf 70922862567457) (lf 909421) (lf 109961363873816)) (node (node (lf 125905692598437) (lf 130853695766576) (lf 125905692598437) (lf 125905692598437)) (lf 7449862223) (lf 16846119099) (lf 138550948364346))) (node (node (node (lf 9463472261) (lf 1035937876733116456) (lf 9463472261) (lf 9463472261)) (lf 130854635823270) (lf 1135028616763703452) (lf 3326217)) (node (node (lf 2214797335) (lf 16577593424) (lf 2214797335) (lf 2214797335)) (lf 1126004373065261234) (lf 16443547813) (lf 3211609)) (node (node (lf 1302559) (lf 8117288045344570212364) (lf 1302559) (lf 1302559)) (lf 9445602264933595480224) (lf 2056437) (lf 1135012668542779456)) (node (node (lf 15503515783) (lf 122059750096976) (lf 15503515783) (lf 15503515783)) (lf 14295916691) (lf 141304224719037) (lf 139654620758136))) (node (node (node (lf 1122313) (lf 8486511174787770613804) (lf 1122313) (lf 1122313)) (lf 417811) (lf 1843297) (lf 3277083)) (node (node (lf 10404368998033204142098) (lf 1112503468981616688) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399665309) (lf 991333) (lf 3244397)) (node (node (lf 53328528793629) (lf 108861986488346) (lf 53328528793629) (lf 53328528793629)) (lf 12027736550504384708614) (lf 16712114405) (lf 92369446043676)) (node (node (lf 792726454291169416) (lf 8117288053041151606810) (lf 792726454291169416) (lf 792726454291169416)) (lf 1108007568553951382) (lf 141304358756543) (lf 9371720692151699734552))) (node (node (node (lf 1269899) (lf 9372062987713613070400) (lf 1269899) (lf 1269899)) (lf 1515687) (lf 8657838161) (lf 3162411)) (node (node (lf 1946378253) (lf 129751499767816) (lf 1946378253) (lf 1946378253)) (lf 8523358271) (lf 139104127590573) (lf 10201096216)) (node (node (lf 1008911880453079196) (lf 140748226822176) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 876611) (lf 140754200477940) (lf 125355600674856)) (node (node (lf 7315365933) (lf 8191345248612301635616) (lf 7315365933) (lf 7315365933)) (lf 1794139) (lf 8658067577) (lf 6641539521041959993372)))) (node (node (node (node (lf 1335431) (lf 9298023790048298139676) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 9445732885811436437596) (lf 130304812884109) (lf 130304812884109)) (lf 139103322218715) (lf 1157564758855778496)) (node (node (lf 10182981059645553180690) (lf 12013748250) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 12953526425) (lf 15772475619) (lf 3260743)) (node (node (lf 121506572230797) (lf 114358605185036) (lf 121506572230797) (lf 121506572230797)) (lf 106115691323553) (lf 1056879) (lf 837756401438113822)) (node (node (lf 8412526040113757855906) (lf 120958896275516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14966972615) (lf 70926889492541) (lf 138551351017536))) (node (node (node (lf 1155205) (lf 9150539916047970631720) (lf 1155205) (lf 1155205)) (lf 4362477615) (lf 69825498701915) (lf 3260685)) (node (node (lf 204809) (lf 15839158380) (lf 204809) (lf 204809)) (lf 35738222026805) (lf 131407143297191) (lf 3178845)) (node (node (lf 105014166282395) (lf 7305757406889440149516) (lf 105014166282395) (lf 105014166282395)) (lf 15369674953) (lf 2023651) (lf 1117015862219309152)) (node (node (lf 3288670245) (lf 122060555403356) (lf 3288670245) (lf 3288670245)) (lf 981902380739747986) (lf 139104664527069) (lf 6641530511643681980440))) (node (node (node (lf 1188972292462395396) (lf 8265105214304626065460) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1466515) (lf 53332690051105) (lf 3490079)) (node (node (lf 120409073885339) (lf 76974940848136) (lf 120409073885339) (lf 120409073885339)) (lf 106115557073053) (lf 1925227) (lf 3252619)) (node (node (lf 10625612834976808796184) (lf 129752707727386) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 963883583378350214) (lf 16980549845) (lf 105563585773596)) (node (node (lf 1342104577880981538) (lf 8117360110635189665818) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 8120885333) (lf 9445881521099734106302) (lf 8486313005409049673752))) (node (node (node (lf 147337511141389) (lf 1117015866312949856) (lf 147337511141389) (lf 147337511141389)) (lf 1466535) (lf 141302345490653) (lf 3326251)) (node (node (lf 51129237069837) (lf 8707583853505326350344) (lf 51129237069837) (lf 51129237069837)) (lf 12953575599) (lf 1135037413930598572) (lf 11543863340)) (node (node (lf 303139) (lf 114360215797796) (lf 303139) (lf 303139)) (lf 1925327) (lf 140754200477880) (lf 98967589650476)) (node (node (lf 33538393350157) (lf 7674737337554715590692) (lf 33538393350157) (lf 33538393350157)) (lf 14967087323) (lf 8658067521) (lf 8412471988117571960860))))) (node (node (node (node (node (lf 155655) (lf 6641611578635998052380) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 8781541988576371720240) (lf 59926403915789) (lf 59926403915789)) (lf 16846151899) (lf 8657838145)) (node (node (lf 94568470126730) (lf 9150611998930776129622) (lf 94568470126730) (lf 94568470126730)) (lf 1368215) (lf 141302345474257) (lf 3391803)) (node (node (lf 33537319477261) (lf 7674638242969750470664) (lf 33537319477261) (lf 33537319477261)) (lf 17114325179) (lf 140203773452495) (lf 15301959780)) (node (node (lf 88253503491431971867082756) (lf 140748495257636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 128657491869834) (lf 16980599019) (lf 105564793733166))) (node (node (node (lf 1089541) (lf 8486529180390187106332) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 139103322218709) (lf 3293443)) (node (node (lf 10268893319) (lf 12013928496) (lf 10268893319) (lf 10268893319)) (lf 1531963) (lf 7315693605) (lf 3260747)) (node (node (lf 121508719730829) (lf 140746884644876) (lf 121508719730829) (lf 121508719730829)) (lf 141300197728417) (lf 893009) (lf 783720902490964012)) (node (node (lf 88859811084653856798556166) (lf 114362497499206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123159329751240) (lf 141304224768237) (lf 15436677222))) (node (node (node (lf 4764803079) (lf 9150611973642008690728) (lf 4764803079) (lf 4764803079)) (lf 864788446912544936) (lf 140202833862815) (lf 3227925)) (node (node (lf 87971199107208) (lf 16577839214) (lf 87971199107208) (lf 87971199107208)) (lf 68723570860077) (lf 9076870067985174806694) (lf 3342685)) (node (node (lf 999887088878043286) (lf 9445624755439914237964) (lf 999887088878043286) (lf 999887088878043286)) (lf 14228717700) (lf 1859763) (lf 94568200896536)) (node (node (lf 97318121824393) (lf 130856782774366) (lf 97318121824393) (lf 97318121824393)) (lf 134155184283858) (lf 9445872510601273245884) (lf 6862963498122637312024))) (node (node (node (lf 756688309476966532) (lf 1008916280579457088) (lf 756688309476966532) (lf 756688309476966532)) (lf 846777897163571364) (lf 70925010329633) (lf 3178789)) (node (node (lf 8043618171440365453450) (lf 90169080578056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 9298023808194401697948) (lf 15906726115) (lf 3416479)) (node (node (lf 123705863954585) (lf 103364830920736) (lf 123705863954585) (lf 123705863954585)) (lf 13490512009) (lf 991351) (lf 94569274638376)) (node (node (lf 3288703013) (lf 8707854079378573721626) (lf 3288703013) (lf 3288703013)) (lf 8120967253) (lf 8658083965) (lf 8265006119719660945432)))) (node (node (node (node (lf 548899) (lf 8264952078723155656732) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 8117504250012521594950) (lf 130304007577765) (lf 130304007577765)) (lf 9224371956933029675162) (lf 141304224751841)) (node (node (lf 221203) (lf 9372081032898448162936) (lf 221203) (lf 221203)) (lf 4362543157) (lf 1153045214564942032) (lf 3350935)) (node (node (lf 6241361933) (lf 9445804897225986129928) (lf 6241361933) (lf 6241361933)) (lf 1581121) (lf 1144045712696787118) (lf 17046790270)) (node (node (lf 95119098552483) (lf 120958090969136) (lf 95119098552483) (lf 95119098552483)) (lf 7449747535) (lf 17114816731) (lf 126455917625396))) (node (node (node (lf 106501) (lf 8264979101420431556638) (lf 106501) (lf 106501)) (lf 104465417232550) (lf 1135030266232520916) (lf 3227913)) (node (node (lf 14429642887) (lf 13959299123) (lf 14429642887) (lf 14429642887)) (lf 105016045559963) (lf 16443613413) (lf 3244369)) (node (node (lf 8117414157133615939724) (lf 8117261023746805940236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7121298999747529801888) (lf 1056849) (lf 1116994971498381370)) (node (node (lf 15503532199) (lf 130855172161606) (lf 15503532199) (lf 15503532199)) (lf 15034097864) (lf 139105067049149) (lf 136354475212896))) (node (node (node (lf 13355901063) (lf 8265096202707324796972) (lf 13355901063) (lf 13355901063)) (lf 105564995944616) (lf 9371954918371161194654) (lf 3162395)) (node (node (lf 101165808427144) (lf 1112503467505221658) (lf 101165808427144) (lf 101165808427144)) (lf 68723570810925) (lf 991335) (lf 3318163)) (node (node (lf 1318945) (lf 90170288537626) (lf 1318945) (lf 1318945)) (lf 12027736550504854511682) (lf 8389566549) (lf 123155503644696)) (node (node (lf 101716705222793) (lf 140753461313646) (lf 101716705222793) (lf 101716705222793)) (lf 122609976631447) (lf 141304358985951) (lf 8486276976612030644248))) (node (node (node (lf 900812294652502150) (lf 9150593972437638709312) (lf 900812294652502150) (lf 900812294652502150)) (lf 93696104730989123072213014) (lf 70925010313297) (lf 3309861)) (node (node (lf 18143888236557) (lf 114358336749576) (lf 18143888236557) (lf 18143888236557)) (lf 4362592315) (lf 1126030764565946594) (lf 3408255)) (node (node (lf 123708011454617) (lf 122056528871456) (lf 123708011454617) (lf 123708011454617)) (lf 745551) (lf 2023655) (lf 105564391079976)) (node (node (lf 3020201997) (lf 8117414157129253093408) (lf 3020201997) (lf 3020201997)) (lf 1549291054145634328) (lf 70927023808577) (lf 8265105198911463276568)))) (node (node (node (node (lf 1204357) (lf 7084387479601361141788) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 8191345275000580702288) (lf 103915460010125) (lf 103915460010125)) (lf 12839492372788973043740) (lf 1157564759124410592)) (node (node (lf 945853788618670227) (lf 16577036300) (lf 945853788618670227) (lf 945853788618670227)) (lf 12416622745) (lf 15504023779) (lf 3162439)) (node (node (lf 103914654638235) (lf 96766418878476) (lf 103914654638235) (lf 103914654638235)) (lf 70922862469153) (lf 8657952877) (lf 774704907143184412)) (node (node (lf 125906229469349) (lf 140749300564016) (lf 125906229469349) (lf 125906229469349)) (lf 14027448519) (lf 9372081034554964132026) (lf 117660629778496))) (node (node (node (lf 11074084997) (lf 1117002670025932840) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 1135030266232471708) (lf 3178765)) (node (node (lf 2214797321) (lf 14765416540) (lf 2214797321) (lf 2214797321)) (lf 1126003273486450842) (lf 1099008066820260004) (lf 3227993)) (node (node (lf 52229017165851) (lf 6493992581253686394892) (lf 52229017165851) (lf 52229017165851)) (lf 9445602264933327044768) (lf 2007267) (lf 123158725222496)) (node (node (lf 1384489) (lf 129756331606096) (lf 1384489) (lf 1384489)) (lf 14698602707) (lf 141304224653533) (lf 139654889193596))) (node (node (node (lf 22541666164743) (lf 9150593961442522431532) (lf 22541666164743) (lf 22541666164743)) (lf 1482931) (lf 6510338141) (lf 3293467)) (node (node (lf 10404369013426501156891) (lf 1112510066051481648) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916399599773) (lf 827433) (lf 3309933)) (node (node (lf 35736342749209) (lf 114359544709146) (lf 35736342749209) (lf 35736342749209)) (lf 127007083520135) (lf 16712114389) (lf 94568469331996)) (node (node (lf 828755251310133384) (lf 8117306067439661121562) (lf 828755251310133384) (lf 828755251310133384)) (lf 1108003719927611542) (lf 140204578824415) (lf 900815593186639896))) (node (node (node (lf 1155085) (lf 1008923977697722454) (lf 1155085) (lf 1155085)) (lf 1515671) (lf 6510223393) (lf 3195179)) (node (node (lf 4093878299) (lf 130851011411976) (lf 4093878299) (lf 4093878299)) (lf 4228341807) (lf 138554371817700) (lf 10470121500)) (node (node (lf 1008911880453079192) (lf 96768029491236) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 876635) (lf 1153058410315284664) (lf 126455112319016)) (node (node (lf 7315234829) (lf 7674638258362913259556) (lf 7315234829) (lf 7315234829)) (lf 6376104027) (lf 70926889590881) (lf 6862900449926877265948)))) (node (node (node (node (lf 1204363) (lf 963880281889751068) (lf 1204363) (lf 1204363)) (node (lf 846773498580074636) (lf 9445804952201567518828) (lf 846773498580074636) (lf 846773498580074636)) (lf 123709890977949) (lf 1157563659344150720)) (node (node (lf 10182981059645553131524) (lf 16577151002) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 16711688377) (lf 15504007331) (lf 3342663)) (node (node (lf 121508719730843) (lf 120955675049996) (lf 121508719730843) (lf 121508719730843)) (lf 141300197744817) (lf 909393) (lf 774711504212951080)) (node (node (lf 8412490009117514285188) (lf 122058407919676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16040714439) (lf 70926889361469) (lf 139650862661696))) (node (node (node (lf 1351813) (lf 8265105207707556298792) (lf 1351813) (lf 1351813)) (lf 3288703017) (lf 52232909938719) (lf 3293453)) (node (node (lf 2214797321) (lf 16577822828) (lf 2214797321) (lf 2214797321)) (lf 35738222026797) (lf 1108016365720846534) (lf 3195229)) (node (node (lf 122606352326811) (lf 8117414146134136815628) (lf 122606352326811) (lf 122606352326811)) (lf 14295834757) (lf 2056419) (lf 1135043454868357240)) (node (node (lf 2751766537) (lf 129757136912476) (lf 2751766537) (lf 2751766537)) (lf 1744981) (lf 139104127525053) (lf 7084252369413516525592))) (node (node (node (lf 9740061028098481635332) (lf 9150620987438333214772) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1482805) (lf 6510338129) (lf 3178785)) (node (node (lf 120407194820755) (lf 6493884492663606050824) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472877) (lf 7449976939) (lf 3449251)) (node (node (lf 10625756950164884652056) (lf 130852219371546) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1035941177416278150) (lf 16980549813) (lf 123155772080156)) (node (node (lf 1342130966160048162) (lf 8117414153830718210074) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 5839167513) (lf 9445881521099733975230) (lf 7084387477402337886232))) (node (node (node (lf 1206988891270258692) (lf 1117018065336205412) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 1466519) (lf 123710025212065) (lf 3359023)) (node (node (lf 51131384569883) (lf 9445453616455050592264) (lf 51131384569883) (lf 51131384569883)) (lf 12953575583) (lf 138554371768492) (lf 12080734260)) (node (node (lf 319523) (lf 120957285662756) (lf 319523) (lf 319523)) (lf 1695883) (lf 8523849851) (lf 102266124582956)) (node (node (lf 59927477755949) (lf 8117459195324550135844) (lf 59927477755949) (lf 59927477755949)) (lf 14832853203) (lf 70926889394241) (lf 8486258964412544385052))))) (node (node (node (node (node (lf 286727) (lf 6862999529118679597084) (lf 286727) (lf 286727)) (node (lf 59927477723149) (lf 8191345257408394657840) (lf 59927477723149) (lf 59927477723149)) (lf 14967070875) (lf 141304359002361)) (node (node (lf 774704907278172292) (lf 9150621011627589025888) (lf 774704907278172292) (lf 774704907278172292)) (lf 2023591) (lf 123709890896033) (lf 3195197)) (node (node (lf 51129505521677) (lf 8117360100739585015816) (lf 51129505521677) (lf 51129505521677)) (lf 12819226783) (lf 1144045712696983758) (lf 15436177510)) (node (node (lf 88255274378863047984037892) (lf 103365904662576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1695823) (lf 16980599003) (lf 102266661453876))) (node (node (node (lf 872488965) (lf 9150611967044938924060) (lf 872488965) (lf 872488965)) (lf 11142328850567662002214) (lf 123709890928797) (lf 3318163)) (node (node (lf 14429659287) (lf 12617932860) (lf 14429659287) (lf 14429659287)) (lf 4094124059) (lf 15906676963) (lf 3342667)) (node (node (lf 846764701413228684) (lf 5903651734897633214476) (lf 846764701413228684) (lf 846764701413228684)) (lf 141300197695665) (lf 892977) (lf 837768491234181172)) (node (node (lf 11342766243) (lf 120959567364166) (lf 11342766243) (lf 11342766243)) (lf 123159329751240) (lf 141304224768221) (lf 16644636792))) (node (node (node (lf 10134560903) (lf 9150620980841263448104) (lf 10134560903) (lf 10134560903)) (lf 864788446912544936) (lf 140202699612319) (lf 3277077)) (node (node (lf 101165808427158) (lf 17181335680) (lf 101165808427158) (lf 101165808427158)) (lf 35738221977645) (lf 843877) (lf 3211615)) (node (node (lf 999903581619609754) (lf 8117504218126684389388) (lf 999903581619609754) (lf 999903581619609754)) (lf 15302459524) (lf 1728691) (lf 98966247473176)) (node (node (lf 101716705222821) (lf 140752387571806) (lf 101716705222821) (lf 101716705222821)) (lf 1761367) (lf 70927023726687) (lf 7084324427007554584600))) (node (node (node (lf 900803497552822404) (lf 1117002671636545600) (lf 900803497552822404) (lf 900803497552822404)) (lf 1098981675520925874) (lf 6510321745) (lf 3195173)) (node (node (lf 8043618172539877081226) (lf 96766150443016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 9298023808194401632412) (lf 16846266603) (lf 3441021)) (node (node (lf 106113677893785) (lf 108862389141536) (lf 106113677893785) (lf 106113677893785)) (lf 114912455614601) (lf 1040503) (lf 95668786282536)) (node (node (lf 4094042157) (lf 7674584212968361459744) (lf 4094042157) (lf 4094042157)) (lf 6510256153) (lf 70927023841377) (lf 963880281621315608)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150395794262824747036) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 103915728511117) (lf 8191291226307494019142) (lf 103915728511117) (lf 103915728511117)) (lf 1810525) (lf 141304224751809)) (node (node (lf 10403111059) (lf 12013600776) (lf 10403111059) (lf 10403111059)) (lf 8120705081) (lf 1013431976714698912) (lf 3506497)) (node (node (lf 6241624093) (lf 84671790792716) (lf 6241624093) (lf 6241624093)) (lf 35738221944865) (lf 1144045712428351662) (lf 711652313336627224)) (node (node (lf 99517413531813) (lf 122057602613296) (lf 99517413531813) (lf 99517413531813)) (lf 6375989319) (lf 17114816699) (lf 138550545711156))) (node (node (node (lf 2483134469) (lf 8486313014205142695976) (lf 2483134469) (lf 2483134469)) (lf 130853696299174) (lf 1008927827197329564) (lf 3260681)) (node (node (lf 7895918115861830975622) (lf 13960110160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 138001394393243) (lf 134706081079461) (lf 3260753)) (node (node (lf 990895282651873420) (lf 6936696424625011425292) (lf 990895282651873420) (lf 990895282651873420)) (lf 9445602264933595545776) (lf 1056817) (lf 1008911878976176192)) (node (node (lf 15503515811) (lf 140750776959046) (lf 15503515811) (lf 15503515811)) (lf 14430150867) (lf 141304224719085) (lf 139653010145376))) (node (node (node (lf 13356032135) (lf 8486457131592242069548) (lf 13356032135) (lf 13356032135)) (lf 434227) (lf 9371954918371161129118) (lf 3195163)) (node (node (lf 1269787) (lf 936847139521822752) (lf 1269787) (lf 1269787)) (lf 95507501207548606221221916) (lf 843817) (lf 3342687)) (node (node (lf 18144022470681) (lf 96767358402586) (lf 18144022470681) (lf 18144022470681)) (lf 12027664488512300269574) (lf 8389566517) (lf 136349643374616)) (node (node (lf 6789194545579406164104) (lf 6936696432321592819738) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 122609976533143) (lf 141304358887647) (lf 9150359763266782461976))) (node (node (node (lf 900812294652502148) (lf 9371954901322555981888) (lf 900812294652502148) (lf 900812294652502148)) (lf 1515699) (lf 53332555735073) (lf 3326245)) (node (node (lf 33537319477275) (lf 120955406614536) (lf 33537319477275) (lf 33537319477275)) (lf 4362592303) (lf 1941613) (lf 3441023)) (node (node (lf 864779649745649816) (lf 129753110380576) (lf 864779649745649816) (lf 864779649745649816)) (lf 876623) (lf 2023639) (lf 13423149096)) (node (node (lf 7315234853) (lf 7674737335355692335136) (lf 7315234853) (lf 7315234853)) (lf 1549304248956272664) (lf 8658083937) (lf 8412724187497681911832)))) (node (node (node (node (lf 1335429) (lf 9297996768450533867548) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 9445723872015111913552) (lf 130304812884133) (lf 130304812884133)) (lf 12839492374438441811996) (lf 1157564759124410560)) (node (node (lf 10182836931263069306884) (lf 1112477078286237708) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 16711622837) (lf 15772459235) (lf 3211591)) (node (node (lf 121506840682651) (lf 103363488743436) (lf 121506840682651) (lf 121506840682651)) (lf 96718788228421268288241712) (lf 7449976913) (lf 810733704162213916)) (node (node (lf 125906229502117) (lf 108864268189756) (lf 125906229502117) (lf 125906229502117)) (lf 14966989007) (lf 2072701) (lf 123158187999296))) (node (node (node (lf 1122437) (lf 7896161319033439420456) (lf 1122437) (lf 1122437)) (lf 3288719405) (lf 1826911) (lf 3195149)) (node (node (lf 3825475609) (lf 14899634270) (lf 3825475609) (lf 3825475609)) (lf 1126004372998078618) (lf 7449927751) (lf 3277145)) (node (node (lf 10551960982613777399830) (lf 7305649320498383061004) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 9445602263833815416992) (lf 2007251) (lf 136352864755832)) (node (node (lf 2751782949) (lf 130855843250256) (lf 2751782949) (lf 2751782949)) (lf 14430134419) (lf 141304224653501) (lf 5829873772398985314328))) (node (node (node (lf 9740061028098481635332) (lf 9150620983040286703660) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1532083) (lf 53332690051153) (lf 3326235)) (node (node (lf 10404369013426366930962) (lf 936857586157355078) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021021) (lf 8120999977) (lf 3342701)) (node (node (lf 53328528793625) (lf 120956614574106) (lf 53328528793625) (lf 53328528793625)) (lf 127008023044231) (lf 16712114357) (lf 98966515908636)) (node (node (lf 828759099802173576) (lf 8707601877799440515098) (lf 828759099802173576) (lf 828759099802173576)) (lf 1108007568553853078) (lf 140203773386943) (lf 6862999526919656341528))) (node (node (node (lf 147336437276676) (lf 1035945575461994582) (lf 147336437276676) (lf 147336437276676)) (lf 2023609) (lf 8657838113) (lf 3244331)) (node (node (lf 6241361947) (lf 140746616209416) (lf 6241361947) (lf 6241361947)) (lf 8523341883) (lf 130307833233580) (lf 10604339230)) (node (node (lf 1008911880453062808) (lf 103365099356196) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1486246157188972610) (lf 1153058410315284664) (lf 136350717116456)) (node (node (lf 33538393350181) (lf 8781442902787499622436) (lf 33538393350181) (lf 33538393350181)) (lf 6241869851) (lf 70926889590849) (lf 6346436651858344083484)))) (node (node (node (node (lf 1335435) (lf 1008916278163537948) (lf 1335435) (lf 1335435)) (lf 1062952877965025420) (lf 139103053766869) (lf 3162371)) (node (node (lf 10182981059645553180676) (lf 12013797408) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 12416524441) (lf 15772442787) (lf 3162443)) (node (node (lf 103914654638221) (lf 122055186694156) (lf 103914654638221) (lf 103914654638221)) (lf 141300197744801) (lf 909361) (lf 783718703467708456)) (node (node (lf 8412526037914533249156) (lf 129754989428796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16040845519) (lf 68726792364093) (lf 14362935382))) (node (node (node (lf 1105927) (lf 9150548923247225389096) (lf 1105927) (lf 1105927)) (lf 4362477613) (lf 69825364451359) (lf 3326221)) (node (node (lf 88520954929289) (lf 15972810803) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311931) (lf 1108016365720846502) (lf 3244381)) (node (node (lf 122606352326807) (lf 7674737324360576057356) (lf 122606352326807) (lf 122606352326807)) (lf 15369576581) (lf 2056403) (lf 85772107743256)) (node (node (lf 3288670217) (lf 130856648556636) (lf 3288670217) (lf 3288670217)) (lf 761941) (lf 9445872513900345000124) (lf 8264843990133075312664))) (node (node (node (lf 1188972293469052932) (lf 7896071256936496496698) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 4094074917) (lf 8657838175) (lf 3211553)) (node (node (lf 6862900449933387776138) (lf 7674476113383164837896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 139100905906333) (lf 893035) (lf 3187075)) (node (node (lf 10625756967207516225564) (lf 140747824168986) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1035945575462789254) (lf 16443547861) (lf 125354795368476)) (node (node (lf 1342130966965370924) (lf 7674737332057157451802) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 8120967255) (lf 9445881518900173848766) (lf 8264979098121896673304))) (node (node (node (lf 774704907278172292) (lf 1117019164847833190) (lf 774704907278172292) (lf 774704907278172292)) (lf 1564839) (lf 141302345490641) (lf 3440943)) (node (node (lf 2214830093) (lf 6936714436824497684488) (lf 2214830093) (lf 2214830093)) (lf 17114341567) (lf 1957999) (lf 12483387450)) (node (node (lf 15235063971) (lf 122056797306916) (lf 15235063971) (lf 15235063971)) (lf 1925339) (lf 8389615675) (lf 105564659515436)) (node (node (lf 59926672416781) (lf 8191291207615796346916) (lf 59926672416781) (lf 59926672416781)) (lf 16846135515) (lf 8658034785) (lf 9150341751067296202780))))))
set_option maxRecDepth 524288 in
private def p20362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1302262c56d098912f62b684bc943f15b450f44bf8ada12fa261c56d0985060612c8180810301c404043d18ade0f421e9c56f07a50f5e2b783d68d971b643654a8781e60234543807c965b0d940344b2b807a0f0c594c4b306912c9e1ce838495f70ffc57d4b25818207340324b2387920ddc1a786a10dc21a5a590c36b068d2c760238b1c963f07d403c4b1d80920a2a558c07115612c6e0fa807c80df00a40374abf80e2048455f46338d1a18ca31bc0770c6e1b84315806f81760162036c06d002201ba58cc48507552c5e0228aa8834702f423581608337011449640178346005c0cd4b158762103257dc3fd0a91274600480d6926324c40828afa926324c407c89d095f3189c32a464f8dc2193a536c29906591af653686bc8d832be43604b13939e24bc49480f11279273e4e780ed020e27724e7c9ed01f6273a588c1bf00bd2c3e3158b0d8dc218da585c3150b321e6a584c02914712c1e014892c960b00f41a34b0387f610ba4e9c58d0bb924b605e8058924f249c08280ef021224b2493c9d3022203f449349d3926603e44e9464d8c9a026436f8640928f042c087894696030ebc2a44aff837e28e257ecafd01ad1b4615389e28cb71b4432d4afd8012078257dc0ef12552be636c862e95ef0efc2084af5837e2bce05e805e95e304d42308a2e95df128c1de834895db042c03d4aeb81322ba631586438dc2190a316c6db0c5a017a573c369153d2b96140832c95c70f0c1e08acc95c318ec331816095bf00f41a44add885a0f0c56dc3c1159d1ba62b786e895b302e404c46458db6191256bc08d01ad2b560df8ad38176017e014805e8567095c1594ad182b6197632686df0cb92a5e1fd8a96959f2b341c246938ade1a4a566c4eb09d215220afc30f02bd2b2e04682a701ad2b261c589a8958f023404b4ac5890e0e9a52ec07114b92a9e2418aa69587175c2274ac18b9e14322c4c58905652afe01980808d0f1b843434abd88b2104a55dc48b07552ae61de8414956f11fc1d546898db21a2231fc68d0c7d198e36c8662956b1b8435e43d58ade0f52559c3fb0b9e11ec2274ab182420202557c02700f12ab62b7856b08912aae09181769553009c02d46538db2194a553c5cf089d2a96025836506b9144611685109437096c12c802293e7119c23a89f2942f1ac436283a306da104250aca15142e11742338a1a942f285450b84551431285622f847308d22852043c01d002a021a0d3ca2105160d741af81a706fa0e6c01183b707a52a8e01680ff00ed2a860348067053e031a54fc037068d1b5636686d488a30a7c065444d88a20de4226444b86f60dfc2254a9d81520f4a3e4c56b060a1f222eec56b0bb91cf615081d68e63095414a82668be717cc39885fb0e792a6e0bd8a24953309d4138814a952f11f42184a9580f218dc370862b00b11a9e3538376952701e4548c3a30c7e1a343584a8f8db618b22bdc5690af52a3615386fe951708b40d885068557028c063425184a20aaa0a1c27504e2050a544c5bd08612a1e0698a85944e18d2374c0ab0d270ebc1ea46918d221a4c37446818dba1a02541c30704592a0603889108e1b1c0438485ed0e1929fe14080c28aef15a415085768aeb15a42ba4a7d8ad215da53dc1a9045929e60d482328a7f14fc2df472f8612142a134c2690c0217fc39746038c061c0253bc10f125929ce1828a7294eb15ac2c185d88f9f01cc038890e85b3095416c82910aba099a399c56d0f9d17ce2f986010e6529ce03982570b1e0ada538c5590b7d09ae12a826a856301cc12b82b0828f09541488266828b0514140814694df057431b8a6d8dc2197a158c2f9056129ae2b48557052e15d23e7c49509811f262c785dc8e77158411842698e62181439d423184aa09a2117c22f04fe08c21f2c7cf07ca1f22323c6d90c8d171620080e084cb095413245c18b8a14cc2e04a6984ae162415a4a678ade029c1d783d294cb095c1584a618ad22982531c55b0b8520de2b48836866f15b40d7849d097d0336299853f07890316066827501890cce19b82710665298615085550af1297e138827f03a92976090803b0101296e14f81d694b300e45234a57864e0c74145408380e2086401c808294ab0a640eb8a5384fe0cba2bdc29d0af5294601d83468cff089c136867f0dba1a0a526c5691499293e038803b01052936150857a907b20f414085de9497082c04148418b9e11fc286837f089120f62b583d30a7e17620ecc1ad0985074e0e9827303b120ee150857890730a8c2bd4837854615e21ecc837107e21041ec883a906f20dc41e83db107120de1ef83e5106d29260d88495097d154e2a98572948f01c404146738dbe19ca522c63b14871b643604679805606f402d46278c4e19e2336c6cd0cd929062018548947f138c27b46758dc219d251ec407070928960178a2500f128ee0dc8a39808a016a51bc4e1044a07722bbc5510aed28d614f81d08d2b1b7c34a4a338cce1b843154a31839201a2517c0b502b928b633986df0c6928ae1cc83a8909712dc42544458616160c2224a29817e0a2a513c6df0c9928960c38a238c7219a636d8668888b15ac22286090bb928862b681ad0515064614f80a707aa0644064839b0096018c1ae41678536059c0634847898e13544234a1f835a12fa0c8c0a707a506360c681910045) (ReplayFast.packedGroup 6 0x45c2e24c59877e2d1262bc367074d315626f81e098a700b408680768b0f101c07145858b0a161c1c24c51844a077a627c121085d313630d86190aa220ea625c4870755312627184f8988f160c2ee4abd87ea2af2622c3fb18870e7c1c24c41805e081403c4c3f83c601f261ec4db0b2e13e261dc4e309e916262c480e09873045c200842e986f11ec2244bb997721aaa61ac63f142d30ce0138c31820e01da617c121175d30b620080e498572a3c0374449873e11225cec4fd09ee16145ce4377968a0fd41bb44e789ce13941e18c2987821522007c17b001d309e05d8098984b0cac12646d788de0e8a337c66f0dad1ac631986b098370e2460d4c2383da2a6a5e9c02717a530862da842c979f12c45e746298c5618a43338695030e131c1a84c1f8c7a18d4336869506a2133c60ec4c7030d2e860bd8186962f0e240138ba1162d1a6634c86ac962f01143158697162d306e02280770c6a18e434a8a8f162f0d442678b16976f00a45db4c1989321254011835f06ba0e6c54e4c178736299a60ac39b06b9304e203814898230fcc0724c0f89c61432606c36b14a1302e17a867e981310142018bee980f137c31046838d321a0a602c39d159d300e26f81dc9803189c375430381ca0c0c0704bff80662fea5fec59908e2105a02cc099000a01622c7c08d17a90c162c783050bb52fee08d808097f3084c5234bf78d421a6a5fac3af07892fce06684ec97e3102c2048bef894e12b42a44bed808a00a44208b5312590dde521837697d7046c59a45c9807617225f4c1af093a06025f3c0ab07ad2ce61fb8bd508b6289c59c4be587f21b261c9862081a703b41fc813508861b1c364864f0d32034c002834e97c7192c3624be1804202240cf825d012d2f7e1db83d496bf116c5af4bdd800a02625ebcbd703352f6e0cd8045167b0e3c1e48b3c97b30fec2164bd78c562c343724bbb804e2eec0cd4bd5826a0fe40694bd381fe2dfe5bf892c97a313840ee4841872221025e7c20d002d2f365cf8384979719740ae4bc98036067a56cc3bf15b12f1e062873e978b023404c4bc389c62d0e0398b428b1310cc0728303860616225e0c0c5016a1cfa5dfc4b116f92ef60de8a38977718ac5dccb0d15452ede547892c976b00cc0404bb3843200e403f4bb189c62c9a5d7c21301092eb6323863a975707e403c4ba987922e8a5d3c3c9032312dc43b40bf817e06425cbc3c9168a2e5c5d14ba5891210c25d1c391096e0d325d0cb0d00f12e7e2738b9d89ca15225cdc56104d52e6601b84b1041a07241a48017033a158c00d80650182099a5cbc6990d7d2e56039840107092e4e1e4834e97232bec2a484e707092e3e0e9876e971b00840ce4b8b89622c12587c29704cd2aa65578b0f15512e260038a24970f2da45574b85881215225c1cb0f00f12e062dd8afb070918de0228027021a18da5bfcb0f00ed2df6271820d09ed2dee5878aae964300f45904b4d84fe074251bc6270c9128b601b8b4c8baf16d427a41c586ca12c454f41a7805e05ec03e8a2d146d02fe1ce84e3009600dc1b28b4d068a01a41ad80c1017e299c0d385d7045614320c8c04b006e0d945a68a9f068a01a425381c5097e06425bcc2930ac6099a5bbc213149d2dd631a807c96e700f4258834896e3187430d8b6f8b0617825b6c3050b1e17825b5c495097d2da631c8b67951e2b4a5b2c3af07a52d8e0198a4696c3158c3984b2189622c825afc3f5082128a60608a28968b0fd45a24b5d8c7e01da5adc63500ed06460c8835e96b3110c365c6cb0d352d5e25684fb0ab60d225aac55b0b7d2d4e34a862896a300e4105807e969f0ecc04a4b4d86ca2d2e02580668893173c2244b498b2e13c25a3c17b03b92d1622a841096870e7c51e461f8c3e18a402d4aef8abe12d20c5c03103162bbc04e4b418096008a59fca6706b52cf63148695069d2cee34f86be96731aec2084b37963a019259ac03b01012cce195824a965b12ac25985488d6b101c35a4ac38b9e1862559c03700962cb2553c10d00f52a1e1df841694970fdc56b4841896e0d4241ec03503920192375c0e7054a0782372c02700ed1b6e1fc86da8dc307fc55746df873a0d6a36ec58f060a0aca0c8c3af03211b6e0168a868db30e7c42046cd87322aea35bc39f156d1ad61cf8aa68d4b0e7c56146a38ad620f22e4c0711495159e2b385c8869b0ce41a6435386720d4a1a8c33906a109861278260869f0ce41a7458984ae1622346c39f156509b636e826c8cf71a3433d466f8d1a19ba32bc68d0cad192e346864a8ce31b84338400f8dc2003a333c6e10ccd1a1637286848cfb1bac33e41a58d9a0692345c6cd0d151a8636c86b68c471b6c311469f8db61ad234cc6db0d31188636f86208c3f1b7c30f43778d4a0dda341c6a306ed19c635083768c431a7c1bb426d8d0609b20d2c6710349003e310800e8c4b189400746238c46003a30fc61f001d2cc60398144965f044c0404a9d876e2a722e2c0730b8920e62b488388aa715a42a9483b8ad220ea524c56d149107662b681d881c701cc07140df80e6037a072c07301c9039e03980e68bb315ac2ec42b784ae0ada15ac257056917862b585e08bb715ac2ed40e180e60382042c071010901fe038807e8af315a42bc45738ad215ca2efc56b0bbd025612d809484cf095413344c18ada)) (q (ReplayFast.packedGroup 6 0x1a6458940c1806a03040e540ef81de02d412f8ac686230c444f8415f8b3e356206ac0ef01aa19740af464f8c9e2f52568c13515a2163a6b3c4dd072218826b2c4dd072219c26a8c30f017235426b1c3850b23164415a436189760d8206ac2a701a9358612f81849abf05fc25045958baa16526aec5cf08f6186a373c3c90885057e09a815e8b471b9c2d149f388c627ca0afc0ef02bd10461fb84109ab7137c5d0866f8cde13c26acc1610d7a105a685c0b50b1e1954328866d151e342a6abc0090139104607884109aab097404f4d53811e039a6a8c10102c1193605a858f01d602343264443826a0fe42214d4f8802038a6a6c11d01c52e3617e832c939f00545c6492780ea249c4e74d4b87ee03ec2094d4986420baa6a3c37f09f127b6086810b13d913f610885bd09f935162b683609a8708446704bd182f62f425afc10716bd1b261fa84e10d913506022884084c7071c13140d587f204d406a4cef84aa095c174467d84b6095c07242278cfa089a0e5c1cb00c92e162058b8499d30dfc27d4c198ae20fc2133c55d04cd2c5e0f88b1684c7098c00b4a978b6e311a2fbc5bd02462a5a29dc53b1831034e1c780d28bbf29d42ef40d783ce035a147c5f7051d2d661c78b5898f703cc63d4c1b804e306a59cc0f11671069e0f481a6849f00a412743718aa633ba006c00d06e131b613d8c6c8acf0bcc2b342f785ee33a262bc39518ad34fe2aa85789907122464146b5827a1ad2525c0f7149531e601d8344852b0a5463c4a9d8ade2a7269ec37b09f134ee27081e08f6b1ecc3ce85f70f6934e6190824c9a6f10045934481872e12041d54d358802045c2184d278b7a349a699c13301cd1cbe39785068bd300d42f4431b82760c6c0b94d31872a0d9c5624d2f892a287a696c3fb08fa10ba129c6450cc1093e129824f016a025a54fc365153d34ae24283a49a530ffc5f74d27880204742194d25827a101c08a80e09a47086c5234d2188c20f241c784429a3f11e41d54a31806a28c268ec2a30ae9346e23a8ccc992b0e541ad46af992a1abc2c74d1982562cd2033c03300960e541b380669a2f0e6c1c246778cd219da20dc41b0709115e1c58457074532561c58c949a2b0fd42094ccf999e18e22c7c0eb0b1d344e10c84fa9a23285c319864b00b1343e05a8bc581d62f121f1c74d07c61ea2686c5550ae5342e02b8007030d2b3e1e08419159d34260fa8b169a0f128c1a14d05808a2c4a615cc2b0c7130d62338c53021a0efc61a4d0386c60e541d44d01806e0d941a24cff86c60e9267ec397075533ee24383ac99f30ebc1e84cf786d20ea2669c36914552e4e0fc807c8a1f0e5c66945098a1e0dec2844b13871e2e4a53ec0a7018d177e2ef87c905fe0b9a348c57f0b45168603980710a97249c5894319848218044ca428f851e152c15f857f06321a442d0460f8c1e0a7453e40cb8146032a67ac07319e72594153894a99e301cc079895a99c7048c67545e9839206722bec07319c5159e2f4857d0acd0c06180850c99df007c0098a6b149a067a4e8c673144e077c0ed837513a133b6511818899d716e42184ce98b02159a149c2930ac206541184ce78aae0a5c2bc4ce58b6e13e2671c30114c933862de84f89513048c5444cdf81fe01ea66ec555106d035e1fb82a701ae2be46284cdb820e01ea10ac12504292eae0178baa95ab18e45478ad499b320dc0bb42158072085266bcacd1889335618781090345085610a807e945f040c5174c5189c23142669c481074d334614a8264999f2a3c5794ccd81720572343c08d0c86193c343809701a2332e0aa82ce99930234663c3f701ad006e00d833706b92ef60158bbc998b0e541b3804b06b9330e24a84bc99832ba404b4cbf8ae21e9a65ecb5300b92aae3558b0d15552ede5db86ac955707b403c4a39808a28e45a9884090170c8455543738792202a1b8c37100160dcc06b82a71977195465cc62703c103f608f820f00fd035e15380fd01ad04e6047813901c132de1498264996b086c0424b59808a0f245ac834e99670d8c1a14cb188f20e9a652c315194932be57d842c97af009c0838bd695430d8c1a2406780ce0d6c0538aa0995b104c5aecb5d0d8932ae04983ba995311fc1d24c6598ca01f2653c55b07892a165428076984316dc27e485587f611ec610484d80760d221f4c85507d22132652c47702c12a465488076994702d4650c25f0f75327e05383d4979300445e44a95804e2a5253fc29b14fe0cc264ec67303b5326e1c48c9988ea0e8a64bc021033d325623183a299272f2403242bd857a1e22648c0370691323e3168638991b042c645c20100f9322618585de98eb049403f4c1587aa30541e9483580c60daa419cc75106a13344194c87841a3122642c38b08ba0e8a63dc08d005a31ec06b42e584ae0954172414b8146052a052c0a50142008a641c1230b7210d2172c123064a16e417246af8ca61aba640c6690ca131fe046890e98fb02a40114c7b8ca618ec03e4c798ac608c263bc37f09e931d626c84cf10fd31ce1bf837918e315b42b5850698df11744e1404d809a0d72636c38104fa21f60288a1a906320c426a84d910f920c641a84d3106131ae1cc83a498d30efc633c10d18a63196522841098c7119c1d14c6180662fe262fc125041e021262ec29f03a9316e19082488b8b) (ReplayFast.packedGroup 6 0xedc05480948cf715542ba46578cae19ec57e47d7813a0f9c04b46ef8a4a0092236c5bd158d0b8e08f8cb485c3138c62242cd854e076a12dc1131769096613d826f059a096410681d6848b08cc1224025804a14c4452425984b20954258819e84af02340074025804a22ec12b87d71145095e5bb889304b2096c01781ed02f601e431c863b151e290c17088a704ae008c01f82e3009622a41c48c1e84af095c0398a8d11350b8e447803f0cf10b86061825704aa0b82012c0c304ae0954012803b006e00f43f288931176228c0f680790c76290c37782e184220c843f182e305c222d42cb85b7022a231c236889a8ddf228c44788930dde229240cc21118b51f9601d8893007a228c3f2802503da01e431e86390cda2a3c32288a704be042c0378055800e01523f2c037111d1f8e12b82550b7a048c17447bd8b6e08723cdc1e903da2342377c0bb191d1a0634086ee82af0fec1c24153824a2cd20a7c15302ae053c40c41538fca054c3de47898f121e44161879a818714c406187e2871b01c41c647e38a4a22ea360c17b0cfb00c46d54653841e04aa1c6c033168103b60758d1a8187227c45280c30cfa224c36080ed0ca6223c3728b0d0d5618ec3318639151e18d4513863d0c4e11d457980bd071a06d40b081e31bb9194e076836d114600bc0f680770c7a18ec58686ab0c4e194c23a838d87460e346d288c1054e138c6a188a68faf083416646c1916a11bc45a80cf011a2a8c09486350c76289c5218cc71a96229c2cb821119dd19f606188a5113e1f5c360889311362a8c31d8a4301fe04cc12b825b0cfa039c0988407042222d445b87e308b51b0636088928fc7165c6a346c181fe1b0233ec27904fa095c12d80df182619f23ebc89f0186095c12d889b1bf6100407480e70266224c360caa30c76198c68d436d841a3642166c25904aa12c40d040c3913e2294630821300e200ec0428a1b01d200fc061836d071a0e2c44788c1116e2efc27188a3188a312445a85970cf211bc360841281873184447827d18c200ec0388a1b007e084c042826f04ae0954704889b103622d46fc88a7018602f415384750f8a1f5c3ef82cd08521f8a704c11b103622d26c8c1c91b21381e1b587489c0b097c153878696ff009c54280ed000a2dfa701c4570d562ad40818c58952300b45484b4184b2096c5a04e01823637ea5dbc389008a206e5db86d6902b206c16188149bff02e43a346918a9e1a42128c251019e04a26fec21b00fd37ee200867c9bf304942de821b19dd37de5138cc69beb02f45f2c1bd00bd2f560768bd49693128c5a4842c97ab289c5f2800b17a9373e0848dce9be704dc18b865b0d1d37c652284169bdf07646618337033937b61bc8432981b128c6064deb841e293a6f4c1eb0ef5379e68286950c8135565b98bcf077a35526f2c34b164134a61fe8d289bc700ac05e8cbc9bc32bec23d842d0c320f042e685489bbf0a9469d4dd983d637626eec30d049928e60158a389bb706241618d3a9bb30a9c69d4a39837a28e26ebc33907ea37563418d049ba7083c08c8084997b01140de8cbd108137460878dcf8b3e105a2aec55d04d537361e488809b972e7c6cb4aab805e2aac64244438886163a64dcaa3161a1aac64d4dc989462e826e3c10d154e36e66dc863a9b8b00dc50d4dc3805e322a24bc49709da14cc25a46cf8ae221fa221c4430cae1b3a64ccc9900f1370626a81849b7f0ef46484d89879201f46c48ba29b7b00c4080825f012d36ee05383d69a7705ec69d4cbb87f203d4153817b09c207ac65d8ad69b57097c0c44d9b9b56025a64ccb0d1b352ee65dc8c9899db042c12f8ced00f903460f980d09b73290c62c4d91806a36426dbc1eb127536d6323866a97a3088c5e84db381e6277229fc5370a7d36c6195848902ed0a2610882888b3708442cd40e181ce038408a82b29ae716f46b94daf8b7235ca14dc29b018d273e1ba81e08387070c4e74dad88e63062145c4691831070e0e381c305150b161628414992b012c1b38c948527048c19082110b7a0bac27e82931a7136ae0028b129b3307c46cc4055830a001402a809691ff07c447f4da784e6369a6d4c1f11331369e13882329b4b0db41b78afc9b47167455e4da188f233f26cfc45f0b8e220a6cec8a911561522610c2111841366e3558c98960711e458148ff83da23fa6ccc1ed12ed365e2de84fa9b2b133c5d04d339a66056a6c9c2ff0a19363e1148d8e85130c8c1264277851209dc0634d9184aa09640cc4d8f84560a2a072c0e5012615226c6c1bd1741295e52b824a9b1711ec5614d898d2a18d2068c2a718aa002406842478646091a2cdc32304910b462cd831305a1361e09781769b0b10341c24d8386560922131c20904c50d7e025835e9b03042c4cc4d7f81e625526bec399189511b62368d4a96eb0c845ba4d7b84be26626bcc5690ad6186a051c177014605ca6bbc48b07592dd6104824c93a30a9c07c89d116e935d613980c89ae7100408e843097b311e45ec4d7181d205ba647c1b9191e2eaa6b7c4610dcd2b361dd8acc9a2b088c601445b88b634526b6c2a713a1353e08b8d4e98a306fc51c4a8581da2a146284d6b862a05826b4c40101cd0d46002835098a303b45ea4ac7824610d24f8c0bb01ee0262352c47d07f61a9234cc2a718a1197606481748397))) (q (q (ReplayFast.packedGroup 6 0x21de66188769ad303fc079894b1a530da467d4ce18ade15b41ac4b039a5233a2131c5291afe338405d8d6901fe03cc4a5810b01d2098c6d9450f8ae2117c1f74263890e014c4a8894f064235f40bb8173014625740648cbd153225342878b030676098a6d9cac512a536361fe83ff17de13d26b4c10d1a3b03cc4ab452981e614a408689568a5303cc294851d12b9338605d802d03d201e431686388a5303fc079894b005a042c6708079161a1aac2944adb95f62b6a294c951190a256423e85f70ce2256c294895e99c303cc08581e31a3a138c67089509a3b07d44ad4d0784ea09c40a44c099812310a671c3fb08f611242164a6d85220a640cf41cf839e29b263ec27f04e2075a61ec4e30d9519c61fd8ce288272ad43388c3d082501fe109807e98a30ef46834bcb806e2f2a5e6c4e70bad2e461b18b8a97070f045c844bb809e12ec1ae4b0f8ab62b3e1d883c49583119c54940a5814a031a55cc10b15211086213842108562b7250dc4e31a851a9e0178b831779194e5278653166919ee1e18ace8387128c27e408f811e070a309c39f1581153e14e86130cf509862a782c904c1155e2aa8d1c852f155c58742318aae0a5c11845e5815a31f22f0c3af182906ae0d5818c8a8f07ac69d4545824a32d22a0c32b125112d627083910d4d0146452805107531bbc01b8cd315ce0da41d4834506f60e5c2a082790bc20eb42a2853904de151c13e8579078a121c2428425018e01b40e484b51a860cc42f288c6926b0fdc63447e58b2e2ae2383c0270fca18e432281d5811a27c2028c6ef04f609f468180510a8a130429c826f0af2075450d8707099a1c22377c6ef115d07562a2827b098214e41378579007a0754419836b067f0da413d826f007a0cfc0ea85450a7209ec13783630af21304267468386720e4434148dd804e3142415c2df02ed1e4e08f8b348f1f1e3c15d8792905312b45e64825809201a23fec2ff0bb9134601684d08beb0e0421944d791ba06f449a44d1821a314c5d6809e899313244148826899313443fd84c90ff9134626884d71049179e2fa85e710552746200842c908707c44e84361809e0e741b044e5908613940868db289cb210c27249319262266253bc35f06b60e7419b488b8ad215ac30a45a18b421c62423c1311ad2049a421c10b01ea29da414c82909961ffa267c843108e133c4454c1385f20aca4f8c029077e27c25f3ca9f00d20ebc1ad835f073a34ba5e5cc1317950e9e1b18aa1084e0e9a589c4eb07091b1658986c495c300bc54946e7880237ca365c5730aa6154427a464f9866041c570408789c6046c2008213010e0c0c27c40e797ce2a741e883b501cd162e2c585d88ba712242da8434889f174c183844e893311841fc8135071e1b9c36586c7000a193a0c0c499030128ce0de8a329b0b00ac6c6454389be0e3c6eb449f8302150c29e849f1b092116626824a899f133c422484389b2133426988429be70e541c24357953a008c1ab80ad07ad33f623f8cfc839f09fc13881ce979b30245e64c4389c6310a69bc50d0a0e06c42604af181e22bc25efc02717b50bf617e832e96df097c4d14a85811a0fdc0148e0a8e4b37dc320471f85e237ca38ec08d15090c2631c823d951e191402c423986122dba11bc239047a08dc38f42398e3a08e43924bcb80960d9401b8a2d00d2299c697835e9723129c5c8461f8672011430f4a3b805628ea035c03706ca012c0354463826a118a12cc03d04b11a46161869093e701cc69b464d80521932176c14d13e50a3e176828e8d4b11f45e544a9895237e20a0c1410d4902a60548bde919f030c467468782021a1a02cc02900b12f8600a8be08d0713843418d4097bb162c1c2462d837e18b202bca8f0c8a2f7402b43f181720fc265ec02b1979382e1df8af717c627c257bc46715ed38260898b349bf72cd40748c5a989f157c1e2444d8dba11325e5c3fb189d072e22e81ca88c7163c23180eb016a2f2a6b3c3391acd2cfe6808365073a2cfc5164df982fe128625c84a09bbb16d46a38ba498b700a423380bb18b5370e2a184b49b73086427b4dab87320eaa6d2c72f04593646283872f13a535d62458c6a862b0c544d14d6b86f613d25b2c1bd094a28ce0158045017a017602e8a331b1914d62a18535078901be0378d40958b0e541b18ac490e30d640268b6490d309c411645e58bca21c44344d6383ea371a446c1111b851ed62f287b490e3180444645e58bd617c42f28870911b17ec4464ccd88c23332690cc53021a36e268dc0451a0a01be34e863300dd2c4e31f8c308397072c1d146cb96261b2c6904d1782362eba5d2c5b5174934466fb86ba8f7b13dc3de84f499df040c0028ad89963101c0398d16991f086c63a4c5b877e344260fc4e70709304e1cd804b06ba34bc0344afd86d2143a571c011009e2dac1a34ac786d22b0a32bc6570d4d2b0e1cb8cb08b8b04f42e2492989062b0a468cae3188922ee10d88b58b6e3122453ca9f15de3402451c21b149d222615a85931ac521ce013807c893b06bc24e84c090df15545fa486d89622b9a302c86f0c0a21b42f888888c0b17bc302887290df18042ff85eb10dd139649e80f71251128627284a091370a146ba46e997de2a7a224c3fb08921ba4346481b8b6a31223f2c0fb00ed1f8e07c81fb00f90ede2388d6a812b) (ReplayFast.packedGroup 6 0x2354484851d11f214c45e180ec921314c447348f9977a2a3c29886ad08ae263a46ac53113212346292898116ee1b1e29889748d4b316c4c346298c96267a076c9f70c52282a061c5250d4a172435286c701da030c5bb89d7006206f45de862b18be199c0bd899f10c7097c0f581848d8f03b435288e118c2256a352c531129e03b629280ec8d0f04cc06841e791a21a92076c0c303ce235447c8863006622042e48a47133e078c4c082a70062097c343865f0d8e14b44e58d6501da270c099868d120f14744e4486383ce23e41d0834b10c623ca47ccb7711ab14c446a899090c7218c58348d583ce14c406180710d5e263c17086258a3a264a0f3c34b0b9a2974061cbb703ce030c32985311c4a149450440c38a4a14c40f38bb70186194c4ed40c38a620d2c0f380c30b9a2edc3298071120e282446a8463160e2fb450383bd1406282a0f3c52503ce2edc3128c61137918965db861f8a6226320f3c52500762edc19c81e701fa2fe452785c9133e279448481e314020114014808d054e05ec311862506ea32e20f3c03b176e187c4ed89e511f237f44ee81e7010627520f3c1e7005205ec4f4461f976e387c5db88ef007637f430f808312f9187e0148045011a0ce40bd861f0c4a261c31382a70c4607ac4e74bb7976e30dc292895a9c4f097c36084d503152ede5bb8bb698b7043c62d4bb78a6230dc4a7462982f600c41c4834b008a06f45de8bb70c5217340f58dfd130d07de018810f03ee097c5fb81f704be062a6fec11f1bf927a60dc89e91475318e2b0884c986f0e2461b8c62801f00c40074e258066348c09580808c4703d4046817b054e188c3288ad6990332040c241cb8712072a710c5251c41388e4798bbd130138865008909008a19e431586671b09218e1de88629c3f14c45044b13873e2c4a583c045005202d45838ae9178935966b2895a9c3b138c2eb4e1b95d203ba70cc30f15a10c5618a89950626261a237c0e908dd301e60386ba9c2f040c2374e15845a1422237c25f08dd285e004867c8c97046459a446f88de0efc05c8a170c96000a639c39f18e62ab2709c4ad159d384612f83bf1b29378612f80029b2b02e40014315861e0c524f4c9e90c5529061cf8c7114820e1238bc25f0e2d17362e689669603131c6ca4431806e072421845cd960217346f08bbf1c2110c61068b7309620f0427384fb0b5210c2560c209048d173670885cd160224446f084e3071225840178ac11a8625941008a930a5a25cc0aa85d6958300bc0f68ac09c2314944b745ab842216ac6244de18a3a25c26e0c45d15252b061c48ac112d5355e2c2840c888f111c5ee4c958446210a337cdc10d8119a626f81eb0cdd17362e68b0100762fec52781e317f2317c2e4896f12ca33cc4b084df02f612940f086770d811736334803312d6293c0f18b010b922fe4107896112de25940bd84df094a167c2e684f08cd319a447145898236024c2c44c758a6a0d2261bc6ab156a2bda580c53112c5280e604884c856b164c15a49e98cce3582337c66f0d81220e35f8645000522061078c7490cf18cc5de486583d61b02431c36b18f11f2617f860b188d1efe1fd8c368d631ac422b46d386d61dba334c0530742031405d8e068b9b1b4c334867c8863067400b817f0ac615220d6c6dd0c3505660d6873282ab114c27780250b6a129c256888b15f610b41e08bef02aa139c27c81e31a8610c407484b108ea128c03d863d0cda11744ce81590d8227a20acc63d0cda0cac30c85cb0a3a1b0450141559116378419385cd0af218520a8c6451aad053e0a7815902aa05443df45ed8abe2c02182cc95198a2b9c6ad8d2f14ce01aa04fc8810bda220a04dc86710ca0f7c4314003813e000c04d41b3860a0b843e441af835e06cc0114bdd93a62f742ee4b23805a098c03e4ae386720fd45914359872a0d8c1ad8ae306b1383e192861c9b670a441324d938352142a572c27515c92d3608c8dfc862f0a6418b819316990bbe11d82ee8ad315a42b586169adf08944c54ced84ea0a140eb4ce5806233b234cc1e70d3133660918cd8950b0844672467188f619c225ac339096929de0258a7681ef03dc5424d65871e35ba6adc3691b6512ee1ce84ba9a1700a4685405580020152676c20119d92b660818ad8889311ec22440ef805603ba568c0eb15a1294e19c8d648aeb0bec6c9456d85f608b229cc27314a5098614682608a2309bc29c8574850f158c13542838ada0a0c143856b0a212fde00481848c3f05ec0dc861e96271014589481783de356a1eac04b008e0f521f6cbf707d9205640a82bb0592205a706c3b30789382e039840117612bde1fb80f715ed37e608a813d0b0d24be27183990a190f9e1f38101125d27b61cc893d83621ccc2834933821a32b2428c27f09821cba1f5cc09068d0f9e4f6892f021e24ca1f2c3e507ce0fac428492f925e03fc081893c925f27b44974df786ca130218bc29904860cb2177c2ef062d2e360a18b8c8363141c0d8850c9baf12c427b4c8d805e32326e5c49d004536ce01b834499d7085c6e54cd9891233aa5a0c55519b1098e13185298a5235fa29dcd0107820f0c54f804b06ca00dc1bc838107fe33845a0853b0a9135a62a98d0d069124a619289289a3b01e458686ab19092a6e0fc81bb09462a6a131c10d1a3a03cc1318d6911c1)) (q (ReplayFast.packedGroup 6 0x18bc331862b0c86030c4da896f020614bc4e580c501da11ac6a881d50346270c517899f12b60c3423f8119029d07de0618cd31369003e0fb8bbf001d07de1c4807109c607941a581f707320e141db879309022aec26b89ed0396274a1dbc1f719a600ec271807107320e141a58c6d18e20edc10d8d1900e20e143ffc409120a213432fcca709e90ede1cc84e318e201c451f8085189227b4604890503962a5c09541f78186262c4d883b711da00a40df8aff0c56190c333803b0106348c4bd81f713310ede06189b100660edc6fe825b13322554041808d12f600c40dd825f02f6320466343b7818626c44b48103077e02e423583b7137222ec4cc8d51061e197c6ac86430b2e000c624825f043225ea1dbc46b0172040c2b883b70ffe0fc24f5cbc312a90e264f58389001d27ae48e891513d6236c0148aff0c56190c50381d5121d281e48a89eb11b62f0c50549eb8186246c4f586cd13eb14bc49249eb8732247444a889309c62444081836915ce356c256890502520f141d88719070924160398bf10709235618787908fff1a7c330431193320c5418889ea8ff7067c24e84ce88bb117442647778ff6134c3ff472f8ee6134c3bb44c5898a1de2226c44d120a06ec48044d7909a13d42ad85850b7d13163b482c30ed5117658784f4889b06fc0de89f4889706fc26b41e583c607941c4800f149e2482007cb7701860ce448d891319a6236c0228bbd0c56282c5e18c7f001d0e265df85c9124107961c481e303ca293c48a41e583c6293c0f289128713078c0aa8a591241072e13f87330e5d05562588a3e8187030c2628d0902aa1314061834b03962eec2e688d508ba042c131899f0802336428e852d1439055629884c50712030c0aa834b140e2eec2e68c1b19e2098c46a844b0899281e5df8843162e261a46aca8d1379210e27182171bad117622e84c58a4a0e240aa83a106962c8447941cb8712072a22ecc1b01850e262928388835f06bc26243898a3a055406188d514120e240e4834b08ba17340858b75133d117606180ff0713235450489c902aa235450481c90696281c2e6815501860e240168a9108ba11cc4e189cb16ea2ccc35a899f0446210c4ad4a8d986a030a504c155041a07241a58a070b9a34e45cc48d591aa055450484b1151a14c44c94a8d818605541c484e31c3a27542988995130e11cc55c4a098a62030c61a898c940f326c06143e3891a28541f149e986661c024f2c4e312bd275610b8d9692bf16f410b84b109f51ea62038c428d53045c54c40c38a4a257c4f28155177e030a33acb2b007a0d246af8c288c2b045415780e28187030c490446787822dca1d1c3fb183d0b3600a8c96839705541d08de482ab072c0aa80c31225072e0aa89d5018618544f484e30f52119c2968925150a245c1c483a30d521a5435586750cce05ec0f581cb123e2f0c309890f04460b320e5c3890792072c1a6800116010fc61df83f093d305544f2c0c3106b147449143e3906a29341f187ac93bb128c6df49db8b6a387424484ad094e0cec65747a98c2a0554061834b13aa247428e852d1246249427185b5103638745428ce303c6128c48b817b123e11741e487a90b9a00c412f867d01720404332866b0d2a191c6cd49d582aa257e06186d78a62245230ac155018614944904155986a0552054c5f7022e02a20aac155069625f430a897f0a4a260428e89830a5a27744c2461582aa32140e5851d0d5600044c18b0d13b62c7c0f181f113021b5c4bb4155986a27940aa86150c3e07b4271802f13b614b44e089bb0c262a145e182231336210c4ab461f8a3a26fa30ac61f02ab2794017834b0c2a27540aa85cd13d214b45db415593aa00bc0f684e31a860e2454989db0a5a05544d189c705c22f0c0a0895f14ca2a320aac1551c3927561a589d50a5a14742928025005e281c0f18201134228240918ddc940f0e2454989db118a273450389c4941314744e6461593ca14c4017834b141218542e6852d132a206c0f189e88c2b149401285310a5a26542da8e1d091212b4253888b15f610b4194c3c117de172c30a8619065215e2504c5310c49279629289bd181a14b461b802f0696279450485cc93cb149401780c31396316c4f289c298b70cac24485cf0ce20884612cc4d184930de28e8525139130362988bf98a4a26425dbc1e304022cf6271881b1a86268a583cb03086528ee04680f50139282e68d891e941307b44f44a0782aa2f3442a4a03816227da500c40119b127de12f810b000527a61c48c9893cb07b44ed47a9891216d43d48cf907a20ff421649dd8b6a338a4edc3891b81275e2fd816093ab326c2e648f98222368a309c4e30c251b5e2de8c488b8b00146de444d938603b668d88f2818703b45f580c28153171423e813d0b0e02a4226446f967a28ea225c5c5188a11f409e80a9089503b607685c90a4a03b404188d481db03b423786d718c2234629289bc8daf11bc076834b074200ec5278bf903c63034710462996ee26f2237c61f01db030c1a5852511a203b46e98e090b9a18a46308bb508de267a314c3890696030c70485cd0dae1ab45478bbd00762fe447940ed91a214940618389069603b412d85cd0dae1aac32186670c52030c01d8b4d0696096c2e685311c2e261a314c03b132206ec0fb862881db2344292803b0186) (q (ReplayFast.packedGroup 6 0x286c630800f09c62d0c5428ac905da2b8439041d183a224dc0f889f88183003c6308979018207460f68db68183003c4bc8091001e138c2248b43018212440e88999142227bc12f84770f15074604880c1092211242e684750f1614b45b740c188923184048800f03a224fc4cc8d81005a01f451180c083a331842e68ac917722462060c25f10ca1d5c2518e1d026102460488abf01820e343604181848210341da8360818302445da80e9006637f455f825b001e03044fd899913be283412f808d00620efc1c440c1801e024412d8abf006637f44cb89a70302254a05fc25f02160302048c091068a0d94025839d1a0214ec36f84bb19c20f045d880bf0da217dc0a0821d0f2a08b4374826f114a074411b47958b52087462440bf875202fa1a2c091001e2694455803709de0094194852d135d0ca670e89db091216d4256832906891cde0f68dc08e4314b44a2409181220d940258d01153e1b7c2568bf48e0712ec368ca6700d6074413a83d28d832a7c680836500961b7c253839d19c203342f64091801e02444d2449f873e138c2e7893d093e0d22048c00f0122180e2988988815f003c48c4091801e0ea404889a506ca0e7467080be81230ea400784e30c0631c405f89a70752003c30180911786138c01b846f00322c9432f82110b5620645ab80af147d197e09784e50de911be2718c71070a302432f40918752138c007860318e202fc23783a909c62a14048848d142a1c0a301c39f073a180c4fe8a1315562502301c39d11560e741cf837d012211be61a8602839b00bc08883bf02a10606046846e812308442d588191a7228fc11481cd03020242301c93b126e180c4a143cd8456174418e8844827f2a640ba4091845600dc04840af894e08a411584e3073e1a9c638801d0032363c5f78a29027e0f3405740919b1e2fbc58e8091004519be591863d0c4e25640bd834c8cbf100c32f83488c07043c62c86c30cda17160bd81eb04be00c4337446f9a222bda224c26b0ac612b4648415184be323467281510c710ede2db8928870f0fdc07d8c64869b0a9c4e78c7a81832fdc04e400f869a020c060834d18c201c4061833909c6003c6a18c45010e26644bd88ed13662554015804507f2188a1a6c0c1177e0304271834d1a86003a1a6c00f0186246c1a6807309c610041c28387188a030c4cc83b71b5236044d9896912f600bc03e86350c721a5432283c9017217141a743b7869a138c0398c450186266408580c31366100408b8ba502720d2c1eb86cb0da60f24411434d818625541a684e50186266448d8da900f618d45138cc913610d36271834d0186246c62280130186266407c8da9005a01f431e86390cda19144bd808d1c4d0d4e09386f4869b030c4cc891b1b52246c4d9825787f21c82060c257010603041a64257801e030406182571786262c4bd83b70802246c08d8bc3136625ec4c5834b06a600cc4b48b4d1332097c187810107722024572837387ae0dca1dcc26b0ac616ec21942578186262c061825712f50ede06188ed13660114237425781860edc060825709c601c4622833911da25544d9804500560fe42a286231331095e06183391272237c495804500562bfc12b862a876f030406184e3069a01c455f8033188a323c4cc896912aa26cc06ac46101a90d36061891a8183030c1a5800f01820d344d983c916e612c467c8e1d1a1a1b4c3d5434d81820edc1dc86c1001e030c1a589b312f60f2401b834d0802045c09c8ba507ae1b4c6b487aa869b030c0dd81f9005e0e3c6bf807d0c7a18d43368695069e0d340038c1c81830edc1dc86c1001e01d4061834b09c631140a085f7168611f44cc81fb0e6e08745b984491a1a29944cc80190e061bfc06087090da20cbc301473789c61bec62243b78e6e003c1db80c30696138c5b984b119f238744ea8d0d09220c4419987990f2a0f7c3cb4737801e0edc061834b09c631145b984b10892275418889e8876f030c4b480c312f60ee406181f9005e01d427181bb01fe0edc03e46d38ae226e21b8c3710e6d1b06360818301860d2c0e9844d0da51b0606186c11bca2402228cced08a11c96199876c8e430a9c63d46c1801e030c1a584e306d62c840e9844d1a361c8462289fe8d4f2c4c52045a182f635844cc44d7811a02ec4f88ae900bd0e26392809c86a7096c48d400f818626c4277800f0186135c4cc8389177e0d4c061897b0b4223b21a9c389177e13bc00784d709c6030c4cc897b191a18ec52186390c8a18d434a863d0cda080401780370222097c0bd86c1030a128c265834909ea0ef42cb89f7082e02741f0800506a5168610086a689af13bc00784e301860e245428211189226e42cb810d18a618ec5218abd13662f0c4aa84691a950e261c483b98186262a1c4c4ef001e01d411a84e3018626c41c4897b005e07e40dd8bab076f18f433683b9076d127e3f284f4877325ec5d084a30f790ede29789b88713138c2588b731086375c27a83bd1332078c2cb811100f618ec5218b45082a26cc1fb89ea8483103424f83b9004507de42181e596aa2dca0a7c12d0b4103b637c82410e01016e6d2850a801f030c0f2800f124226d402d85c919a626047118a4f11e600c4315820f037a05ec3338d61133d016e4c880c3136a26f40fb805b0d9a14bc4e5405b91e606fc014804500b6) (ReplayFast.packedGroup 6 0x3642027c2ed01220bec02788e485f702bc527804f12fa02bc10985310d490bb645180ae809f02bc451804f001e180c0578213147e31242ac800f009e265c13581eb04be1dea0c0c2a70ed5013e04881d1009e242202dc6dd06020aca027c0af00e2013c1ce84ef004a00ec23740558cda191402a404f812202bc0e882ed0076138c0388bb1073a117425681d30302013c02d8355159e31e20c0c39d030216342c28507036214345f4822d06ae09c417d86df0af20cec30b848d0c0a26540dc83d883030e740c042ed815e13bc01282db873a138c63880710ffe2ec20fcc25f130d07465bb80ae81830c2c62340af818202bc4bd40c1815e003c06089a481ef1dec3be82bb0efd03060e880c1015e024407b8a1b0b7a11340e986f917620b6c0fc88d305d90b6e50d839d09c60a0c45786f917620ff41ff85bd0ef2382c5f78e1d04c61d943a982db083a26e43b685fd0ee10bb60f1879b1605087670588cb119a27645f78e1d0a5e278a07bc0af012203dc0de88ec81ef02bc0608e0b12aa2664100802f01f201f431e866d0b410306057891b012203dc0e980af089a030410e88ed1362262c0fc8aaf0eca18f4336895501f61d4c16f84e309ea128c6c240c1812203dc0e980af089a08740f6802f00f2138c1ce86f9070a02bc638898b0a5e0bb446c890501810bb631e866d005e0bb2060c77309c61cbc27a84c70aa203043ba421d81ee02440e980af089a07b410e876486530aec15f87690aba1de2176c4e30b6e372427a41d1815e246a07bc0af123602bc04888ed03da02bc01780790c722a3c31e866d037a19e40038a25030a128c51f82111af5030625c8b84815f003c0578979015e244c057809111ca02bc06086c7073a138c63884ef004a03dc70584ef004a25344bf8b7f0a5a25841948984815f0244057800f11d602bc04881d111b503de50d84e301ed07460578091121200bc06080af09de00940488a1b03a223fc68e88f083a30e742718c7101ef0b841fd836106de00742be84ad094e053c2d48594815f074407b80ae83a3074406080f7112a13bc01282ed06890ca670e84ad094e0ca457d801317610bb621b8e0b1c3a12b42538afb1762004c19481450f9e1bdc09a8a8083a303dc060809103a2074c22586f905c2247a0e8c02b09de009450d81bd1c16247c48b890f06c20dbc0bd81eb054e128c11182ed030d03de07b80c1001e0e24301838b0056286c0e88dc0871303dc0608091001e0e240e981bd0df20b844d4438981ee030400784e314360744557863d0c72189c54789a9168619e40038997069a254a07bc3b5018203dc04881d3037a1be417081ed037a0e242518e1d0a5a271a07bc0f7076b0e2c015873681ef13bc01280f706c2128c1c6c1bd03da0e265c48aa886df0d84170801d073a138c6388c0f0a16175425c84ad029d0d86170801f003a0e742718c7109ea16ec2d484a1029f0fec2a483cb07820eea07bca1b133a0804705866e8183030407b897c825b03fc37240f7818230d448940c181822aac060812d005e138c07b89bb168611d44ab847312d627041db8613192a266a07bc9bb01ee14b44e040f78c26088c07b412d986a030207bc1ed005e01e431e8627168e0dbc54940c1923a1b5c09680c1123e2f0c07b890e818304b422b86ab0cce00ac27181bd0182001c0a78a85068b14b4492414f90c6245a096c09111b50306358867881230304096834506c20244096814f115e0e2448d4091818204b4048834580e214ec5d842ed993a1992048c091029e0304467812d1c160bb41da893085db02440a789e7119e03040968e0b0a760ed4224812717621c5c4cc412d818204b41c683ea825b0bb40a7812d115e0ed2096c0c11a02012c1b286df075e0e7467084bb153e02442a5812d081a299c1a283a90dea20a2206ca2d01810bb6060839d09c601cc0258dc505da0e120a7c14f09de009406083eb80e200cc206839d06ca33841f5440d89c601c45938c61009634041b283b10e061b7a176ca9f06ca33845f8414f89de00941da840d0182053c705809105da25844a589651a022a7c01780f9077a128c0a8440d829e13bc01280c112260d941da853b0892245c5d8825f0e510e260608e0b01220b841da80ff06a50bb604880c1029e13bc01283b501fe382c29d8bb106ca049c38c414f89de00941da80c1029e13bc0128091073a138c01b8365196233842a5812d0dea0faa0a7c14f0182024424782ed06ca1cd41c443f388a618620a7c4ef004a053c1dac0c1073a012c6808a9f06ca129c36f84bb19c217b42d58a2d068b28d4559414f86c20244060814f09de00941ce84e3006e0d946588ce107d6249c09686f4829f13bc012839d09c6225c54f8365068a053c6044389873a138c6808a9f1c260e121b0c0c100962cfa1a2c905153d09060808ccc846f0c543ad40c1801e269400786030122003c63080c1046e286c108824113f624fc4ef89ef141a00bc07d846b07ee32b42cb8c48848324644bc81ed005e01e431d8b0d14861aac4a989a7190a03ec1fb852d006e26a424f89ae846f003c4d280910b9a003c63081d112f2246407f807b0c7a19b42e289968183030450d807318c202440078979046e24fc4f78a0d03da11ac6348dc707e6310c5074237943601cc630800f0b9a08dc3d481ed1282380c4a142378b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x3762df848d0b061812012c02511ad02be3d184d50edd02462b68508803b00641b583448033013c0e2804f04b20394057809105c203841ce801905f2007c009801d009e12a427180dd13ca0ac417f814f095e3874536833302820cba072c0af0122013c12c80dd1b1602bc0278b2b01c20654057809105c2013c12c80dd073a006417c801d1c1612a4271814f05fe299463e818081bb0e74057809105c2006417c801d009e12a42dd80dc81c30e74057809105c2006417c801d009e12a411a8b7d190e014425780dd8b52053a048c0af009e138c06e809101ca0384137827912be0cb2070c04f015e037404880e509520e7427180ed1c3a31c42ba80e1029612bc57d832d17620a7438484d90df103b602780af01ba024407284e312be0cca072c39d09c6083450d8b7d18e215d440d84af0662071c0764091809e096404880af1c16013c254839d09c606ac70e881b0b6a15a425782170326065c07241ab812203740578e0b009e12a41ce84e3032a06ac0f28b8114d21c0437f831519e9079602780af032a06ac04880dd0952138c0f28d13046e382c5d88701062a252c540896501f20d4a0f2c04f035612a42578afb17621c2c380831512ca0b2416586fd032e1bea0cac0af13ca013a048c0af1c16013c254839d09c608d41068a1b16fa321c0288c710602206c04884af0b522e042ee85730e1a093437d8b3d032a0af206ec0dd009e08ac05784e316fa38741ce818f0b521ff40ebc5750459063e1158c3a81bb0374057822b1c3a013c5be8c7d04f22cac0c0c1ab03c90376027822b147e08640578b7d1c3a138c4ea814d1c1613bc0c7825504de09ec01288990a22075c27a826301ba108c0c0418f809e08ac51f80af09c627540d58e1d029a12a410e818f149a037411bcb2b15f503767058a6509de2ec438486ff0e021bf414782bb0e16268c62380dc843b013c11580af03562df470e8b2b03cb013c05784a915f615cc5d887090df20c6438040ed895209bc1488afb1762004c10e40e586022bec5d880e501da261a0d5c39d09c631c20b8c3e90f95052e10b84e3029613e2057c04f015e085c271822b09ed058e5358a4d002d052e54b822c825f17fc2f787b2815f013c04180ae81cb1bfc37e82c30e1502be02784b1015d038663e8299050502be072804f01c202bc0b1839d0b0a079206ec2ed0c0217c43d940db928e2662057c16309c602bc09780dd01b62c9a06ec0af025e021c070814b149a31f452a8163009e0e7427184fb09c6063c5a182db17ba1ed44d140af810e03840a58a4d14aa058c02784ef015e1ed436e80dd09ca08dc18340af934602bc0b8875b0ec6063c164875681bb293463e8a55073a013c06e80e30b0e33a45ee818f0f6a0b6c4d14171934602bc3ad876305961d5206ec04f09c613ec63e8a55073a063c5d882db01ba111c4d181ab0e7a1ed20b1c0730cbd052e0a580e110720ba20a5c14b01c215ec174414b810e03840a5839d09c6058c0978c3b02e205d45a1848c82e3138c15b813d188e0dba0b1c08702960e74271817702de30ec222836e82970f9c098835681c30384072c1c5009d03860b88087073a138c0708a5b053e31f413d828281c3021c0b882a1073a138c070831f1876182c11640e1809e021c0b882a1073a138c63884a901ca04bc0b4816300e6096407085af0651038663b861d0c320a5c2e885cb059a0382072c04f010e05c415084a9073a138c61d85af06aa05cc15b825901ca052c32f86a686ab183417442a187ce04c43af845106a905c602781c502e103de15e80f682e330ec0b8812f00e616bc1ce84e318e2013c2548259170a0e120b8c2a11876021c1ce84e306c205dc0b8860b06df06c4541850c86c30a8461d839d09c6182430881b10a1a05bc0438a828543021c1ce804f09c60f9c09882590ebe0d5c63e82830542134c3b043578ebe0d5626a875281cb138c63885af0b4a2e1402d80e4868b2e2c0274329970a2c9a04ac09500450c0636e830114c90c4640a880710220afc40442fd82e20bf40bb43078eb21d843b1828f0eb50bfe202859485f71d8c2f3875c85f315bc6a242c78e0a134c38442c189a61cb215ec2c705820af2163c787058e1e42176c7990bd61e72174c72f09b213543d8422d836208b428642db8f121e3c15f82c90f0d0a0e676828303ad0ade18583070a190a0e5108d92845712c40274091873a024210ec01f033107462e784830c3506063bb84d909aa209a048c04f041a0242057c10b021e2522048c22b181e0bfc1244087977e013e027800f134a02bc043807117620ffc27189f30122086c09285bd1b2e060415b818104e20be439d82ea83030ba417382910e75024604384e313e6013c4cc8283010e138c0578181012201c45d889f3056a013c4cc81d1009e02bc0438181012211340e9807117620ff41ff81210ff20a9c10e428381ea25520e8c999089a074c141876b0b6a0ca42628db30ed9060611a805105f5021e17680af00e22ec404382b501220744027844d03a626640c0895485070c443924087809e22bc16d80ae809f02bc02785450122003c057804f0506180c03882e1185e021c2e688eb1352118c4a94283815e01c45d884e3009e13bc01282fb073a0a0c1fe83ff00762fbc1a4841f09e90bee0388bb1073a0b842718213189231c440d8b810972) (ReplayFast.packedGroup 6 0x120c5998c73079a08a45148d86859b0cac2e784831849054624482cc817f323431c86450c6a1a5431e866d0216097c100802f02a202fc04e84cb06a10d562da848908590c0e64884e709f50b9604680f50fad09ce5cd826b07863242053c365006e0edc1818a7d014e09cc25f82e48607012c1af835b16d60df41aa42cd822e100469a8c391b620c0c2d383c116c22cb416643bb894a25e21dbc01b182e29da1c5cdd90cee2192165c51d0596006400f435584e602921a9c36500960e6c1ad83cb14a2313c63c432980522bac02f41e780e2079a192c1d30ecd007e298801e862f36d40c24307850623c200fc01f07420c9400f86248603048c696417f84be37fa00fc01f0652007c0bf42ff89ce30e20bfc51d11e901fe1038aec803f01fc00f817e8187030c180401f80fe007c18b803b0a4a0d5452e80c517f600ec52e83a1001e02ec440899f09fe01c41a9830705fe0a9c23a86af0fbe270c23d8d69139615c43f043558742003c4de4353856a1644593434584d60f0c631407f803e0c5c29286290b9200ec5588881120e01fc68b80e9068a02f428e89a11306257470d8be481df03bc32486271bb10d164b28961129600a405d825f011a33045f2401f862e0d4c1db801f02ff030c1d0800f0a4a26aa00fc3a1001e007c1dd852512de02f40bf89c307160d120bfc96f08ea03143a6847b07b1007e1d08051004e003c1dd8525003e22f44e18c6f0716321454986ab0d5a2c3434f86e503da260459581f1133e05fc67889cb0176098c2878dad08020f1c1de8cab180905fe190817e803f0e8400780bb06aa260400f83d98a5a272a1ddc3a1001e23421dbc3530a4a0e840078920803f2cac01e83fb08fa0e74556854106561efc2e785a71aba0f2c6268b2d19ce007c66b43b5837a080455443899b4e15e21b7cd0510ce1a721b6c89b18b90dae1e483ec86c308442de8123160d0d5e3f585010fa90d560f68b7b17c90d4e18b883506a6187c28e88c513920d540c0898286ab07b40de8b8686a720d428b88c3117e009c05d81f5163e2a5431e8639000e010c0208627151e300c62a8ad305ea070433f432f98560cba1a2cbb912dd0cc60f6897c865f098c3724325801e2fe2006c0fb07ee003218bc3170649003627081f1054e003432b432d894a19a2194c5250742003c47943258a3a0c9429288f2864b0e8400788f4863f2a1461084ad173d0c5e28e83168633297c53c42f986720be2049c00d00a9023e30a8093165a082420380ed011e349218bcdfb0a4a0c5c1d0800f186a248218bcc3512450c562088be317890c1e4ae800f12b50c064d6800f13550bfe4b7800f12e10bf608188831b9d0be626f827a85db330c2618dcb06920a145a742e586ca012c1af85e11a010b8612f810b012d0b6641c8a6b149a154c64942c78b32310414cc63b14860434543429185320a440078019058e030c28e8a048597030c4d642c78a620a6204ac35b0036025214cc98b0532003c28f89b685832d241a442bd811a035a156c413161a30fa150c03706ca340454f804b095a2f9c1e2429f998631d425e429d805e2e4a148c2910486264214cc24313150a46121852513150a3e07f8bc08507238c09a88e0835b304c0d6427b871e3752134c27d04f621f2043c9f309d20e742008071042a2cac6028adb010d099e05d80b911f5095625288e4848714c4121421d8912048c192821d1682320a121c527136908de0df8b6910e508b62c1818c84570b94192817f891235e40bf421d891216e4707413b8a6e370a076c13b055a03b210bca530d2e2ea20acc73302b220920fbc427166907960808ca0838f341c1554151821605420e2cb690dc106ce24a8aee804b033401241ab813a06565f1841482ff16e4595803d064a3364641848907fe0ff457d861d165a05fc6738a61033d063e56a86e0831b170c5318b28830308d4028820d165612c42338b9c80332a7c00c8d0082e312b427a4055805601520b1c3130b3a35620a7c58b0bb216341c2414b820a1b9207cc1fb01f201f431e86270d31015612f81eb07f2188c15380f515ae195402a86508283323452288f8825f0f940b840ed822a038a072c12f0f5e17ac3d640e18b220c0206ec3791b2102be23583f081230db4218408787fa1622030c243062d013e2a98162804b15bc2f6401d94e606ca00cc33b1795003e027818f001e08ac00c801d004a138c2d785b516e62e2c6eb8061058e38340c640258032063c00785af10750066043804f001e08ac00c818f0b6e16d40128b73171600d426787fb0a6a099c1398df6810f013c1158025006a00640c7800f0c0e021c2d78ce70af2067c1398271093a3852012c01904560dac057400f809e2e2c258803d16e62efc00c818f001e183c0128b210b7a10ac21282d90ff60ccc14c806305f9009600c804f001e063c5df81f7108614f42c185390982024200fc01f033d003e027802517862dcc686822b001e00640c780dd0b7a0b842128a690e0a09a44f089a3054e0b0206ec04f004a0e7c00c818f177e138c0fb853d0b062144116402589de003c00c8025031e03742bb822b009e138c5b980e10b52107c21289af0c0a15ac33a850504d20e12070c04f01ba00645c58b7319f20f8a06ec22b001e00640c7804f108626bc5b98d0d0ab600f406e84250ff6099c1388c470c09)) (q (ReplayFast.packedGroup 6 0x2cbc089825b042600540eb80df01820adc0e841b1836230f20ebc7c903ad074654582e082df173c0eb81d08183311c060828104e205ba0d8c5af001e0e6427186070af20b840d8886886cf00cc5da836702d2315a0b7c0c902dd06561fb83bf032a0752061c3bf0185132e2cf83dc859b04341df8df1154d0a66629859908d20a62047c13d046a01440474229846a0144166835104520882262cd0d0aa632ca02ec4a5037a07bc02e44c180e630e4116cb9509d208b225fc0bb11f912f601d834d09c6003c1cc8071070a31c41fd83b1109a2a846368c0887630ec40b844bb89c6003c1cc8071070a107411c44b98d6e003a20dcd57070903761c2841b07fe037427a427f927a072c62340dd927a177406e827f0e65105e23583bf020618ac3178ab50c86198c20b80030592068a0b8cca702e20f12255c4ab19a912be1de8d5a86cf0d9c5a5415f821211ac05c83bf02bd12ae316866089530ccc5c6868c894f01cc37344a181fe07fc11b449f83d208da0afc30f02bd0df61be8c02869f0f241a74497894a07bc6c2418d8b0a0632145c3bf020602e41458b3b17f9020603885c900760204523820f0256127c25084971099126e537807a855f126c15784ec894314d45f9434f869e1a6c35083ee84a7354412982ca893f0e5c51e449d817a11ac3274347970a37ca1a1c363072a33841a1834709ce10640098df28897111c2258c8a89230d0429a886f143e20c2012c363154200941a3448f973609ac2b1884c891b0d8c3a44473896e2082237c46f009911365ae8b4484973454125442b8c8a0e2a20fc1bf0ecd0fa61df81d517c6105a1eec4a5005606f440b40879c02021a0c6c03d031909ee19c827a871700a461342d9806a0b621aec36306b903761bf80dc869b334c00742e1925e003a11ccdab001d08b61e18ada83cb0e3c57141d983e20d320d0cd0d0aa62b7a0c9c04d09160cac0c98adf034229842aa82e0832712cc245832b0472360c0c9824a834300f4245832b07560dec1c5861b0c3a06841068209045906866bc81e50c361874125858303b219d20cec19d16f206821c5c48b065607946c1438990da0fa21b9c1b516110dae62c86bb0d7e0dac364408f880e023c692436b8c8a002c04c42e1849608e61c481e58c3608e430e41b3872a0d8c5508347036621c20bfcd05077e02ec22a836a803f007c6f0844682cf0804646863d0c7219b432289f718a2285c06d413984be036c1ee809c81b700bc170409b822e10045d281390216097c40785710152107c1b9842a80db0e64007406b8fa21f1c15f87c4807302e40f2401b82fe00e428f84ff0b920e2c00d898917da239a01cc4ff0b920e2c00d821500722ed45b18ac706d2356c573886d01b633e40c9806900da011c66e8167013613fc035830f0a32267a1c5c51f014d05fe0bf84ff089a0e2c00d84730a3e239c6f1898888e7113427f83f111ca25d400d80bd037e25e402f8b531a81113627f851f00d705340538bb517fe01ac56380e9129e262424c898e8717074c27f844d045e11443b3417f96ee00ec44084730716053423a83a7018a0d145fd817f017a32f44cb80ef12a505fe0bf88e888eb144c1f244738a2626021c5c03311022fec23983e508460fc422384a5071511ce1b480db075907de0fb891c88df00f41ac836315420f2c6278b0488bb15c41f7435d872a0d74438801115410f4e25b83b683ef07dc2378895030211721d7c63300b10a1623b8c18809b0e541b18b05007a0d6455084ab075e0f4c14284bf0099118e2428dae83ef093402581f708c511be28f891488c7244c46d8de312320e541b183a5090a146c492445d8a2624821e6c363158507de126804b029a13fc035891909fe0d2c25b83cc81b707dc63c401f803e036a226c01f0899115e00f86d288a3007c6b7444b803e3602223c01f1331111600f88b08863007c459442b803e2862211c01f12a9107e00f8a10881b007c4db4405803e26ca1f8c01f12f50fb600f88ac87d7007c4d243e7803e23b21f2c01f13690c6600f89b8814f007c4c5404b814e25ac05383190096340c4d3806f11dd012e18c83e5014e13fc02583e7096e269a1f3cae706d2330c3d243e5863213fc04a80a7063213fc4a084b7006e0da414f87a4814f0c641f280a7074e244200dc39500e200ec1ac83631542006c1e085e515860f4a053c0a712ce01bc47140a792222ed40338d5b084e0f9a035ccc51a022a7c6978495014e01aa1f2ca5d07c90fa646d806f12310f9e6ad8ac706d233e43d0879f07c20f7c3a48cdd0f4d0f9618c83e511b601bc562891880df011403743e5863234c427f8ae7006e0da46618d770f4a35a425b87a70ae2251218cc3d906320f8e00f896886332974126c01f1235055e1cd8156812b2bf4182404b80e20e54019804b06ce096c04a4249849a0c6412440258a6a00921ecc01f13610e9e1ca803b074e2cd21e6cac707420f2448f43b787920e866ad836915ce33e443b435f9a92339c3da40fd806603f2165c1091c2106ae1df8dd08187097c1fb808d0355007e1d0801f052214941d082cb09fe0d7c0614351864215040e883510b6620da1bec00915b10d7e1af82ca86cb137c160435f803e0e7455284b900960d941d0800f1462229a1a8c2cd06421504241882a85fb0efc12f80b905f908a60e486b50656) (q (ReplayFast.packedGroup 6 0xfc40bb8035029a025c04c82c9077a05842298435024e01cc0524049888e165c126802d0c2e187436e847b0622071c4238089153a025c04c82c30592217c1ed8860808f04ec1f880fd049a137c0bb86d509e2165c0c3809d0166013c66f86390c8a00b43138035039210c4377825d032e1c1405b809717c200240118c030092011c1118a56816f02e402740b3888e00d40e4804f0bd206642b082970e62051c30b86dd017201aa04ec3d90bc6013c07e824d19be18e43228597005a189c09d83f109be05dc01a81c9088a0fb415c820915820c8c1118c0303be00240bc817d054a15fc0cc82e704ba047404b809d084602cc05b854d055209b42d1418789be1b54278859f088e04ec1f881c91582088c02780fd049a337c31c8645005a189c1be417781fa093407f804e827703f4126802f040a013c252817b0276041c03e863d0c7219b434f818702a31364057413b82f6013c07e824d09be12940178205046a144c07f807d0c7a1b54336862709e206240c38c551806148c34881b705ea089c37140fd809e31841f285c907e237ac223820309be05ec25288650cca19ac339864703c20b2c15383d917fe108a027c04f07e203f42e4824c81fb03f402783f107c62e6409d83d9088e0f94103829904520c6209dc0fd088e0f8c02783f117320f9410381c908621bbc085807f0c6a148c18c8b3302a2088c6b6842281fb013c1f881c916ea0f8a04dc3e505320c62027c3e3009e0c6403283e5001e05dc04d8321042216f409185f70bbe0d7a04dc06507ca05dc630824d001e10340c18447006e09cc00c84571ad20fac04d825f096e1cac42e84c300920bb2058c299049901962918318809f0f8c027819d07ca08740278183088e09cc0278abf049a122403f86390c8a01942118117187236c41de8a0280cb01fc31c86450c7a19b427780370402097c0858031030602341728a3b0272036c0c5885b077a02c40da8c9100ca04ec1ea404f80620f640bb83e501fa111c101859f0452013c126422987b201d40058dc70452101207ec17707ca03f4126820501fa09341ec800b1b8e0d44202419d87c60cac0c1817709120a4c2da84470c32187436e823105b505de007800a82eb045456184ff060a263c27f83d3131104f620e8384822b23bc08a84ff0032269c1ec8ae706d2356c27f84b7198604f423f83b7137504f64e08d0d0d9d045647783d906d20eb206fcc891a9d035e0bb86a902e9006e00d804a818701c4060839909c612f436680df09e9004e1088d3914f22062008c35907960d8c11a8051004a00441e78c1500260e546708829092232ca05fc073068d007e2738d428017035c0058deb003d023e1df80bb005213ea00fc00b01ae0f64223801f07ca167c2e4832d07e1013e0878e090b92108c06183f0803f035c5bb800b881a11d41ec824d077e023c1f1846b001600dc00f80d7081a084415083eb053e12dc05f81ed07e212c4610849308ae013c44340bf896e0844429884f1096124c19d8c20811f103423a80d7001600dc00f83d9049a04341df8431081a084415083eb053e12dc5cb8405017e24d42118115011e20040f683f0817f0844377843108a611a418c831f0b6e166c14484031a7a06a422782328017007c15c824d005a0f641df80d7046a0f9c05d800b07c603142358c33093a0c5469084d10e9a18e431d828d0926191433185e315b228bc045871e80170f9c00f83d9049a04341df80d70862103405f83e509ba04f4211819d07e2023c202839318b20ddc35f800b085506761028dc7154e13b4202413d8e0e0f9a05fc3e70176007c126802d07b204341df80d7086210341088707084602fc1f8808f06d6101205fc11507ce02ec0c181bd03da1ee41b687f6803f093406b83d9081a111c05f83e308d6007c16683e4803f035c1ec824d077e103405f83e30172007c1f8810d02622f1c0e4803d041a12c41508bcf1bde0a5c26440bf88ea111c1ec83bf049a04f405d83e705422e641f583f1072202fa09ec3d9049a094c2118447005a04341df801f07e2083401e8b730962067427081f106d600840bc8aa7080a18f4203813d1801007e223888d175a007a129c447005a0efc12981d514760f9c12f8b9907e1094e1fb810d0c82191c3228a270c761afc52582c5154d035e1ec840d014e13e41a9850101ae0f8c01d80a7169a111c129808307e10d4e27c83d901ae0f8c05c846b077e103421183f7011a11441f2831508222ce401486bb080a0f9c6b3835307d5114627c83d901ae00ec0538d2307c60f64223812b04a62ecc1f840d7814e103406b84230226140401d840d1bfa2ecc22383f1091e1144117810f04be201206bc0a701ae140628c83e481af023401d8dfd01ae111a129c46b04a513e61ec824d021a0efc14883e7017613e227dc46b06290ca60df8328859b167c0fa82cc89f30c2462944ed8c7a37e43138dde81d703ac09a87b686cb111c10383fb007a0d92272c211147d119e2718c7112090d9e07f84df03ea13c42fc89d680cf0d9c033441b89160e9219bc1ed1b8d0ade01e84b116e6119c1068b2b19d6139c0ce84fb066e16a433a409b822e100404d8ba51ad106ce02681b283af00b4086844c83a314f42c18d368397138c06fc93d03962f72060c00f05c60e646258abb090201c427185850a7e29c402d841b147e) (ReplayFast.packedGroup 6 0xda41d68cc30a9e05ac0308832816701d457384f305b50286271821b043215745cd84f480eb003c206403396ee00ca023c071004900ce527821b043200cc28f8975130e01d4473825b157e26344a782a7008e376203ac2190a3e25d4019803102f6086c0fc8987029a078c03a804b077e02ec08781bd062e000a019c51f0065006e2078075003500ce050804f00ce086c10c803306d22b9c0ac804f12ea019c4c484b703f2123c3c640a189fe08bc10c821b014225844ba897711ca0c3c1128785039e107a050c2190142074c47381bd12c6086410d81f9091e02d406287c0814306ec11284ff045e0864192404f89fe013c04ec3d9166a144c1f2808307e2005c1f3811b0242049421183e301de111a04cc3e714ba0f8c05a803b1102111c12f8183068a03143a340919ba6194a044c8e70b922392015c51f13190096126802b19fa024448c80251246026448e80a11242247c1fa821680572494050809c804b09346698099123a093405980b708fe247c1fa80a11242236c01282f9123100960448911049a02cc05b88db017a00ac01e847f123e114c04c891d01422484449889506c60d741df8b05092a12cc26f80d1121e02fc01280c50a06040c3f387130fd611041bb40d188221af457840b78112244449280a112420264145891c816736ac1264089849a028449086cd0111028601580a112462efc050892309c609341cc809900562e444368b730962210c48c84f5036207445aa80b3016e134c1748ced18fa1a4c53d86d905c2247c3048dcc816f0264050892309c6093401584b116e60e6438283b1070902ce04c80a11246138c126802b096213d44218b7307322e440e88b55036224742358455122205bc48f40a1805609345c883888133103c04c80b31232028446d8045049a0e6458c8c4b1b420eac4928911123e114c2b880bd071e0d3a056c3d107ae14dc13a85788143028448a824d07322c644fa40a181662464050891f079209341cc802b1632072449282d90ae202b439c883f0a46135449081cb110902b66dd83d7015a20f2059c0b7124a02cc48f824d073200ac449889508be15c401e836303422a8443d83710cf502de12684851b5502ce1e6824c81433684126402b849a02844918091123200ac48f891319a60dbc46d40a181222464015891f0792244c12684ff096e2ea41d0869d10ce236a015c02b122a028428f8922814300ac48a824d0d6e27d204ec523124100ae04e8913049a0284488802b03c602cc4918cd311b607bc4908a1b1786312448e890f0b2e11ac07883e8816702dc05988da816f028448880911232378c489402b813a028448880b30056236a059c24d014b0e5c67b402b812224644898045005602f45198cbd00ba128c49184e5124102761268397013a347c48e409d877e245c04e8921049a0e5c2918ab712490286240824c813b09341cb8cf70902236c48880bd08d6042404e816312490276126839719ee236c0488919122612e451c8922813307dc49140919a060932044c523124901ee2af8b8280d3005c1f3406383d605ec01882b9029a112c31e86390c76189c322866303c236f412082a5011204cc42380e2809f103c005404981fe21ca023caf9149500d6693844680470f8c1ec800b001e09340118d210809008e12680a707ca07fc66d86390c8a18f4313810708d6101c01680b918d22b6424d83750112002409986ea802f005c1484021801e090a00cc46b017200c41df8314802f005c1f2800f01fa0934218800b01220fc40f6801707ca003c00580190dde00842238211086216f41818cc3095a013c05c840d07d612dc3e6884b00c620dc144845710ad008602780b9002e0f94007840d001600641f584b7086202441f8803701fa093437782b904be11240108349077a139c4fb85d70c860c643598284804312b466188590fb6018c41b882f09b2217200bc049002e18f40bb80fd00f6093200bc13b07e205dc0e480fd049a013c0248cdf008e18e42518645006a005c5e4825d1b29005e01a813b07e2012402384a3009e03f41268cdf0c76290c33186390c8a00b431384df02ee07240a68023004205e40f082a5016e2f14001842304ba005c104844705860aec03483d9080234ca034c40f082a04c4608403580922774023402382760fc402480470946013c07e824d19be18e43228635144e00b4345862702ee00d40e485e9033e082412e844700d2008c0398423011a0a9c0688ccb012d01a602780fd049a012466f86390c8a011c251802d02760fc40bb81c901722f82024c0fd03ea0932023c6d509be05dc07e824d009e337c278863b0cc6011c18c85fb0bf202dc0b0404781fa093426f81770daa13c40c3809d088e0f640278cdf0c76198c313814d008e00840bc81d903c2108c15282bf185a211c09980b702b5011e09d83f109be1b542788187013a0f642cb80350392011c0cf8069016e0122034c13b07e200d40e480fd009e053421886ef063a0c9c58e8069166e0cec14d80a5055602842fa82b1108d0126223804f01fa093466f863b0cc618e43228597005a189c26f8177009202640f08009012e0b243ee81610dba0fca04cc2bf05861f62024c04f01fa093466f86390c8a189c09d83f102ee07240a680490132002412540998546111c02780fd049a337c31d86630c7219142cb802d0276)))) (q (q (ReplayFast.packedGroup 6 0x238c08280fd006222341fa863d0c7618fc5218b5f08b60ef407884b5094632cc47540fd91e223d424280f91b1223aa07cc39519fd038647b80e1073203e2070c8f701de03ec271800d11c6041407e88ef172a23846d088f1028a11941418b9505720384153882d0fea1c6c09e40fd911a0504238859d0c7623c45218bc31a96238207dc8f701f3146c47a40f18c4e19b40bd8dda81df022401240d58a5e147c48640b7801a238a054c51f11cd015647380a90d6e0152054c8e711e20154059806d16323484477409b9a1a0bea044c09b00d2022447380d502f6006447981ef07320eac22985c9149e083c12a88e90cfa19943358673148631540d582a711de2fac470409b8a4e02da04bc09700a6103c009800b013a2e440088975037a026a008c0110015027600c8025004e259c6198639151e1914677892c812f014c00c8013046a06fc012840f0016026c04b896681372e441b18b8e812f333c61940758032144c4ad82bd133d004e2408097084601d40128013081e002c00786b50135025e00b83e700ea009400980fb004e103c005800f03aa0f94323863b163501d6027840d073e01d403885c91c121e4c1f884231112111c2478e0480eb029c00c8242802703bc0098025013a025c1cb8aba80271204009805101de025c241843100ea0f943388447021601fc31e86350c4e289c054840d073e13043468687084502a623a807581de02a403a401381f2004c04b80f115fa23cc28c86b711e903e600980ef012e19c40df81c503d2267c085823681e303bc04b8671088e004c1f2810b03fe005c11b83e6802703bc1fd8097174a17dc08b8481084601d40098446812f025c077c48107b1025e04b8a5d0049027621886ef013a079c20640978902025c07783e5015317dc22386ef086202a4211801301e2029a054c47d00e602a461c84e702ad03c62fb844701b70a9c04681f109fe005c1f386ef08620adc05d83f11a7628dc06d40ef812e145418c409780ea10341f281f5073e005c1f380270dde10c423e80bb0982108c5918529011a18f431c86d50c8a025c1c583bd06020d94223825f07e103b62cc846907d103ae02980bd097d038e5b3865081ab02dc068c51311e902de00c88f2801b003424088f080ab14bc47b4013805a03e2006c437001a004c1bc8399072a23d4475805511de121c08b8d3518722e9453a8cf90792367c47b40558166004c1ca88eb073223d408683bf172d004e0068013080222444478bf106fe23bc0598dc703c613da009c891111e0034039838509c6004c02a88ef1b8e02ca02ac48705fd004e05981e903e2239c47480ed0025003647080b711d202cc085800d11ce0fe401687e300aa18d2066c5b5090e35dc1d583791ad60cec1aa400d8166340c475838f019a23bc068800d11e903460598bbf0d9a23940a088f6819b22446be818111ea32ec47240b7816e014406688e7112223bc00f8360819b02cc47084551269030e2438a8881830ef45cb88ea816f02dc05fc51f11e902de05f80b7016502fe42184e3073208d41c288e503a606ec29788f709163364391845511dd02de1cc84e318e202dc44788ef0b7a363205bc84304c6239405b88f70b6e2a6c63b40b79086239414e863b1486138c55e8597153613d2000c3f5067218840f28635000230c2059c01911b5028666d809f948a116a042c4af18cd020e05a864e80cf28e44b040618032016e28989c28073121c69a8c39022e00e41a58d7d1326268418d82dd101628042d683c10bb6327c2ab89cd08be0f2404f886a807335f4019cac5135900c608a890a80330064036807109c60e1401c8409172a05c401d801900da01c42718385007210242058c71006200cc03a884d154209a45f74039807212f400c4055944e2b2a01cc8a3006201540a6806100722ecc5d784a31736016c472894d12fe25d44bb80b51c31016e0a6814500b6040412f87f300ce328c1834067829a031202dc98711d225444ce81b9016a342c11f8ad0807301540a68061028a228c00c84e3006228fc6dc82130142031402d803911d225444ce80b501d501864518019097604aa02dc94d12fe25d406a897680ab228c00c806d00e2138c1c2803100b628fc6dc84f501420ad4060805480b7018402d405591c6252c4b2896d12c233cc02a825f0e4d018600c806d00e2138c1c283fd07fe31c401d8bef1562227a02dc01900da01c4271838500b616142c98c4904320334033405b91460064036807109c60e1458a80611892086402d806791460064018803300ea00ec55080c3018a238c4a5896512da258467980bb0e220152030c8a3003201b4019807509e629c455d812b0109006601980190106260a00ccb35006600c447a801916ee264c0dc8060803300cc01888f500ce25c405a8183003226846d98cd10aba32dc132826b04e214cc0f582b300d6084c4c981b9061e1f0a033c18300320b8c2474061806600c447a8119024a257426b89be803300cc041898300c226841718545196a25c44df811900322572030c0330106260c12f80611326084c6f440618066020c4c1803111ea06e411a825f03a61da2018c03316c62ed463081e30432086c074834d1326260c4d0803104be05ec247806101660a940dd81850cca19ac339868903b608ec1674061869a00cc03a8b630436019c5da8ae71ab6) (ReplayFast.packedGroup 6 0x35aa019ca3913090046005800d0022009400c8513003626f2008c013001600340008027006625ac008804d134d00460058033001a0044015c513137900460158033002100ae005803300560032019c039072e004c21b800d000211e41fd8aad00660154033807500f201ee28f898880f3009c026407580aa00cc01c800d000201d421b801308f20fec1cb8aad00ce009c02689aa80eb00040068437002600e423c83fb072e2ab4019805500ce009c0c0804d00db25e40de81ed15e618ac5868667029636140e1899680cf25bc4b388dd1472258c0c0803080ab0f3401cc00d007211d2026cd4116a6066a01cc00b07b2004c062801307c6000405e86ef08621bc4703839b07462dcc42a83f108ae06f43a78a4d0e85002e00580338a260032018c97f00262582017c515135d002e005802f0065002e018802f004a103c0068001001600e40268055116e23746a08bd7131e1a744b6863300ce0834258803d16e637bc0c98d0d06e6133a033c001001a00bc0128039009a015446e898f17ae25b46a08697161a25fc446899d04220c841244055802623746a086970d3a2c3432186331866258c0338027021a02ec58481b51aa9013604b89a88073103c681800a806300040178025004e00341f28031130200e44e18013072e25bc61886350c721a5434f8d4113560d8c1ac8ca9078e272c23480bd08b900e61fa843707ca013434189aa806300bc01889c3006734840124031800200bc0128027002625bc6188639151e37d2017cb350032003428980310226256c0098061000200bc4cf803300ea2642019c5130032172465d898080630034000802f001a144c00c896f133e013c2078001007600c44c885c9010206cc4c080611356379c1654031816a12aa017c5130032047c08c895b0a2600644b780b5081e075432380910c5e2c444c8400d80020034012801f137e00a41df80bb005e00c44d0811f023225c427d895c806303a400c89c90b3e06544ae811312e211ac17e89830b92057c4c9402f801a2cd4012401f8002003401280191392103400f89930b92317c4c189a1040629741d3897116ca26b200fc00d004a006429389c8801b0004006803112e202f401789bf004e103407f8aa30c6a18e431d8a27151e198c0cd89ad072a0d8c69589cd08ee05840ae831302662684206836312e22b0c4e2835d0b1e257420084a7055e3532006c001006225c405e840d005e26fc0068993118a23040c08983006626842de84fd003e2f642518d27037a27140f68d0b12b900ce20683b502ce01141b189ac806300bc4df800d132600040188013138a103424383ab072a26b4682869d0c6623140c08bbd130500c600989c500021034006802f137e264c0198d050d3a18cc34b8b0d1392121c584807f036a2684190880b0246226c0b980a3019209c454c8039048900be000802f139200c44b88013138a01542a189ac80ab004c4e28455081a27241b18d77009a27341638982806310340138bd7135a0e541b183bf186218ec5218107081a2ff422689cd19522712017c00100622684088802f081a009c00989c51a060fd422a89ad06720e3c68282ad0d2d00c6006899304221034000802f002620641908d39138a340c0d483f508aa26b413d8b5906720e3c68284db02661a5c6eb841318ba35c2017c027081a25c405e8c3117ae18e404e8a8f1722017c0de8982801b10340008055138a01b44b8800d091600ba006c00d139201b44b88055138a00c44d080791a4226fa03cc9cd081a121c061812308da16f46b98379070225740a780f3013501b602a89c5000210340138bdb135a0e5405e8b110c562c3461989bf163214bc4e6405580021034009839712e202f402a862f0cc62adc07f8ca5139901560098af512e100c6000810b03f608da017c0f91a3626b2006c18f00030034479802f11e200c400080d100d21b3423088e2800303440348089004a07d426f8031005e23c43668001090a371c477400191c601a41cc88f1011200941d2836311d60e3c1e4800101a623bc4708463172a031405c84eb0fda02b40d680e68063148c47b402f81a2148c47b86b700d10036034800d005e0834018400d801a00be01788e4801b0034473851f00d201ec006c05500da23c40068bbf11e9003602a88ef01660034471810700d22dcc5c880c080db2efc07d800d11c623bc235806908fe055407c84b1007a0a7c06280b90fde131c3f8405580aa00bc448818111c90156473806900aa0354034805511ce00bc24285b5111601b45b984b104b22f32036c51f120500be034802f0063015405f88e6805f03bc017806d006223a42db82111842312425181ed11ea308c03c81b50c7a091c3138bd080db0224012806d0a3623da036c069016e027c473802f00da00c447488ef11ee23d41088c490b2e1b142388107157a352c4788bc311c1027e034823500f7015447a406d80d200c4474806d11ea286c02a406d806223a42de888f112201a405484fd0422350c69e8d470706146c03d88f7090a10b2006c00d00d100c603480ef0402038401886cd11c612e4478806d11c20a0c36d406d820a01b4271888f08ce2e5427a88ef0b2e027c446403181c203bc100802f11ea00c400988e308fe041403e86350c7203e434a864511d62e8c4208005027100c647a80e101de080401788f1001a)) (q (ReplayFast.packedGroup 6 0x343c1de8035003a04cc0a1849b0196114c39f86f10e8a0b7c56e401d800e00841ec801700721a3400e4035888e049c15386f511121d62011c0070026023c223803b00e2005c01c839f00420f641f18bfb084622241538041014e12a446a401d8632001c00983e3002e00e400783e5154618ec331863d0cda1b5403480b506ce128c56f8022800f00841ec8069080a001c206804300ca00d403583190b8e013c05d806308be01f400e80de80fb1ebc3a884250aae05b43da404f800e019401083d90dde10c415b83f100d202ec003840d080a01ac18c85c7006a0194021804f004a00841ec81ed00fa0c8409182110b7a0bac2ef82950fa501f61f8840500d60c6422f8069017600d41de8043000e1034027802500420f6422382870216097c4fb8cbb0c92108c31381170a8e1eec40682a502ca353a035c03500420f640328043000e103402780250dde10c42da84891a6a108c03580db07820c7c223406b80420f6403285b50086122469a8063800e103402780a7084602340128263006a0ef403480bb065100d601083d900ca010c003840d080a01fc1f8803508da30e42238cbb084500d601a807f07e201f401083d900ca010c003840d080a122418c85c700c60844223825f1976108c200811708660ee453a881280c7001c206840500420f6402184890632171c01a806901760194040806b00c500d60328007081a013c012802107b214a4085803480d71224091816902d610a422387d3003a01aa031c8030e2a018a040c007081a01fc1f8804f03da009203fcb7300c901f603e80a7000e103402781e9004901f605380650086001c206804f004a00841ec806900fa174c074823680fb029c003840d0a420c62032c00708ea1032031c14f14ea37b2021c069000e1034027802500420f6400b83e300c6111c0218423023a0a3a021c0cf0085018e003840d080a013c012806308460f8c0828069004e13845ea8b5a80c70f8c003840d009e0094082801700d2009c202839300420f64200806307ca1374103807d0c6a02d403280c50de6188403f8d530e822db421f875080ff04cc055849b08721d2a032c3e300d21014003840d0726013c0128027020a018c1f284dd016a081c03e863500fe1bcc31080650266052424d830b08761d4203fc017018901961f18007081a013c012810500c60f941038069004e01f40328405002e02d431d866305720314666843d087e1d2c3a88a9d16da211a032c3e300d2005c5e0406380420f6420083e3000e10340278025020a005c2028069016a0314230873f0e9a109c5b983f109c2018a021c007081a013c1f18069004a009c202871d084501062e4808107e1001e00783e500ca00841ec80070912003c1f28083004a1014377843100d20104115844703ea01fc31a869504ae108c260839d1a0a0faa020c083004a0fc400783e5094a0e340344007810600941f1808700d2003c1f2812d0c722a3c31e862709fe0fb422284df03ea009c4968af3000e010c02081c118aa302c0ee408781060f8c012800f07ca128403440838106021a047c02102a60f62043c06907e206f400783e5092e19b43188ad28107101401083d9086201a410a84470b92029c0df80830846021c68d83ea810701a41fc80f5054e038c56b408180420f6400b8098804301a400b800b001e0f940408025011e0f8c619863d0cda0084011c49707e1008600b800b0126020c18c85cf086e025c0488081004a01a404783e30042103c24e809b0412008c0944093812e020404980248137060c04d82b9081e1e0c3be82f30b020bdc376868504a1026e16a82d305ae1e0c3bd87810ace1a0413040978102009400b800b001e07d41f24091802e02040128069011e0f8c0838bc0811f005c005800f07ca004c20280810113358c012408180421e4c1f1802100d2192c04784228043024401085c9002e002c2238081004a022400980939b8e1012044c089081e04c2048c091088d008601080a68113111c04483e30212005c005800f0102024c59a82210ea9024e0498b51002e002c223808101120f8c084800f07ca167c207802501421bd43b18405073e0632049c44701120f8c08480170016003c1f280a703fa1d5459a821e8113111c044809187e2005c005800f07ca132c03440898026101400b800b001e0f9422381f30042029c5a88dc70049008600b80210015020e00b800b001e0f94041852b014d020e04480830b920fc2041c089166a005c005800f07ca07bc04480910846020c1f18013080a01a408f8093088d024604183e30026101422c83f5002e002c00783e50b3201a4014809112660092048c0831c120f8a041c089010602443258422812301a408180170016003c07683e48113005c005800f01620f92041c47100d2111c18980910112020c0124091802e002c00785e3081e17040a683e5014e0ccc5854089888e0c4c08480170016003c2f1840f0b8205341f2859900d202d4040808905a2097c1f8820b0fa229fc424408988e2005c005800f07ca1a2c36181aa8103003c0f983e480f31ed42f98bdc80eb15442bc406d822a26fa033c00100de0032028c0510002009c00680671156259c0c0806c80cf28e402688a103022582028c23500220034000839506c6014407c8d2b018a0d0c1ae8a4906b21a8c28d80eb06ad01561bc842d0676) (q (ReplayFast.packedGroup 6 0x4c4b580050002006c5dd89a68007001c005839719ee002c009800300020024012810d001e127c4b1400f804a0004014801100260efc21b800f12de2efc5e184b90062252c4b981ed08d20e1a007c10d000202ec01483bf06122c6a004c00b0026000c003801919fa00f2001c0030002001600380a50015000e05a800f001610dc00186470c8618bc359815100bd000e23580b502060efc11e8661145e068c1788029049e075456c805900060024002808b0c6218bc20b828d026e1a8432c865b015e1a3c2b284d9099a0bbc0d2826c801f02d408183bf050a1acc35c8643075d002e0068007001626ec00a806d1a36269c237806d0176001c00780251a36269c1b1897d072a06f41ac8ad3078e18ac3178b0d0d42143c4e0841b12d60cc40244015801a002c0038015004a005c68189a6802f26ec0038cd30002341434e8633161206fc0de898d0b9225f200ac007002a003400589bb002e346c4d34017801a002c05d802d000e0e644dd8363002e25ac23080ff17a601dc01f863906b62a3c34f83c715a613641f74017800e0d8c6ba89c1098a32fa005c00b002e000400e8019004a009c1df80bb021a007c5df80211b8e2a9c4bf8639037a015a010c01d002e00040038019003e2efc01284e30732078c6cc8c4909ee22d4681827e803f0064012810d077e138c0038399003e078c6248dd709ee165c3cd819508ce075c4ac401f821a371c11b898e803b005c00080290176001c00f8363004226a44e1804500ba25fc31b80250b920072010c00102fe26ac04480010042149c4c440218b92293c4bc820f07ba167c4cb401f9456001a00ec527131d005e66980068017001c006800b060a00dc14f801d138a002c00383051352016c0308025002e001c57384a306d22e2c4bf81cd133a018401281a703da263c108884a803b007c00e80070016356c0068ae70abe0f141d9830519f214d401b83690042011c01281af00322e9c4d54021801611541fa8085000d007e00e800700160da44e480191716009419b8982803b0fd4003800b1ab60c141de8513135a0ce41c78017180e2d1200bc0e9021a2ed4012400f803200ac4df400d801a001c007801599a60002007c00f002a011c0398040801f014c0068007017635f400d801500e6254c00789a9018a2cc44b381350e1d005600d8007003e00542428039002a008c00f8007090a121c006800f007a001c5738001008a0e6400b88b7117219ec5e9884d0049005e0038ae700390056003800d00462b9c00d801f000200bc00780c5002a26a445489ab12ce00cc05d846115be0eec3f74015800e00340118ae70036007c000802f006a005c012800f018a00ec0218adf069200540108041004a001c1cc8401172a2744217811d1b3208840978551015a2b32021c0010076001c1cc833d04d208b4020c045065d00ee45c8bdf114100d60038ae7000200bc007800d073200ec426826900662cd45fd80e9084222744508499117100ce1de8007073222ac4d48967045a19344a9402f800e35f400640238046001c00d800f090a154c0178d5b090e114c00f8035006600e201ec9730a4625ba01cc9af0a4626aa01ac9c30a46271a019c001008a0e3c1e48d050d361a743508633006603ac58484d9069d00ce29182670a1d00be003800d001e00bc242848707320f041e18cf90676109420c8341070a13ac2748d9d006619ec45c88a1079202e43f34033800e00341cc800f04de09e4463826907520cd403c402f890e0e640628d5b04ee19ec13e826f018d008e0068dab000d007e00d8007001a003c00f823880430cfc003401f89c60e6424280dc8037340c003401798d6001a006c007001e00341828001002e031405d848d000d003600b800f003e00344b6801d12cd003600f8001001a005c00d8025004e0134003801b004a144c28f89ab00a2262200fc007002e007c4b38369001a356c00789a908c2006c01280ff0042109c1d64021903e001c242851b135d007e00780071ab633e41b48ae7001a005c661801f174e25b200fc00d0036009425b80071ab60f0c1b480ff032202e423987e9084e20dc43c83df10fd003600b800f000e00344b889c5060a356c1b489ad19f20e3c1e48461088625745ff802501fe21d4213881c802f001c00b801f001a02544d6401f800e2b1400b801f00f5005e0178021003e003c207814d009612dc1a58007090e005c46e80011ab62b9c67c8cc3032221e41f083df0fd2337443f4017802e008a017c021000e0da4011c06f000100860038d290019007e00f8d29000d007e0108007158a121c007801f00ce26ac011802f065600ca011c007001e00d41958b1906f2008a01ac007158a00ba019cb710c360a04138830b0cb9008e0038487004616c403a883701ad008e00384871a6a10b466e813f1a7d00860038ac5090e003c1d580cd19f60dec1b480550d96000400f8a7501ca23244d781810065007668d8000802f014c00381751325003e6d08007802e001c01c800f07ca0e7c01083d907f6137c00983e30dde10c403480b50046009407f812d03ea18f431d86d50cc600d4039822d003a04cc0ad849b061a114c56e82c1085e00f408e80d90442157407b8446806b01a401083d9002e001c009802307c600e400783e5004a04b431c8645073e0fec0fa80ff016a00a437784310846) (ReplayFast.packedGroup 1 0x1a000c00580050022001c0008025003226f429186b71381000600680030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20362 : (runProg 6 (evenMask 217) (s20362,get4 s20362 0) p20362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h21 h36 h38 h44 h52 h56 h71 h72 h74 h85 h98 h102 h108 h116
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5097,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1112,Z7554,Z1112,Z1112⟩,(R u101 Z2311 101),(R u56 Z3282 56)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5820,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u91 Z1388 91),Z2470,Z3566⟩,⟨⟨(R u10 Z683 10),Z6798,(R u10 Z683 10),(R u10 Z683 10)⟩,(R u91 Z1590 91),(R u56 Z2815 56),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),(R (R Z7092 u7 7) u71 71),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z1902 101),(R u57 Z3118 57),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5152 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1146 u85 85),Z2362,Z3319⟩,⟨⟨(R u91 Z541 91),(R (R Z6112 u7 7) u71 71),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1429 91),(R Z2537 u97 97),Z3663⟩,⟨⟨Z712,(R (R Z6898 u7 7) u71 71),Z712,Z712⟩,Z1646,(R u56 Z2868 56),(R Z4274 u36 36)⟩,⟨⟨Z934,(R (R Z7126 u7 7) u71 71),Z934,Z934⟩,Z2011,Z3180,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5400,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1219 56),Z2399,Z3412⟩,⟨⟨Z608,(R (R Z6162 u7 7) u71 71),Z608,Z608⟩,Z1505,(R Z2644 u116 116),Z3746⟩,⟨⟨Z760,Z7003,Z760,Z760⟩,(R u98 Z1758 98),(R u121 Z2941 121),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u52 Z1009 52),(R (R Z7162 u7 7) u71 71),(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R u98 Z2148 98),Z3208,Z4939⟩⟩,⟨⟨⟨Z177,Z5660,Z177,Z177⟩,Z1329,(R u44 Z2442 44),Z3471⟩,⟨⟨Z666,(R (R Z6732 u7 7) u71 71),Z666,Z666⟩,Z1547,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨⟨(R Z803 u8 8),(R (R Z7068 u7 7) u71 71),(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z1817 u97 97),(R u121 Z2981 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7369,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u44 Z2230 44),Z3263,Z4999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5116,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1132,Z7675,Z1132,Z1132⟩,(R u101 Z2320 101),Z3293⟩,⟨⟨Z406,Z5851,Z406,Z406⟩,(R u91 Z1392 91),Z2477,Z3602⟩,⟨⟨Z687,Z6871,Z687,Z687⟩,(R u91 Z1597 91),(R Z2854 u120 120),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z908,(R (R Z7109 u7 7) u71 71),Z908,Z908⟩,(R u37 Z1959 37),(R u121 Z3138 121),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5184,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1181,Z2371,Z3351⟩,⟨⟨(R u91 Z554 91),(R (R Z6134 u7 7) u71 71),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u21 Z1461 21),Z2574,Z3689⟩,⟨⟨(R Z719 u74 74),Z6921,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1651,(R u56 Z2873 56),(R Z4430 u36 36)⟩,⟨⟨(R u91 Z967 91),(R (R Z7140 u7 7) u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R (R Z2060 u72 72) u102 102) u120 120),Z3192,(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5462,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1251 u72 72) u120 120),Z2429,Z3418⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z6168 u7 7) u71 71),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1513,(R u52 Z2649 52),Z3753⟩,⟨⟨(R Z775 u71 71),Z7026,(R Z775 u71 71),(R Z775 u71 71)⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u121 Z2945 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z1027,(R (R Z7170 u7 7) u71 71),Z1027,Z1027⟩,(R u44 Z2175 44),Z3234,Z4957⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5716 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,(R Z1357 u74 74),(R u44 Z2447 44),Z3491⟩,⟨⟨Z671,(R (R Z6737 u7 7) u71 71),Z671,Z671⟩,Z1551,(R u101 Z2738 101),Z3879⟩,⟨⟨Z816,(R (R Z7074 u7 7) u71 71),Z816,Z816⟩,(R u98 Z1857 98),(R u121 (R u91 Z3029 91) 121),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R u21 Z1098 21),Z7406,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u44 Z2239 44),Z3268,(R Z5016 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5125,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,Z7775,Z1136,Z1136⟩,(R Z2351 u38 38),Z3306⟩,⟨⟨(R u65 Z447 65),(R (R Z5960 u7 7) u71 71),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1421 91),(R Z2486 u108 108),Z3619⟩,⟨⟨Z691,(R (R Z6886 u7 7) u71 71),Z691,Z691⟩,Z1621,Z2858,Z4075⟩,⟨⟨Z921,(R (R Z7115 u7 7) u71 71),Z921,Z921⟩,(R u37 Z1970 37),(R u121 Z3149 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z5376 u36 36),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R (R Z1198 u71 71) u85 85),(R Z2379 u102 102),Z3357⟩,⟨⟨Z565,(R (R Z6139 u7 7) u71 71),Z565,Z565⟩,(R Z1494 u85 85),(R u98 Z2586 98),Z3696⟩,⟨⟨(R Z723 u74 74),Z6938,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1655,(R u56 (R u52 Z2878 52) 56),Z4542⟩,⟨⟨(R u91 Z980 91),(R (R Z7146 u7 7) u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2096 121),Z3196,(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z5478,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u57 (R u27 Z1267 27) 57),Z2433,Z3445⟩,⟨⟨(R Z639 u5 5),Z6354,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1526,(R u52 Z2656 52),Z3763⟩,⟨⟨Z780,(R (R Z7057 u7 7) u71 71),Z780,Z780⟩,(R Z1788 u36 36),(R u121 Z2973 121),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R Z1037 u116 116),Z7299,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z2217 u108 108),Z3246,Z4964⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5750,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1379 91),Z2451,Z3505⟩,⟨⟨Z675,(R (R Z6743 u7 7) u71 71),Z675,Z675⟩,(R u27 Z1559 27),(R Z2778 u38 38),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R (R Z7080 u7 7) u71 71),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z1882 37),(R u52 (R u44 Z3069 44) 52),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u21 Z1103 21),Z7467,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u44 (R Z2249 u36 36) 44),(R u56 Z3273 56),Z5037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5141,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z7811,Z1140,Z1140⟩,Z2356,(R Z3314 u120 120)⟩,⟨⟨(R u10 Z481 10),Z6070,(R u10 Z481 10),(R u10 Z481 10)⟩,(R u91 Z1425 91),(R u121 Z2523 121),Z3645⟩,⟨⟨Z705,(R (R Z6892 u7 7) u71 71),Z705,Z705⟩,Z1629,(R u56 Z2863 56),(R Z4150 u36 36)⟩,⟨⟨Z930,(R (R Z7120 u7 7) u71 71),Z930,Z930⟩,(R u101 Z1987 101),Z3172,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5383,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 Z1208 56),Z2383,Z3375⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z6152 u7 7) u71 71),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1500,Z2632,Z3732⟩,⟨⟨Z751,Z6951,Z751,Z751⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2934 121),Z4638⟩,⟨⟨Z1001,(R (R Z7151 u7 7) u71 71),Z1001,Z1001⟩,(R u121 Z2109 121),Z3200,Z4906⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5612 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u121 (R u91 Z1295 91) 121),Z2438,Z3463⟩,⟨⟨Z647,Z6626,Z647,Z647⟩,Z1539,(R u56 (R u52 Z2665 52) 56),Z3823⟩,⟨⟨Z787,(R (R Z7063 u7 7) u71 71),Z787,Z787⟩,(R Z1812 u97 97),(R u121 Z2977 121),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z1041 u116 116),Z7335,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u44 Z2224 44),Z3258,Z4980⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5769 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u91 Z1383 91),Z2463,Z3524⟩,⟨⟨Z679,Z6773,Z679,Z679⟩,(R u91 Z1580 91),(R (R Z2803 u102 102) u120 120),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z830,(R (R Z7086 u7 7) u71 71),Z830,Z830⟩,(R u101 Z1895 101),(R (R Z3102 u108 108) u116 116),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1107,Z7513,Z1107,Z1107⟩,(R u37 Z2291 37),(R u56 Z3278 56),Z5076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5101,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,Z7559,Z1113,Z1113⟩,(R u101 Z2313 101),Z3283⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5822,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u91 Z1389 91),Z2471,Z3575⟩,⟨⟨(R u10 Z684 10),Z6804,(R u10 Z684 10),(R u10 Z684 10)⟩,(R u91 Z1591 91),Z2843,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z7093 u7 7) u71 71),Z883,Z883⟩,(R u101 Z1903 101),(R u121 Z3132 121),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5169,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,Z1148,Z2365,Z3321⟩,⟨⟨(R u91 Z544 91),(R (R Z6114 u7 7) u71 71),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1430 91),Z2541,Z3665⟩,⟨⟨Z713,(R (R Z6899 u7 7) u71 71),Z713,Z713⟩,Z1647,(R u56 (R u52 Z2870 52) 56),Z4286⟩,⟨⟨Z935,(R (R Z7127 u7 7) u71 71),Z935,Z935⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3181,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5403,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1238,Z2404,Z3413⟩,⟨⟨(R Z612 u74 74),(R (R Z6163 u7 7) u71 71),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1507,(R Z2645 u116 116),Z3747⟩,⟨⟨(R Z771 u71 71),Z7004,(R Z771 u71 71),(R Z771 u71 71)⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u121 Z2942 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z7164 u7 7) u71 71),Z1016,Z1016⟩,(R u98 Z2160 98),Z3209,Z4941⟩⟩,⟨⟨⟨Z187,(R Z5709 u36 36),Z187,Z187⟩,Z1344,Z2444,Z3472⟩,⟨⟨Z668,(R (R Z6733 u7 7) u71 71),Z668,Z668⟩,Z1548,(R u101 Z2729 101),Z3873⟩,⟨⟨Z804,(R (R Z7070 u7 7) u71 71),Z804,Z804⟩,(R u98 Z1845 98),(R u121 Z2982 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1095,Z7376,Z1095,Z1095⟩,(R u44 Z2233 44),Z3264,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5119,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1133,Z7676,Z1133,Z1133⟩,(R u101 Z2322 101),Z3294⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5854,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u91 Z1393 91),Z2481,Z3603⟩,⟨⟨(R u10 Z688 10),Z6872,(R u10 Z688 10),(R u10 Z688 10)⟩,(R u91 Z1598 91),(R Z2855 u120 120),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z909,(R (R Z7110 u7 7) u71 71),Z909,Z909⟩,(R u37 Z1960 37),(R u121 Z3142 121),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5191,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1183,Z2374,Z3352⟩,⟨⟨(R u91 Z557 91),(R (R Z6136 u7 7) u71 71),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1470,(R u98 Z2577 98),Z3690⟩,⟨⟨(R Z720 u74 74),Z6924,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1652,(R u56 Z2874 56),Z4458⟩,⟨⟨(R u91 Z970 91),(R (R Z7142 u7 7) u71 71),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R (R Z2061 u72 72) u102 102) u120 120),Z3193,(R (R Z4880 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5468 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1252 u72 72) u120 120),Z2430,Z3420⟩,⟨⟨(R Z616 u108 108),Z6262,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1515,(R u52 Z2651 52),Z3754⟩,⟨⟨(R Z776 u71 71),(R (R Z7053 u7 7) u71 71),(R Z776 u71 71),(R Z776 u71 71)⟩,Z1765,(R u57 Z2947 57),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z7171 u7 7) u71 71),Z1029,Z1029⟩,Z2207,Z3239,Z4959⟩⟩,⟨⟨⟨Z191,Z5725,Z191,Z191⟩,(R Z1358 u74 74),(R u44 Z2448 44),Z3493⟩,⟨⟨(R u10 Z672 10),(R (R Z6739 u7 7) u71 71),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1552,(R u101 Z2740 101),Z3881⟩,⟨⟨Z819,(R (R Z7076 u7 7) u71 71),Z819,Z819⟩,(R (R Z1869 u108 108) u116 116),(R u121 (R u91 Z3038 91) 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u21 Z1100 21),Z7426,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u44 Z2242 44),(R u56 Z3269 56),(R Z5020 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5126,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,Z7782,Z1137,Z1137⟩,(R Z2353 u38 38),Z3309⟩,⟨⟨(R u65 Z450 65),(R (R Z6030 u7 7) u71 71),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1422 91),(R Z2487 u108 108),Z3620⟩,⟨⟨Z699,(R (R Z6887 u7 7) u71 71),Z699,Z699⟩,Z1622,(R u56 (R u52 Z2860 52) 56),(R Z4083 u36 36)⟩,⟨⟨Z922,(R (R Z7116 u7 7) u71 71),Z922,Z922⟩,(R u37 Z1972 37),(R u121 Z3150 121),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5377 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1200 u71 71) u85 85),(R Z2380 u102 102),Z3359⟩,⟨⟨(R u10 Z566 10),(R (R Z6140 u7 7) u71 71),(R u10 Z566 10),(R u10 Z566 10)⟩,(R Z1495 u85 85),(R u98 Z2587 98),Z3726⟩,⟨⟨Z724,Z6940,Z724,Z724⟩,Z1656,(R u121 Z2931 121),Z4546⟩,⟨⟨(R u91 Z982 91),(R (R Z7147 u7 7) u71 71),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2100 121),Z3197,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5489,Z141,Z141⟩,(R u57 (R u27 Z1270 27) 57),Z2435,Z3446⟩,⟨⟨(R Z640 u5 5),Z6464,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1532,(R u56 (R u52 Z2658 52) 56),Z3813⟩,⟨⟨Z781,(R (R Z7059 u7 7) u71 71),Z781,Z781⟩,(R Z1789 u36 36),(R u121 Z2974 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R Z1038 u116 116),Z7301,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z2219 u108 108),Z3247,Z4965⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5751,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1380 91),(R u44 Z2452 44),Z3517⟩,⟨⟨(R u10 Z676 10),(R (R Z6745 u7 7) u71 71),(R u10 Z676 10),(R u10 Z676 10)⟩,(R u27 Z1560 27),Z2797,(R (R Z3975 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7081 u7 7) u71 71),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z1883 37),(R (R Z3099 u108 108) u116 116),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u21 Z1104 21),Z7474,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2276,(R u56 Z3275 56),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,Z7836,Z1141,Z1141⟩,Z2358,(R Z3315 u120 120)⟩,⟨⟨(R u10 Z482 10),(R (R Z6106 u7 7) u71 71),(R u10 Z482 10),(R u10 Z482 10)⟩,(R u91 Z1426 91),(R u121 Z2525 121),Z3647⟩,⟨⟨Z706,(R (R Z6893 u7 7) u71 71),Z706,Z706⟩,Z1640,(R u56 (R u52 Z2864 52) 56),Z4206⟩,⟨⟨Z931,(R (R Z7122 u7 7) u71 71),Z931,Z931⟩,(R u101 Z1995 101),Z3173,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5387,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u56 Z1210 56),Z2385,Z3376⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z6158 u7 7) u71 71),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1501,Z2639,Z3742⟩,⟨⟨Z753,Z6983,Z753,Z753⟩,(R u98 Z1752 98),(R u121 Z2936 121),Z4662⟩,⟨⟨(R u52 Z1002 52),(R (R Z7158 u7 7) u71 71),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R Z2112 u97 97),Z3201,Z4908⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5625,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u121 (R u91 Z1296 91) 121),Z2439,Z3465⟩,⟨⟨Z654,(R (R Z6713 u7 7) u71 71),Z654,Z654⟩,Z1540,Z2700,Z3854⟩,⟨⟨(R Z798 u8 8),(R (R Z7065 u7 7) u71 71),(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z1813 u97 97),(R u121 Z2978 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z7337,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u44 Z2226 44),Z3259,Z4986⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5771 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u91 Z1384 91),Z2464,Z3525⟩,⟨⟨Z680,Z6790,Z680,Z680⟩,(R u91 Z1584 91),(R Z2804 u102 102),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7087 u7 7) u71 71),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1896 101),(R (R Z3103 u108 108) u116 116),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z1109,Z7531,Z1109,Z1109⟩,(R u101 Z2304 101),(R u56 Z3279 56),Z5082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5102,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,Z7658,Z1114,Z1114⟩,(R u101 Z2316 101),(R u56 Z3284 56)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5825,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u91 Z1390 91),Z2475,Z3591⟩,⟨⟨Z685,Z6821,Z685,Z685⟩,(R u91 Z1592 91),Z2849,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z904,(R (R Z7094 u7 7) u71 71),Z904,Z904⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R u121 Z3136 121),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z5178,Z35,Z35⟩,(R u21 Z1152 21),Z2367,Z3325⟩,⟨⟨(R u91 Z546 91),(R (R Z6122 u7 7) u71 71),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1447,(R u52 Z2554 52),Z3666⟩,⟨⟨Z717,(R (R Z6900 u7 7) u71 71),Z717,Z717⟩,Z1648,(R u56 (R u52 Z2871 52) 56),Z4314⟩,⟨⟨Z959,(R (R Z7137 u7 7) u71 71),Z959,Z959⟩,(R (R Z2058 u102 102) u120 120),Z3186,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5405,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1248 u72 72),Z2418,Z3415⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z6164 u7 7) u71 71),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1509,Z2646,Z3749⟩,⟨⟨(R Z772 u71 71),Z7008,(R Z772 u71 71),(R Z772 u71 71)⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R u121 Z2943 121),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z7165 u7 7) u71 71),Z1021,Z1021⟩,(R (R Z2166 u74 74) u108 108),Z3210,Z4954⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5710 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,(R Z1354 u74 74),Z2445,Z3488⟩,⟨⟨Z669,(R (R Z6734 u7 7) u71 71),Z669,Z669⟩,Z1549,(R u101 Z2732 101),Z3875⟩,⟨⟨Z810,(R (R Z7071 u7 7) u71 71),Z810,Z810⟩,(R u98 Z1848 98),(R u57 (R u27 Z3003 27) 57),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u21 Z1096 21),Z7385,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u44 Z2235 44),(R u56 Z3266 56),Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5120,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1134,Z7770,Z1134,Z1134⟩,Z2325,Z3302⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5872,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u27 Z1395 27),(R Z2482 u108 108),Z3613⟩,⟨⟨(R u10 Z689 10),Z6883,(R u10 Z689 10),(R u10 Z689 10)⟩,Z1606,(R Z2856 u120 120),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z910,(R (R Z7112 u7 7) u71 71),Z910,Z910⟩,(R u37 Z1961 37),(R u121 Z3143 121),(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5251,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R (R Z1195 u71 71) u85 85),(R Z2376 u102 102),Z3353⟩,⟨⟨(R u91 Z558 91),(R (R Z6137 u7 7) u71 71),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1476,(R u98 Z2584 98),Z3691⟩,⟨⟨Z721,Z6926,Z721,Z721⟩,Z1653,(R u56 (R u52 Z2876 52) 56),Z4502⟩,⟨⟨(R u91 Z971 91),(R (R Z7143 u7 7) u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R (R Z2063 u72 72) u102 102) u120 120),Z3194,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5474,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1253 u72 72) u120 120),Z2431,Z3441⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6264,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1518,(R u56 (R u52 Z2652 52) 56),Z3756⟩,⟨⟨Z777,(R (R Z7054 u7 7) u71 71),Z777,Z777⟩,(R Z1786 u36 36),(R u57 Z2952 57),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R Z7172 u7 7) u71 71),Z1032,Z1032⟩,Z2209,Z3240,Z4961⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5735,(R Z192 u72 72),(R Z192 u72 72)⟩,(R u27 Z1377 27),Z2449,Z3495⟩,⟨⟨Z673,(R (R Z6740 u7 7) u71 71),Z673,Z673⟩,(R u27 Z1554 27),(R Z2748 u85 85),Z3882⟩,⟨⟨Z822,(R (R Z7077 u7 7) u71 71),Z822,Z822⟩,(R u37 Z1879 37),(R u121 (R u91 Z3040 91) 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u21 Z1101 21),Z7438,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u44 (R Z2245 u36 36) 44),Z3271,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5127,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,Z7803,Z1138,Z1138⟩,(R Z2354 u38 38),(R Z3311 u120 120)⟩,⟨⟨(R Z455 u74 74),(R (R Z6032 u7 7) u71 71),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u91 Z1423 91),(R u121 Z2516 121),Z3642⟩,⟨⟨Z700,(R (R Z6889 u7 7) u71 71),Z700,Z700⟩,Z1626,(R u56 Z2861 56),Z4130⟩,⟨⟨Z924,(R (R Z7117 u7 7) u71 71),Z924,Z924⟩,(R u101 Z1985 101),Z3155,(R (R Z4851 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5379 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1201,(R Z2381 u102 102),Z3372⟩,⟨⟨(R u10 Z576 10),(R (R Z6146 u7 7) u71 71),(R u10 Z576 10),(R u10 Z576 10)⟩,(R Z1498 u85 85),(R Z2589 u116 116),Z3727⟩,⟨⟨Z728,Z6947,Z728,Z728⟩,Z1657,(R u121 Z2932 121),(R Z4562 u36 36)⟩,⟨⟨Z989,(R (R Z7149 u7 7) u71 71),Z989,Z989⟩,(R u121 Z2102 121),Z3198,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,Z5491,Z149,Z149⟩,(R u121 (R u91 Z1284 91) 121),(R u44 Z2436 44),Z3447⟩,⟨⟨(R Z642 u5 5),Z6472,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1534,(R u56 (R u52 Z2660 52) 56),Z3816⟩,⟨⟨Z783,(R (R Z7060 u7 7) u71 71),Z783,Z783⟩,Z1801,(R u121 Z2975 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R Z1039 u116 116),Z7314,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z2220 u108 108),Z3251,(R Z4969 u36 36)⟩⟩,⟨⟨⟨Z247,(R Z5761 u36 36),Z247,Z247⟩,(R u91 Z1381 91),(R u44 Z2453 44),Z3519⟩,⟨⟨(R u10 Z677 10),(R (R Z6746 u7 7) u71 71),(R u10 Z677 10),(R u10 Z677 10)⟩,(R u27 Z1564 27),(R (R Z2800 u102 102) u120 120),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z7083 u7 7) u71 71),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z1885 37),(R Z3100 u116 116),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u21 Z1105 21),Z7504,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u37 Z2278 37),Z3276,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5149 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u85 85),Z7852,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2359,(R Z3316 u120 120)⟩,⟨⟨(R u10 Z484 10),(R (R Z6108 u7 7) u71 71),(R u10 Z484 10),(R u10 Z484 10)⟩,(R u91 Z1427 91),(R u121 Z2529 121),Z3651⟩,⟨⟨Z707,(R (R Z6895 u7 7) u71 71),Z707,Z707⟩,Z1641,(R u56 (R u52 Z2865 52) 56),Z4254⟩,⟨⟨Z932,(R (R Z7123 u7 7) u71 71),Z932,Z932⟩,(R u101 Z1996 101),Z3174,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5390,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u56 Z1214 56),Z2395,Z3378⟩,⟨⟨(R u44 Z583 44),(R (R Z6160 u7 7) u71 71),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1502,(R Z2641 u116 116),Z3743⟩,⟨⟨Z754,Z6986,Z754,Z754⟩,(R u98 Z1753 98),(R u121 Z2939 121),Z4722⟩,⟨⟨(R u52 Z1005 52),(R (R Z7160 u7 7) u71 71),(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2117,Z3204,Z4910⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5644,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1307,(R u44 Z2440 44),Z3469⟩,⟨⟨Z657,Z6719,Z657,Z657⟩,Z1541,(R u37 Z2703 37),Z3861⟩,⟨⟨(R Z799 u8 8),(R (R Z7066 u7 7) u71 71),(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z1814 u97 97),(R u121 Z2979 121),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7347,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u44 Z2227 44),Z3260,Z4991⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5776 u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u91 Z1385 91),Z2465,Z3536⟩,⟨⟨Z681,Z6792,Z681,Z681⟩,(R u91 Z1585 91),(R (R Z2805 u102 102) u120 120),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7089 u7 7) u71 71),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z1897 101),(R u57 Z3106 57),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z1110,Z7533,Z1110,Z1110⟩,(R u101 Z2307 101),Z3280,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5115,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1115,Z7673,Z1115,Z1115⟩,(R u101 Z2317 101),Z3291⟩,⟨⟨(R Z298 u102 102),Z5844,(R Z298 u102 102),(R Z298 u102 102)⟩,(R u91 Z1391 91),Z2476,Z3599⟩,⟨⟨Z686,Z6823,Z686,Z686⟩,(R u91 Z1596 91),(R Z2853 u120 120),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z906,(R (R Z7107 u7 7) u71 71),Z906,Z906⟩,Z1958,(R u121 Z3137 121),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5180,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1173 u7 7),Z2368,Z3326⟩,⟨⟨(R u91 Z548 91),(R (R Z6126 u7 7) u71 71),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u21 Z1455 21),(R u98 Z2573 98),Z3670⟩,⟨⟨(R Z718 u74 74),Z6917,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1650,(R u56 (R u52 Z2872 52) 56),Z4423⟩,⟨⟨(R u91 Z964 91),(R (R Z7139 u7 7) u71 71),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z2059 u72 72) u102 102),Z3187,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5409,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1249 u120 120),Z2424,Z3417⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z6166 u7 7) u71 71),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1511,(R u56 (R u52 Z2648 52) 56),Z3752⟩,⟨⟨(R Z774 u71 71),Z7010,(R Z774 u71 71),(R Z774 u71 71)⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u121 Z2944 121),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z1026,(R (R Z7166 u7 7) u71 71),Z1026,Z1026⟩,Z2170,Z3219,Z4955⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5714 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,(R Z1356 u74 74),(R u44 Z2446 44),Z3489⟩,⟨⟨Z670,(R (R Z6736 u7 7) u71 71),Z670,Z670⟩,Z1550,(R u101 Z2734 101),Z3876⟩,⟨⟨Z815,(R (R Z7073 u7 7) u71 71),Z815,Z815⟩,Z1851,(R u57 (R u27 Z3012 27) 57),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u21 Z1097 21),Z7403,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u44 Z2236 44),Z3267,(R Z5013 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5124,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1135,Z7771,Z1135,Z1135⟩,Z2329,Z3303⟩,⟨⟨(R u65 Z443 65),(R (R Z5958 u7 7) u71 71),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1401 27),(R Z2483 u108 108),Z3618⟩,⟨⟨(R u10 Z690 10),(R (R Z6885 u7 7) u71 71),(R u10 Z690 10),(R u10 Z690 10)⟩,Z1620,(R Z2857 u120 120),Z4054⟩,⟨⟨Z920,(R (R Z7113 u7 7) u71 71),Z920,Z920⟩,(R u37 Z1969 37),(R u121 Z3144 121),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5347,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1197 u71 71) u85 85),(R Z2377 u102 102),Z3355⟩,⟨⟨Z560,(R (R Z6138 u7 7) u71 71),Z560,Z560⟩,Z1483,Z2585,Z3692⟩,⟨⟨(R Z722 u74 74),Z6935,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1654,(R u56 (R u52 Z2877 52) 56),Z4526⟩,⟨⟨(R u91 Z977 91),(R (R Z7144 u7 7) u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2093 121),Z3195,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5476,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 (R u27 Z1258 27) 57),Z2432,Z3443⟩,⟨⟨Z618,Z6318,Z618,Z618⟩,Z1521,(R u56 (R u52 Z2654 52) 56),Z3757⟩,⟨⟨Z778,(R (R Z7056 u7 7) u71 71),Z778,Z778⟩,(R Z1787 u36 36),(R u57 Z2953 57),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z1036,Z7296,Z1036,Z1036⟩,Z2214,Z3245,Z4963⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5737,(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 Z1378 91),Z2450,Z3496⟩,⟨⟨Z674,(R (R Z6742 u7 7) u71 71),Z674,Z674⟩,(R u27 Z1558 27),Z2753,Z3883⟩,⟨⟨(R Z824 u72 72),(R (R Z7079 u7 7) u71 71),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 Z1880 37),(R u121 (R u91 Z3041 91) 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u21 Z1102 21),Z7453,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u44 (R Z2248 u36 36) 44),(R u56 Z3272 56),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5136,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,Z7807,Z1139,Z1139⟩,(R Z2355 u38 38),(R Z3312 u120 120)⟩,⟨⟨(R u10 Z480 10),Z6044,(R u10 Z480 10),(R u10 Z480 10)⟩,(R u91 Z1424 91),(R u121 Z2519 121),Z3644⟩,⟨⟨Z701,(R (R Z6890 u7 7) u71 71),Z701,Z701⟩,Z1628,(R u56 Z2862 56),Z4138⟩,⟨⟨Z927,(R (R Z7119 u7 7) u71 71),Z927,Z927⟩,(R u101 Z1986 101),Z3158,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5382,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u56 Z1205 56),Z2382,Z3373⟩,⟨⟨(R u10 Z577 10),(R (R Z6150 u7 7) u71 71),(R u10 Z577 10),(R u10 Z577 10)⟩,(R Z1499 u85 85),(R u52 Z2600 52),Z3729⟩,⟨⟨(R Z750 u7 7),Z6950,(R Z750 u7 7),(R Z750 u7 7)⟩,Z1658,(R u121 Z2933 121),(R Z4578 u36 36)⟩,⟨⟨(R u52 Z993 52),(R (R Z7150 u7 7) u71 71),(R u52 Z993 52),(R u52 Z993 52)⟩,(R u121 Z2106 121),Z3199,Z4904⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5500,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u121 (R u91 Z1293 91) 121),Z2437,Z3449⟩,⟨⟨(R Z643 u5 5),Z6570,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1536,(R u52 Z2662 52),Z3817⟩,⟨⟨Z784,(R (R Z7062 u7 7) u71 71),Z784,Z784⟩,Z1811,(R u121 Z2976 121),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),Z7317,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2221 u108 108),Z3257,Z4979⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5763 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u91 Z1382 91),(R u44 Z2454 44),Z3521⟩,⟨⟨(R u10 Z678 10),(R (R Z6747 u7 7) u71 71),(R u10 Z678 10),(R u10 Z678 10)⟩,(R u27 Z1566 27),(R (R Z2802 u102 102) u120 120),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z7084 u7 7) u71 71),(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z3101 u108 108),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1106,Z7510,Z1106,Z1106⟩,(R u37 Z2285 37),Z3277,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5150 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1145 u85 85),Z2361,Z3317⟩,⟨⟨(R u10 Z485 10),(R (R Z6110 u7 7) u71 71),(R u10 Z485 10),(R u10 Z485 10)⟩,(R u91 Z1428 91),(R u121 Z2532 121),Z3661⟩,⟨⟨Z711,(R (R Z6896 u7 7) u71 71),Z711,Z711⟩,Z1642,(R u56 (R u52 Z2866 52) 56),Z4258⟩,⟨⟨Z933,(R (R Z7125 u7 7) u71 71),Z933,Z933⟩,(R u101 Z1998 101),Z3178,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z88,Z5394,Z88,Z88⟩,(R u56 Z1216 56),Z2398,Z3380⟩,⟨⟨Z596,(R (R Z6161 u7 7) u71 71),Z596,Z596⟩,Z1504,(R Z2642 u116 116),Z3745⟩,⟨⟨Z757,Z7001,Z757,Z757⟩,(R u98 Z1754 98),(R u121 Z2940 121),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u52 Z1008 52),(R (R Z7161 u7 7) u71 71),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u44 (R u10 Z2130 10) 44),Z3207,Z4914⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5655,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u10 Z1324 10),(R u44 Z2441 44),Z3470⟩,⟨⟨Z665,Z6723,Z665,Z665⟩,Z1546,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨⟨(R Z801 u8 8),(R (R Z7067 u7 7) u71 71),(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z1815 u97 97),(R u121 Z2980 121),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z7362,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u44 Z2229 44),Z3262,Z4995⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5780 u36 36),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u91 Z1387 91),Z2469,Z3539⟩,⟨⟨(R u10 Z682 10),Z6795,(R u10 Z682 10),(R u10 Z682 10)⟩,(R u91 Z1586 91),Z2806,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z7090 u7 7) u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1901 101),(R u57 Z3112 57),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1111,Z7541,Z1111,Z1111⟩,(R u101 Z2310 101),(R u56 Z3281 56),Z5085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20362 ok20362)
