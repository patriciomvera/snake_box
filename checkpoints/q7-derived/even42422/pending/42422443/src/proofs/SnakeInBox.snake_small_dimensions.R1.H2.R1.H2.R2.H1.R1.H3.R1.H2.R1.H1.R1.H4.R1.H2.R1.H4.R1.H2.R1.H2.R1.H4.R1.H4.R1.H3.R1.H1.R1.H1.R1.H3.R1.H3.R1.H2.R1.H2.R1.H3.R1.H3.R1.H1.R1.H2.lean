import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s25055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117002668952191000) (lf 57349) (lf 57349)) (node (lf 128655344107682) (lf 120959567364147) (lf 128655344107682) (lf 128655344107682)) (node (lf 14430150867) (lf 1153051260267528300) (lf 14430150867) (lf 14430150867)) (lf 70926889492541)) (node (node (lf 114909770817677) (lf 1117024660258488360) (lf 114909770817677) (lf 114909770817677)) (node (lf 417811) (lf 8191345237617185357836) (lf 417811) (lf 417811)) (lf 1135030266232471708) (lf 9482761497348356702400)) (node (node (lf 51129505521677) (lf 131956697792612) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 6936768489915630878746) (lf 33539064438813) (lf 33539064438813)) (lf 59930162520101) (lf 3244369)) (node (node (lf 123705863938193) (lf 129754385448974) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545760) (lf 8191147092427720228900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1153054011597390000) (lf 783712106733486108))) (node (node (node (lf 2483134469) (lf 1080958479038251036) (lf 2483134469) (lf 2483134469)) (node (lf 15906250925) (lf 1153051258992459884) (lf 15906250925) (lf 15906250925)) (lf 1108007568553951382) (lf 139104664527069)) (node (node (lf 5704687641) (lf 1080989266438029356) (lf 5704687641) (lf 5704687641)) (node (lf 1515699) (lf 936836688792256526) (lf 1515699) (lf 1515699)) (lf 9371954918371161129118) (lf 3227925)) (node (node (lf 846764701413228684) (lf 9150621006130030886998) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472885) (lf 1062958374046236698) (lf 139101174472885) (lf 139101174472885)) (lf 1108012517094375590) (lf 3318163)) (node (node (lf 1859747) (lf 1112511164086730778) (lf 1859747) (lf 1859747)) (node (lf 1035945575865442438) (lf 9445669804630327558180) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1728691) (lf 131952939237420))) (node (node (node (lf 11342651537) (lf 1117002669220626460) (lf 11342651537) (lf 11342651537)) (node (lf 130304812884109) (lf 7674566187574735667212) (lf 130304812884109) (lf 130304812884109)) (lf 6241869851) (lf 1153061709118619870)) (node (node (lf 1253401) (lf 1144024268595511348) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 936852081955274766) (lf 4362543145) (lf 4362543145)) (lf 6510321697) (lf 3227941)) (node (node (lf 86441664369572614550765582) (lf 806229005090111500) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 9445471644047699640352) (lf 8523341883) (lf 8523341883)) (lf 68726792478765) (lf 3391859)) (node (node (lf 1026915284316102818) (lf 846775147242684452) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 6376005711) (lf 8707800048277673082928) (lf 6376005711) (lf 6376005711)) (lf 974951) (lf 117661167124566))) (node (node (node (lf 9887652997285959254020) (lf 131954818400286) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474381430824) (lf 9445525676248111906828) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 68725987057749) (lf 14167680482238152835136)) (node (node (lf 981886983818403986) (lf 1080987068756918336) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819341499) (lf 1153043558988234766) (lf 12819341499) (lf 12819341499)) (lf 141302345474209) (lf 3522875)) (node (node (lf 10625612834976808796184) (lf 1153057303689166860) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862469153) (lf 999907979665588256) (lf 70922862469153) (lf 70922862469153)) (lf 1135039063399415980) (lf 94567664214060)) (node (node (lf 3288670245) (lf 1153019922709741616) (lf 3288670245) (lf 3288670245)) (node (lf 22549364817) (lf 9445669817824467091516) (lf 22549364817) (lf 22549364817)) (lf 8389615675) (lf 139654084034686)))) (node (node (node (node (lf 548869) (lf 1080990364607496216) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 135805525344364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 8707863116264642429008) (lf 14430134419) (lf 14430134419)) (lf 114852675792889672658419772)) (node (node (lf 14027202705) (lf 9150395803058917769260) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 9445732841830971326476) (lf 1466515) (lf 1466515)) (lf 69825364451359) (lf 3195149)) (node (node (lf 6241624093) (lf 1117019164847833190) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 8191147086930162090010) (lf 68723839311925) (lf 68723839311925)) (lf 130307497681061) (lf 3162451)) (node (node (lf 123708011454617) (lf 1112477079225761818) (lf 123708011454617) (lf 123708011454617)) (node (lf 680003) (lf 7674692301558441803812) (lf 680003) (lf 680003)) (lf 2056437) (lf 1116978479159509020))) (node (node (node (lf 2617368583) (lf 7084360458003596869660) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 990868890009583628) (lf 12684992653) (lf 12684992653)) (lf 5839167513) (lf 9445872513900345131228)) (node (node (lf 10182981059645553180690) (lf 131954818531374) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 2023609) (lf 1153009474127265806) (lf 2023609) (lf 2023609)) (lf 6510338141) (lf 3195163)) (node (node (lf 1302559) (lf 1135039062526099552) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 8707800036183045177370) (lf 139100905971885) (lf 139100905971885)) (lf 6913040425) (lf 3309929)) (node (node (lf 88253503491431971867082756) (lf 1112479278651703328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712329) (lf 7674692308155511570480) (lf 1712329) (lf 1712329)) (lf 16980582645) (lf 131953073455150))) (node (node (node (lf 92369178460294) (lf 1080987066340999196) (lf 92369178460294) (lf 92369178460294)) (node (lf 3288719375) (lf 6936714439023520940044) (lf 3288719375) (lf 3288719375)) (lf 14967087323) (lf 1148555360443547838)) (node (node (lf 10805780631) (lf 1135039059573309492) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1153024867290284046) (lf 12416622761) (lf 12416622761)) (lf 8657838161) (lf 3211569)) (node (node (lf 122606352326811) (lf 806241099718197260) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 8117360113933724549152) (lf 12953575583) (lf 12953575583)) (lf 1639378441399517228) (lf 3449251)) (node (node (lf 6912548903) (lf 936847139790258212) (lf 6912548903) (lf 6912548903)) (node (lf 6375989263) (lf 9445723854422925869104) (lf 6375989263) (lf 6375989263)) (lf 2023655) (lf 139651399680126))) (node (node (node (lf 94568470151309) (lf 1117024659587399710) (lf 94568470151309) (lf 94568470151309)) (node (lf 132503030849705) (lf 8191201122429109239820) (lf 132503030849705) (lf 132503030849705)) (lf 12839492372788973043740) (lf 141304359002337)) (node (node (lf 18143888236557) (lf 1144046259633373248) (lf 18143888236557) (lf 18143888236557)) (node (lf 138001394393243) (lf 891800697484607514) (lf 138001394393243) (lf 138001394393243)) (lf 1153045214564941984) (lf 3375425)) (node (node (lf 88521357631641) (lf 98418102239246) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691421857) (lf 8191291205416773091360) (lf 106115691421857) (lf 106115691421857)) (lf 1648386739964526670) (lf 131952938418187)) (node (node (lf 11879653541) (lf 936852081955274803) (lf 11879653541) (lf 11879653541)) (node (lf 123709085573265) (lf 8707863105269526151228) (lf 123709085573265) (lf 123709085573265)) (lf 16980599019) (lf 5829873772398985314328)))) (node (node (node (node (lf 548871) (lf 1080950782456741916) (lf 548871) (lf 548871)) (node (lf 59926672416781) (lf 999913478498795600) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804051) (lf 9445732885811436437596) (lf 14832804051) (lf 14832804051)) (lf 141304224768221)) (node (node (lf 188435) (lf 9297996777246626889772) (lf 188435) (lf 188435)) (node (lf 103916265447589) (lf 846761396367736846) (lf 103916265447589) (lf 103916265447589)) (lf 105785658228184424664121374) (lf 3326221)) (node (node (lf 121506840682651) (lf 139654084493438) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570810925) (lf 7674692296060883664922) (lf 68723570810925) (lf 68723570810925)) (lf 15906676901) (lf 3195229)) (node (node (lf 8265006124671624773776) (lf 846775146571595802) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1867976) (lf 936857585150722084) (lf 1867976) (lf 1867976)) (lf 2023651) (lf 1144001176435408926))) (node (node (node (lf 13355901063) (lf 7084387479601361141788) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 5903651734897633214476) (lf 97318390243469) (lf 97318390243469)) (lf 8120967253) (lf 9335178535360133824700)) (node (node (lf 10671562903) (lf 8264979113515059462196) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 990882084149297166) (lf 1564839) (lf 1564839)) (lf 6510338129) (lf 3440927)) (node (node (lf 18144022421519) (lf 1117024664285020260) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401632412) (lf 9445795899922336022554) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1925227) (lf 3260781)) (node (node (lf 88255274414894044227608580) (lf 108863664947232) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 745539) (lf 9445579739234849751088) (lf 745539) (lf 745539)) (lf 16980549861) (lf 864793392700719162))) (node (node (node (lf 109962438312080) (lf 1080990364875931676) (lf 109962438312080) (lf 109962438312080)) (node (lf 104465417232550) (lf 8191093036038052151308) (lf 104465417232550) (lf 104465417232550)) (lf 14967070931) (lf 70927023841345)) (node (node (lf 32437673631771) (lf 1144024268998164538) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 129755660517390) (lf 12953526425) (lf 12953526425)) (lf 123710025212113) (lf 3375413)) (node (node (lf 999887088878043286) (lf 135802974732300) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 17114325179) (lf 891816091050278944) (lf 17114325179) (lf 17114325179)) (lf 139104127639781) (lf 3539325)) (node (node (lf 15503532199) (lf 846775148047990832) (lf 15503532199) (lf 15503532199)) (node (lf 14966972615) (lf 936857586761334844) (lf 14966972615) (lf 14966972615)) (lf 991289) (lf 131956428898400))) (node (node (node (lf 9961593097067773902854) (lf 1035937876733116456) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132503030833321) (lf 990900779068653580) (lf 132503030833321) (lf 132503030833321)) (lf 139103322218709) (lf 141304224751857)) (node (node (lf 6241361947) (lf 1117010368754810966) (lf 6241361947) (lf 6241361947)) (node (lf 1548349) (lf 8707583863400931000346) (lf 1548349) (lf 1548349)) (lf 15504023779) (lf 3547567)) (node (node (lf 106113677910169) (lf 13289021454) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 8707854082677108604960) (lf 106115557105825) (lf 106115557105825)) (lf 141303419347153) (lf 702645114417414168)) (node (node (lf 12550791341) (lf 999902483382517820) (lf 12550791341) (lf 12550791341)) (node (lf 132505178546321) (lf 999913479773864016) (lf 132505178546321) (lf 132505178546321)) (lf 17114816731) (lf 1080950782188306456)))) (node (node (node (node (lf 1335431) (lf 1080956280014962716) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 1062963873282097232) (lf 59927477723149) (lf 59927477723149)) (lf 6376054867) (lf 141304224719069)) (node (node (lf 14161240211) (lf 1144024268058640428) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925874) (lf 1062934181702746126) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 123710025097375) (lf 3293455)) (node (node (lf 103914654638221) (lf 1080987070099095636) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399599773) (lf 9445579727140221845530) (lf 103916399599773) (lf 103916399599773)) (lf 843875) (lf 3342685)) (node (node (lf 11208532131) (lf 135802974847002) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865450695) (lf 1153030367264899108) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 2056403) (lf 1116985076229275688))) (node (node (node (lf 13490069639) (lf 963880281889751068) (lf 13490069639) (lf 13490069639)) (node (lf 130304007577741) (lf 8117261023746805940236) (lf 130304007577741) (lf 130304007577741)) (lf 1794139) (lf 115457138711704186634616894)) (node (node (lf 14429642899) (lf 1080969475765305396) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 990888681219162126) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332689952801) (lf 3244321)) (node (node (lf 17044242358287) (lf 1144050660901109880) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592303) (lf 7674584212968361459744) (lf 4362592303) (lf 4362592303)) (lf 1941739) (lf 3211631)) (node (node (lf 125905692598437) (lf 1062947929088426016) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925327) (lf 1062958375522631728) (lf 1925327) (lf 1925327)) (lf 16443547829) (lf 131954281414720))) (node (node (node (lf 1155085) (lf 9372062967922403770396) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 7674638245168773726220) (lf 35737416605737) (lf 35737416605737)) (lf 16846119067) (lf 70926889590881)) (node (node (lf 102814874558611) (lf 1135039059975962682) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 1062963868517138446) (lf 16711622809) (lf 16711622809)) (lf 123710025113761) (lf 3359031)) (node (node (lf 999903581552459926) (lf 999897532962947084) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 8707709967489032486944) (lf 1581121) (lf 1581121)) (lf 139104396091565) (lf 3506559)) (node (node (lf 15503581351) (lf 936845484885434416) (lf 15503581351) (lf 15503581351)) (node (lf 184724396580942) (lf 1153030368875511868) (lf 184724396580942) (lf 184724396580942)) (lf 136905708437688) (lf 1144039659342381156))) (node (node (node (lf 10805715085) (lf 1080980470076440616) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 8117504218126684389388) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1135030266232520916) (lf 9482770506747171700960)) (node (node (lf 2214830093) (lf 1117015866312949856) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311931) (lf 891802896507895834) (lf 68723839311931) (lf 68723839311931)) (lf 15504007331) (lf 3293515)) (node (node (lf 88521223381137) (lf 114357195898894) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197695649) (lf 6936768495413189017636) (lf 141300197695649) (lf 141300197695649)) (lf 140753663525072) (lf 131951597060120)) (node (node (lf 15772115107) (lf 1153024870713393212) (lf 15772115107) (lf 15772115107)) (node (lf 1080978823360086160) (lf 1062970471626932316) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2072701) (lf 1080969473886257176))))) (node (node (node (node (node (lf 90117) (lf 1144024266716463128) (lf 90117) (lf 90117)) (node (lf 128655344124066) (lf 135804451602524) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698586323) (lf 8191345275000580702288) (lf 14698586323) (lf 14698586323)) (lf 70926889361469)) (node (node (lf 114910844559501) (lf 6862999537914772619308) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482931) (lf 8707854071681992327180) (lf 1482931) (lf 1482931)) (lf 1826911) (lf 3318163)) (node (node (lf 51131384602653) (lf 1117018065336205412) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 891809493577760794) (lf 68723570860077) (lf 68723570860077)) (lf 7852630117) (lf 3260753)) (node (node (lf 123708011454621) (lf 135805524606990) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 8707655926492527198244) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1007733) (lf 864776900026302492))) (node (node (node (lf 303109) (lf 9150359765465805717532) (lf 303109) (lf 303109)) (node (lf 12684992677) (lf 792710503452491788) (lf 12684992677) (lf 12684992677)) (lf 1108003719927611542) (lf 139104664527037)) (node (node (lf 5704687645) (lf 1117024660526923820) (lf 5704687645) (lf 5704687645)) (node (lf 1564857) (lf 990879885126008846) (lf 1564857) (lf 1564857)) (lf 9371954918370892693662) (lf 3277077)) (node (node (lf 990879889489084556) (lf 1117024663345496150) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557073053) (lf 1153030366593810458) (lf 106115557073053) (lf 106115557073053)) (lf 135255433986214) (lf 3342687)) (node (node (lf 1351717) (lf 1062947928685772826) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 8707863092075386617892) (lf 14027399367) (lf 14027399367)) (lf 9224480056518695862450) (lf 1116987275252531244))) (node (node (node (lf 13490135185) (lf 1144024266984898588) (lf 13490135185) (lf 13490135185)) (node (lf 8707709976289488437388) (lf 8191075021639542636556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6376087579) (lf 1153061709118619838)) (node (node (lf 204823) (lf 1080987067951611956) (lf 204823) (lf 204823)) (node (lf 4362543129) (lf 990895278289027086) (lf 4362543129) (lf 4362543129)) (lf 70925010313297) (lf 3260709)) (node (node (lf 86441664369572064459407374) (lf 1112473779751305228) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 6936768493214165762080) (lf 8523341855) (lf 8523341855)) (lf 68726792429613) (lf 3424627)) (node (node (lf 1026919682362613922) (lf 108862657421348) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 663631) (lf 9445669811227397324848) (lf 663631) (lf 663631)) (lf 974935) (lf 123158725263456))) (node (node (node (lf 95118293082253) (lf 1144024267119116318) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381414440) (lf 891816089708101644) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 12839492374438441861204) (lf 14167680481138641207360)) (node (node (lf 981886983952621714) (lf 9298167925027583557696) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105016045559963) (lf 6051252716781923729434) (lf 105016045559963) (lf 105016045559963)) (lf 141302345375905) (lf 3277117)) (node (node (lf 10625756950164884652056) (lf 98416625664014) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241712) (lf 1062958374448889888) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1135037413930598572) (lf 123154966773827)) (node (node (lf 97318121824421) (lf 1153057306105086000) (lf 97318121824421) (lf 97318121824421)) (node (lf 123709085573321) (lf 8191345264005464424508) (lf 123709085573321) (lf 123709085573321)) (lf 8523833435) (lf 1135043455203901560)))) (node (node (node (node (lf 90119) (lf 1117024659184746520) (lf 90119) (lf 90119)) (node (lf 59926672416805) (lf 140754065866880) (lf 59926672416805) (lf 59926672416805)) (node (lf 981902380739747986) (lf 9445732879214366670928) (lf 981902380739747986) (lf 981902380739747986)) (lf 114852675792889672658288700)) (node (node (lf 114910844690577) (lf 9297969755648862617644) (lf 114910844690577) (lf 114910844690577)) (node (lf 1482805) (lf 9445795892225754628108) (lf 1482805) (lf 1482805)) (lf 69825364418591) (lf 3244301)) (node (node (lf 51131384569869) (lf 1144040762612105318) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 8707655920994969059354) (lf 35738221912093) (lf 35738221912093)) (lf 15369789605) (lf 3277139)) (node (node (lf 123708011454609) (lf 806234503587856410) (lf 123708011454609) (lf 123708011454609)) (node (lf 811075) (lf 8191201135623248773156) (lf 811075) (lf 811075)) (lf 2007267) (lf 109961767157790))) (node (node (node (lf 1237127) (lf 900818891990007836) (lf 1237127) (lf 1237127)) (node (lf 15906349229) (lf 999876089398542348) (lf 15906349229) (lf 15906349229)) (lf 8120967255) (lf 9445872513900345131196)) (node (node (lf 10182981059645553131524) (lf 1144024268192858158) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1564851) (lf 792723697592205326) (lf 1564851) (lf 1564851)) (lf 53332690051153) (lf 3244315)) (node (node (lf 18144022454287) (lf 1144046261780856928) (lf 18144022454287) (lf 18144022454287)) (node (lf 7084401006900703232156) (lf 9445669799132769419290) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8121016361) (lf 3178861)) (node (node (lf 88255274414894044227608610) (lf 846775146974248992) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 745551) (lf 8117414165925346115632) (lf 745551) (lf 745551)) (lf 16712114405) (lf 864790094165835828))) (node (node (node (lf 109961364504710) (lf 9298167905236374257692) (lf 109961364504710) (lf 109961364504710)) (node (lf 3154436111) (lf 891802895568371724) (lf 3154436111) (lf 3154436111)) (lf 14832853203) (lf 2105473)) (node (node (lf 12416458905) (lf 8265006138411358617658) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 114362497499150) (lf 12416622745) (lf 12416622745)) (lf 6510223393) (lf 3260721)) (node (node (lf 122608365609119) (lf 846775145632071692) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 8191147090228696973344) (lf 17114341567) (lf 17114341567)) (lf 13429788191944845590572) (lf 3187075)) (node (node (lf 11342766243) (lf 1112503468176310308) (lf 11342766243) (lf 11342766243)) (node (lf 647183) (lf 8707863098672456384560) (lf 647183) (lf 647183)) (lf 2023639) (lf 1117009265485086804))) (node (node (node (lf 11544002701) (lf 1080958479843557416) (lf 11544002701) (lf 11544002701)) (node (lf 132504104607919) (lf 8707709956493916209164) (lf 132504104607919) (lf 132504104607919)) (lf 12839492374438441811996) (lf 141304359002305)) (node (node (lf 51129505521691) (lf 131955624050772) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325083) (lf 7674566195271317061658) (lf 12819325083) (lf 12819325083)) (lf 9445746397716005126304) (lf 3408193)) (node (node (lf 88521357631633) (lf 135801497583630) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691323553) (lf 8707800039481580060704) (lf 106115691323553) (lf 106115691323553)) (lf 1648375744579616814) (lf 131952938606636)) (node (node (lf 12416524453) (lf 936852088599216188) (lf 12416524453) (lf 12416524453)) (node (lf 132505178595473) (lf 9445732868219250393148) (lf 132505178595473) (lf 132505178595473)) (lf 16980599003) (lf 900805697581842456)))) (node (node (node (node (lf 286739) (lf 900812294920142876) (lf 286739) (lf 286739)) (node (lf 33538124849165) (lf 999913474472263760) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482325) (lf 9445795936206219739228) (lf 16443482325) (lf 16443482325)) (lf 139105067180253)) (node (node (lf 221203) (lf 9298023798844391161900) (lf 221203) (lf 221203)) (node (lf 134702591025317) (lf 108861986127886) (lf 134702591025317) (lf 134702591025317)) (lf 123710025195679) (lf 3162383)) (node (node (lf 103914386186381) (lf 1135043458961997944) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 8117414153830718210074) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16443547813) (lf 3244381)) (node (node (lf 8265006124671624741008) (lf 1112492472388780058) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15302557896) (lf 990900780679266340) (lf 15302557896) (lf 15302557896)) (lf 2023635) (lf 963862688898400296))) (node (node (node (lf 13356032135) (lf 1080966175619760156) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 6936669403027247153164) (lf 130304007577765) (lf 130304007577765)) (lf 8120868889) (lf 9445872510601273245884)) (node (node (lf 10268893319) (lf 1080966177230372916) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 846773490995822606) (lf 1564823) (lf 1564823)) (lf 8657838175) (lf 3490079)) (node (node (lf 34636831121423) (lf 1135039062794535012) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298010295745849426076) (lf 6493992592248802672672) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 893035) (lf 3309933)) (node (node (lf 125905424130211) (lf 135802974896160) (lf 125905424130211) (lf 125905424130211)) (node (lf 876635) (lf 936857585956028464) (lf 876635) (lf 876635)) (lf 16980549845) (lf 1008908580776837178))) (node (node (node (lf 106507) (lf 1117024659453181980) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 9445471633052583362572) (lf 1450033) (lf 1450033)) (lf 16846151899) (lf 70927023808609)) (node (node (lf 85231410240267290920763402) (lf 1080987068354265146) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 140750776958990) (lf 16711688377) (lf 16711688377)) (lf 141302345490653) (lf 3391797)) (node (node (lf 8191210140627843104918) (lf 936847138179645452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 7674692299359418548256) (lf 12819226783) (lf 12819226783)) (lf 130307900350637) (lf 3359103)) (node (node (lf 11745419427) (lf 1112492473865175088) (lf 11745419427) (lf 11745419427)) (node (lf 122059751022790) (lf 990900782289879100) (lf 122059751022790) (lf 122059751022790)) (lf 140754200477940) (lf 1117015862554853472))) (node (node (node (lf 9961593105863866925062) (lf 131954818482216) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030800529) (lf 999907978323410956) (lf 132503030800529) (lf 132503030800529)) (lf 123709890928797) (lf 141304224686273)) (node (node (lf 33537051025421) (lf 1144031966519083094) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 9445453626350655242266) (lf 35738222026805) (lf 35738222026805)) (lf 15772459235) (lf 3162443)) (node (node (lf 123705863954585) (lf 16577511438) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197728433) (lf 9445723845626832846880) (lf 141300197728433) (lf 141300197728433)) (lf 141303419347121) (lf 756688309945958424)) (node (node (lf 12550774947) (lf 1112511166368432188) (lf 12550774947) (lf 12550774947)) (node (lf 132506252353681) (lf 1062963874557165648) (lf 132506252353681) (lf 132506252353681)) (lf 17114816699) (lf 1080956279746527256)))) (node (node (node (node (lf 1335443) (lf 6641602571436743295004) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 1062963869255565392) (lf 11879686309) (lf 11879686309)) (lf 6376054807) (lf 141304224653533)) (node (node (lf 945853788618670227) (lf 1080980470344876076) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098979476296319140) (lf 792721498568917006) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9371954918371161194702) (lf 3326223)) (node (node (lf 121506840682637) (lf 1117024663211278420) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021037) (lf 936857584479633434) (lf 139100906021037) (lf 139100906021037)) (lf 843815) (lf 3162463)) (node (node (lf 1351843) (lf 1112503467505221658) (lf 1351843) (lf 1351843)) (node (lf 963883583378350214) (lf 8117504231320823922724) (lf 963883583378350214) (lf 963883583378350214)) (lf 2056371) (lf 864785696119324716))) (node (node (node (lf 11342651527) (lf 1008916278163537948) (lf 11342651527) (lf 11342651527)) (node (lf 103915460010125) (lf 8191048000041778364428) (lf 103915460010125) (lf 103915460010125)) (lf 6376104027) (lf 141304358985951)) (node (node (lf 10671546503) (lf 9298023803242437673012) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 1062946276330831886) (lf 4362543157) (lf 4362543157)) (lf 70925010329633) (lf 3277089)) (node (node (lf 34636696870927) (lf 1144052859924365436) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362592287) (lf 8117306070738196004896) (lf 4362592287) (lf 4362592287)) (lf 1925347) (lf 3285391)) (node (node (lf 125906229469349) (lf 1112518861070893088) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 1153030368070205488) (lf 1925339) (lf 1925339)) (lf 16443416757) (lf 1116998270368809024))) (node (node (node (lf 1206980094170578948) (lf 1080958479172468766) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11215908654132681343016) (lf 8117360102938608271372) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1810525) (lf 70926889590849)) (node (node (lf 837756402579759250) (lf 131954818678848) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9150449853405299277976) (lf 1153035862406725646) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 141302345490593) (lf 3408183)) (node (node (lf 1318945) (lf 1112511163147206668) (lf 1318945) (lf 1318945)) (node (lf 35738221944865) (lf 9445579730438756728864) (lf 35738221944865) (lf 35738221944865)) (lf 139104127590573) (lf 3539327)) (node (node (lf 15503515783) (lf 936845487502917680) (lf 15503515783) (lf 15503515783)) (node (lf 22549241934) (lf 8117504244514963456060) (lf 22549241934) (lf 22549241934)) (lf 140754200477880) (lf 1144040758854008934))) (node (node (node (lf 11879456909) (lf 1080987067146305576) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827363070096) (lf 8191291194421656813580) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1008927827197329564) (lf 9482770506747171569856)) (node (node (lf 4093911069) (lf 1135030264822464608) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504365) (lf 7674584209669826576410) (lf 33539064504365) (lf 33539064504365)) (lf 1053968771944571042) (lf 3342667)) (node (node (lf 106113677893785) (lf 135803645329422) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197630113) (lf 891809494248849444) (lf 141300197630113) (lf 141300197630113)) (lf 140753663525040) (lf 1116976280136253464)) (node (node (lf 102266259734690) (lf 1153057306910392380) (lf 102266259734690) (lf 102266259734690)) (node (lf 1080987069898670224) (lf 1153042464174506076) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 68727732019293) (lf 963880281621315608))))) (node (node (node (node (node (lf 155653) (lf 1080987066072563736) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 122059079704670) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8707854109065387671632) (lf 14295916691) (lf 14295916691)) (lf 68727329366109)) (node (node (lf 11879587985) (lf 7084360466799689891884) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 9445723834631716569100) (lf 1532083) (lf 1532083)) (lf 69825498701911) (lf 3547567)) (node (node (lf 4093878285) (lf 1144039663100477540) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977645) (lf 7674638252865355120666) (lf 35738221977645) (lf 35738221977645)) (lf 7315693605) (lf 3293521)) (node (node (lf 106113677861009) (lf 140749501890574) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933327044768) (lf 9445525689442251440164) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 111830139851395718072385586) (lf 109961632940060))) (node (node (node (lf 1105927) (lf 1080959578549895196) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 108861046505484) (lf 11611185293) (lf 11611185293)) (lf 1108007568553853078) (lf 139104664395965)) (node (node (lf 10182836931263069306884) (lf 1135039059036438572) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515687) (lf 999887084514967566) (lf 1515687) (lf 1515687)) (lf 9371950412022486253726) (lf 3326229)) (node (node (lf 990895282853224602) (lf 1135039061855010902) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472877) (lf 8117504225823265783834) (lf 139101174472877) (lf 139101174472877)) (lf 1108012517094375590) (lf 3514795)) (node (node (lf 29140078370853) (lf 1153057304628690970) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646791) (lf 9445732855025110859812) (lf 1646791) (lf 1646791)) (lf 8121131061) (lf 109962840899630))) (node (node (node (lf 13490266257) (lf 1080980469271134236) (lf 13490266257) (lf 13490266257)) (node (lf 1433647) (lf 8707583855704349605900) (lf 1433647) (lf 1433647)) (lf 6107586587) (lf 9445881521099733975230)) (node (node (lf 270361) (lf 9298167918430513791028) (lf 270361) (lf 270361)) (node (lf 8120705081) (lf 999902477677985806) (lf 8120705081) (lf 8120705081)) (lf 53332555735073) (lf 3326245)) (node (node (lf 88521357615255) (lf 806232303625043980) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575611) (lf 891809493980413984) (lf 12953575611) (lf 12953575611)) (lf 1639378441399517284) (lf 3539315)) (node (node (lf 1026919682631049378) (lf 108863664980004) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436465167) (lf 8191345257408394657840) (lf 5436465167) (lf 5436465167)) (lf 2040055) (lf 16107765904))) (node (node (node (lf 10470162573) (lf 1080987066475216926) (lf 10470162573) (lf 10470162573)) (node (lf 132503030849709) (lf 7674692288364302270476) (lf 132503030849709) (lf 132503030849709)) (lf 12839366271999406669852) (lf 141304359002361)) (node (node (lf 1286173) (lf 1117024661869101120) (lf 1286173) (lf 1286173)) (node (lf 12685107355) (lf 6493974574551758274586) (lf 12685107355) (lf 12685107355)) (lf 1153045214564942032) (lf 3326269)) (node (node (lf 10625756967207516225564) (lf 98417028366350) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241696) (lf 1153030366996463648) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1135039063399366828) (lf 16107307075)) (node (node (lf 11342766245) (lf 108864268107827) (lf 11342766245) (lf 11342766245)) (node (lf 114912858284177) (lf 8707854098070271393852) (lf 114912858284177) (lf 114912858284177)) (lf 8523833403) (lf 1144050654458658936)))) (node (node (node (node (lf 155655) (lf 1135039057694261272) (lf 155655) (lf 155655)) (node (lf 33538393350157) (lf 1112510068198965328) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 9445795929609149972560) (lf 1744981) (lf 1744981)) (lf 114852675792889672121417788)) (node (node (lf 936845490254913676) (lf 7084387488397454164012) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4094074917) (lf 720660604922314766) (lf 4094074917) (lf 4094074917)) (lf 105785658228184424664186958) (lf 3260685)) (node (node (lf 88521223397517) (lf 136355549610104) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311917) (lf 9445525683944693301274) (lf 68723839311917) (lf 68723839311917)) (lf 16443613413) (lf 3227993)) (node (node (lf 7084274890716363292816) (lf 1112479278249050138) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15369674953) (lf 8707709969688055742500) (lf 15369674953) (lf 15369674953)) (lf 2007251) (lf 1008893187614048286))) (node (node (node (lf 1368199) (lf 8264952078723155656732) (lf 1368199) (lf 1368199)) (node (lf 15906218125) (lf 1062926485121253388) (lf 15906218125) (lf 15906218125)) (lf 6510272537) (lf 9445872513900345000124)) (node (node (lf 10182981059645553180676) (lf 1080987067548958766) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1466535) (lf 108862657298446) (lf 1466535) (lf 1466535)) (lf 70925010329693) (lf 3277083)) (node (node (lf 34636831121435) (lf 9372063005305799114848) (lf 34636831121435) (lf 34636831121435)) (node (lf 9298023808194401697964) (lf 8707854079378573721626) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8120999977) (lf 3195245)) (node (node (lf 88255274378863047984037892) (lf 1112492472791433248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876623) (lf 8191201142220318539824) (lf 876623) (lf 876623)) (lf 16712114389) (lf 131953476108340))) (node (node (node (lf 109962438246534) (lf 8486529180390187106332) (lf 109962438246534) (lf 109962438246534)) (node (lf 11879702695) (lf 7674584201973245181964) (lf 11879702695) (lf 11879702695)) (lf 16846135515) (lf 70927023841401)) (node (node (lf 101165808427158) (lf 1080969476167958586) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622837) (lf 120959567364110) (lf 16711622837) (lf 16711622837)) (lf 8657838113) (lf 3309873)) (node (node (lf 122608365592731) (lf 108861046808588) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 8707655924293503942688) (lf 12819325103) (lf 12819325103)) (lf 1639378441399468076) (lf 3219847)) (node (node (lf 11745435815) (lf 1062947929356861476) (lf 11745435815) (lf 11745435815)) (node (lf 14027448519) (lf 9445732861622180626480) (lf 14027448519) (lf 14027448519)) (lf 991349) (lf 1135023663994601556))) (node (node (node (lf 43433863667727) (lf 1008916278968844328) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030849681) (lf 9445579719443640451084) (lf 132503030849681) (lf 132503030849681)) (lf 123709890978005) (lf 141304358904001)) (node (node (lf 1946378253) (lf 1144030867007455316) (lf 1946378253) (lf 1946378253)) (node (lf 16845856923) (lf 8117288053041151606810) (lf 16845856923) (lf 16845856923)) (lf 1153045214564843680) (lf 3440961)) (node (node (lf 123705863954589) (lf 103366105989134) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744801) (lf 9445669802431304302624) (lf 141300197744801) (lf 141300197744801)) (lf 1648386739964330030) (lf 131956428505099)) (node (node (lf 12416589993) (lf 936852084572684348) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353737) (lf 9445795918614033694780) (lf 132506252353737) (lf 132506252353737)) (lf 16980598971) (lf 8264843990133075312664)))) (node (node (node (node (lf 548883) (lf 8412471988117571960860) (lf 548883) (lf 548883)) (node (lf 59927477723173) (lf 1112511167710609488) (lf 59927477723173) (lf 59927477723173)) (node (lf 134155184283858) (lf 9445795937305731367006) (lf 134155184283858) (lf 134155184283858)) (lf 139105067180221)) (node (node (lf 10403111059) (lf 1008916279237279788) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460773) (lf 936833390257324046) (lf 134702859460773) (lf 134702859460773)) (lf 140202833862871) (lf 3211535)) (node (node (lf 121506572230797) (lf 1144050658216755320) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665309) (lf 8191201130125690634266) (lf 103916399665309) (lf 103916399665309)) (lf 1099008066820260004) (lf 3277149)) (node (node (lf 8265006124671490523280) (lf 108861986332698) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1867988) (lf 999907979934023716) (lf 1867988) (lf 1867988)) (lf 2023603) (lf 1026913083681701928))) (node (node (node (lf 10268844167) (lf 1080969474154692636) (lf 10268844167) (lf 10268844167)) (node (lf 103915728511117) (lf 891797398010150924) (lf 103915728511117) (lf 103915728511117)) (lf 8120967193) (lf 2089087)) (node (node (lf 14429659287) (lf 9297996781644673400884) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 108863462703118) (lf 2023615) (lf 2023615)) (lf 6510338081) (lf 3178785)) (node (node (lf 52229017165839) (lf 1117024664419237990) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808193998979228) (lf 6936714450018637217824) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15906726115) (lf 3342701)) (node (node (lf 125905692565667) (lf 1112503467907874848) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328519692063621130) (lf 990900781484572720) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16980549813) (lf 131953878761530))) (node (node (node (lf 122891) (lf 1135039057962696732) (lf 122891) (lf 122891)) (node (lf 35737416622125) (lf 6936768482219049484300) (lf 35737416622125) (lf 35737416622125)) (lf 14967070875) (lf 70927023808577)) (node (node (lf 85232590831888008332066826) (lf 9298167921729048674362) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 990906273405468686) (lf 12416524441) (lf 12416524441)) (lf 123710025212065) (lf 3424565)) (node (node (lf 999903581619609754) (lf 1112503466565697548) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325167) (lf 8117414157129253093408) (lf 17114325167) (lf 17114325167)) (lf 139104396091621) (lf 3383707)) (node (node (lf 15503515811) (lf 108863665078320) (lf 15503515811) (lf 15503515811)) (node (lf 1712209) (lf 999907981544636476) (lf 1712209) (lf 1712209)) (lf 1153058410315284664) (lf 1144037460319125600))) (node (node (node (lf 9961593105864873598986) (lf 1117002670025932840) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7084346957107568115856) (lf 1062958373106712588) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 139103322218653) (lf 141304224555201)) (node (node (lf 51129237069837) (lf 1035951073020133472) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026797) (lf 6493992588950267789338) (lf 35738222026797) (lf 35738222026797)) (lf 15369789603) (lf 3195211)) (node (node (lf 106113677910161) (lf 114354578415630) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197728417) (lf 8707863089876363362336) (lf 141300197728417) (lf 141300197728417)) (lf 132507057660081) (lf 864774701003046936)) (node (node (lf 15772115117) (lf 1062952878165819452) (lf 15772115117) (lf 15772115117)) (node (lf 1080987069898670280) (lf 1153035867104739408) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16846250171) (lf 1080958478769815576)))) (node (node (node (node (lf 10872832134) (lf 6862963500321660567580) (lf 10872832134) (lf 10872832134)) (node (lf 12685025453) (lf 1112518864292118608) (lf 12685025453) (lf 12685025453)) (lf 122609976631495) (lf 141304224653501)) (node (node (lf 3557007385) (lf 1080981569856520236) (lf 3557007385) (lf 3557007385)) (node (lf 1098981675319574692) (lf 846764694902669326) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 8265145767599913156766) (lf 3178773)) (node (node (lf 121508719763613) (lf 1080987070233313366) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138605) (lf 990900780008177690) (lf 106115557138605) (lf 106115557138605)) (lf 135255434215622) (lf 3211615)) (node (node (lf 15235063971) (lf 990890334647713818) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 8191291207615796346916) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1859795) (lf 963864887921655852))) (node (node (node (lf 13490135175) (lf 1035937875927810076) (lf 13490135175) (lf 13490135175)) (node (lf 130304812884133) (lf 6936696424625011425292) (lf 130304812884133) (lf 130304812884133)) (lf 6241869907) (lf 141304358985919)) (node (node (lf 14429708439) (lf 131954818580532) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 1153018270220419086) (lf 3825639449) (lf 3825639449)) (lf 6510321745) (lf 3326241)) (node (node (lf 52228882915343) (lf 98415686041612) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 8191093047033168429088) (lf 8523358271) (lf 8523358271)) (lf 2056427) (lf 3309935)) (node (node (lf 125906229502117) (lf 1153019921635999776) (lf 125906229502117) (lf 125906229502117)) (node (lf 15705260238) (lf 8117504237917893689392) (lf 15705260238) (lf 15705260238)) (lf 991351) (lf 1135012668878323776))) (node (node (node (lf 1206988890263601156) (lf 1080969474288910366) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369121227842879528) (lf 8191147079233580695564) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 68725718605909) (lf 70926889394241)) (node (node (lf 981871590655615122) (lf 1117002671636545600) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584834534455804051482) (lf 1062970465587003406) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 141302345474257) (lf 3424567)) (node (node (lf 35736342732825) (lf 1062947927746248716) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567473) (lf 936857584882286624) (lf 70922862567473) (lf 70922862567473)) (lf 1135039063399416036) (lf 3277185)) (node (node (lf 8486285992611741450374) (lf 1112503468981616688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 8191291220809935880252) (lf 184724396580942) (lf 184724396580942)) (lf 2056315) (lf 136355549151352))) (node (node (node (lf 14026940557) (lf 1080989266169593896) (lf 14026940557) (lf 14026940557)) (node (lf 434227) (lf 8707800028486463782924) (lf 434227) (lf 434227)) (lf 1135030266232520860) (lf 9482770506746634698944)) (node (node (lf 6241394717) (lf 1144037464077221984) (lf 6241394717) (lf 6241394717)) (node (lf 33539064504349) (lf 8117306067439661121562) (lf 33539064504349) (lf 33539064504349)) (lf 1876069) (lf 3178833)) (node (node (lf 123705863938201) (lf 120958292295694) (lf 123705863938201) (lf 123705863938201)) (node (lf 7121298999747529801888) (lf 7674638258362913259556) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132506990543024) (lf 711654512695427100)) (node (node (lf 128654538801314) (lf 114362498310224) (lf 128654538801314) (lf 128654538801314)) (node (lf 1080987069898621072) (lf 1062971571138560094) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 68727732019261) (lf 1008916277895102488))))) (node (node (node (node (node (lf 286725) (lf 1080989265095852056) (lf 286725) (lf 286725)) (node (lf 33538393350181) (lf 129755661099116) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 9445723872015111913552) (lf 14698602707) (lf 14698602707)) (lf 68726792364093)) (node (node (lf 14027071633) (lf 1080962878158569516) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 8707863078881247084556) (lf 1466531) (lf 1466531)) (lf 53332690001951) (lf 3178765)) (node (node (lf 6241361933) (lf 131956832010342) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977629) (lf 8117360110635189665818) (lf 35738221977629) (lf 35738221977629)) (lf 15906676963) (lf 3342673)) (node (node (lf 123705863905425) (lf 806232304564568090) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602263833815416992) (lf 891816091318714404) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2023669) (lf 131951865495580))) (node (node (node (lf 1543626759) (lf 6862999529118679597084) (lf 1543626759) (lf 1543626759)) (node (lf 15906218149) (lf 936825693675831308) (lf 15906218149) (lf 15906218149)) (lf 6510272597) (lf 139104127525053)) (node (node (lf 10182981046451145162756) (lf 1008916279371497518) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1515671) (lf 1062937480237678606) (lf 1515671) (lf 1515671)) (lf 1843297) (lf 3162395)) (node (node (lf 990895282853224588) (lf 1117024664016584800) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472861) (lf 8191291202118238208026) (lf 139101174472861) (lf 139101174472861)) (lf 8121016421) (lf 3211625)) (node (node (lf 55528894341157) (lf 806234503990509600) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 891816092124020784) (lf 14027399367) (lf 14027399367)) (lf 8389566517) (lf 1008901983707070510))) (node (node (node (lf 13490266265) (lf 1080981568782778396) (lf 13490266265) (lf 13490266265)) (node (lf 4228259887) (lf 6493992581253686394892) (lf 4228259887) (lf 4228259887)) (lf 8255135771) (lf 1153061708849987774)) (node (node (lf 466969) (lf 1117024661063794740) (lf 466969) (lf 466969)) (node (lf 12953526453) (lf 1062952873400696846) (lf 12953526453) (lf 12953526453)) (lf 70925010313249) (lf 3178801)) (node (node (lf 105014166282395) (lf 806234502648332300) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 7674638256163890004000) (lf 12953575599) (lf 12953575599)) (lf 1639370194860933164) (lf 3252619)) (node (node (lf 1026919682631073957) (lf 135802974928932) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 778319) (lf 8707854091473201627184) (lf 778319) (lf 778319)) (lf 2089207) (lf 136352864796792))) (node (node (node (lf 11543904397) (lf 9371954882630858309662) (lf 11543904397) (lf 11543904397)) (node (lf 97318524493969) (lf 8117414146134136815628) (lf 97318524493969) (lf 97318524493969)) (lf 12839492374438441861148) (lf 141304359002353)) (node (node (lf 2214830107) (lf 1135039060378615872) (lf 2214830107) (lf 2214830107)) (node (lf 16845873339) (lf 6936696432321592819738) (lf 16845873339) (lf 16845873339)) (lf 1013431976714698912) (lf 3350935)) (node (node (lf 10625756967207516209176) (lf 98417296834574) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691421873) (lf 8117504229121800667168) (lf 106115691421873) (lf 106115691421873)) (lf 8523702319) (lf 131951999082526)) (node (node (lf 11879653543) (lf 135802975125564) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353743) (lf 9445723861019995635772) (lf 132506252353743) (lf 132506252353743)) (lf 17114833147) (lf 1144052853481914492)))) (node (node (node (node (lf 286727) (lf 900806797361922076) (lf 286727) (lf 286727)) (node (lf 59927477755949) (lf 999913472794427443) (lf 59927477755949) (lf 59927477755949)) (node (lf 761941) (lf 8707863122861712195676) (lf 761941) (lf 761941)) (lf 114852675792886373586534460)) (node (node (lf 1204243) (lf 1080966176693501996) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 792718200033984526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 105784551419033653416149022) (lf 3293453)) (node (node (lf 103914654638235) (lf 138554572865660) (lf 103914654638235) (lf 103914654638235)) (node (lf 33538661785629) (lf 891816090647625754) (lf 33538661785629) (lf 33538661785629)) (lf 134706081079461) (lf 3178845)) (node (node (lf 8265006124671624773784) (lf 1112485875318915098) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1736904) (lf 9445579732637779984420) (lf 1736904) (lf 1736904)) (lf 2007219) (lf 131951999713310))) (node (node (node (lf 1630343) (lf 1080962877084827676) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 1152998479010840588) (lf 103915728511141) (lf 103915728511141)) (lf 8120885273) (lf 9445872513899808129212)) (node (node (lf 10268893331) (lf 7084387492795500675124) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 936838887815544846) (lf 1466519) (lf 1466519)) (lf 53332690051105) (lf 3326235)) (node (node (lf 52229017165851) (lf 1080990369707769956) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697948) (lf 8707863086577828479002) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 197920146882600) (lf 3244397)) (node (node (lf 88255274414894044026257412) (lf 108862388985888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 647179) (lf 8707709976285125509168) (lf 647179) (lf 647179)) (lf 16712114357) (lf 1116991673299042356))) (node (node (node (lf 109962438312070) (lf 1080989265364287516) (lf 109962438312070) (lf 109962438312070)) (node (lf 12819243183) (lf 8117306059743079727116) (lf 12819243183) (lf 12819243183)) (lf 14832853147) (lf 70927023841377)) (node (node (lf 1269787) (lf 9298023806540972556346) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 122059079008270) (lf 12953526441) (lf 12953526441)) (lf 70925010214945) (lf 3326257)) (node (node (lf 855771900802187414) (lf 108863664783372) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325087) (lf 9445525687243228184608) (lf 12819325087) (lf 12819325087)) (lf 132507057873125) (lf 3416479)) (node (node (lf 11342766215) (lf 1153019921904435236) (lf 11342766215) (lf 11342766215)) (node (lf 14966989007) (lf 9445795912016963928112) (lf 14966989007) (lf 14966989007)) (lf 1056889) (lf 131955757809750))) (node (node (node (lf 9961448981879698046982) (lf 1026930677478359080) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390276241) (lf 936857583540109324) (lf 97318390276241) (lf 97318390276241)) (lf 139103322218715) (lf 141304358772929)) (node (node (lf 4093878299) (lf 1008923977697722454) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 8191075029336124031002) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1153045214430625952) (lf 3522881)) (node (node (lf 88521357598865) (lf 13287972878) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557171361) (lf 8191345248612301635616) (lf 106115557171361) (lf 106115557171361)) (lf 1648386739695894574) (lf 131956428505155)) (node (node (lf 828759099802173604) (lf 1112503469786923068) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 123709085524113) (lf 990906280519106640) (lf 123709085524113) (lf 123709085524113)) (lf 17114816747) (lf 1080949682676662296)))) (node (node (node (node (lf 1204359) (lf 8486258964412544385052) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 1062963868517138483) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 139105067049149)) (node (node (lf 14161207443) (lf 131954818514988) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 999883785980035086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123710025162911) (lf 3260687)) (node (node (lf 121508719730843) (lf 1144052857240010876) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 8707709964190497603610) (lf 139100906021045) (lf 139100906021045)) (lf 1892455) (lf 3293533)) (node (node (lf 1335331) (lf 108863664898074) (lf 1335331) (lf 1335331)) (node (lf 127008023044231) (lf 1062958374717325348) (lf 127008023044231) (lf 127008023044231)) (lf 2056419) (lf 1035920282936459304))) (node (node (node (lf 11342585991) (lf 9298023790048298139676) (lf 11342585991) (lf 11342585991)) (node (lf 130304812916909) (lf 7674539165976971395084) (lf 130304812916909) (lf 130304812916909)) (lf 1549304248956256280) (lf 8658083935)) (node (node (lf 10671546515) (lf 8265006135112823734324) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 936845484885409806) (lf 1368215) (lf 1368215)) (lf 70925010329681) (lf 3211553)) (node (node (lf 52231030448159) (lf 1135043461646352504) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362592315) (lf 891802896910549024) (lf 4362592315) (lf 4362592315)) (lf 16846266603) (lf 3162479)) (node (node (lf 125906229436579) (lf 990890335050367008) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794255) (lf 999907980739330096) (lf 1794255) (lf 1794255)) (lf 16443547861) (lf 1008911879311720512))) (node (node (node (lf 221195) (lf 1144046257217454108) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 891809492638236684) (lf 35737416622121) (lf 35737416622121)) (lf 14698569883) (lf 70927023611969)) (node (node (lf 85232590957988797898440714) (lf 1117024661466447930) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622825) (lf 999913472794427406) (lf 16711622825) (lf 16711622825)) (lf 141302345490641) (lf 3522869)) (node (node (lf 999903581619609750) (lf 990890333708189708) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325151) (lf 8191201133424225517600) (lf 17114325151) (lf 17114325151)) (lf 132507057823917) (lf 3441023)) (node (node (lf 11745419399) (lf 135802975027248) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 1062958376327938108) (lf 184724396580942) (lf 184724396580942)) (lf 1153058410315284664) (lf 131956697333860))) (node (node (node (lf 81605370723245044522893318) (lf 1144024267790204968) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8855234388183685070992) (lf 1153030365654286348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 139103053717661) (lf 141303956250817)) (node (node (lf 51131384569883) (lf 131956429357152) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026781) (lf 6936714446720102334490) (lf 35738222026781) (lf 35738222026781)) (lf 15772475619) (lf 3260747)) (node (node (lf 123705863954577) (lf 114361222430734) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115288670369) (lf 9445732852826087604256) (lf 106115288670369) (lf 106115288670369)) (lf 141303419117745) (lf 109961364504600)) (node (node (lf 12550791331) (lf 1112518862949941308) (lf 12550791331) (lf 12550791331)) (node (lf 1008921229322158224) (lf 999920076843630684) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9372081034554964132026) (lf 9150395792063801491480)))) (node (node (node (node (lf 106501) (lf 7084324429206577840156) (lf 106501) (lf 106501)) (node (lf 11879686285) (lf 1153043562411065438) (lf 11879686285) (lf 11879686285)) (lf 1108007568553951430) (lf 141304224522429)) (node (node (lf 5704491033) (lf 1080987067414741036) (lf 5704491033) (lf 5704491033)) (node (lf 93696104730989123072213014) (lf 108862388830222) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9371954918371161194654) (lf 3195157)) (node (node (lf 121508719730829) (lf 1080989269256601686) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 999907979262935066) (lf 106115557138589) (lf 106115557138589)) (lf 135255434215590) (lf 3277151)) (node (node (lf 1368227) (lf 1112510064575086618) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789254) (lf 8707800041680603316260) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1859763) (lf 1008900884195442732))) (node (node (node (lf 13490266247) (lf 131954818383900) (lf 13490266247) (lf 13490266247)) (node (lf 130303739076749) (lf 891800696545083404) (lf 130303739076749) (lf 130303739076749)) (lf 8255152219) (lf 141304358756543)) (node (node (lf 14429642887) (lf 1117002670831239220) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 108864268107790) (lf 8120639541) (lf 8120639541)) (lf 8657838173) (lf 3195173)) (node (node (lf 86441664369572614550798358) (lf 135799081385996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 8707601881097975398432) (lf 4228341791) (lf 4228341791)) (lf 1941613) (lf 3342703)) (node (node (lf 810742502202319010) (lf 1112485875990003748) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1695823) (lf 8191291214212866113584) (lf 1695823) (lf 1695823)) (lf 1040503) (lf 1144019868133081152))) (node (node (node (lf 1206988891270258698) (lf 1008916278297755678) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369129474381430828) (lf 8707655913298387664908) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 68725718605853) (lf 70926620958785)) (node (node (lf 981886983952629915) (lf 1144024269400817728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11585104751533025091634) (lf 1062971565098647566) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 123709890896033) (lf 3391803)) (node (node (lf 53330676293661) (lf 1153019920293822476) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862567457) (lf 990900780410830880) (lf 70922862567457) (lf 70922862567457)) (lf 1080994218402152620) (lf 3309953)) (node (node (lf 1384489) (lf 1112518862144634928) (lf 1384489) (lf 1384489)) (node (lf 184724396580942) (lf 8707800054874742849596) (lf 184724396580942) (lf 184724396580942)) (lf 8523849851) (lf 138554572406908))) (node (node (node (lf 97317584773261) (lf 1080990365681238056) (lf 97317584773261) (lf 97317584773261)) (node (lf 483379) (lf 9445669791436188024844) (lf 483379) (lf 483379)) (lf 1135028616763703452) (lf 9482770504547611443392)) (node (node (lf 33537319477261) (lf 1035953272043389028) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 8191093043734633545754) (lf 68723570860085) (lf 68723570860085)) (lf 7315693667) (lf 3211601)) (node (node (lf 106113677893777) (lf 135804450734094) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545776) (lf 8117360116132747804708) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140753663295664) (lf 756690508969213980)) (node (node (lf 128655344124076) (lf 135803646296144) (lf 128655344124076) (lf 128655344124076)) (node (lf 102157552558725185994768402) (lf 1153043563686133854) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 70926889492573) (lf 131954818351128))))))
set_option maxRecDepth 524288 in
private def p25055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20da693c7bf0f6e194c3dd46a7850a0bba211c5cb08451a7635380a70e961a7268dc35b04bd34661128d178336080267ec105021229e2367c6e70d9d33b620085a2906f33f42a4472599da20da359c7250d651c56207846480db01b438a4ce388ca340437f472d89fa10341ca46e38e5a1d3437f406d8dc601b41e58d2c8d3f1d3434f406d80da338a678c2b306f9338e1e383cb159d1b36062880480db349c03684d1077e0ebe03e8cfa82c30314053406d8dc6349c6838d170bf213442248479081a11f40728ce306b60ebc1d68d1919e2007c65880c50d1e1a2434584fd0e421d343a386cd0d6e1a84131825f02c202b40ef806d05160a3469e8aac99c717e4268844908f211f41df8d1b0822338c0b58d0e99c713442248253077e338c24e8423054e0acc05a8d3f06fe021c0c94d418e8e1a8269fc3bf09a2112424e8ce30bf211e42008423016a128404383fb0cda064a69ec19b038534ee29d83bc9a7314f469a4d37877a34d629d85a29a671a9c3a586b4994f11246534d318e0e1af637386bc9937172c64d4d2f8c062fe2696cad10c0e2b32695c35b02c9344e1e283c1159d1cce1e18d128dc71b8c38ac3cb157d1b8e1e186e30e661c52688c4df07ed1cce102820f1a0e2fcc04080668e2b1b8c693873307960eb41d58ad10a921cc439d87151a5234445664d2981021ca2688c1091a21349e1e183cb1595349622a80de9a470684101473387961cca690c0cb03d6014268fc58b0b2e18c2687c4df19f70ea41fb473395a2343c51246e38dc603ec68d46e38dc6083c68b46e38e6633ec68d835b07960eb45688d0d0a922ab4398873b0dc60a341894cfb8e660f0c68d807d19f534760cd81fa99f70d6c1d68bf30a921cb4398874d0e761b2437182630626077c145828d19f5346e1e58a9e9a13066c0df47339a12341c1d783ad1a2e152439987210d1e017c68cc3cb1449345e1e58ad09a2b12b42334d13878e2fc2688c40f08d1343e00f8ce49a1b08940334cfb9722066c67d4d0b88aa038a684c10501f628fa683c20f041a29d2682c6e70d2133c61d78cf09a07089403546bb8e761aea680c74d0e2133fe26583e099cf1cb43a68ce699fb1cc4620846699f708940df4cf98892128267bc4cf07c133d6081846699e713241f04cf181fe017a677c7150e761c0c1f04ced9126018c3de4ceb87c2098c674ccbb0e09339e37f83e099cb0eb46654ce38b96171c2524ce18b96171c24d4cdf8336007266ec2ad0b3e147a66dc11d0329336617280de99af03a465a809319391ab639d86ac99ab066c1014cd3805e0e941ce4cd183c23122667c223199b066c0e04ccb997e0172664c22f04e9331e303821902161524614805e998b128c38b4cc386da0de415c4cc185120a1c00e4cbf9852152265ec4bd09962dba65dc7210d9932e6383871907b20eac2324cb7996e32e425884bd182132e665b8c070952302a65bc4b3099212fc6014cb580a6007c07c805a9967013402582d5019932c600f80611852151a251c7210e65127e25183b7093d32be05c84209907171c1a88c828c8b171c322431b863617b43154cad85060b2c14c4cab823a1052654c2a705460562653c4d508f91bee37d83b4994b0174651c3d918b71a4437387068eab171462d45db8b8a176a3a9c74d0e59175e16c85d6870b0d2c33683848dd31ba43aa87529943110c09e80d4993f05fc1c14c9d81aa30b43434c9b8802108a64cc71b0e961bf2377c6ef0de21d4236ac7490da914860e885208bab17142ea4c978b8a175a64ac5b10aaa18a20aac5b102a9324e2da829a8daf042451c46858d0a1b5a648c5c70bce1902190c28306420b1c2da8298990b1724642429d85060a72647c5e70c55323614182c7053105562aa862a82a3054415981549917058c3448c898e9a1ada643c5c50b5e0b342ea4c8589e21482369c74f0da5320e2f986449903179c2d14c7f8b720a6a63ec5c706aa191a63dc2850b8e17cc2d1429785060a5a14dc283053531e62f082df84fe0b7a63bc5e70c8531d629c8c73833607f2351c73b0d4518ce22780dc8c5f18cc2c4862e98e3172c05a8401084131be2e285ab18a531b62d8863118d7165c28a4c638b8a318a634c5b30c61313e2e28c4e98cf17240ea84f90a3d0e1e2c4859908290e0e1c382a30705319630d868108f2318e16b85ad0bb1318647289370ca224e2394c11b00c919be337834b0c891a0e341872898bf08fc0334c5d85620dfa62dc2d30bb531662e282d70bb5315662a82b30c8d1c9e396874d0e4d315e118806698ab171c21085990c81148e0e8852298a70b5c2ec4c5185b2176a627c2d90bb131360ec84f10a3d312e2d585d298930084104805d188f0974622c6890e9a1b22621c68d18831cec38a4c3f8a720ef261ec57507f530ee124807298730f3c2744c278042309c02ec05300b930de0418c348baf16a42eb407380aa01ca61ac21f00cd1d0616a81ee8db31d3c3a046d1853e1b443aa86d8986707a40264c318d0e1a4e3a58692985f032415c4c2d8e961a9a615c6a90e9a1a52614c7330e421a3a613c1ad184b1a2c360c7470d81308e282854698430ee41fb4c1f866e09fc17a82de983b0d442f982ee983706cc00e4c19816a108c49083d1005e011c1ce4935926a14a44404c1783a2147a490c0b50841170e2e085c31241) (q (ReplayFast.packedGroup 6 0x36765328d9d1b3e2e2410480851751367e0e482050a220e440cd8045038136760e48bd113de0e940178d9707220e3c0268507182e366e39d839e9b330d3435347598a1a158c2d983948d671acc3ac86388c5b16cc3164d97874a00bc0254d95812603c406a40b7857202dc05d801c9b270e945e8454b8bf2152a6c8c6bf0359363e2ff854c99131a9c6444d8d871e362e2db85149b1312a42324d87804606c439680aa9b0b17fc2a44d8389fa06b26bec09301a92f7e3878464839307245328d7d17be03940324d819aa201226bec1c900f229925efcbdf039201945324bdf8392299403c81c914ca2f7c6be810d1622024c29980671b022e240118bd1074a00bc0258391071e030427e840d0a8e029c35287348eb70b7c3ad86389b0307241128a649afb072453280791af935fe03f8c349afb0724532820500cd35e607a805e9ad302141bd818c839307245604d6786ca27b636f86ea83930f2c0e449e9833200723adc6e10eb51d1e2a483b308cd1ce628585130b45117e0bc804e83bb03243a741c98e722f6c5ef80530a66077409481c90e8e2ea4108824900ba017c03a80090d2a1d4c37a845f0a911d1e08381c90a66014c4f4872b0e8e017a4f4c12919be359c58841c9825214cc02989e913da1a1c0e48ba91ace2c4407a8cde9acf02144f589ef028e05143a78bd11aaf00bc6b44cdf985a11046bc80d48e8f021429989eb13de081410b8b8903d2066c0e084fd0a8a17fc5f0837b0e8e337c13a41dd97be1ce45ed89e913da07745d4821103923276083805e909710ec37a41c984920844299868f0d0e32742518cbb0e7a1a4c2a4825d04be1d742b5807300ea17fc2fd81c906760b0431c8027053e1d5a0eecbdf0e722f6c0ee884b1aae041c02f8085042e2e240f482171712066c10281c1037e16e46b38c8d019606326abc1070d1a31046ab4d77881a11926abc4a71aee355a6bdcc2d0882035c6bcc0150db935de25384db17c217fc207846a9aeb11046b9c09301ad212e5ef80e502fa0604425874700bd212e07284a717be14cc39c8bdb0d1e1a342518c41109615242ff8be109b6355e5ee843b0e29212e0c0817d17be1d1e10b8b8917a200bc2b641dd8e722f6c5ef884b17be03940ee8d568adb07a402441dd81ca2f445ef85330e722f6c02989eb13de1a3c343868b09461cf46a087470a9217fc5f0837b010a00bc0c980c10192032c00f840f014e005436e843908762f741e884a10c6a18fc2b685690e9e0ae41228517033e07723a3c74717bd212e042819106f62f8431781070bfe12fc4254d5780be1d1e04289eb13de081410b8b8903d2066c0df81c10b7232b40c9804906d6355a39cc7470e7135c6094814b028e2f7458884430e6d337e05880cb06a6337612682b88e93084439f473995821d2439f8739025235c43438cd78d261d32658c5cf11451ce65ef87491ae21ce45ee8c9d0e7d3156344873f803e017239ccbdf0e9235c422484d50492315425086350eba1ce439f86890d36328602e800100e5327634386930d1e1cf4029853304921d7403980750912004436e4c5587a22f4260cc13d0df21d7e00680708ebb14cc124856c8e9f079c0f682b88e9b092403a474b805e337a3a4cbdf042235c23a3c3cb15811d1602b8cd68e87014c658473b8802306239bc01f19391be602b8ca08de3171c62a42dd84fe0b7231cc5bf0c71034e02b80d281af015c06b40d580ae035203ac05500e90a3e13e828e80df0154037407780aa01da038c05500e1016e029805a80bf014c02f406180a60182370c6f10dc11b9e3a486f8853f1d2414f46e58dce1b92362c6e70d891abe37386ae8d4b1b9c352469b8dce1a6a37ac74d0de91afe3a686be8dbf1d3c36f47218e421d7a1ffc73b07fd1c6e39d875c8e1b1d1c38646f78e961bda36ec74b0db91c2e3a587368e131d2c38d45858e8a161237cc7430b090ffe38583fe8def1c241ff43b58dee0ed237ac6f507691bce37c83b48dbb1bcc1da429f8dba0a7a36dc6db053d175e2e285d68cef19dc3aa45218b921482657c409195d31de2e38c7685af0b5c2ea466f8b8e19ba628c5c518a1312e2e28c4a98a717146294c4d8b923132291c5c90a4519062e386408c93171c32446438b8e190a2ecc5c50bb1174e2e285d28c8f171c323409b8512026a14cc283053114962e485248a3b172428e4c178b92305a28fc5c90a3d24862e58920883f172c20f44218b961082212c5cb084916562ca8cdc98eb089c63a45c38b7a170a38fc73b0e3d327602980ed012632740304d7197a22ea44f780851ada35ba0f9c01b03e603826b7c02f074a0e44025804d071e104c208851509e230641cf4d6d810a35ae01781e91ad30e940264d6793d608140cd81c1037e16e414c4d65843607026b1c1bf0b7232326b0c4131abf144c1ca4d5d8c6e24e26a2c44d1a89356e2e787dc8d431d1c35080a68e7b1c8439e4d598c6e15b26abc3771aa135562f682009aa300ac6a84d5380f21ca26a8c02d0571353e299856c9a9b01fc39446918d221b9c38383da9a9704443194d498b6218aa6a3c60708cd1b6614f85850db21b6a6a2c44b0b45348e011828d01551aa63a686a8991314ec691471199121c42344c74d0d1130761428c1c9a87112423d4d3f8be21912696c6070a910bbe142834f05dd20de1d683ab0c0e) (ReplayFast.packedGroup 6 0x310c2324e67994632d2732c02f07351bd621d83c10de9398e25e83d89cc303a4108805e9ca71a243498e5300b502ee05d80b10095397e31b8490997f32fc0304e5d88aa052424e4e5b9aa201326cac4411b2939661168e578a72080272ac40f1b11394e00080709ca30384727c01b0401393637f8e4b8d12392600f810700b5391e025804d01621d3a722c2e501c127be3238641054616242ea41d3803a33040e982b8921317a42f583bc920705bc0ab411b823611ea47fcc6f18c60e4a353c0210a0a27ba14bc5b50bda1a9c151834d18ea0a5a43ac651067a0d92438c33b06c921be47f887510e2149c43748ff920614b429588fe9207242429489029c870f141ed8c2900e519162f386449a2b10ec68a4e418042085c02e4e3f87860f6a588c10116222f6a71ec3570c9138ee26183d69c7317e423c4e378222113c23d4cb99a0a32e271ac10100b538ce22780e09c63310423143b59b1210ec1da4e2f88f214d629b85350826364e20885a298531a6c3834bdb898a0f62362c6c50e692f4637e83d696a7186c23c4b1198b6016a532c70507b527be2a38c2900b927ae22086f48d8f097403a82398d261b1a0e4cd9317a200bc4f78391071e16dc7168a65047203940358bd1005e07245a989eb13de039c07e8b1117b6113c20881f30b46007429e82ed012a0ef410180df07a20d4c0ab4e2d89ea13c400e839f073a0f446574e2b89a611f2714c3d118e1389e1e8839c9c4b005c0274e2388aa055a710c38f073610442104ac188a62b0270fc45308a235ba61dc3cb1875387608a80649c3717fc263846a9c3311f423d85b30bd2168a6f8c0931be117ce2f983510c8508e65e883a5071e0e442db802f0472105470bc401080a0e7c633801c9b6b01ec6da4e1588021052709c45908ae35be283850d0b452f766808da0876b31041da4ba99b4237d434d8718847327ac4f7823917a200bc1d28391071e0e74209841109e235142d18ac18a7a0ef238ec6a90e3908e653281c916a627bc1df8bd107a22b045ee8135018a12d411c8ba90492058c6fd8074847301ec62b8067047235ba708c07b1869383e27e8c269c1b14cc2a34bdf888237c42578c2d17bd382e2d8851494cb29945604e098d4a1c626e8c539044e37426e4c19b1b91381e21481629c0b10242114da1895e3682701c01f00b5380637085849be304bc22180d49713377c1de4a6594ca007c5c44d33888204ac06a8d3302c52e267008a6517122f6c0e48b530202016c3468c410d761a2c6a084c1081e03142328163087204a46f84e0197122f6c0e48b5314ca2c443a2c44102561d126f8ca6503922d4c5ed8101024e37c26f9c019038537c606e808f02c3103c0b04b8983922d4c53280f91be62f446c981c916a629944f589ef1b36007c5c480c507220e3c283850d082235146ef85a30c2638046f88d410d161ae40308205041215845d48573187e2f841e884cd17ba04d40b14e0193de27ac6f98d93072214341c784111bbe141c6a281c916a62f440628dff1bde2f726ffc135096a37f66fa81631bf71aec34b4df98096013c0f4808c9beb0f246fa4df78126029a6f9cd9314ca37cc5e84df5826a01c26f9cdf3072137c60e48b53001a37c26f9c1c916a632d43458d4101f2007c062802f071e103420980a7011e007427a874b0a2930c60388c3100b537c61c7840d02c135960cd8d649bdf0f441de4ded8d1232d26cec1fd040207341a6825083db08b403541c99b3a07b40e4806a9bd701e403241c9839208b40f64de9847e01aa6f3c6a30d1937966a086aa9243082402e44fb834213ea39bc13d0e6d208e12681fc8d430f2409e807483db364c5328d9d039227ac4f783911b360e3c27e8b89081a00840f680c117a2079c5d4820903c2208c5ed8107193a309c34580130d41208e01783910a1a141c1c784111a8a168c3098ca708fa24840c3839f182e01320f6ca650392364c6cd8b89071e0e4428684fd104607b45d4820903c2309c0cb8bd1005e00746b8c405082907b65328d9d13d627bc0428051009607b400c8d5106d606346b8834f06a608140fd48238392364c6cd8b8907221434283838f14ca36744f589ef082235142d18613194e11f42708be11896173c5e8802f1b2e013c04281771752082441180ed162218cc6578c17073d208e42985571045378e270847c9bc3067c00e4ddf8a6e14d42d14dd998ea066c100834d04a20a940e68dd89bbb16e414e4ddb812603b437c4dd9837e070428782989baf15cc30d85609bab0214288823303d20e540e381c10b76006402480cb0531374e6a285a30a6e0ef26e8c55f0ac6186c2bf4dcf88b20bb40704dcd8442157a6e1c3c91b85372e00d81c09b93089c0e04dc788ae168a6e2c0ed1af9370e09e80709b3b07246ce8dc180f236da38ec71d091d367656081c917a229946d38b89039200846ce80e513de079c5d4824903c236fe62380609b4f089c6d34dbd8d1201826ddc61b0ab936e61d28d9b8a220e420f3c085005e0e946cb8391071e013428381e70a3e366a6dbc22d00cd01fe03f8db58472019a6d9c511072936c61a885f30c9136be278851e9b5b10042104d9d840a36746d5c07900cd36a627e855e9b4f144429c819b0eb207140e08da585920a626d1c44101ad368621d8464985f032c6174d89887636226cfcd0500b5))) (q (ReplayFast.packedGroup 6 0x3e3e0068c3a85b30b642ea4f8d84223e2e5ed8c5b1e51392e5648e4b1f0f1bfc73d4e4b8d12392c5d88bd903ea29b41d28b8f0e7d392e7c38b5b010a392c5f389fb17b200bc0f383a51ece01341c8841303d238b428a4f89878a398a725c1f51c9629b27c3c1f514da335e6f68cfe8f17132c78141f59f121e2c564807d03920f1403c8b5b09960f640fa8b1900f22d6c564812b00fa07241e2807b1762335c37e4f7983be06b244ac3cd07351e2e0fa8b19112a354c5f38f791f063c145f58f4509521e2c0b687c29ef307d458c88951aa62f9c22081c9097a2b241e28deb07b2039437f8d010e2922565ad88950392132c3e184ef00ca11cc1c7489596b607d458c8f83159204ac3c58151079e0fdc26881248d5b3d943568df083eb07d40868b5b15923e1c0e4811517ce0f145ed87070d7a3e247bc80e509de03143e187fd02ce01ec03180411762225412c886c9f130e945ec4f8783ea04345ec8ebb80fa00bc1e683a71d753e1605a839a9f0308b479d41f5959237ac5ad8f8303920f1474e8f8303923e045f3806500f62ec4035844f159237ac5ad83c50dfa1a4c124807517b204a409a80df17d607d46f74f8380fa01927c0cdeb16b613141ea845b01fa07b46f5857909de2122237c46f07793d961e08f649eff10ec2334df181ce37c27bec23f0ac53dee0738df69ef304540868be7098a2d6a7bbc3cd07460fe27bac5ad0ba53dce10b8ea09ee311241e78c3e9d5711941e08c411d553dbe25e8f6d9c92041c2078cb89ed714e40fe4f69879a0ef27b3c3a5071d3d9625c83d89ec70f145ed4f618d0e3d7e3498c3a9ebb100420f4f5b87520fe27acc505042e3d5e010805d17db1a3c2518e0c971f08441048bed1b362e3a7aac20900c137f609a8dfc9e0b0f3c78249e9806627a27a9c0b501993d463238c8306960cc2377c5df0dde21d2305c5e10c153d3e07680f115053d362dd8cac8ddf1bbc3044f4b823a3d0a7a4c5a90ba53d1e32886398bbe18e27a2cac9027a2faa612c693002201c20d7cc25035d3d0e30f847c8b5f0b242dc81bb05350b362d782cc853f009c014829e859b0b342ec4f418ae618742b04f3f9bce018279ec6270ac1325e25383dc8ccb199464b4f3b80fa019a79cc5cf0fa50b4616880cc9e6f0f347324f3584c6311402f4f338b5a313a0ecc1d904a118fe31f814b09413cc63e38f2f98a231640284f2d8d361c8a795c1d103dd0c8e1918382847301d411c825e9e53040402f4f27852207ac0df42c184ba0b0412f4f2584522232791c2071a353c8608f8f069e3f04540354f1d841a042c02f49218042248278dc6fd1c7d39162278e449e33187c2bd4f178c4a168a789c449079e3c4a66cc44f022e336278ac3c509863b9a789c4d109413c4608280609e1f081c76b4f0d84720972034c22900d13c2e1ac832c9e1308ec0334f07847601aa782c4d907ed3c0e06281629e030bac0fd4eff9bda0f8277ecded07b53bee1bd85789bdb37b437f48dd8cae237277cc01918ce0e7277bc3cd074e3bd6017839c9de713c428e4ef183f63bbe00d80e09ddb39341ed4cdb81c6006c0fd43ab9c961a520b2c37119b501be09581650d6e1ad4354869300ea01bc1d5800d01a9051604a814501b93bae0818d2a833307940cc81be9dd3310c02f4ecd83d2021413d450f847a14e476645098a1e14242d14ee799463922740c4ab1d013b961ba83710afd3b8e3038ee18a6632fa192c3250c5d3b7e1e183dc9dbb0b940ff4edb844e345a76cc7570c713b5e1ad82629dab020c62b4ed3888203ac06a4ed1820612bc21d8d469d9f08a40334ecd83360b941004ecb89a20fda764c21100b93b1e2798ec59582168a757c3611d5d3b0e283850d1a8a11e2760c3ad042e151a75fc21119c93af61d1838e9d77012c1cd80b51965367e2338d9f0e313ae604583fc9d6f135c2b883f49d6b16cc20a4b538892134c5a94e699cd2017a759c28d040e206a1efc4c907bd3ac60798c189d5f13340b34ead8d763aae38183d89d53328c02d4ea781f203ec53543e987360fa4752c3d109d93a8e1e783f69d43017474fc6890dfe38fa74ec4cb07b13a6e6f980489d330f141ec4e97820a3a3e10980609c4f11c42d9862891270d5c323488d823e01aa442c4231c4e108240fc73907290c2e185830f060222ba40ec81d1106206c179881e9107207417b82fd1109207640e8883060e2232448c28505063a3a445c11d066105660ac889311160bcc448415982b2223417f888482b30be41848882816702c40ac40af816602bc00e4e9584520722749c3c500e53a4608e861f09013a3e08e83750c3e0cba746c1e110f93a2e2588bd0983330b434983c918311ab635687029cef1a4402e4dbd83c20a340d846a18d4239dc34a80051b793a2605c801c9d0f027445e4b838b760a6a478c219042e2de2400c801175e084c5c14801841a08245c6479d8f3e1e7421587a28ff71fec47887fd08562002478c42f085a23e23fdc8ef0ff610d44784e85878a01d2741c4b11d030f041ef4a498422082c1078a489cff1a143a848518a56214273ec3c5156939ee1e283da806300c41ce4e7984be01b465d8a649cef1a84615cc2b0df139d66a8804e920321cc480852d121939ce2078e6a9ce314cc1e186dc9cdf08442a4449d82521272736c079009539ae0838e491cd3) (q (ReplayFast.packedGroup 6 0x20aa0e9c1d303ae0ae2778c2e51de1415e17280e29a6b113c08e82e51116038430b86250036026469a82009aab35546cc50558d7e06a268ac2210ac1180e3018d14a0a704bc54a4fa589a23e92828c97112e6168a827c60308d5350e2688d42a09b03a459644d981161362825cb7101ea2bc2824c24f14d9411e31385629cbf0f2c221813d1cbd411627e9034a0870a0c14381be86cf093c1b38274a08304a412280749c8b045c7224eef85ca3b740fd83bb1ddd4036141900c9b9708bc08b8dcb0c650c4e300835f0625349e31a8d270caa195c3e94efb9df609d281fc285050e080a81ec6011fed33261b88cc899270cc4649832aa07717fc7fb4ff19fe21a3a81cc5b9195940de017839e98670214619503583d235920f1c1e3049a09d2819c4df08f940c62998544a05f04140e4502d8876118a815c3ed0af13f667ec8e3e98530f1473d8c2900e940a61d98462a04f18043ef50258a661804665502389fa333a2e0c3710b8119fe2e285c70cfd40861e28e76a03f052408782e51a4940760ca80b10321405e2bb9016a03717e480cc6350cf9405e0458ee288b311640714ee389c60ff26c0cc2f1b011706117827a8b7f042c77145698b7e17042b44e07889e045c23e4427884e381a7bfc4af1efd3f360888fcca02b0dd4087818ea027041c2ff8cbe909f14b44274c47988e3b22804c3c32011404608e848098b7316c71f500f84122e5a62dcc5b1241403616382b8a0171a4439f50098a6615aa803ccc50a992f461e18bd0a00b1b8c1eb5003841e181c2a6466b8cd631da800c33503e20cba1bfc34706fd3f5e0628fd68d971aec3654fff8696191a7fec28d03513fce02b8ff29c5711247154ffb841e3fe63038ff78a661522666c22519993fd626984788e8f083c30381030e8d3fce2208e70900f201c498842f123d3fc6251854c9fdf025400e4fed854603327f5c3c1176d3fa62628bc49fcf33a412e4fe583d6079415c4d1b841e346a532c73d14c93f8e27388f69a5b083c6964d7d81ce35f27eec4411fb91b9637287349fa33f442a64fe1802602aa7efc1151a053f7607584649fb702c404a86329fab066c7ea4fd99ce21bf27ebc0fb02cd3f56172822303f51a766f880e701261a727e8cfd104c53f4e114811300d53f463a986c89f9f04547e6c44f01bd3f2e17283309a5738641de4711820612bc76887111a553f262b5870b0e553f1e1b883349f8b0eec2b04b55820e04145aa4fc3846e189c2b24dcd8a7237325bbc4ab09862dda7e0c5c907413efe11b8f3c9b4304046d04fbd8aba0eec23c4fbb888210ec5934fb985120a140704fb5967603d45714c118972133c60840d781ae034c22181409e7f13f47da4dc79e7e02aa22cc4591b8d36661008d9903f93ede076805a852f071414b8562892314e42484fb58a72158a7d9c3bb0ac53ec637f8e809f5f173c21b4fad894e3aa27d5c627023a329a6acc3c71ab13d4605880cc85030eb414041dd810a0772377c6510ddd3b8e10c8ee29b7b008c6de4e2d8b2238b2699c0eb1a6535ee02b8d7a99bf015c66f4ca199223d42441c3c519410c2e18588828e6f110c39b46a7842e1a9a7a3c3c31c752f7e0758bde998f014c663473b8b961cea31fc4db0c7d23c610888f092070d4c48146f787121bda1ffc38907fd29b61158a6c9db70cf47a34eb7879e3ada767c07d1d9d3a462708e90852f0c5c14b4d7581e235d2657c5391db513ee29d84fa97070b2c5c147e7816a326a2d5c5cb195d0b5e2d582d68fcb0ee42b042958b460a540e247bf8fca1efc32d87e69f5302141b8827a9f4f00bc1d38f92987b022c61e4fa5879e30f226cc3cf09b230f27d1c44f022211f27d0c0891f213e7e1a382509d33132c74c4f9d8c4e2d6a6d1c0871f35326631385390ac1159e21d848e89230b9472780da850310ec25585671d023264248427f850209fc6d14f9b879a0e9c6884f979aa2012a7cac4f1182d3e1e22484d508f53d163448f869c9715c42b04e479a821ae2352c6a50e0d37f6041806698af01ec62b4be7874a0e425f0c3a907212ec65608c70971f11346b74b5b889e045c23f41dd96b6012c0ee804c96b700b40158c2f0e9e0142564c14915912c6610e82e1049e07ea564c455021e0372536c53913f30b840ff41f59c962f841d48ac9071e10340fa8a6d13f2021c0448b5b17622e3c00f80f9018a0184343868b0d2635047c780a693f3392c5f089f9079e0ea40fa8f0507ee13445f38b1917d7049c3c24bd9887639aa4fcc9f917ce2c645f58e5503ea29b44fc8be70e3234147244b1983ea041c53649fb842e01824fccbeb1c962f841d4838f03ea29b44fc83b7089e11b41fb8b19010e3d140768dfc93f3392c5f083a9072207d453689fb13f23e5c00b8bd901ca03e40768b5b1632021c26f8f9507fa11f406f8555028e391c2bd4bd997d6392c5f083a907223e6c5ec8f4515922c6409a8b5b02223e5406f4f9797d63e5c7cd8ac917b204d47a28b5b1a962c625eccbeb1c962f841d48bd89f37392c5f083a902522f666fe80871a220f345ec4dfd83ea29b47258be10752007c1c7840d16b612d40628ac91bfa058c7ccc00d0d6e1a7c0534f95810e137c7ca4f979c962f841d4839103ea29b407280f901da2d6c58c808709be03847cac3fd08fa17b40aa4f93811230ca7c8c57507f1) (ReplayFast.packedGroup 6 0x32d26f1c61b1bc504360868deaa16f04143a150b387220e3c2db853a9d3b092474e45378a6e0ee40178f67138a10041cd50b1879e0ef26f7c4551bdd0906120888ca15713d46cc475f8d521a4c3af509b87a24256017839d1f2a013281fc3a91e0940461d48e229d9714542ce84149cc714e429dc53b0a2901a608c80689cc337ec3c54e23879e3b2a70ac1491a9537ce627867a8e8f13145ed86ff1a021d4c3a3483197ce362c7b348298786398a27cc1131e0d07560ea84f90a49209e2d68e14903b14445f0430b903a0c2c418882705ea20a2418c30505f620c2685ca6701e228ca5eccd270fa927166b78be6930337cc027496d8a2207024b4c1c105923f946a88fee92cb03d402d494981e608340304409881202e404d494192822524854896692932504143828505120f1473d86ff0dfa1a243498949216e390c0388245025240fc0fd83bb040a0874071805f138203cc4c54949929209141438285043607ea4a4ce7b0dfa1a4c1e282870512426c03949419ee600e23c9c62720211dce088909488471bf4731403f840a1ec201cd09d0072281a01ec1e104b900e601c803f213a271201cc941078a259485680391ca641b201cc2ad0542068c0f7894903c200e41d285a1055e108c2c782a10bb20a1c14487930f32007401e842f0ee525964a090ad0722068c15682a103de25944a481e110e6155c4d549499a1625224b2ce5312c70084810494192c626044b48d0b127a00fc4b3894119a100fe6cd8965007e33024b2c287050614440e14963a15a26024a0c2450f7b14e481f455989562f6206dc7bd128225b406d82491279036e2ac89411c4625944c0821121561bfc344805f1cc2039406d8962a157388c67f89649c4725b4124894092db250412987b1040a25b47118e9d12c9414637f86fd0d121a4c4414e9d9c8600048104e2389960f846f6896d8f7a251449e83c512da01d434986fd1d3925b649e812b1c451eae84f814e8ab326c42ac403b807600722acc7bd12820a1c1428caf0a72080c1228559129633444e04559928225b41ad825305560a841be87bd07aa156404687aa8ab325044b6835b1356094c15582a106fa15643dc803911b5395e1438539050a080c15582ad04a1394e10289aa92db25b44d8c22b13570a1c1428e5692db26ac4a087bd128a08348528e9f00bd1ef64a082530f7a25b23c5c0e70f151ef611487b1855a0aac143828504a207ea3d5c28505061eac3d882ff0f7925b668589411362094c15582ad050e0a144b6909d04a207ec102859f0b36163c2d08e53049241424b6c941198200944b68e598492390a729c35b1cf1342e14382851cb1281618482f9116508fe11f90b0936342744d84991876611a24a0d0a1215642cc4a0859f0b42163c2cd909d20a125061e28941132204ac0748e9913471bfc72986fc932f04a43c549919282265c343899101b6039402d805f0042081484e90a7138926464d18e411316429c1178205132203fc02f49978d260f141428289216e01c46fa8129213a265a4a0ce111281265e4cb8d0b140942d611890a6928342d41e289411c46036c07290bb0d2642e285dc6b50f153ee67dc86fd1ec542d609583c5216a42e603890b7804a330285ac69309962f42859d0ad21413ee63498c2d0ebd388e0948285051224f44a0813501c611544ac40db85560abc142828901b6388c7dc50b1850e0a0c28881c4a15742ac70890a08f9b181c3e650af80f6019a855c9652142251485690ab137142b614382850442395a855ce7b0dfe1a2472089a72153086c8534f7380423dca853c1e920854296072810701da26dc84a8986a147007c75450a1a13a275284fc117212942760178cc0a137009400e40398072330284cc3d509cd425e120806aa12b113c7dc400b80160044738454b89fa152c23c50938d6a058a778c1031de1424630f81c8a11f1a2437f8cfe89ef13dc28f508d8c66045c0e44c07980e12bc6054ddf843a377a7d8cc4308d51c6e2918ef318ce0702381c3b708fd198e331871b0e051bd637a8fb0a11708d403350899c1a421e25187051c7d38e66b0839509fa142c2a28d451c7142162628ee6a1070a34110881a971f112c5c7508185ca0cb2189c0fb051a08543008312a0ff15cc277507d899e0f5a83dcc9112213fd62ff90308dcb087476e431386261b942a64ef18c0e11aa6efc44f022e3bc26e2cddf208d1a9630f8ff4814b132c06283d70d4a029238ec4430e3a371283cc107193a41de6218e54a0eb14145c94e8f80423a3a839c7031d011c8e2b98dcc8d5f1abc391507199be1c3a6ebc3b91bad41be00f8ea0a0db008473b45998b3218aa830c50520c141ae28280f920c1029601180fb051a0292834c0b5084906be082828d035e01824a1c6e31c191b0e4a1894105711a8e35186c2a0cf13142558a42962703b4589504d82024132832c37b09c20652831cc7f0659381e3138e06a0c3085c82fc5330e853c5e30b8f169fb7045c7ed4c11898a3042263c4c71805417607c80ed15d115462a88478831b32a40c64907921a241c29588729f5f13247d74d6383d2066c6b19034834b06942974f01a07206fa769c24f1e011d7e095875f1da5416e82d80ff02162dc282dcb5902022f9244ac02f074e22527e1c11d06e208dc31383351f8616bc7d45059856e0a94066482b851a)))) (q (q (ReplayFast.packedGroup 6 0x2f24724868d18821aec3458d41003e103407e89e113c6058406284c1082a023c04980ad08d6058c0b3859d161a04a4184845905ca07d235ccb4f171a01f4530801f01f20ea45d78bad157a35045e686b917ab04d47814bb187462eea5d7c3a9071e2af4062840d014e00346ff8bcd175b13441e783f4971b2f841f883eb071e27844f1841108262d5c2bd4a6b812603bc053460f818a3dea306c01b01c5160e30685830c1d22d619f8c78915f0c4418188ae860b0edc1dc85f685eb0bd41868305116924ee5358c61127623a25c5c16900fa0224524880114a92dde01783a51b2e01346388b599f2a40da5abc5071ba52c5e1d28f6717ce27142098e2d0e721452563c3a5005e013a535c6352191286632a8c9293ef007c7db4367843a0d9a0f1c21b03c51246115849093eb13145bb475d87961d7208dc4d50235240e07c90a4816302c44814497817a125a05cc0b91c0922b601c8a18910719fc632478d8776386238ac8ad18fa24aa223c0c51bfd0f662608e6882d305a40e483a9071e2f842db89f713ea2f5c1e6802f1dee0e6c2788f950802013c5d885a28463350c06941f98b9e3cc20f9c4bd0e2905a65eb816916b200bc1ec8f67081a132c06281f314d63a9c00f8cb521721a2c0948d411ef6029c58b808f089e038c00e81f91bde034c09a8ac683e72f5c0f9807b0462019a0f9c3d9078605a45ac8baf03e601ac08a8ac7088e2c5a0f9cbaf040a0f645eb8f670822104c4fb89f5005e2f9c1d28e2d1a8a0f0c2d1816916b214f41de83d101a62b1c09a86ad04922c5c3638e1d022a0bb40ef8dcf03e63f3c101804f012a240a1eccbd702d22d645f283d90dfe340407e878c846308c4860478d874a0e3c206802f17ca362406983d10736100458a43d9878605a45ed8b5882d30f645f28b5701a612ac5eb8169110629aa0b4c3a5005e034c0868deb00f239b458b816902fa2b1c09e878c96af2f5c01783d1074a0e6c20e83d9162b3d9c562cbe713e316dc20a488391060f664f883d901a62f5c1e889f713ea0e947b38be7073a104c20884f11d8929a61e883a5073a2f9c2f3909b1f2a117c65349f1805e2f5a1ecc9f107b22b1a4f8c3c11d150f662588c2d1aa629ac1e08bd707b21bfc34489f1175e27ce01783a5186643024f8cbd713ee27d44908b8d1ece2f9c2088ddb0e7e1ce458b82050a7a0bb468b48839ede2f9208dc44902350f261e480550d261b740088df48fd3135c069474d810e40fa073c3dd081a338a069c74d175a039c04287e901a629a44f98bd51ad6079c5c5821717d1039e5ab80e703920f0c1ed80d31bda29a23f4c0e70392034c5348ac50eb7007c810474d81a629a45ea874d1b7227c23a6c0d314d22fa410880e703921d3427e8e0d0e561cd456286931a0a0924441474d97ce2f521a0c2091ced034e56280d30fd20d045d6824901ce072406982051e361a4c3858c3b2012003c012800117aa145c1128be71ece0e945c584fd073e3834638872f009e1b047bc4341843e034e07381c90786034c5f48db500d62eb4033807916ae0d045f18115162a111e0958e610e990d066da8bad01ce072407283c317b61bfc37e869f0d2630ec000800d02c1034e07381c9078636ac5ab90e717c6019c035807b01ca04545d68b15012604ac3a686950d321a4c354873d0dfa034c6be875d20fa111c1a0875aa1cf36ac5ab80e703920f0c5ed86ff0dfa1a7c349806700f62eb4872cc3b00020034871c0fd02c13b2e06c8d188ebf1bfc3af86fc80973e0c79d8be10b6e0ea4026804b037205f47948ecaa1c3167428a50df841606b2073c0e714d201f45ea90dd87522f841e690949e530ff42ab83909cdf089479d4ccb86c207d24f8cb8b19a2092456240e793e2039c86e8be90422203c299872b19961a4c0008c3b1589203e2998e6e81cf0ea4562839109fa27c44078b5701ce2fa440e8b8b041207844908c270d0e003c7af40e781ce2f8c4f8821117da3ca2407c3a901ce2f8c04390dd17d217fc0fa84e3101e0fda86ecac513e220745c58f918492334261bc3b90ab927c65d6808913e2039c5ea83cd07463ddc1fb857709d127c64f88c3714d138862ce858b082927c6407801f01ce2f8c083840f17aa039c5f1808b074e3e9c7c8901717162fa40fa82170bfe12fc7d8806081cf039c5ab8da317a91fa61168be88efb0f2c3a640e793e22c54562812b018a039c3f48163094e1df4407c3cd17a91fa60ad86b70d122f5465a8ebb14d11df606289f1162a2b14095815b02a2039c3be83af02411df63be87e90086203a4f8c9f117a9382e26e83fc9b5b01f470e45558aaa382a4f8c9f113e6364e1d1844f079a0ef40178d931c420e6c2fa8095017a038a6c9c3a307223af42db84f31b25125e24b8daca01f084480750db8446345a86cc219041a2f3a865d0c92196237a86bc5cf121943561aa864291e3005c026480191e22002869c3530165434600c804ca19f041c83050cd869a0802865c93b18c1432663090c91277195449d50c98c9a239a49dc65b1275324e326865311c50da61518369069a324a786cf0d00e53c0e25a8f02a0ef39240839076a18f12ec31b878d11261f526d0cda102022ea438c80011a0a38d2862c22900d5430e21d84b11ce543065f383a5005e42fe7168830a17b15fc79e50bb818a42e607c8c8b9916) (q (ReplayFast.packedGroup 6 0x20f224ec10501de1b5a0e7c71d126a24c20e5c1cf0395095619c8254819f17fc3c640358d6a033c5a180350e9a072201ac7ed019e2d0c35a8ab30d56295401a89131cf61bfc344849d0b622eac00f89f700b62c0407283a5029238546928ca7032202e41a285ed0ce6190c24f45b18d5616c224ec6ab14aa033c5a1849d0d69244e3558a55019e2d0c35a849d12260f542be87ec92271ad43558a55019e2d0c55980350f8612f45d58449099207d473d86ff0d12378c0728e028fdb00d453087c4893b135424e478d8b9e244a35aca61006a2e9c1c88b77071d1aae0678b431aa600d45d3802f162a0e947b38be7009a10045ac423182563064849416ba1362dda067c78d14aa033c0e48ab3078a3bf2067cba7019e2c04118816b1756274c4e88d92819f08c406980cf1be108c60b58bab006a278c71140cf8f1a295407480cf02d62eac0ad86ab1a82048400f80c501261ad4053812f081a08c235ac6ab1a821e3452a80e9019e05ac5d5815b003e03140498121014e10346a180d3185a1ad4781478d82d62eac01a80650f1a2e9c1e683a31d7a11cc1fb478d82d62eac01a8065022a2c040e484cb15661ade09583c51d5a1e2a0b5c16b039200d486e8ba682d705ac55945b19ede29520b5cba7005e0e940ad80351b2e013406082d502d6034c1e88f85019905ae07e84c5087604d40b186b7071e34046bb411b97ba0f1437f8bda806b046c5d580350dfe1a240b580791c9229520b5c11b175600d437f8d01168603f472a80d314c20e3c1c885b7082a10045d383d11cc900d655980351686021c0e4811b1f122eaa01ac5b114aa046c5d58ab302b602341d4838f081a3684069816b103a05a41e78be109fa04044e989d1024e392434784a303362b047fa873903ea101426080c509ae007401a87ec8b632acc08d8bab00fa3d8c0e4416b96f2056c559811b1756274c4e88059020200840468e3517c20ea434784fd071e128c2068da101a60f3c0b58eb71c3e049c0fa8f75077a173c2a7885282d705a45c58e0c82372e9c58681c90236034c55e8a55096201e45f38b4309fa1ab45808f1f040a250c116816882372e9c5f38abd14aa2c340e48b4f0236104422489d313a2104c1e883bd02d613cc5a1878d0b46132c08a85ef1dbe2c0425087070252154635e878a823727444e9844907a20ef42a881690a62046c1ca8479168613cc2d884cb0a2a339c71c45518a6a15441ca4b4f87a211241de8b0d13a6274426984d503ea2d0c0628b4f0a6a0e3c1ca857f0b9e010c625880a969f07d458681c9169e11cc1c783950086160462585cf10152d3e0fa84a7169e103476f87010e1a3eba5a7c39508fe24246a44b0d957a01f452a4abd80b22af40438be107520e3c5a18ab3081a104c208801f01f2031458680d3162f04d46ff8f991e052c364e989d108920f3c76383bc957b29540e489d313a2023455e8ab301a60f142588ba714c22f9c7b3802f0826104485180e501da2c0422781451c5a10842d190371f2a2b1c0c3816f08fa17b47e64abd974e0e941e8844913a627441c8838f082610441de816b89aa11241dc84f30f1a168c0b585ef094129a669d878c94c30e945d349ed822a07b224ecf6f175501c602a86930dba01c421c849c93c70e8c5d349e18102317a2d4c5d3189616a42ae492f826a1df20e5c1cb0039095612a8c1f13da0d8a471c5ef0c81231607281ec903f0f0c5ed41cd839a09420d8c739103e168c2dd81c4835714e40ff40078362001c0d545898b1231aa43fc8c505e6238a43ec2d30bb11c7638e887d0a4e21fa38ec52d0a5624ba1cbc5ab003a0e5c05f84248d73387c5c444ef878a3ee216bc0e500d505867388bd0814b2e342778bc9014a05845e18da3177505865dd86b909de2f241c7841308220e440b08a61003e02944f089e3005e2af47168d450b462ddc16b871d206e3e545638179030e11f42fc86170c2607d45e7810521b23b8238ecbcd09de2f2425883c102c2298405284170b56352c586813d0e390b5e017817702de2b1c16b8f950ff602f444246b9871e10341c8816114c2007c052874d157a2f0c1e286b914d204a40a48b0d012603b44fb86870d161a4c6a08071014e2eec01280c107a20e747ca804e94d302942778bc90892135425083d117751ae605289e313c213bc5e4838f08222eec0178a69162d13be22d84ef17860ea45f0838f0b6e10542008f37177513be5d78161814a354c6f5810d17920394586844102c22f0c0f98b8d071e1034052810d161a024c6f5811903ea039403c80670e2635041128d23170905860528d5300f20ea41c7804b005e2eea052c161178602945308cd7169d05860b08bc90d7213bc5d886b917c20e3c5bb8bba82c3103c5a780a514c203e40b08bc3196a131465c416188b605823ebc12920ad05860528a61169e0ea45f08161071d13be5d88e22814b029435c806507520e3c27786b900ce02945f085570af513be1fe83f908e630e2052c6b9169e2f0c2bf80a51792131427780c5081e201447b8919008e31441c6887b124e14b43eb40a597862d3c35c8e1d161a024c032811f03ea0f0c03380a5044a2e125ebc4fd1287250c76f4baf9ede298235cc6b9171b0e945dd46b9969e031435c8391189615fc3ff9059008236bc48346b9969e1ae41d48be100fa0e3c53081618b6e) (ReplayFast.packedGroup 6 0x2d044d589a90c4617e429c82530d6a020c1728201003606840cf845906a6094235ac107003e110425f8d9e8c430814104820d0912143e2878296891314e459a8563135a14e40cd8d55038b14e46398caf069a066c4d589690389111e29c8563208e188459a819b12da36940e24083888e020c57286c315c612245788211041e28c457386b51312261c574874b17ce3d9c202873889131b0c2448ae28d87020c5728447040a08245188f3b15d6082c5788a8d078a081c573888d15da01ac072853907b61bfc680840f1b1207cc5778439077a0f4457446b58a7a0b9c68c464988060ef214bc539195e066c28882968bc722a463e8910888f111c57885330bc62bac57483cd0746020c5728be11dea2a3427e851704920f2c7e48e0c888f178c5758a8d0c922b8c2238d9a8c930f2c041864915c9178e54683c501062b942f18ae30c9307843248f0d04ba003c00086c915d21afc6c18be68c93020c1248ae48bd7338c1eb45e39d3e178c39f8a308bc7122404183d5044a2ba41d2857d112d175671887308b370924395873509460a7c38586cf0e0a1d7412f86571dbd020e0418aeb1c7e166c571808315d638445188f7315e226244c386ff0d121cfc724820504262bb457385390baa411c3ac8af31896141c57484c90b9e35141d288f91d4a0ef22eacdb51462166c571820504263d04573459b8b362b9c11781e903363c9c2cf8ac715d1167e05780cc8b37315c518801f151a020c57583c5020a1a4402d44899b722ba211ac1052145020e57483cd091228c404183a307ee0e3c0338065046a11cc092458f97c213c4418448989122bc4299858f0d4e2b8a2c7cfa715d1122624483cd15d112262ba8989130e14e41108dcd077a1584283850d0bd6168c2018ebd15d1111e1d18ae884fb09f419d86d107010d2e1a58d3e87db0d4c05b43818b4e0c2414742d98b5a0b6205fc0bf1d110abe2008884855b101406c809a855737a42888db30a6a11dc7be42878c9618dc83d4285879a0e9c1fa4283812634ca136c53307961bea135d0a103f7427413581fb13f909ae097803f01122f841d483f9071e0ee41e78cc1004a166c1558649007e02241fe859f0b1e0a842d082af0bb2105426f84dd08e611c4066805103d214547df838104d6432c4c2426b920600fc3c486b5137a111c50f421f888239ca0fdc941025d053e0bf88e6825f04bc7088953011204bc708803f12a63ddc4a7412f81b635fc3de403f825e00fc10f412f843e08142cf859b0b1e0aac1508287055e0a14141826d0aea15dc2ca86430baa178c0a781a30a2a12244ae895f0d860ab40fd8201128a09a413583b9077621bc19683ed0c521eac0974489843e09b42ba814f0912163c2cf81a30a2a0a842bb85d50556166c3218595040a0a1c1428217144207ec134826b10de0fb469387950fb614a43ec414f891209b42ba821f040a0a1c142814f0f4a27320a7c26d0aee15d42cd858f0f32053c314448984da0a842c785770baa16542ba821f040a167c13983f120861454437414f843e081413685750aee1e6424482ad0542163c2ea82ab0b36190c14382af050a0a0c84f81fb04d209ac821832b12ce053c4e789a7131611d40958d270f211e6610f8205050e0a143d285e3043e0814143828505061b0c196826b03f5178e136821f040a37f2136d0ad043e0814143828504da178c456821f0f3221444a0894690a3087c45682170f7b42744a747999392085c4a946c38d86085c10c89c08d87251c10a894a855b0dc415645e3843e081414382850f4912262cd858f0aea15dc31542ad8b36163c1428283065a0cac08e8628843f1e642cf858f043e15d415690a709110ab63cc821f0d8615d42f1421f855a1e643de8953043e1e6415687bd215e254a3dec2ad0f321ef485489c88f7b1e648568f5911591e96821826903f51b0e10d879884db019c13681fa894313f484442ad8f320ab484e8941129d0ab63cc90b5007214fc06d859f0b1e1454428412f855a0aac15082af050a0a2407184a10d86256409786370976219a3ccc7991226165477b89d48f331e6448985951dee0ab415582510f7a281a3ccc9130b2a3bdc4f18249055a0aac128879900fa0ea43d2479994aa14cc3cc4a558e561cd47af8d05000201744a749e39226165477b897093a714cc2a3872b0e6a1a4c6828c3b000201722f1c59f0b1e122628a8be0867b09241e58f0c853f0f0c299872b0e1615a439a86cf0d2609243ae8c3b00ea097c160833d0016122414f85e31db1177e1e185330ad21a4c124875d187601d412f82c10bbe0cf40058489053e3b624e8c533210e34b249ac68d188207ca489ce570af9215e1d1839090a3354c42847998a8e13f45f04797878239da3cac7990f2e149c3ca48518b1e168420a8394909b41441ef46b98a1a1ae238ec02d0099153e5a5871d169114ee2a7853a83ff398c0ff4461908a212423088549083164c20a483da09a412a3f6c01f0fd9205e7a78b2c83af37840cf81d703f52056227844b0135204e25f84a915111fb60838e491bce02b23c6c78d102a149c40b478d8a5614b442645b18b622102101c01b04051c7625784ab168d1b5e2588cbc82a70d240a946b590aa193442b449d893a1ad40838b128d6b127468546ab98ce40da33cc5c50b8e19e2339c85310a220622d8c8130a56))) (q (q (ReplayFast.packedGroup 6 0x3b400f80f901060da414b825304d61274240814b010a1e542eb82ef03ea095426481891e710bbe240810501da03e40418369052e0394129826b003e052c2eb808506e20bbc2e389a509922f642388f6713310bbe14b80f901da020c1b8825304d60bbc082836901ca12740428c2f03ba0e945908f7303c62be2177c0e5020a03b400f80f901060da414b825304d61274240814b0f2a0dac12a83c301f203b40418795052e0394082836904a609ac24e801f0902052c31280cb010a0bbc02e86890dfe0dec14d821d06d60cac1a78c9703210dee042837a85df0dac042820505de0dee0f485790b810bbe14d82e1065509560b48a9103ea0f1426483dd0dfe1a2402e8e41040a2bdc2bc8ecc8297021432584e120ca187c1bd86190c22064454882ef0f76052c1a9835701a612c462787d30f6e1e9c3d987d5204217442f282548903039408280ed01f2020c1b4829704a609ac3df8565010a13840c8848120ca104c65380b306ae37ca2b2c0e501da03e40418369052e02142b28ca716463d9c5bb8be68acb039408280ed01f2020c1b48297093a1e5441e85648f7f0dc41b587bb932607741d28b0e8acb02142bc8d5a893b12743138fab1f860dc411b8335111615cc6d882cd010a1e5c4d285648f2f173c3df87e30ca21eea2b2c1e7164512764c981e7161d0eb66518920852f127414b83690f2a03e40768083003e041407283ad09c215942708b0f16421b441088797163d15962a3847d0c3e205c0b445479ece10442098be7005e0e941db844d0732427471685a2875b16042b28a9904223b243f7868f075a0f0475f84a30a8e17e427e8ca717ce2c7a2b2c83d078a15943f78b310b9e132449347ef842239da2b2c3c5094e1fbc2b2883d9eea312c1ca47ef99463b222b2cb310b9e24341d28b20893b0a5c1b4879501f203b4041801f020a2c2c01a8a8f20423dcc1028af51ac2066c79385d9093a02942c085cf121a0e94581449d9ac2066c79385d909c2187c1ba857d0d010a5e076801f020a12745808565040a082414b8af68acb4084548449d81ca03b407c80830f2a0da400f87ef0456189c24e8fb30aca378c2bf449d9f5614fc01c883d00ba1a2437f849d1d06268224ec6270a7e00e424e483d8a22189c104898d09391fbe07c80ed01060da47d5862701ca1e5429f8039003e263c58483c109623294102849d8f3211fc6f1853521790da6076810700b212743ca8b250fde007c1b48b07107a2cb46cd8afd0722334410481e109fa0914613819704563daa41ecb07102f3a7c7644369820e03b407280f90106016424e8795164a1fbc4cf899d03ba0da440b8f7315fa066c58c4369933a267c0ee8d9b046e0da453647ef874a2c723cac1070f2a03b44cf899d07522f841c783871c4216dc2d18401112a2c723edc6930a661b740088c3a8f2b03e407680830f2a368c549479581ca03b407c80830fb6021c26f810517c20ea427e83fd1a2218841db90330f2a1e2401a479581da03e404187ef010e137c1d48da3071e104420f90171e5e1fec06080f901da020c26f87948fdf021c80847db81f203b4041810501ca1f6c6d18b208fb7368c3ed8627161d1f6e26f808720660edc67d47d98a7208ac79e47ab9a8a34aa1ccc5cb0b920e623d2c227052d1e665c78fb28f2b022c3bb87c3202e3c148348c510f8210ac3e3479181163e6a3c4c6271e311c2e2fc880e8e070a9c1518156859f0b1c16781c28df70ecc2a2456f840a36a2222c4451ae512460878490891b18dc6ac856f0766145c2468417206d1b462248f4a886f031421b46c3895610ec75546b5a1a23c0402846218422274a223c2211bae30fa203c20b00690efe29a8dba874335542b040a1908a20bc05087ee852b1ce414a41ff80662914102806b03fe05a41038b3f1e7626e44dd82530afa2a9c1248b630e960e945f38f671152142c2898c4d080a168c81b853d1d9610220ffc033148a08147e9808300d6039408f8b7108823cec5b58b71097a33bc0f94033842200cc0ff8be716c50e16204839a83ff0844019820d02d2082459f8355137226ec0ff873916c60f341d18ebd0802100c20283991ed227a427b41ff841208440198b3f16d607fc1088033041a05a41048b3f06aa26e44dd873886ab14f417390da83ff07fc1aa874b16c50d565b88099010620f4220893513ed07fe2088f6716c500ce106820904a608142238539135600cc28885070a1a26a459a8b3903fe0d5459d86271a8a0ef42088703077e11e4072801f1f590d5628889ab0a720d541de83bf166e0f441828b3c86ab14444d48e1f21862cf2182c4ab1dcd07fe2888b39135214344d585391ade0b9c30a81ff0402067c1c2835516760c141de86b908722cf474084ab0dfe3404232840d1ece2cda1aac511135235bc30a850d16ae0c16182835504a10e1629c8511135226ac6b782e70402006c30a85610a1a039419983311b9e0b1c1c28fb5060a2d5a019c205088e0834104851100650e761e78451077900ce59a853904a60e846268b37079a0e8c1ce8ef9006608041708250874326a44d585391ed606ac00c8c6705ce35bc1d08f69166d0e861db840707422cda244c61d1c95111e10285390ac60814104820d088e188459d84890a7217e430e8b410d863b7435a80828d8718841048205041a111c2448b3b0c3a) (ReplayFast.packedGroup 6 0x1e64072852520b9205e5a2803d147e0f0c40b4843807a3dbc51f41c183d207021dfc38d077d07061198db30a22104429a85630c260702071c2e301c5205e019900a8fcf0b2c2cf45df8bae09d20ffc9f516e500f60ff8c350079108e0498c2b1b8507fe03d803d968a108c792842316a22a7c01e8b6303fe0f144d7859b207a3fdc1ed87050dfa06b665d873d0bbd00f65a889b3047e2cdc10381e1153e092419e803d04ba003c0008cf30d922d9435f861b035a08b479f47d5808a3332211cb4508461f52333c7e707b5108e40b83c316be2a7c02a8b6308461f6c2208666906f103c2f54817a12e044c0418b5f1c7e1f9e37f85539a02154a3eacb450fce205c4d78b510faa2d7a40bcaa3153a274455347d58faa2d8a401ce0901551f9e54f8b5f105200f61248b510e0a32ec6d38b37040e00f23f1c6ff0dfa1a7c3498f8f01551f567fd820f0b351e5628281e10f291f4e396854c8f9710ec2558467188241ca07bc50501ed1f2634f86bf1b0d1efe3898d4100090e8629c83a08f772d6c04147b786ba098a3d9c10b1a8d1eae3038549106e40123cac54d000e0c2413141c18382071c0ce85bb0b450b262dd82c905351e1e0e88c848ef735047f047739b1a0e423a8c5b719d91d3e44a8ef717c218647ca8c71158d03de30380f6815b2fbc2548bf08153120c09a90c6800b02b400280a88e77132c754470b8f6a1e1c17e87ac86ff0dfc66a46df803e1b7a376cbe109fa417a375cbed00c10d462248350831f2f840c786188dbf028c03046db8ea63832369c3cf069d0e0618483808da30dd43404691855231fa203c215080d1a162f68d188cd703fc10c805e8ccf3f4c0414609854e33c21c0c5a7070239fc30443378226425a0ffc20f03fd0b7e19b8d6705bd17861a68cae85bf178419b82f905bd06be01181ae8a4b14e429240ed823a03b2332c2371e810aae26986d0847f08fc1554625861a22ba2d2c01f0b49143e11e850e8c330ea41c7404b8102012a0d7c213035d18363b98d348c17007c80945e59e52019a2ebc21b1ac5169610c90248b33081c6de44f3827a020a24fc229183911461528c5c87030aec1c041a981fe1272009c01303510d46228839113e20e3a18cca3701e229e2144c1fb0e9d02e62d280c901960a241e88391071e166405c8413080a026c08881491f9a329c24f8c7b0cca0d4427883190cd60644020890685130a240648391071e1664209840508920ef404d8ce109e604443d545a589aa16661c8838f0b6e35c22c1cfe51cb50d3e224841308220d3a2c0c58d0b31154e22080f103e514ee09484908a5b14e4172822b0c1a0802292c2e504563942229c4c3209d10c61af8fd683330a9414c81988407154c85941db805e076c29240e1840603821bec38f0722103427e900708d10d96108833d0492000462343638ea6340426185ff2052361214fc29f1fed0ce60cd82231e4d0c663338c76860f07ac02890d1059606fa162c02b1fdd07c62c18e7f051d063e7108d8a82df0a946d7415f922a057c46088fd0bca237c47e843111da16ec1658b83058a21dc2968905036e10ac30c859f11e605bc0bc840118e2063c653841482bf245447e815f086223b20afc91511fa237c32f842b11e6172c21a8803060e100463887e707a2057c0f88877058b01043e441f1922a1694162837d0a562414488890b0b6e13c401f8c4d0b4622ac22983630dda1b5414781a30a760ef20afc91511be23f421a88030cbe10ac47983070b4a0b1419c86d30d0a1bac3a881f102be130442187c90bae010448b867b10ee182c0fa825911a20c6444c433984a60a3c0d181e110ee0b54795873a83e3237c21a8803060e197c162887106ca218c19c8337115623443e4816f0b020b5443b81f104b22262183c3070612210c48b85d7886223b421584770b66175a30cc42b11e6013401787e68bcb10d440145d7882a10044794581886a10ac4018f5311e50d8e19c836286fb14b448a431d858e0c741be418f8b660d64253818f0b0223cc2158c4f122916062d987e718e210041e88cf908291596224847c893b1a4402f44818db61b7c45a437b8a22157a1b4c0211d2d0d3e5608d3683ab075400e432f86b603fc79a42ef876e0fda07bc44101ee0854803846684ab434c0c84189878a32920a5c9271252196c47040ed89c23d0a051c795029603b40c4810503920da407c808301ca028c59583750c3e138412a82ef0cf60b34115833485df378c2268fab1d220dd430f84e11c7a36c40c7832f111608f45c14297831e32a42ec425596520dd430f84e10afa14cc34082cd066a1a9c1118afa81471e540a580ed03122c1408281c906d203e4041801f01ca028c7d58b291d921a3c251870b194d028e3ca814b01da2c9c259864b03122c1408281c906d2173c41e82550c4e2ca42c08211124e228c23883291236028c46342558c96052c0768795031220f42e78255164e192c2bf8fff1ab909561b4814b01da1e5407280f9010604140e481890b9e2c6c325883d074a00bc2a3847d04aa01340c3804e84ab2f9c32585af065e320c2bf8c6083131e540a580f901da020c4cd8b1b03ce27ca0a5c0f901da020c14b80850312365c0728105003e0da4129826b0902052c12a862502ca11c42e982ef0b9e2c8a177c7cb013e1dea12ac0851b2e2c3a0c4c0e5020a)) (q (ReplayFast.packedGroup 6 0x2fc2318cc091806034c1368a7b0c6217a4342426d8a66331a01bcc09006e29ec4478f59173908a66018bbf1812230c01b80d30c0e083c7fd88a50e5e35043608225120a2e7201bcc090a66300c5df826d173a082c0f085051c1a128c1148fd300ce1dac3b4886b11423eec3798045006e42fc399426d98062efc48984f916d22c9c7dd8ad702a204ac3b3877d0d3609b2461cc090a66300c53d8f59173a223c66380d2911f29ec5df8ad706ca18840ef90228c6318c46348d5e910f088c3d046578c6e12cc32b48339d863ef2410cbe70e1305ac7b3465f94ae41b45bd46519276062c467464d8c9624a432b86510c9a1d5449346578c9624ac7ff8c910cad194632586510caf27bc0a546039fa60a422f8c8e30c8217c41de448d8e0a1bf439e870909190da61c187bb11c10c3e07c89a28603132401089d085fb0da4621860285f70bec410888705fa223a17dc2fb061e0c0445942fb90660bec41746539092234c17e88c28c4b1894329865f0cae24e2329c62511d2194c47240df821e037a32ac8db121a195448848fd996e139431247ad8f6a1f7c17f87ac8bc3236c4d588bc839b31d42f081cc91f71f443ee86530fc110de26084368743089c1d041b7989606da25bc64b096d16ce2e385b28ea3172c3a8404b8096186246ec0f916a923662878da6891b0f1c24647db80aa1f6a143c483050d07c62d381f0865f0834197427d857609f20b5c38d02d509b602a826c8b1f163c77b4537874a14da025cd53009523560c0817d00a123365fb8b1d18322b32078c10701e1156606981c90d862f4a279c0a301e1133e01c89fc898f00f45ae44bb809a0c1c6a844ad97662ad44e78b4486df295c4cd8bb481e329c40788a3485b72ecc52b85591769057e0af82db1432237216dc8fd11f6193447c417f82fe062c23e41ff83fe12dc25684c716d10a462799053154107ae0f5829106de032c16d440b924e233449441c7802e102a0dbcc8718b2071a05bc291036e02da0ffc1ff180e2db2256c4bb095a2d9a25bc4cf13ea12dc5b7454f8a9e12e47f448cf8fba1f8432687de8ca324ac494865111c10be63dc87b505f21f7a466c64d1255232e0f582cb009122ee67e81c88cb71f7c3ee865b0f7122e630482d085e70bcc46688b905fe239a45bc409003922c62e58fc090ff1fd4451842f1139213e427887f11a9213e427830905fe232a427c8b105f222da179ca0511920bcc46c45b38b663202312c92b124e195447042f59032213c429415985ea056431288bb05f6233a17ac35905ea05620ffcc1103fd0b1e1998331058e31fa510c5cf0149287e1ae8cea93e71324052464586ae19124f8c2051ca61e624f5c205193227324f4c20920f1278e1ac901893ab173c53f49d38042103c0d749d1841206224e7cbb509de2c0a3d7c28d0f5d166635f8598939b26bc5bd820d170d270600f89bd841a40824d7c213135d26ce6388ac703de0a9c21045598ab22eda4d7c209006926b621d81090bd526ae184890e8ef7042c7478c431b1116ee14e85bb0a1a0e520d7c28d06d206bc3bd868a8d47008c14685990d4602aa401c40f1005072e0e581ee80ef1a4c03b44f3826a13ca3e4c7c90d9126a600f8f10817f02fc21247a5821e14920cbc1fd0abe065c70743d982020f62324c6490829071628887a5044e07121f7c92707de24324d3ce130779269629c837a9343086439f499f8432084401a499983d226624cec19b16320ce47ea82c519b9266e08580349333021466441a9841a06a2186c545061a3f5a04cc44f045e045c6e5863301be142c00d809905d206c2366c0430d99264e30285030a892646255902c931f10940cd80be84ef3bec13b45df8436177a4c6c7f3008a1ffa21bc40f086d262e2e885cd0db1262629c822b1db9261e2648f38930b20f46ad496d8dfe1a243a449698c3613847e286791c5e15824b3c4e11c0d0d06010834092bf1e6423f495d8c4e14e41e987990779256622780ec92970a34082800485bf0be416f4947a03e028a4a2c7531a02181c69681091321180e08586029283082401084c3031124d67268f888fdf007c3f740d9833631d4657834d01b20074016825080271b2435f80130f9124160f089048f5f173c3d749178996226248ac6fd19ed244e08c8f069217131401e490580460424103828d0026081c1468d869207046486248f380f23432476c07918bd0e860cd83a091bf0784792816911be3c3a396c1e11e1d0d8e3a98d8f0e5a0d8a46fcce919fd234637d872d1de121466678f4d1a790e0621f83808df7181c37d8850915f113c45748c1889e30fa45ac5390456411a457c1170a4922ae40b8f2501a5101e102888d080d22661ad83e11a623f5a442c0c50fe91eee3dd80a506be00d243bc21d05ca336a2a8c5510e0d21c637f87071a021a7c35e846b000a0c240b3486f8416219e265894290c708547fc48518c0e33d2422c5390cc9210e146840f018a001240bc35b1fad183e011860e8f770d6c66541c180ae27aa01ec03d147e205c54f83c51366036c4228b3703822d8c81a821b033613f4285884316be0f6c84486ff04321a243a98b5120620d542fc829513ee10443dd41c1908a2cdc40b89b301b6210c0e08b5e908b00f451f8a9f078a26cc06d80211eb22d8c4218b5f1cee0f6c10282130dfe2d44344862700b6) (ReplayFast.packedGroup 6 0x29ba0e7c4fd044607245378bef015a10ec8018cc50f6506d60238c6f037221fc0b7c21114dd054e00c815302de06d40ae8b90836b011c1ca8c63036906ee270861f0da106d65c88505100d05be20f84250b56163415382b7005607542ec81ef039d054e1238019008200dc1c68153008e06d40dd4153828e107c123803702a605bc0dac1b504863a445fa41b590d607845c8416f837600da0a9c24718de21fc1218bf51d2206ea0a3c58d21c100660a381b500320e4c4288981059a240200cc147036a00642898c4f02dd0066289850b09fa013c0a98019120e171416685d9037e0a841c781db052229ba0edc4111a8a34e40ed4291840a088c0e488bb00be1a3c251900317dd06d61c881b914de084444b414787221dcc2c584f1028e06d46278906836b051c169877309e213f40208037009e241c5658025189606d4270829085a729340f088728523091c00f8ec90d1e1a1c25186930a9a370c2fc8fa3163506d67108acb09fa23ac3108528828f1dcc27a90b30082051c0da80c9007620540edc3d3077906d60a3838f11fe1dcc2ce841f008206d42cc8bf4836b11b43fd41478ee638840a3416f9de6241a0a3c03703be091c47583650a51037e0a382e301bd054e0ed8521009d01962a08f7e80831c2401b8041213a00bc1d28be71ece4304716815300ca26d43a58225033610141c381b082a72f9c1d2802f0d821da40da81b9003a2b1c2d580a18b3e05bc81b406589ce12d4112860280831c2401b80a11eba010403280670e3a1f3c23b8473023e38743e881c9090e12143c787e1093e0d5c3d6831d05f1010626380a1081a054c36084130ed2018c020838d008a05745c88f2103920d6c07d883510fa0bd20aec5051d190106050840d02a61b043b4806300823c840e480fb107d01061c886c10ed2018c209851509e201044838f330bb2389438182d30c660a4440887f102ba2172020c39103be01042d7883f1d0e26320a9cbef0ad62b2a050c0a100ca1c7470e811f0392054c3dc835b098d054e304815305221e3a38ec4e70e5e1f42050c71d0d82131c3b4838f008601141ca87671e42072407d80a08ed33c7c148815110b5028603181bd01411d9e5c881e110f21fcc435809f00c62062301c89f041e072430184f90eb7054443247098d0a1c22397c4b509522d9a384c0370e121cbc5378211081a131c25a873f003e03e406286870d161a346168d410d7637c40538f03102e2c6c047812921191cbe5378211072a1ca627e8bed0e7d1c2601b872914de2fbc20682110e12131a394c0370e3b139c5f784a9081e2462388cc850f0e1c72231c43b0952181c231470988760f62379d07917dd0b7e16f87b483ff07fc3e8456b826a1c440e4856b1fa600345ef8b1a8db703ec78146cb8e063d42360c205041e22340e4456b975203940818e9500d506be08281ae8acf3cb42b3436586ca41e456a41bb83762fba294c40f14f10df65c182c9009d0c4627382ad896a23da123c20b042229320ddca6f201e41e201bc03703762f2c15682471bd6043403c872900d203945848067178a034c22082050c0e0df41d28feb0ad5091e5a58bb7074a3d9c18882471e42034c26580fb11ee11cc41f4311a1822eda156ca5d1ee62e042fe8bb6848f2edc1d28528837700dc0dd824700f2019c112807900d204346a990c117ee2c7c0368666848f00dc1238bfd150e17f456f83c506822e8a123c247055a0c442fec3a5005e1d2c84e85ab206e0e6c2e483b907220e3c2788513189a36bc20285a319aa0adc176809a862329cc181c2110eb50ab65158acf074a084471f83910dfe13f436d4247a18229cc7b98b9483871a3c39e81c2837717f401b824716ea2ff486081bb181e3c8448b80d283772ff456f83c51ece10345f3802f098a13bc5ed8b2f0dfe1c1438384f91a0232ec35e80d306b6040c235816701822b1c0ef81b9037606cc60d8ed700d60b141818311055a22ca123c037048e17f2222c02f18e2102460d8ac6848f091c01e83a51ece2f9c86085b70e9608942028897088a1052123c2472182132c7b383a511ee139c2398d02848f132c67f87070d7a22ac123469b842241ba2fec0370bfa1a161d2808d0c631c241c845fd807a335c539459981da090c52488968ad712f441b41ad8e0a06b437e45298a9e3f8a281cf230d96205a27fc0c50ef11116102820f111a034a17fc2492011096e27386d70fa1091e01e8d1317ee2ff4567874701a613bc7e98b1e84530e1c3a841ad835a0a7a0e1c53304920f2c31083650a5215aa06bc0ab1c1211a201bc037177e302460580d71e4a354c1148bbf01a6083c5b4835b15ae0f2c12482390256089478f8b2681af14cc5df8a0f142629ec1088f59173a166406981c316d21384082801f0e8632fc03084fd0a0613fc2fc85fd0d1e1a1c34583951f4632ec6168d41081a2c9c04980ab014e0a2c18482ff018634f422281df0dce096c3588365048e035a0e1c0d31eb22e746b0821106b60cbc07f81df00be1a3c0cd84a31c1a13f41ca81c310a2323406287f88b3329ec7ac8b9d142a28442cc819d8c3e35841ba80ed1d221384226844b1a8a1a0439c819d059a318c0e14599977e29ec7ac8b9d04222da4111819b0672167c442422998122e7428281e101a6083c5b4835b04c616643644037845200dc68f86311062))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2216dc54709c2186c6f1817f02f2220c56342d7847600dc29f84cf15962fd412484e10c3625a47d1820501461a8458d4297846a2eca11dc037046a2fc401b823520ee2fba11ac3a51ece2f9c286823183b610520e6c0211ea905b615b89b282a736ec5be84fd035d046e5698f91173103de0e68dc8806f03dc00c80371782054c0b68b4d02362ee43568b0b022a08ea08dc16d169a2f1c5e08bb91ece2aec20680fd023505b60208bb882a700dc00c80f717820f0452f81531dfa2d320a9c0f70032029401b8153178212c452f83c1037608d401a415381ee00645e08037178e12ac21d8e7314bd03de07b8153003200dc0b6823109620a5c54d8ab517ce13f43568a8f1286081478f429784620a5c09a8e990e0e1af479286db00690a5e258803d17ce13f476f89430dfa08140358f1f01ca30640414231968e2ecc25a8ab7018a08c411dcd03218108c6072811504622c120b6c153003208ec2a7816d09ce0a5c5da416d8032054c11d854f01ee00dc0b684e7052f0e9447b416d956a00f40b680351fa6273a11dc15301ee006401b8b47177a2adc257816d026a07242738fd30eb505b621d8ed10e1e14cc1e4415381ee00640a980411aa62ed20a9c037003203dc0a98e810dfe3404255843b120600d4303816d08ce081416b416d8ea6340430387d308c5054e03c8d53177a01a46f5810d00ce00d40728b05012608945be8023051a200c72a40f7803203dc0a9868514ad054e01b801902a603dc34284b1007a2ad409a90ba8007040425c83c11f163aa43e58541000503de00c80a501ee05b40ddce91037616b41ba861f023a13847d18f33052d05b60568bb5081e0b6a0a9c01902da006407b80a5006e0dd40a98bbd0c3e138408e8e910376104c7d18c4f052d054e21d8a59095239ca07bc019014a00dc07b803502a6295c2588be709fa250c10a85fd148d06762e4839e82a70f0401a84b1046903de07b815302db1a145d9415394b2267c01a8bb309c227741358f6717ce2adc206841109fa007c39b81af160a2df411d8fa281ef03dc01a815314b6181c0ce4153806a054c0568bb481ef29644cf8035177a10ec25480f682a7267c21d84ab01ed019644f80630fa1006601b801900ca02b40a9816d09620b0c16fcb971aa6237c01e42c39aa600f4790889902d105b60b6803d0962096e77f8a7482db05b41e081cf94ea0d045cb416d94ea300408c8e8302d21bfc1068c5482a702b4032803700320b0c0e78153172e00f40cc81e109ce096c43d80450621054e16180370032019405681cf021a2fe4255807900ce37ac0a9816c839f2fe4255843b1d021bfc3838d010d7a0b7c01e8ad109de04d40e78b2085bf37ac07281f2858702b4032803700320f045fc830514e906d628f9036833312ac25c8b7080cb006401b8199036a01947928d53007a3d9438386bd0dfa1a4c25c892f02fb205c55f4065833206d400c803700ca05f436b803d09ce096c366816e82fb06d40cc8037003201940a98deb021a01e403384b102db056c3e787d102da060c0be84e50f1e1ee43bc848b05861f84334849f05be1f7a1abc20f0f290196479803d09ce1b5c7b287070d7a340c112819b01ca227c05f820f123a01942ac8abf026a109a032cf650dfe340437e876d0ede13e403288cc85eb161c4204199836a0bd47b38be70b6e0e948608f210e9608942d581991b5e40da17acf67074a076c56240038006002437a406580ca1bd2073c0e70729001e5588ac3051a082c00386c51c190b4e2828ab08477184439c406584763c1c44f80e500c906d600c8037036a0bd4169803d1eca1bf4349892f14490bd600c81b5006e0f04169803d09720a82169c685036b00dc00c82d3015a06d474186ff0ea60bd218eca7709c229c217cc1e10a0a437a17aca4b05c7082c2828e0c85a700dc00c80ad036a29dc2588e830dfa066c05f83c105a629c427087d111ee24740218805085210bc48c8927071a0752169ca2508761f6a150c96d07b907be3b78fd8836b0f043f7419d82121f2a00cc037003206740da8bf303de4302148c5f913c507be5f98b6b17ce0e947b3851315b212d40ed84151e42072440b8dfb125d076e0178e16839f3bac27c8168836b067400c807910422fca0cec019036a00640ce8c0d006e073c6028bf314fa2e7c01082090a8e00bc1d28f6701da2b641be81c9048604140308eb30d0e04447588b28839f29f44f48b9e836b1a145f9419d803217f45f9411991220dd4270867f033903de08581b480330064056c5fd2181010603c88208033010400c8deb021a01e46a9811900ce08940e48b9117de02b407b8b1a82df0e3c710877282a73d7420f81470729006602080370032054c4c7816f039e0e540ed81ef17ea29bc2708211113e10ac21688a31e661fd20f7c91f113a150c108820f124a424453f41db806e010400c8153131e05bc0e78395081a08145fa89fd14de27fc0ce84e1003e072408281d500c21a2c6a081db03de044458d8737159507be424842b10a5076e48e88471246044421a8df7163507561668c631a79073e01b8a6f042207520dacee90f6505be1c681b502de073c1028211041e410c53f8955033a07220e7c38d0a26142c27e8bf513fa29bc4ff84e11a8a38dc23c85f91fe21b7a0b7c1cf02de227444d84290fea010c3d041d58de6) (q (ReplayFast.packedGroup 6 0x30c05290a109b602e452f89df177200bc1e883a506a20e6c20e8f6f178e05bc1de811114d102e6061802901e2031c52b802f07a20e946698ef9003a02e47128f950721031e05280c7003e3dbc1e18f59157239dc5558119133d031e06383d1005e0e9400f902102de05044cf40c7956a007c7b78bb50556267c81040c3805203c406b88ad018629d451680c71515030e0f780c3005e0f444588f6f0522304a061c3d1074a00bc6698351116218fc0ec80c31ede0a4456e41ef9802007c5688f6f17f20aac4de816881af00a407880d703de0f446698517053e28bc1e28a6505fd0a7e1e883a5005e0d44458863f053e0af449e829114510af61e88cd303b20e94061429f874a136c25e88f683df25345128a7709b609240f78a710556298c107829f0bf23e8c0a483591cf107be26d8a2500aa12f42078edf03de1bfc2208945146a050453141bb888217aa06bc69b0051030e12488a8805300a403c80c31b6e01e40348d53177a2f0403c81c90c0e04240868067160a1104049822516fa008c146840f01ad030e01480791b6e030a0b7c39b1df222da061c0291aa601045f7804117e601e4033822500f201a40e48d5301860e54636840f0f99030e6a9810d00f201a46f580e502de0724303840d070e0e3463480c3088211a40a9c3110e2d030e57d8505126500a607880290186029426d82971f562d4c30d840d1f46296400f81c90a720e840a940c3805203c40618a7f0376039416d84491bc506ee07880c314fe136c4aa8953005206ec7d58b530c3607242068fa3146e024c29a8dbb09fa14443518a4c8377030c014823514dd052633e8681183a0b3417940c3805203c406181491f5640ba061c02901e205240dd8adb04922fd41e88cd317ce030c136c2b11b5d06ee7d581c909aa2d4c30d86791f460afc58d801f1292024c00f840d0d163504055828d038a2e420a4c029046a04ee565813993fe0714053cf91172100a60788029014a29640538107177a041415581c8814f03c401480a514b22f0405382ab089214cc05284db13ba42840e4899f17660f444d4868f09460d3c2a58394814f2adc5e089d913b62ef45d9802f07a2052420783a502820e6c58284170126110400f83cb0a66014c72486870d161a343498cdf0dba1bdc6a08c41027604e41c580110156029c2348073057a169c2fd824b0db105260dd8bc082830dd426d8ac90292050480a8043017106ee13681c8805303c401481bb14fd0b6e45d81f1a03e0c620ddca6f144e031e12483d1074a334c1a8863f03b222a2061c02f074a334c1c881d9212a3e5422f8824805303c40148105128e0722014c02915b607c4606402981e2030c0dd81c9128e072456c802905563012014c01f0392286c50b8e49081e1a1c345868d0d2630b46a08c41203e30ec3be8b29001a00a4013813b1aea11040538469018e12020ddc10517e60f4450e88ad03763014148c34f1ecd06ee1068ad90492017c34786870d1632ec3498d4118760004006840f014e030416d825c818703c40dd80c305222b5415581c9020a084402f868f0946383427e8be6852303c4148894706390a460e481050422136c02f868f094632ec39e8249101e1d74148825e81870f441a0826d020e030a0a0c149021e0642061c1c906ea25d44bc821109b6120c0ad805f0d1e1a1c345868d094630b46a0880f1c1a17e430285fb0d020d9454a8441003e103c0498d951aea39cc05580a7067e0af421680c302820ffc35886d50dce1404147436588b6043c72e882708c10d06083826d03920c761ba821109b6017c34784a30e7a203c80d875c8623128c7fd41bb83760c440e4901f063a0aac56a431d814607c2188cacb020a07c610881c300bd06ee0dd84db06ea07c20ddc211039206ec64e42db83be2b1a0f8ce4917e61a3c39e84a3101e17e433e86350eba2b2a0ddc68f09463fec5f940f1806e370401b853f02b607c4188803901e20e947b38db9005e20841be82350a8e0b6c20880a512c228bc41e8a53138a09244868613117a178c2e685d1121e05fc14686ef11b503c601b831103e203c452b853f00720c74544895b09c2186c0dd88331f46034c2068535147603bc6dd809309fa14443518a50863b116c29f803914ee254418e861b096220cc1df88f681e307c452b81f114e607c401b8311078629c4258840f087620a42f589ad0dfa03c45318693144a14ec3be431183e200dc53f8a6f0477208416d823483e300dc29f823b00720c440f880a509c2186c33c8833082614d46dd85071a8a30fc1e982bf85b620820f8c53f06820e947b38db9005e20841be82db107a07c45708f91174907c622d83c109620eb447b88bd121a062c23882bf0bc207c448743418a7e00e4399834117fe25a400f82051d410d0629f803909623a0c1d686ff0d121cfc1028969141607145cc4311847600dc1888235176e430c5da4311862208d43998eed17ed0c461e0823509620eb483b8a0305af07145c9423b806e08ec16b80a52142277400f84e10c3606ec4b488331f460724102840d0a6a2c140518dbb012614445be828d1b8d0b5e01b823b05ae302c5088a1509c2186c0dd88331f460724206853501462c9c6dd809309fa14443518b9c85af00dc11d83c705ae2f9c6dc882109fa007c16d8adb1742092410481e1060b3c3412e800f1b22) (ReplayFast.packedGroup 6 0x35c2c0862b0bda053c26a818708e209620a7c8e10642327c32940d781ae24a2023c0070052192c020883d008e019653785cf0422088c451404783920d742538d610c96011c315844d0bd217b42f38625030a327c1bf819b08f60a9c1678c9b071a1fea023c93711ce10d40c2880c8053001c32580410052053c6ad40298052001c325804713e601942ff8a21176a0e940db4065808e00a4003864b13e6010403281eb0c9627cc0b94065800e192c317892900ca061c1b7802f074a2b1c47f81ee808f001c3258041005229645de85ff097e173c083809d029e24dc023862e813b01947a489270302214a014c007005202742ff81bb02e20e9432581f8837717fc0dd8170831331440c441ef8c96139432883d1092a0e6a0f5c3a5005e17f43a5901f07a20e120ddc3a50992173c0dbc8f7121a061c0c4c8ff158d05c65388303159902760208189013a05c40034189813a001c32580410312011c0ae418980520274003864b008213240b941838236228a0b9c04712520194272901f09e50276003864b0c5e1f7c003864b0c5e00a404e815d874a243a04ec64b0c5e1324036892907ba062c37f88e70d120d743a48a628053001c020864b005202740b985ff14f208440a781eb044605720b9c09d0052001c02081718c96011c3ef414f98a2321c62c8c4b1d35027604e8029800e01043258029008e001c01480410672088c0a785ff14f208440aec64b0bb632c20a7c2230c9622941088a79097e24a403281f109c900a6325862f039218041ae88bb0051031e10887a0813b031c003404786aa011c2c38628808f066c11187b106aa18a42c6858b05290106003864b008e01e46a980690c5e07bc003804700f2354c32580690c5e02740208d53099201e4034806d00ce0814325862f07ae1bfc1b181b6813b01e403480070392180404e8b7d051a192c4648c8703750276003807900d207243008deb0c960d74473817b030620344948755086a24da023c047013a430452b409d82e2001c04e8047214205745f38f670b6e10440a789bf155613241e2801f1d520f7481080e501461bf44cf86931a7201d20a7cbe709fa3904347868909461bfc0a74171800e0274023864b02e227cc0b98a5b14460f141d283dd0dfe1d4c7fa84fd072105ce04e8047000e192c4f9817316fe2aac1e28ee682e7085c0108189157217fc01082171c8233946514171808e295c0aec04716f6027402380070c9627cc10b80210293062455a409d808e2df452c8217013a0e941c884fd1ead02765d98047a18202745258047000e13241f087050d0607842e785050a5d02760238007042202740a4872917cd052632584c902920f8441e86ff0b9e1a243ee89271d9201140c58001155a220447282571c8505261088bd7072102e61249050813b248434486ff19e5011e003864b048e02e40b883a5029220f404e8a4d13aa08ec0ae88a3071a011c121811d052102760b880070c9620f404e80431ab502760b880070c9602e41d28149107a091c0b9811d0522173c40588a310a6027405188c71c8a113c66c82c90652005c23e817700910a46325883d072a051c7c38259883e173c405891b0852248a11dc5cf0a0a24c20b9c2470392090c30087f51146229421a8433113e11c444d41498c962e6c2e7815d18b205220b8c0b9048e001c3258897048605c453c838f02e60b644ea890c82e7225c121811d107e0e3c3ff809d117a0b245638a6e82e3192c11d811d071e20fc0518e45089e407c66c801706fa22f404e87ff05b205cc0b886550c8a11f211dc01f15aa070c76440b9848e001c05c82470c9629344ea81e10a0a14bc3938d8e82bb07840ae8c4b110107be813803483b3192c31781691a5e1f7a0ddc5cf126d06de3ef860117a5053e76083de823708140db890d124e046c3ee4149808a1f7208dc0450316220412c88e48233092424640f187860eb2073c4c90b9e198c67940e189920a8206bc18b11cd031e32581c90c5e409a03ac44f00ea336205cc4bf0c160ecc739407582520b9405c807481870b8486d40b9848a0382032c855030224a2014c14f10a9001e01480b91aa637ac086804101ca001c56983c517f62c8c25e840f0375001e05c804100ca2ad405c80791b6e019405c807900ce01a40208d53005203c403680c3044a2b740348ab105a6078400340c380f2019c11284db00f2019c1028deb01ca01a40868d530186199c54c40c3897a030c3338a908187181c06340658172030c0208d53176a02e403c80f10052136c033820500ca37aa063c7ab12520ecc63680e680cb12f403240c381e200a405c8079008236dc1e284db00f2019c10280691bd6354c03284bd17f22f4c1ed86ff0e0a1d4c35f8cbb044a0d5c5c940b9805203c405c80c3014a031c5178a7707a20e946698be70492313445440c78a7e00e4063802f07a22f9c4588e1f0a6e0ef2063ca0b038a046a061c0b9018608ec52b802901e202e429f80390476030c71f86ff0d123dbc5da8fab12d200d410289a8818702e411d80f1005202e429f803909b6030c4a880c7097a29c47d5844916a6186c6f1853514c63e8c0a4855d06da0de40bd817f071a3e5a063c9510fa223dc022887b038a078452540c3805202e4078853f007238fc37f8689003e392439f805b040a0834051896902822f4a05cc02901e2))) (q (ReplayFast.packedGroup 6 0x11c4818069014e00a41e180070afe18741ba8a7314e212c421d840f0cce17ac51a80e5017101a60538047000e15fc2be806902763eac4b38139003e028c3998bb709623aa209dc00700d215f405382351ede2ed2034c0070afe011c2be861d06ea00fc034811d013a03b4070c22b116a1e64348833480d3001c2be8235014e001c2be80470a1e240c03483c501c212f474e8209172503861d68ee71725029e003857f008e240c05380e114dd029e003857f008e029c5d980e1827203842be41398a8e03b2053c0070afa029c6dc813a814f001c2bf80470afa18740538fab12ce03b42a389ff15962fc458d80a313e2092435040a7800e15f411a80a681c33d9c1d2853904561d6411840a7814e2b2a05cc22b1f95011e023803501c202e407880e0823718f433d40e18236354c02380070afe15f4270861b1f462ecc55a8a5701c22c0a08dc0070afa3704023811b1cfa001c2be89d714ae0dbc24e81c51399046e00382970af9011e023811b074a00bc003854707223d9c014857f082205ac6dc8de30a0e05e40278c1719a640dc15783d102d9046e02380f1846a00a206bc3a5005e40dc1578f6681a30f4456040b9874a00bc003854707223d9c209841102d615fc2be84e11b72186c6f185570a0e16ec0bf817902b2013c63d88ff0cf5011e003857f0afa02e406b8d530c3613847d180d1157e001c2be80b901ae354c2bf84e10c363e8c0688a25003e011a068c0d114c62c3c070cf4513ed03464e08951146a0924077809301a2081c0f0828d0f92097206bc0b9000e15f406b8abf000e15f405c80d7159a20a41e186ff0cce1a245498f1d021a289206bc3c501ae2f4c3338f6f161e043453140d79b82270453889511c7e3964207810900021f8c14680d1838a292a05ccacb000e15f409c8dc114dd027e33d8db102b1027630d84e1007e08f47d58ee501da222c6d8844d08963ecc33d85c50a1101e67278dce80db181c2ea8d2c80cb070c3a44047841a3a82020cd0702d2084453140298afa001e003864b00520e9441e90d6805300a4020804713ae0712023c0291b82011c014804100ca2ad452b83c513d6197a032c047000e010455a8a571e2a2ed2023cbb30083011c014804112e60712020c04700ca01046a98069944a316c5564041808e019401480071b820102023c02900ca001c0238dc1099201a44a881c480d309241f09051040a2692023c029000e01946e080690fb2011c5258a6303c213241038a1e808f0f14124804680d309240348a4b14e23d1c0f085cf0e0a32ec341825d0a5e14e42b740698492334478a8b9280cb0194014800712f607140348dc1144d01a603481c9155e07841048c490a7208ac122819680d3083455781e10f6e3114490406580520194476813914dd01960148dc1014e29ba023c9cd109901065128aad159a130c0784029800e011c0148bb9000e0104023c3a50c96435c1d28188808300a4003864b0082011c6a98065107a356c3258ad114ea13242e78cf321ae046c4939051008a062c440825711c901960238d53000e01040148ad114ea0c045cb4047800e00a40328047000e010401484c90c9629d45688bf9078a38ec2e786ff0236127434490511af2042c1228b211faa05a2023c0070052011c032c07900d20762023c007008200a453a8ad1172e25045fc404197e600a602088f30082001c32580291ac220f402390a100ca0e942a38be71ece142c208882100da04740b8847d02fe061c3288ac718f606e4445406da142208401a86011ece10445f3850b0c9620f46b0815d0c5611c423b85b30bda18940c28321158e06e417d4065800e01b402380290c96010441e8d610172047404e85f9194e019406b8d5b0c9605dc3288c830b9e235c7e6885310d20344581409d800e192c41e8d5b0c96132486b85cf124e0274021893708e2202c04f891a8173356c01a86010c96295c26480e7133e173c04e82f7114624dc18d88d680db2ecc023c0b9104202e400380e10c0217e402380290c96010441e806d023a329c03280d7119e196c1aa866e817303842fc8029000e192c020883d1ac202e41d2854717ce3d9c0bf850b082224ec2e3909d0b4617bc1de83d10c8e1bc415881b48173011c00380e10c0217e4014864b008220f40a5806d80da298c55f83db042202e2070c0e1000e192c4c240e1808e001c020814f01c105c630b8f170ea2172481b414f8c9620f426485cf0446060a070c0070052192c020883d1ac203841d28be71ece142c0ae862b08e217b42f3862508a205d44848fcd0a3e0f44222903681c3011c003806d01c2298c1ae80e6808f001c0148041008e053c2fc86010392047465385fd14de18040b881c8829f01040a781eb14de0104023814f02e30844443414f808200a4003864b008e1f7c6b0862b0bda17a40e4814f0fa211d42388395033608040de870a829f011c01480070c96010441e8d61094e053c31585e711f5053e3ef8047800e00a43258041107a011c2fc86010392052e08e8ca700ca035c0c586511906088c44540d78c9611f40a5834b081501962fc864b094e196432e864f08fa23941a58938808f001c014864b008220f46b0804703d62f9c27e85470c960724107835d1fa2077c5638179030e061423e8c8f0c49011e00380290c96010441e804700ca358432581c906ba) (q (ReplayFast.packedGroup 6 0x1aa439e856900c6234404e8ab5157e08ec5568f0709f2039402b8a92813b131476f86ff0ea63404468853307861c1439e85690dfa1a4c053809d00ce13f47fa85450bf6181408984f9006a279406941138c0a17ec29984c51dbe1bf405383c30ebe1c1439e85690d26273c4ca80d385fe1f6c3ae877d0a3210f409986e70eae18e2033c22500ce1f541c8409d898a3b7c37f87531a0223440698fd3006a02741058b8681a7131476f83c30ebe1bfc4e7899501a60d8c0d640d3939e082c57c40638786000c0278063156a3e34512406382b6000c1ea808d098a0f0c027857d1dce0154262876502c210f421f8edf07861d7c29987050e7a15a437e86930dfe1d4c52b894d146a1d1c17f877d1326298c28c81330b0a0b9437082dd0f69000e02780631c22000c5fe82af15a1000e1e184c51dbe1bf4001815d1dce29ca001cacf00062892031ce1100c502761e184c507ba1bfc3a98d0111a2250c2828b8680c7013c1e184c500c63b9c51240638786131477384ef078613141ee86ff0ea634040ad80db14ea254451a8063043640d40cd84fd058a3b4c37d8a6300d33f5419c8cdc80c713bc51a8a750a660f0c26283dd0e0e1af437e86930dfe1a7c3a98a4b10c614146118a631fea151410282e514ee17e41b980fd00460cb41458063048a3a4c006800b08ba02aa031c455132e21da027c235052204b4027806304d22f1c5b88c0f07aa2b7449782470d26245401b406380d204644108291009e0f5404688c500d204641d283910a1a141c14880db005e05fc7b38821009e076c2d1812d013a10340898db90a6e052c3618b4b167a09240f086d7081a1b0c1db83d5011a0f0c1ee81f10dfe1c141038d011976034c03184650c2a15fc220812482330a44027812d04d20e941ea8b75169a066412383e100320464553406980d20e941c8850d0a0e0a4406d802f02fe3d9c410804f07aa02340ed85a3025a02741db83c3022610346dc8537098a0f7437f87051a0232ec7ee81ed01ca1b0c23580630bf215fc092c22d03da0df40ba8aff152e2c2409281e104920b9c785826082eb0cdc17680d3109e19b42fb406388d621242fc80630fc9044e0968291213101a6096829104d20f0c262804f074a0f5403483dd011a1bfc1c782471a02103401b8fdd0c9613ac1b480fd0d8621240898b2e813b0e941c78391005e334c1cd8f950479013e096829104d2036c04e8175009e2dc20bac12d0522036c0278259013a04b41e1829104d2303c0ba8add026a0c3c1ee4259854e0276096829101b60964027c3a50722143428388211ece00bc0bf85370442076c14085a3206e31c4027826704e602742f6817084b30ad412c812d052209a483b8b74856b09641e1908484b304b414a829120ce0f0c13480db074a00bc0bf82b5148a290c29b8f67104210341c883dd0dfe34044c885f902e20884139828104b10ad60968295052209a411a8a87145a0abe0ae86fd103d04b6148812c854f0a541488269046a2a0a148c3a5005e05fc1ea800703f602140ee8d5705660ac406b8daf182e38841c94269825a0f0c134853f07aa0a442a783dd0dfe1d4c1238037054e192c5e28ab9169213ac31b813510ca224c495406987aa01a2153c53f074a0f541c8824709fa3fd401b4291852a0e9401783d505220a866fc829f84360a5e0f4819b0fce342214ac3a500f618c2148c53f21810a0663388231b5d09fe072899681a303443a8426984a604b41e1853f074a0f541c8824709fa00dc32584b709d60f7437f8753206217e432640698afa01a4325803684b3013c6389036848f0f542be423d98e2013a096c0db015b0e9401783d107361074669817f07220e3c27885b71d89015e1e1853300ae09fc056812d19bd08ee1058c2283ff024c35141f98a72158c75a839483e33f9c1f041ef9e3e10220f5ca67040e293a0ecc11d046e189c7e3816517061e4a0e1cfab12b906f61098962837714cc2658edf12861bfc38387530d7a0c320dac12b036906de095878a8317028c082818a81ab024c09e80d50d5e397a0dac55107b506ae09e844309620f1402a8e8302c2309437e419d842a308a08ac38f1c3a04547e785651c5638cc24b801707d1065e30d857302e1062e0b4818186e206020c4c2370c4e04744af4187802e39120c2c21704322e1a0c1c13b1725060610e860c82ff172c0ce41799f3a0ba4209841105360aa46b78dc482ef15cc4b441758332303a0a7c5390442053a0a0c14107c101ae01b864b09ce23f42058383064a0c9c035417392163db20aec693026a05740534079821e0dc410e82e502720cac2da86290a7a01e20b8c5391a2905761408e8482b3165c644414f8ac6157c2b9862c82971b0c55241418dc6151209dc2210a72144463a837b04d2359209cc10f1f9503c66bf8a4a81cf0d7c07340e19fba38247bd40d981fa1efc77840ad8a6611041e18edf02c21bfc37e838b071234046bd846718f218142fd8e00814f10ec1e4409d844206aa00dc9b1045614e44c482e50402006c0cf81a104a23e7c15a82a306a6116431190630ac501a62bf84eb03fd011e7fd82490e6a1b3c68d40299bd203640924007808e001c01f857f06ea01a408e861f01da00a404e80e080d301a405380070afe011c48180ad028203c405cca71144a28d41e28666815b02e411a80ac8173) (ReplayFast.packedGroup 6 0xe5471f86ff0d1201d40ea80451c7e1bfc34480750e0e1af4382873d07aa001c01e808d0fba01dc265817c80ef149c17f4045833600041ca84110722333c1aa8223008a148c06384fb12a206c203ac3d5000e00f465a8a5680af002c014800100ae01d416f8bb880eb002c000802900ae3c9403a800b0052000402b807909fa0e542068f2500ee38fc380870d0dfe1d4c1ea8007007a0b8c55689c3035a03147d740798a0a2dea03ac07500ef101c5bd820f170d01d61ea800710ce00f202bc00b00520f0c02b81cf1771015e1ea8007007a335c02b85051495015e1ea8007007a335c525886f14ad00a61ea800701b600041d2802f0a8e3d9c5f3817f082610440b590c10e7215f40468f21001a00dc32583830ba613b431286f10c8e09b481b400d87a224240b783bd0bea0452005c0010016003401e8d53005229d471f86ff0d1201d45cb805702d2041470140759aa629d450480210316016a014c00b001a00f404283d503f6000429980291ac207a402b8075206a086c68485d71d9a09d481c82990af2091402882a909c20e340c98e3902521cd46148d0513422afa03ac00b001a00f4000802900ae07a429980851aa60f540fd83c3144a254481a821b1a12175c7668275207215e4122856d00a213840128063871a064c71c812900ee1caa02bc1e9010a00041ea811d06e226642e0857909c24194155895904a9013e1b8811d1f8e329c5c1818d053500a60148e3f0dfe1a247b989c71aa626844fb80a703022be2014cd53149628944a885051c7e422437f82150ea6298c818811d030217e46538a35035629ca006c00b001a0f0c77e8e1114e900360058001001a315c0008cd71c7e1c1c35e8951144a07a40fd81b7146a40d40cd821b09fa3b4c0df81bb14c602647ea824d016d00360fd8cd71c2214cc1e18a2514963a6426585050dfe1bf4383908902821a7c34986bd040a08542fc8a63001a00460db8a3505ca045c163400d92a20e542068413082234e401180c51ef628d408b807480173d9c5f3816b010a0e94017829507aa0a8486040039df238a43554001809e000c566800b0006013c1ea8001000e00345e9801117f237540de8b9280230f54003804f04323d645c984a120690036027800300020f540038e1114e10006005804f000600f45018bd3000229c40068bf9037a0b5a006d08f0cd50006001800b009e00f45e983c31c222ed41ad800d000200a45c940018492081c79181e10d923c3435f800f00023ff2006cbd31c222ed41248bf9041e39e2005c00b07aa001c0278003001a2fe40c1890314e200345fc83d5000e38fc37f8689046e0214010805b0a7219943ac8bfb0ba6261c008849109e500364818a7114060f54003808503f60dc47ac8b9303d20ce40f183671b01002e001804f159a013c00183c3001600345da805714e23e442878b9280af00f40068bb5066e2c740958e610ef9003601e8db51dfa29c2005c04f00060f0c5fc800b176a00340328a70801b00f40068b9309f206d458e400d9402068c105859b20ea3832005c04f007a002c66b8a70801701ec8454003809e000c00583d5000e003402b8dd500fe2afc5128aad02163a3c34486ff1051015e0058003001a013c7c486ff0d1239241ea80071a0201fc53184bd0212088420781f308a611ac21c8a770bf230fc2b987e4802314e43328010804f08dc3d28e1308ae07e2006c00b0006013c7b783d5000e08dc03f83c3097a14e433287590ba60032008c4e50926126461f400d87aa001c04280570172261c80f84e48017000c027801100160034485803d156a2afc1f086ff0e0a1a2465d8f1d144a00a43968aac801b00f41e18bdb0016242c07e86fd0d260314207800d10e20004013400d81fa1bf434986ff0d3e031420790e310e20034013cc3b0069002e485803d0786002c8428a2507c20cdc37f85531525002e01e83c3001600f41e18bdb0dfa1a4c37f869f07aa0cdc87284ac8023000c008804f02e6013c01e8db5103e1c043868a630206242c0938027149607a411985110e361e3421b40279b6a049c53183d503460a342dd882f20fe20b2008c04f007a0f0c842804f000600f40088db5144900466da83c30017002c0088bdb09de2c4437e80010d263a4c1228c7513122be2008c3c300422c42005c81f09de1bf43838a3502ba1af453984550a4a09fc2964003809e000c01e83d5000e02140058ad1126a30d453a400b809e000c01e83d5000e021461a804f00163dbc512400b897a14cc1e1804f000600f41ea8007010a3b7c37f87050dfa1d4c39e869301a6081404e8063001640d427e85450c0e3b9c531400b83d21a4c02a853307860f544cc8fa9048a15e46a78e931d0a192c008802700160d0c37a813f087e1aca031c2050ea61a2429983d5000e018c03c8185014e0674078409d9dbe1bf434986ff0d120f542208ff3001600243b287631b8625942bc84db14e501e61ea800706e2027403c810f05ca17e4777832b0a8a091427e8e85072a04a45c18d6881a73b7c37f803d128613f481a87531fee181c2fc86890a660f0c04280a7043a02743b081c100c5029e5318e41170d02761b8821d0271018e51a8e4115f1015e7738a768007000c262804f00ae2ee456883e10dfe1bf434f869321c9015e1e18003098a013c76f85330dfe1c1437e8d010ea6)))) (q (q (ReplayFast.packedGroup 6 0x42c427b82a50562074482c8e7480eb01d409283a9175a295c5398249026a031445487c510c202c43ff4075824a06842bd84dd075201d452b8a73049204d425a80c510be229c05887fc834315ec01f80bd89ba0f3c2248ce107520e4430c84110e7218ec05e849a824b07a4044815b01530ea402890d10b3e0ce402240578002003c054815b00ae0492053c6d30c31016e0f0820b014d015e0ad861917c2031c208841314ae253c52589510046068402d8a750a0e374c1e783eb14e61f6425a805680b70784124820b00b506860ad80c714ae292c01180c503c2092430c840d079640445398135125e12d4363869500ae081434f81a11ef622bc51a40a98002003c054815b024b031c51240a98002022400781250aea3ddc7d28a730aea065c29c817114ee02a423783e3050d04960ad8125018e06d20ddc089012b15d404a8170836b06d410e8089018a068652580230752186480890b30ee6103453981a104020b9434e8a34836b15d43ec412582b6031c0448a751496298c2828313075229dc2bb8e0a812b0ea430c847107f90006000800e8087087404a400182b6010c000815b03d200e404c409585ca045c66c8ddf1c8a0ccc1988349049a0254806400182b60004021c08d036d00060db8001008606d2014c5370051010e313853900520262000c1b5032e000441e81ab024a002c062828d117e010c3fb41b7904202620dad0c1013102f664d80bd1e2503be04980ef14d6379437c4001800227520d6c001141906ae00081c88353000453e419d800229020ccc00113690636000897a831700045f9418980022daa0c2c00114f1060e0008c0482fb00045b4417980022efa0bbc001168d05d60008b6c82e700045b3416d80022a520b5c001163505860008bf082bb00045c8414b80022fba0a4c0011765050600089fe827f00045fa413980022e72099c00116f904b60008b38824b000452641198002272208ac0011395044e0008aa0821b000456b410980022aba081c00115a903c6000897681cf000456540d38002289a05cc00115b101de0008ada8097000455b400f801e02e40258b5f136e01da025c00f01a602e47c180e500f204343a6804b004a2c74566842317ed034e007807b14e202e600780b901a601f47c18ebb01b7186406bc47300e9034e51f80c79dee3d9c5f38f9509e2000c56340b9801e021c6d180a189be01d630c901107523d743e187c1085a10ac3bb8f330f8d003e000800f16ce001c042825300e9003e00080a1148238440008aa1168e131c0078b39016b00bc5f383a50072142c0dc8c1b182e07bc81b400f8002092401181e11e4a0724103828d067a097400790550d9102866a980a0814f0924011805b867a0974007805b0d91028604c8007013b02144104099800229ba03fc3d108920ef203dc74d0e9d01e61e6802f074e04340b7407790ae225475e8e21045101d60008bbd186a29e2037cf830c320ea423985e480c7040c421405b8d7e0be2027c1e9206a086c35a404583d240d410d90391a1100f630d84e108f100e67b38be7158e142c0014011846e189c1b8811d066a004415485870535004611b862706e2222c08e833502f20624209804e801b175c0f490350336086c00681bf048a093c81c8063097500360f485de8017377414e841307290006005803900020f5400685111ba1003601c800b001a000400883d5000e00f402d822d03da3c7c07284cb00220f54003803d00ea01145c38aad15f20d6c124806e808b0f54003803d07c21c1437e870719761a4c35e804504921df4791812b161d01d61ea8007007a2ad435b8b0280b70f0c03a83d5000e00f4265805a80eb0f54003803d16f6292c0d48b8680b70f54003803d0786015c4e6801f075a052202bca5714c628941248502808b05f455a40118a1e09041ea8007007a0f0c457801120ba007c39d4011845622d431383d5000e00f426580108073002c09d800b000200341e1804500b600f4286853f007208840bb85d300ea16ec04285391b6a01dc03c84a700ad01e6000850d0ba6003429f803907aa007c75481050146279c0fa89a7130e13541e940779496298c3d78a7680eb14fc01c8221000205dc042800d07aa189c7d5811d03860dc465087971415016e28685070996016c7338db50a7e00e44a88a631a8a0f84223870714ee1af4218405b9b6a088431388af02b6004482e90a2802328941f08d31002101166da8395116a14e411087230ac63dd42fc8471008a00f4042805780ae38fc37f8689003e016c082898703e9015e4c38a76808b36d42658eff14c6039c53b400d8a7e00e400083d5074a00bc2a38f6717ce20846dc817f0a6a104428389c50c2600a4003808d001a000c020cac71f2a40dc0b680d680532f9c28388211ece02140018ac704e609bc2b04003874a000c0508f53016a0a9428f80d6801700041ea800b000e00a401e805700822ee426582c304b50106000805700823c841ea800b000e00a401e83c3008a13f403a82251e3e219c1078abf036a2c3a03ac3d5000e00f40dd8034808b015c0338041801600a403a807707aa001c01e80450082219a022c0570002002c014807703360f542be8d61000e00f406d804506723bcc2ec859f018a202440587790a56263203bc3d5000e00f466b8a5680eb002c01483d500ae15f400380db09fa) (q (ReplayFast.packedGroup 6 0x28fa00dc01100ae008404e80a30036021c03d83a917c2063c0658f2f01aa03bc104907717f6173c86b85570f4503be06a9077172503567c88b948037004402b8021013a028c055808700f60ea40c780cb014a12fc5bd8bb705fa00d421d801b020e035458140cb8ae23b8a055c07b1769028e000807b07522f8430c85b71eba295c124818f0146138c7ba8a770a72435c1f38648814716dc04383fd184200fc2b88c4b0aae1fec06582f5082a10140e590d1009a354440990cd0f4d02763a680568043027402b801104a609ac045818f00f61d341d48be10c3215d480b8f2f081a0bd41c381dd06d6190427e80ab01de028c01081af209207d2077c6410caa2ffa055c6551731028e143893a813b015c04e801104a609ac2ba808b1eee13641d48be10c32405c62582f5070e0774320836b14ee24ec1438a72813b00440c7805780ae0674008812d02e6041c830818900ff08d42634057800e0044129826b00fe015c04e801f014608d40608141081e041c29c80270cca05ac09f84410126173c25f84650e2e1c4c38c86831a8234140558c9d034e0692060c1070356274c27e8395070e053a051c1ad03ce052a04ec05701460274867818a81473d640c14095846a026203fc085036d01be26f8eb880772ccc3108b3e8023116c0078011007601bc22d800f00420f2c03f8be1018e13f45a2824903c200cc182407f811a2084263406f800e137c04383a905de0ff4037811d00fd01be4d780070c3201bc04390111eba2f841d484df07fa02542ab8571107a1e7204ac00709be0ea404383fd007e2f8461082ef04861dcc2c4859109ea366410081fd1b3a04440a282eb00a223c406581d2807700ec07d8007023a137c04383a905de0ff403fc789206501be6d18006807700ec07d800709be021c6d183a917c2186480883fd1eba15c42ab8c4b139a1e7201dd0c10486200459b80070076137c04383a917c218648088fa307fa16247ae8d490ce21e7201dc00709be021c1d48be118421dcc2c490aa8023004401d88af04a609ac03790c1098e02241d48be10ee613d41628187196501be860844f01be04640a0818080770044037845b001e00ec22d800f00fe002c0dd81ab04260a340cb8221024a05d203fc00b022201fc0d58213020a420a01dc03b21822d8c830810516a100ee860811100fe06ac08280b4802301bc22d800f012a094c135803b0c4e08dc00880a3033200a426340a380ea15d43f24011810a004201dd0c10076028c8308b62807704741b880852182028c830818b09be0ea45f08165203a405c3b98ef3028e314404d84f5007616c204ac06f08b6003c060812101de02241d4800b012a020c051906102d203cc41540ef84a609ac0cc81ab0146084c830828d0312002c08f881b17ce156c01440c1822a368c26f808507522f8430c901100fe405c79783fd081a3d7423b80e50ff615d40bd85890c82057c0fa80c10042418459880ef182904560d580850016208408a811f84260a340cb8221107a047c09f4125907a047e2e78888822b028c05ad061031501be129826b08b6003c07d808500de113c05a80df022a137c0ec811987521dcc2c881dc822b02d408a818080df02140378371023a015c26f81d902ca40746d1808507522f8480b87730e22051c62584f5013600ec05185b081f704b40638b36816b044405a406f80de02d602b807f89be02141d48be105de0ff480b903302aa165c2aa406f80ae368c26f808507522f8430c901107fa405c797841108ee107c2ba87fb0b1205ec320815f1731015e042882102b9010600780010027004c0ad80411cde02d4073404182b602d40208e6f04920f2c79081ab02820d6c11f818b041e08e40958fdf02d5010662b815b016a39bc0a440139c22010402b815b00de004c7c18dad018e18645f080e5023e103427e8abf03fe2a4a009c1e100fe09040d5835b040e03ec14680230026098a03fd0c101cd01be0ad804b018e2ad202bc15b0212031c55640419c22000e02b806f00ae01fc4f6815b023200bc1d28be71ece076c716816f00060f440204119848206ac1e581490492078410386c7025605aa02bc07f2182015c02dc14900b6062a03fc12500fe01be03e806e80ff09040998115023205740d5853700fe03ec09c8135125e05466fd8f02824b43040ae805780fa036c7c140018002015c0c28125006229c2092c00100ae255c0c28151112a0e8c75e8125072105460008a7080af000451483cb030a003c02b8a5b02a206845408135125e12d434b871f0a7229c444a8f69082e10e424741a19452296c0c28249149e0f2c0f08a710a7237bc51c812b0efa1b1c34c820503d632ec130836109122a120a8ca4f00b62a0a02bc057000205440c2874f14e105460c283cf00eb0ea47d04057800206142c78a708003003c000807500ad00c61e683a30722225475e850b0802108415b851f0061049628580d081630b346378d0880eb056c03a893f144a225477b83a7034101d603a88951dee319c1cb83a7079a0e6477b815b016101d603a812502b606d40de8a5714e604d449784b50d321c840a884dd14ee0d842e786370cc1054643288f70fa205441f288c0837b15c452b8a7314ee24bc25a83610b9e18dc34c87210cc106d67b8807582b601d41e688951dee0e9c1cc81a198ce0e5c058c4490b2a) (ReplayFast.packedGroup 6 0xd4401d84150a3a1d441de8405033614c400e802514ae068c20683cf09820f2c080801f018a392473987ed18621a1c34683b102621a4c03886bb188201cc26b8f7502ce11ac12585c304f902a603a800b0c321d3c2068a571b422eda021c0f916f62ee45db80431c8101d6058800b001a0234054882100da01d2058c0a90492002c006808d0afa1ea427f905904a20acc7f640a9801600340468821029102660128f60811f04042608135125e368404786970d76109a047c3cb026a159c497407582ba3e4404c404188b60102036c51101ed010e09a868d0d763c0a01cc3a3083a030a005c00b0152003409d80430072062a021c1e9053e2b1a01cc533033600e422d825304d607a4036800d198e06ac19c8b190b3e2b1c05a82c51faa09340a082b8807300e410d81e9001a052c14b8ac6807307a4006813b0072062c10d800d03d200e438d90350a1604ec0588d090b72094c13580430af201d40a08d4480eb01b406c80f9008640d428584fd03d2086c684819b04a609ac0368673011e1a3c03a84a308ea383410c813f03560d5458c831f0c8624ea047c06d196a0362021d03509fa0364036808f01f201b406c8cb50d1e1a1c2518e0d206208642fc8161028206ac0218c1902d5023e26990350a16086c27e825304d601b406c8449196a01d60cd868f0946383481882190bf205040d5847906aa10440d8402f843a420200bc1ab011e1f5a005c00d00da005c005802f00b201d404483a9079e03bc46e8bea805f005c0dd800b802e002c11a802984a609ac7b383a5005e2f9c208817f1ade184c014400b80da03641e5800b02ba02d40a580c10982103c7248e6b0d0e10e429c80b70dc902d603680d902961d140b5400b82ba01b405a88af0356002c08f40b580da0364006816b20ba03140958197027e13346454017816a163c05a80df002e01b4006808917c218641d4818f1b1642cc27a820105ca0ea406d905d0f09005e06f80b5001a02245f086190752063c80885891b1642cc27a82011b320bac22782c502ae32cc00b80d701b9037e05a800d01122f8430c83a9031e362c06f82710f89037e5f084f501120ea438890110c32087447880510b3e3ccc1518703120e09940ac80d70c6502d686080d900da03e403680b502b9036606c806d00b202a400840d980da016400881e9001a00e426340c38e720e4205fc7e903e902ee7e981aa816f1a4c820852c81670f3c56040ad879e0e7435c409581d604ac8388fdc80db01b40548094815700ec01840a9801a02240f480a8812b01b404a8c57015604ec0d440ab801a315c0ce80c5081e13040f4821b0336342414580d903560ce42cf8ac70131025662b800080db01b404a808908b600345f086190752020441085b7081a0bd4710841500221454202840300ea15d41e783fd01de292c27481271bba03f4260822102e217e433a846b04f209ec389824f0512350401580bb003a03740fb830b0c1e28ca04ac06d08b602ac6da8094815743047088098813b03f429985ff1c361c5c38984a31a8240ec2a281a7000902066da818e80db3844000400d82b60274036808113c20032040c06d013a056c00880811b6d029629c82271bb1027604e806d1aa6021c051cd0d031d028612485330eba1524160825f10ea1ba476d409d82b60032036c15b001a35fc003405782b60da2027d09d0159006612980188093067c41140458b7a262a00dc3cb0fb50036008801b001a01143a6881d0062066c04383a917c2186469084fd0a26176402482f5070e10542d08405003a013c0128d5100ae0eac61d405780ae138c713857b014a19041fc893b07720d1c1a28cd480af30840618034809f2f8427e80ab0c422fe2024c087014100d601a8bb90a66267c85b4045801a0044129826b0e9a00861d48be10c32144c0f4808b00a223c4022837106ce07742c982f51956137c72280b30321003600380110276094c135801b002202146b5800d029602146b58141031607a410d819b04ee09341278d811e4e007c2df81aa801b02146b58141001a0f4c6b081e9010a35ac10d819b206a09dc05f850b049a093c6a281dd185e0ef41c68049038e34e2006c0851ad6062c2998141079607a4042821b001a342413b8025049a093c4658d80801b13540f480850436342481a8277049a093c01080b7001900860f48085049a093c6c08c2f03ba0ddc0c98ecd09b640aa00dc01100362074000845b079600843a68031129e29d453989510a66021c1d48be10c32348428984150806013c08780df028a160a027c40f08b613cc51a8d89027a41c2010c02100021d340188a5714ea29cc5318533081e10ec254806c80770e8c44a8ebd072210742898414804304ec000845b00421d340188371045e04bc1d48be10c3207a47c983391332405c2898c4b05ea0e1c6a890d5069a29dc314833111aa057a010c08b0752013a00dc011000e35b404c40118076006c02b80110042063c04e874f01462d7a077c3a90aea022403a83fd0772199427440a38e9e186420683a9014615d4044807507fa0ee4274866516c21dec5a840a39f222d1204ec74f166d00ee01080570036004401d809d1f22028a06ace1f187d028e5a282350b1d02761e78075031d00ee5f084fd013a022459b8235007502764108b368043015c00d8011004208d451f40218b1e))) (q (q (ReplayFast.packedGroup 6 0x1a346a086bb1fae3abc25a8077021a2d4c206894b007100460008017000e044c01480d3005e06ac07f804b041a0d6c04680b900be1a3c25180c51c1a0cbc27e81df007622e4008403b8f361dd4121819b1a7a167c1498cac805f000400b80070052034c089804b005e05b4074801f0076000406286870d161a346168d410d7637c47bd8eaf021a103403b84490d4900ee00080170052034c025818d1d92073405c81c5021100be0008017000e00a404680d30002045c089804b018a03e43b88fdb019a0b4416582d50f061dfc1b0825700ee1e0430f90008053000400b80070226015c0098102802f000401780b9002e00a4073402f80020174084802f208a0122017c0011c22034c02e810903d206340788205043206ac0cd8d09067200ec58c8d51003a016c01782b901360eec12684051a3a0c5c18a847f002d016e0008e1101a60174084819b01e208640d58339031a2c646a8801d06aa40d404b8738809300042998e1101a61d0c0008e1101a603e402d402f843a012401782b880bb000402d8e1120d6034a02dc00102260004042882101cd015e22d80558002005a027c2ad00022eb41428ace808f000455a40258002009455c80010206022402a4025809e011c0008103004a39bc5148055010e2a8c07c80010dda040a02ac001159a000486e8102804b0004299805502060094566405580022ac43538a28809f0004081897d12fe2b745f08539015a1d3c5664047800208140818f3b14520834108820915862b742878ab08087004c0074041810e0ea4065403b8336086c76982c504a609ac034403787ce17c2017c24f13f1009e71e867a80470d5406140178046384400b4023802e03c40c6810301a6103c00f8037004e044c26080c501c205b401d80b9004626740844023803e103c26080c501c205b4083809d042e01dc64e802306e61a2c2fc8d41000a0a2c017402781a6005c08180270172021486781091ad6039a013c017006e040c06980f1031a010410f802702d9010625f884500ed00de0d580d3003e040c01d85bf017100d610b85050dd5005e081804b002e103c00381130982010401b80070226012c19b80348083040c0038113081e05b40498bdf021a013c073403b846a039a01bc0b9006e02ea01ac1ab006a00e60528108806b130401a403782a63bc200bc10301a6012c2078107003e001c08984c1018a392473980e10d161a3421c816d1a821aec8718163102e005a019c7bb0e49009603c8eba8047041c2078fb11939006e03d80068033021c687401184a615f43bc400d9daa0202005c6070bfe02fa001c8950072163a000c00b0002000c00780590022207400580010006003c02c8011001a36e4263400b801a002c0008003001e01640198be109fa031c00c862116c50066006800b0002000c00780590066031c5a24003800200340018019045a3cec22d807e8033006400182251e76116c000800d00ce144c26383a504623d9a00cc01908b6063a00cc00d001600040018019031204b410584c7009e2f9c0be84fd0876383400d872a8033116c00c81768007002c000801100da003422d80030002020c01b800b006600440558023147d000e0008011001a00dc00580330336116c5f086190156144c28582f5082a1684202801d004a00b401d800305ca0ce47ea83ed08b1000e0018a3c8077000400682f1000628fa01bc00d00160004008803308b602ac5a24033833a05dc032818880471104124803301ea017c3508687003626e44dd8b7516c602cc01c88948007116c1e58055006630ec34a86990d121d4c65d873d00be0174085905b00120284299884a800300040018f810006008c0004035902e391c03140238026006603e80a28007000402c800b003200dc01a88d90006052c06284c1050609240ae816b0a060cdc0d5401980320004011804f0076004c0a5403b8982103c01d83cb031614cc0238095035613e40b5403b8016016c0ae40238016013c0a440198002016400c803511b2000400580030296103c0114037800201640058149006b010411a40198002002c0068035049215f400c864b06c21334276871511c2015c31a87551e4a01aa011c14b02ba008c0b04035801600340bc857d006e192c2768656800301d401a8001079e0ea41a88c3e800300d403a804300021d3c30c881d081a292c539802381fa008c01d404380ea00d430c881d0e9e10340218249003e03e401d8b9503c208246df404380ea1d3c30c840d0016007c07c8bb70077031458b403580ea00d45f086190b6e103401d80430002116c71082f5082a16842008405112a01cc53a800109820f2c2998047012a298c51a82e51faa066c111833908b2075c1f64043807601d45f084fd006a002c00686210086031c03983a917f2281c038407387520d441e78d3b0ee5010e5f086190b6e116c20a8405031e066c7248099003900ee03a8be109fa00d43a7803b000218845fe8135125e03e40a8403b80ea1d3c5f084fd006a00ec539892f0d2e1aec07e8bd48077023c3108bfc806b002c8508075001a00ec01a83cf07520d441de90b3018e010c038cbad017a15ea021c00b176900d601d800100ea002c5f086190e9e13f42db8bb50822010c28590a113ae168c1aa80348087002c021403b8016428403a845b01520f3c5f086190752063c289850b070e) (ReplayFast.packedGroup 5 0x122004c009000e1d3c83b8011007601aa00ac00701ca041c009cf83002100260098011020e001c009801100a614cc1e38619001e2f842db84150b4213f4206874f1b120ed438b8713001200542518d410096438c03880390042011a007c00700f61d3c0078039018a01ec02484b5000e18641d48031002203e40138473002e3ccc3fe4017800e003c01c83a90c3201ec02484b50062004407c8f5d17c23bcc00d802708e6013c20c841b00c6018400b84110ff6416436580290b9e23d442f802f0a36146429581370aee21b402287410bba030a014c039009212d447c40279076012400384dd1eea00bc2e7863710b200dc429401b91de11cc41c400f801e006c0148d61007a01840318041009a314c00384df00f618645f083a9103a07942088f5d0b5e06cc0dc83fd01861fec057857b004e1844661809f00ad013600384df0c320ea440e8d2100a201342088f3307fa030c064802d1aa215ec3088cc3023501060438006803700f400d400f807a006c22d815b001e00f400384df00f6011c02482091eb201ac0378657008200ba037c0070ae200bc2598be1010e155c3cf403d800e0ea480b803d1a9a00443c8808b09be01ec0358049005e01cc25985cf0c6e01d201ec0070f22022c26f807b0aea30f401e806f077201dc2d48c9100f101ee00383cf09a2112467083a9175a00fc053407991f600ba03bc3b708f20e3461b407582ca04741b88c510322224c496407380ae1694017407184223832032c5cf00e20fba02ac45b00aa0f3c032806300c203545f0406588b6015444a841d1dee16541e783a707321ae45f3404b8e3200a468289fa80871d34003403d8c3615c426f80cb07f60edc61b838d0079009e08e84df0af61e240768e2b06ea113402180270321010e08e8677032a31447998e90807708b400c403188b601640214013800e39bc0098065000e0ea41c884fd071e10347c180e50032081403e80591c1a1cc462080310076012a009c013000e116c29f818e80cb3b3c003403b801e181c2358d89094e3a8c01d4031800e14fc694818e8027004c01240199e76001a008c065002200641d183910a16225475e87bd01a200c2038c3f107e623e200cc0650022163c11a83cd0032031a000c001130501b6000814280d70004568406980022a9a033c00112d501960008a2480c700044b84061800225ca02fc001155501760008aa880b7000454d405780022afa025c001153901260008ace80770004552403980022a7a017c00115a500a60008aac802f00044b740118002034a003c0550002004400b8007022600a4069802f035603fc025820d06b6007c06280610d16)) (q (ReplayFast.packedGroup 4 0x19402e4003800e000c00483cf00023d6a001c0070c32003c004800117c216dc20a840107520f3c1fa84d706a201f400880890006129c2068e490d1a310423585f90d761a2c6a08e6b0882007c24180c521c60ef43f6816702c6024414585a706b20aec18487bb02520cec252806d0d621b5414781a3040617cc1964001800201540044001800e000400484d70aee192c1e78043001e00545f083af09fa0044724868f0946002c0068e490d1a310435d868b1a82186420684c1018a063c735846b000a059c0d18380801b001c00484d7079e0ebc008801f075218645f085b709fa103400a8577007e010c006806720be00d44cf805f0046066c19c84010bb2167c3fd400d84221d0c1d983d8801701a4038805a8007001c0728101002500060038001011215ea000c0090086001c1d480010c323dd4007838717c23254006818f0016000a006c0cf00b9002e0d990d08007031400383a900120d441e780430c3200540078be1070e0fdc1de85310b6e10542028c95031e0bd400084fd09060074015802d0006005c0088019001a3c241028323001600ca00bc03f008601643a181270246081479382b9029a038a001c0090086001c7c180110e860814183859f0fd500060038619007e00240078001070e000c0354009801e009400480070e9e) (ReplayFast.packedGroup 1 0x800f004900060038009079e010c0008003075218645f08f5b07ea16dc25384d70ba6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25055 : (runProg 6 (evenMask 217) (s25055,get4 s25055 0) p25055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h36 h38 h44 h52 h55 h56 h68 h71 h74 h85 h98 h102 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5018 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z6577 u35 35),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R Z7795 u35 35),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3173⟩,⟨⟨Z394,(R Z5412 u56 56),Z394,Z394⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7022,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2381 u102 102),Z3316⟩,⟨⟨Z686,(R (R Z5775 u36 36) u56 56),Z686,Z686⟩,⟨Z1508,Z7332,Z1508,Z1508⟩,Z2548,Z3691⟩,⟨⟨Z818,(R Z6158 u71 71),Z818,Z818⟩,⟨Z1655,Z7507,Z1655,Z1655⟩,(R Z2911 u116 116),(R Z4754 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5098 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1125 85),Z6706,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2219 u108 108),Z3201⟩,⟨⟨(R u10 Z475 10),(R Z5495 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1378 91),(R Z7074 u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2432,Z3415⟩,⟨⟨(R Z718 u74 74),Z5829,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1539,(R Z7367 u35 35),Z1539,Z1539⟩,(R Z2644 u116 116),Z3756⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6276,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1817 u97 97),Z7545,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2944 121),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u68 Z184 68),(R Z5154 u36 36),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1141,Z6938,Z1141,Z1141⟩,(R u37 Z2285 37),(R Z3258 u119 119)⟩,⟨⟨Z565,(R Z5616 u36 36),Z565,Z565⟩,⟨(R u27 Z1399 27),(R Z7120 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u44 Z2448 44),Z3491⟩,⟨⟨Z749,Z6038,Z749,Z749⟩,⟨(R u27 Z1566 27),Z7410,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2762,Z3835⟩,⟨⟨(R Z932 u66 66),Z6358,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1960 37),Z7664,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4860 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5273 u36 36) u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6981,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2341,(R Z3289 u56 56)⟩,⟨⟨(R Z669 u69 69),(R Z5734 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1475 85),(R Z7166 u71 71),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2477,Z3596⟩,⟨⟨(R Z798 u8 8),Z6100,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1626,(R Z7456 u35 35),Z1626,Z1626⟩,(R Z2803 u102 102),(R Z3991 u8 8)⟩,⟨⟨(R u52 Z1002 52),Z6490,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7711,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z3112 57),(R (R Z4900 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5047 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,(R Z6592 u35 35),Z1107,Z1107⟩,⟨(R u121 Z2106 121),Z7809,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3180⟩,⟨⟨(R u68 Z398 68),Z5440,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7030,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2398,Z3373⟩,⟨⟨(R u10 Z690 10),(R Z5780 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1513,Z7338,Z1513,Z1513⟩,Z2574,Z3697⟩,⟨⟨Z822,Z6236,Z822,Z822⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7514,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2931 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5116,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1129 85),(R Z6895 u71 71),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u44 Z2227 44),Z3205⟩,⟨⟨(R u10 Z482 10),(R (R Z5547 u36 36) u56 56),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1382 91),(R Z7081 u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u44 Z2436 44),Z3443⟩,⟨⟨Z724,(R Z5848 u56 56),Z724,Z724⟩,⟨Z1544,Z7374,Z1544,Z1544⟩,(R u52 Z2651 52),Z3799⟩,⟨⟨Z904,Z6296,Z904,Z904⟩,⟨(R u98 (R u68 Z1857 68) 98),Z7635,(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,(R u121 Z2973 121),(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),(R Z5174 u56 56),(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u55 Z1158 55),Z6948,(R u55 Z1158 55),(R u55 Z1158 55)⟩,(R u101 Z2304 101),(R Z3263 u119 119)⟩,⟨⟨(R u68 Z596 68),(R Z5648 u56 56),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1422 91),(R Z7127 u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u44 Z2452 44),Z3546⟩,⟨⟨Z754,Z6054,Z754,Z754⟩,⟨(R u91 Z1585 91),Z7428,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2777 u38 38) u56 56),Z3861⟩,⟨⟨(R u27 Z945 27),Z6370,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1973 37),Z7677,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4867 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z5307 u56 56),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1234,Z6987,Z1234,Z1234⟩,(R Z2354 u38 38),Z3293⟩,⟨⟨Z673,(R Z5749 u56 56),Z673,Z673⟩,⟨Z1483,(R Z7298 u35 35),Z1483,Z1483⟩,(R Z2484 u108 108),Z3614⟩,⟨⟨Z804,(R Z6122 u71 71),Z804,Z804⟩,⟨Z1635,Z7463,Z1635,Z1635⟩,(R (R u55 Z2827 55) u56 56),(R Z4353 u56 56)⟩,⟨⟨(R u68 Z1027 68),Z6501,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z2046,Z7724,Z2046,Z2046⟩,(R u121 Z3136 121),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5069 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1111,Z6610,Z1111,Z1111⟩,⟨(R u98 Z2148 98),Z7836,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3187⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5452,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1344,(R Z7057 u71 71),Z1344,Z1344⟩,Z2406,Z3380⟩,⟨⟨Z701,(R (R Z5785 u36 36) u56 56),Z701,Z701⟩,⟨Z1518,Z7345,Z1518,Z1518⟩,(R u98 Z2586 98),Z3743⟩,⟨⟨Z827,Z6250,Z827,Z827⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R Z7531 u35 35),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,(R u121 Z2936 121),(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5127,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,Z6917,Z1133,Z1133⟩,(R u44 Z2235 44),Z3209⟩,⟨⟨(R u91 Z544 91),Z5591,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z7089 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2440 44),Z3463⟩,⟨⟨Z729,(R Z5857 u56 56),Z729,Z729⟩,⟨Z1550,Z7396,Z1550,Z1550⟩,Z2700,Z3814⟩,⟨⟨Z909,(R Z6314 u35 35),Z909,Z909⟩,⟨(R u37 Z1882 37),Z7642,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2977 121),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R Z5183 u56 56),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R (R Z1199 u71 71) u119 119),Z6954,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,(R u101 Z2313 101),Z3268⟩,⟨⟨Z621,(R Z5671 u36 36),Z621,Z621⟩,⟨(R u91 Z1426 91),(R (R Z7142 u35 35) u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2463,Z3563⟩,⟨⟨(R Z772 u71 71),(R Z6068 u35 35),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1592 91),(R Z7435 u35 35),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2784,Z3879⟩,⟨⟨(R u91 Z971 91),Z6450,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1995 101),(R Z7697 u35 35),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u52 (R u44 Z3072 44) 52),(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z5377 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1240,(R Z7003 u35 35),Z1240,Z1240⟩,Z2367,Z3301⟩,⟨⟨(R u10 Z678 10),(R Z5765 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1500,Z7304,Z1500,Z1500⟩,(R u121 Z2516 121),Z3620⟩,⟨⟨Z809,(R (R Z6134 u35 35) u71 71),Z809,Z809⟩,⟨Z1646,Z7476,Z1646,Z1646⟩,Z2899,(R Z4733 u8 8)⟩,⟨⟨(R u85 Z1070 85),Z6514,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2056,(R Z7771 u35 35),Z2056,Z2056⟩,(R u121 Z3143 121),(R Z4933 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5084 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,Z6618,Z1115,Z1115⟩,(R u44 Z2171 44),Z3196⟩,⟨⟨(R u65 Z450 65),(R Z5472 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1356 u74 74),(R Z7065 u71 71),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2417,Z3388⟩,⟨⟨Z711,(R Z5798 u56 56),Z711,Z711⟩,⟨Z1534,Z7352,Z1534,Z1534⟩,(R u55 (R u52 Z2595 52) 55),Z3749⟩,⟨⟨(R u65 Z859 65),(R Z6260 u35 35),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1812 u97 97),(R Z7538 u35 35),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u121 Z2940 121),(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5149 u36 36),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,Z6926,Z1137,Z1137⟩,Z2276,Z3234⟩,⟨⟨(R u91 Z554 91),(R Z5604 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),(R Z7112 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2444,Z3471⟩,⟨⟨Z735,(R Z5870 u56 56),Z735,Z735⟩,⟨(R u27 Z1558 27),Z7403,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3820⟩,⟨⟨Z922,Z6338,Z922,Z922⟩,⟨(R u101 Z1896 101),(R Z7657 u35 35),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2981 121),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨Z247,Z5191,Z247,Z247⟩,⟨Z1212,Z6974,Z1212,Z1212⟩,(R u101 Z2322 101),Z3276⟩,⟨⟨Z650,(R Z5703 u56 56),Z650,Z650⟩,⟨(R u91 Z1430 91),(R Z7149 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2470,Z3572⟩,⟨⟨(R Z776 u71 71),Z6082,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1606,Z7441,Z1606,Z1606⟩,Z2794,Z3885⟩,⟨⟨(R u91 Z980 91),Z6461,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7704 u35 35),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R (R Z3102 u108 108) u116 116),(R Z4893 u8 8)⟩⟩,⟨⟨⟨(R u68 Z390 68),(R Z5386 u56 56),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1251,Z7010,Z1251,Z1251⟩,(R Z2376 u102 102),Z3311⟩,⟨⟨(R u10 Z682 10),(R Z5771 u36 36),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1504,(R Z7311 u35 35),Z1504,Z1504⟩,(R u121 Z2529 121),Z3668⟩,⟨⟨Z814,(R Z6139 u71 71),Z814,Z814⟩,⟨Z1651,Z7501,Z1651,Z1651⟩,(R (R Z2906 u116 116) u119 119),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R u85 Z1086 85),Z6530,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R Z2060 u102 102),(R Z7784 u35 35),(R Z2060 u102 102),(R Z2060 u102 102)⟩,Z3158,(R Z5008 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5020 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6580 u35 35),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2096 121),Z7803,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3174⟩,⟨⟨Z395,Z5431,Z395,Z395⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7024,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2382,Z3326⟩,⟨⟨Z687,(R Z5776 u36 36),Z687,Z687⟩,⟨Z1509,(R Z7334 u35 35),Z1509,Z1509⟩,(R u52 Z2552 52),Z3692⟩,⟨⟨Z819,(R Z6160 u71 71),Z819,Z819⟩,⟨Z1656,Z7509,Z1656,Z1656⟩,(R u57 Z2915 57),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5099,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 Z1126 85),(R Z6889 u71 71),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z2220 u108 108),Z3202⟩,⟨⟨(R u10 Z478 10),(R Z5503 u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1379 91),(R Z7076 u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2433,Z3417⟩,⟨⟨(R Z719 u74 74),(R Z5832 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1540,(R Z7369 u35 35),Z1540,Z1540⟩,(R (R Z2645 u116 116) u119 119),Z3757⟩,⟨⟨Z883,Z6282,Z883,Z883⟩,⟨(R u98 Z1845 98),Z7558,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2945 121),(R Z4810 u8 8)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z5156 u36 36),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1147,Z6941,Z1147,Z1147⟩,(R u37 Z2291 37),(R Z3259 u119 119)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z5634 u56 56),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u27 Z1400 27),(R Z7122 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2449,Z3493⟩,⟨⟨Z750,Z6040,Z750,Z750⟩,⟨(R u27 Z1572 27),Z7423,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2771,Z3837⟩,⟨⟨(R Z933 u66 66),(R Z6365 u35 35),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z7666,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4861 u8 8) u36 36)⟩⟩,⟨⟨⟨Z287,(R Z5276 u36 36),Z287,Z287⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6983 u35 35),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R Z2350 u38 38),(R Z3290 u56 56)⟩,⟨⟨(R Z670 u69 69),Z5736,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1476,Z7293,Z1476,Z1476⟩,Z2481,Z3602⟩,⟨⟨(R Z799 u8 8),(R Z6106 u71 71),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1628,(R Z7458 u35 35),Z1628,Z1628⟩,(R Z2804 u102 102),(R Z4023 u8 8)⟩,⟨⟨Z1016,Z6492,Z1016,Z1016⟩,⟨Z2042,Z7718,Z2042,Z2042⟩,(R u57 Z3117 57),(R Z4901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5051 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1108,(R Z6600 u35 35),Z1108,Z1108⟩,⟨(R Z2112 u97 97),Z7811,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3181⟩,⟨⟨Z399,Z5441,Z399,Z399⟩,⟨Z1307,Z7035,Z1307,Z1307⟩,Z2401,Z3375⟩,⟨⟨Z691,(R Z5782 u36 36),Z691,Z691⟩,⟨Z1514,Z7340,Z1514,Z1514⟩,(R u98 Z2577 98),Z3703⟩,⟨⟨Z823,Z6238,Z823,Z823⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7517,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2932 121),(R (R Z4774 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5117 u36 36),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u85 Z1130 85),(R Z6896 u71 71),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u44 Z2229 44),Z3206⟩,⟨⟨(R u10 Z484 10),(R Z5550 u36 36),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1383 91),(R Z7083 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2437,Z3445⟩,⟨⟨Z726,(R Z5849 u56 56),Z726,Z726⟩,⟨Z1547,Z7376,Z1547,Z1547⟩,(R u52 Z2656 52),Z3810⟩,⟨⟨Z905,Z6306,Z905,Z905⟩,⟨(R u37 Z1879 37),Z7637,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2974 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z5176,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u55 Z1167 55),(R Z6950 u35 35),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u101 Z2307 101),Z3264⟩,⟨⟨(R u68 Z608 68),Z5656,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1423 91),(R (R Z7137 u35 35) u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2453 44),Z3548⟩,⟨⟨Z760,Z6058,Z760,Z760⟩,⟨(R u91 Z1586 91),Z7429,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2778 u38 38),Z3866⟩,⟨⟨(R u91 Z964 91),Z6372,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z7679,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4873 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R Z5323 u56 56),(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨Z1236,Z6989,Z1236,Z1236⟩,(R Z2355 u38 38),Z3294⟩,⟨⟨Z675,(R (R Z5757 u36 36) u56 56),Z675,Z675⟩,⟨(R u85 Z1487 85),Z7299,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2485,Z3615⟩,⟨⟨Z805,(R Z6124 u71 71),Z805,Z805⟩,⟨Z1640,Z7465,Z1640,Z1640⟩,(R (R u55 Z2829 55) u56 56),(R Z4355 u56 56)⟩,⟨⟨(R u68 Z1029 68),Z6502,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2047,Z7726,Z2047,Z2047⟩,(R u121 Z3137 121),(R Z4911 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5078 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1112,Z6611,Z1112,Z1112⟩,⟨(R u98 Z2160 98),Z7841,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3192⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5462,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1348,(R (R Z7059 u35 35) u71 71),Z1348,Z1348⟩,Z2412,Z3382⟩,⟨⟨Z705,(R Z5786 u36 36),Z705,Z705⟩,⟨Z1526,Z7347,Z1526,Z1526⟩,(R u98 Z2587 98),Z3745⟩,⟨⟨Z828,Z6252,Z828,Z828⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z7533 u35 35),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,(R u121 Z2937 121),(R Z4791 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5134 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z6921,Z1134,Z1134⟩,(R u44 Z2239 44),Z3210⟩,⟨⟨(R u91 Z546 91),(R Z5594 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R Z7107 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u44 Z2441 44),Z3465⟩,⟨⟨Z732,(R Z5858 u56 56),Z732,Z732⟩,⟨Z1551,Z7399,Z1551,Z1551⟩,(R u55 (R u37 Z2703 37) 55),Z3816⟩,⟨⟨Z913,(R Z6316 u35 35),Z913,Z913⟩,⟨(R u37 Z1885 37),(R Z7652 u35 35),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2978 121),(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5187 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,Z6958,Z1201,Z1201⟩,(R u101 Z2316 101),Z3270⟩,⟨⟨Z639,(R Z5689 u56 56),Z639,Z639⟩,⟨(R u91 Z1427 91),(R (R Z7144 u35 35) u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2464,Z3564⟩,⟨⟨Z773,Z6070,Z773,Z773⟩,⟨(R u91 Z1596 91),Z7436,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2786,Z3880⟩,⟨⟨(R u91 Z973 91),Z6452,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2009 u71 71) u119 119),(R Z7699 u35 35),(R (R Z2009 u71 71) u119 119),(R (R Z2009 u71 71) u119 119)⟩,(R (R Z3099 u108 108) u116 116),(R Z4886 u8 8)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z5378 u36 36) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1246,(R Z7004 u35 35),Z1246,Z1246⟩,Z2368,Z3305⟩,⟨⟨Z679,(R Z5767 u36 36),Z679,Z679⟩,⟨Z1501,Z7306,Z1501,Z1501⟩,(R u121 Z2519 121),Z3661⟩,⟨⟨Z810,(R (R Z6136 u35 35) u71 71),Z810,Z810⟩,⟨Z1647,Z7478,Z1647,Z1647⟩,Z2900,(R Z4735 u8 8)⟩,⟨⟨(R u85 Z1073 85),Z6516,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2057,(R Z7773 u35 35),Z2057,Z2057⟩,(R u121 Z3144 121),(R Z4948 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5089,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1122 85),Z6619,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u44 Z2177 44),Z3198⟩,⟨⟨(R Z455 u74 74),(R Z5477 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1357 u74 74),(R Z7070 u71 71),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2429,Z3390⟩,⟨⟨Z712,(R Z5811 u56 56),Z712,Z712⟩,⟨Z1535,(R Z7362 u35 35),Z1535,Z1535⟩,(R u55 (R u52 Z2601 52) 55),Z3750⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6264,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1813 u97 97),Z7540,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u121 Z2941 121),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z5150 u36 36),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1138,Z6927,Z1138,Z1138⟩,(R u37 Z2278 37),Z3240⟩,⟨⟨(R u91 Z555 91),Z5606,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R Z7115 u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2445,Z3472⟩,⟨⟨Z738,(R Z5871 u56 56),Z738,Z738⟩,⟨(R u27 Z1559 27),Z7405,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨⟨Z924,Z6340,Z924,Z924⟩,⟨(R u101 Z1901 101),(R Z7659 u35 35),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2982 121),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5218 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1223 u56 56),Z6976,(R Z1223 u56 56),(R Z1223 u56 56)⟩,Z2329,Z3277⟩,⟨⟨(R Z665 u69 69),(R (R Z5713 u36 36) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1446,(R Z7151 u71 71),Z1446,Z1446⟩,Z2471,Z3574⟩,⟨⟨Z777,Z6084,Z777,Z777⟩,⟨Z1620,Z7443,Z1620,Z1620⟩,Z2797,Z3886⟩,⟨⟨(R u91 Z982 91),Z6463,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7706,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R (R Z3103 u108 108) u116 116),(R Z4897 u8 8)⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z5399 u56 56),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1253,Z7011,Z1253,Z1253⟩,(R Z2377 u102 102),Z3313⟩,⟨⟨(R u10 Z683 10),(R Z5772 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1505,Z7312,Z1505,Z1505⟩,(R Z2537 u97 97),Z3670⟩,⟨⟨Z815,(R Z6140 u71 71),Z815,Z815⟩,⟨Z1652,(R Z7503 u35 35),Z1652,Z1652⟩,(R (R Z2907 u116 116) u119 119),(R Z4748 u8 8)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z6532,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2061 u102 102),(R Z7786 u35 35),(R Z2061 u102 102),(R Z2061 u102 102)⟩,Z3166,(R Z5013 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5038 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R Z6582 u35 35),Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z7805,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3175⟩,⟨⟨(R u68 Z396 68),Z5432,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7026,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2388,Z3339⟩,⟨⟨(R u10 Z688 10),(R Z5778 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1511,Z7335,Z1511,Z1511⟩,(R u52 Z2554 52),Z3694⟩,⟨⟨Z820,(R Z6166 u71 71),Z820,Z820⟩,⟨Z1657,Z7511,Z1657,Z1657⟩,(R u57 Z2929 57),(R (R Z4758 u8 8) u36 36)⟩⟩,⟨⟨⟨Z88,(R Z5111 u56 56),Z88,Z88⟩,⟨(R u85 Z1127 85),(R (R Z6892 u35 35) u71 71),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2221 u108 108),Z3203⟩,⟨⟨(R u10 Z480 10),(R Z5504 u56 56),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1380 91),(R Z7077 u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2434,Z3420⟩,⟨⟨(R Z720 u74 74),(R Z5833 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1541,Z7371,Z1541,Z1541⟩,(R Z2646 u119 119),Z3763⟩,⟨⟨Z894,Z6292,Z894,Z894⟩,⟨(R u98 (R u68 Z1848 68) 98),Z7560,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,(R u57 Z2950 57),(R (R Z4816 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u68 Z186 68),(R Z5161 u56 56),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1148,Z6943,Z1148,Z1148⟩,(R u37 Z2294 37),Z3260⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5636,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1401 27),(R Z7123 u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2450,Z3496⟩,⟨⟨Z751,Z6042,Z751,Z751⟩,⟨(R u91 Z1580 91),(R Z7425 u35 35),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2774 u38 38) u56 56),Z3841⟩,⟨⟨(R Z934 u66 66),(R Z6366 u35 35),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1962 37),Z7673,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 (R u91 Z3029 91) 121),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R Z5294 u56 56),(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z1231,Z6984,Z1231,Z1231⟩,(R Z2351 u38 38),Z3291⟩,⟨⟨Z671,(R Z5747 u56 56),Z671,Z671⟩,⟨(R u85 Z1481 85),Z7295,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R Z2482 u108 108),Z3604⟩,⟨⟨(R Z801 u8 8),(R Z6110 u71 71),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1629,(R Z7460 u35 35),Z1629,Z1629⟩,(R Z2805 u102 102),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u68 Z1018 68),(R Z6497 u35 35),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2044,Z7720,Z2044,Z2044⟩,(R u57 Z3118 57),(R Z4902 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5052 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1109,Z6608,Z1109,Z1109⟩,⟨Z2117,Z7816,Z2117,Z2117⟩,Z3182⟩,⟨⟨(R Z403 u71 71),Z5443,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u10 Z1324 10),(R Z7053 u71 71),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2403,Z3376⟩,⟨⟨Z699,(R (R Z5783 u36 36) u56 56),Z699,Z699⟩,⟨Z1515,Z7342,Z1515,Z1515⟩,(R u98 Z2584 98),Z3727⟩,⟨⟨Z824,Z6240,Z824,Z824⟩,⟨(R u98 Z1752 98),Z7519,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2933 121),(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5120,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u85 Z1131 85),(R Z6898 u71 71),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u44 Z2230 44),Z3207⟩,⟨⟨(R u10 Z485 10),(R Z5568 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1384 91),(R (R Z7086 u35 35) u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2438,Z3446⟩,⟨⟨Z727,Z5851,Z727,Z727⟩,⟨Z1548,Z7385,Z1548,Z1548⟩,(R u52 Z2662 52),Z3811⟩,⟨⟨Z906,Z6308,Z906,Z906⟩,⟨(R u37 Z1880 37),Z7638,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2975 121),(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z5178,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u85 Z1175 85),Z6951,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z2310 101),Z3265⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5659 u56 56),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),(R (R Z7139 u35 35) u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u44 Z2454 44),Z3550⟩,⟨⟨Z766,(R Z6065 u35 35),Z766,Z766⟩,⟨(R u91 Z1590 91),Z7431,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2779 u38 38) u56 56),Z3868⟩,⟨⟨(R u91 Z967 91),Z6390,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1985 101),Z7681,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u52 (R u44 Z3066 44) 52),(R Z4874 u8 8)⟩⟩,⟨⟨⟨Z320,(R Z5375 u36 36),Z320,Z320⟩,⟨Z1237,Z6991,Z1237,Z1237⟩,Z2356,Z3299⟩,⟨⟨(R u10 Z676 10),(R Z5760 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1493 85),Z7301,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2486 u108 108),Z3616⟩,⟨⟨Z807,(R Z6126 u71 71),Z807,Z807⟩,⟨Z1642,Z7467,Z1642,Z1642⟩,(R (R u55 Z2830 55) u56 56),(R Z4657 u56 56)⟩,⟨⟨(R u68 Z1032 68),Z6503,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2054,Z7731,Z2054,Z2054⟩,(R u121 Z3138 121),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5082,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,Z6612,Z1113,Z1113⟩,⟨(R (R Z2166 u74 74) u108 108),Z7847,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3193⟩,⟨⟨(R u65 Z443 65),(R Z5466 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1351,(R Z7060 u71 71),Z1351,Z1351⟩,Z2414,Z3384⟩,⟨⟨Z706,(R Z5787 u36 36),Z706,Z706⟩,⟨Z1532,Z7348,Z1532,Z1532⟩,(R Z2589 u116 116),Z3746⟩,⟨⟨Z829,(R Z6257 u35 35),Z829,Z829⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R Z7534 u35 35),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,(R u121 Z2938 121),(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5144 u56 56),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,(R Z6923 u35 35),Z1135,Z1135⟩,(R u44 Z2242 44),Z3211⟩,⟨⟨(R u91 Z548 91),Z5596,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R (R Z7109 u35 35) u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u44 Z2442 44),Z3469⟩,⟨⟨Z733,(R Z5863 u56 56),Z733,Z733⟩,⟨Z1552,Z7400,Z1552,Z1552⟩,(R u101 Z2732 101),Z3817⟩,⟨⟨Z916,Z6320,Z916,Z916⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7654 u35 35),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2979 121),(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5188 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1203,Z6971,Z1203,Z1203⟩,(R u101 Z2317 101),Z3271⟩,⟨⟨Z640,Z5691,Z640,Z640⟩,⟨(R u91 Z1428 91),(R Z7146 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2465,Z3566⟩,⟨⟨(R Z774 u71 71),Z6072,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1597 91),Z7438,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2790,Z3881⟩,⟨⟨(R u91 Z977 91),(R Z6458 u35 35),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2011,(R Z7700 u35 35),Z2011,Z2011⟩,(R Z3100 u116 116),(R Z4888 u8 8)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z5379 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1248,(R Z7006 u35 35),Z1248,Z1248⟩,Z2371,Z3306⟩,⟨⟨Z680,(R Z5769 u36 36),Z680,Z680⟩,⟨Z1502,Z7308,Z1502,Z1502⟩,(R u121 Z2523 121),Z3663⟩,⟨⟨Z811,(R Z6137 u71 71),Z811,Z811⟩,⟨Z1648,Z7480,Z1648,Z1648⟩,Z2901,(R Z4740 u8 8)⟩,⟨⟨(R u85 Z1077 85),Z6522,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z2058 u102 102),(R Z7775 u35 35),(R Z2058 u102 102),(R Z2058 u102 102)⟩,(R u121 Z3149 121),(R Z4962 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z5090,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u85 Z1123 85),Z6620,(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2207,Z3199⟩,⟨⟨(R u10 Z471 10),(R Z5484 u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1358 u74 74),(R Z7071 u71 71),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2430,Z3412⟩,⟨⟨Z713,(R Z5819 u56 56),Z713,Z713⟩,⟨Z1537,(R Z7364 u35 35),Z1537,Z1537⟩,(R (R Z2641 u116 116) u119 119),Z3752⟩,⟨⟨(R u65 Z866 65),Z6270,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1814 u97 97),Z7541,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u121 Z2942 121),(R Z4805 u8 8)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z5152 u36 36),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1139,Z6935,Z1139,Z1139⟩,(R u37 Z2281 37),Z3241⟩,⟨⟨(R u91 Z557 91),(R (R Z5613 u36 36) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),(R Z7117 u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u44 Z2446 44),Z3475⟩,⟨⟨Z739,(R Z6030 u71 71),Z739,Z739⟩,⟨(R u27 Z1560 27),Z7406,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨⟨Z927,Z6346,Z927,Z927⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z7661,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5264 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6977,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2335,Z3280⟩,⟨⟨(R Z666 u69 69),(R Z5714 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1468 u21 21),(R Z7160 u71 71),(R Z1468 u21 21),(R Z1468 u21 21)⟩,Z2475,Z3575⟩,⟨⟨Z789,Z6090,Z789,Z789⟩,⟨Z1621,(R Z7453 u35 35),Z1621,Z1621⟩,(R Z2800 u102 102),Z3890⟩,⟨⟨Z985,Z6464,Z985,Z985⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7707,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3105,(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u68 Z392 68),(R Z5404 u56 56),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7013,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2379 u102 102),Z3314⟩,⟨⟨(R u10 Z684 10),(R Z5773 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1506,Z7314,Z1506,Z1506⟩,Z2541,Z3689⟩,⟨⟨Z816,(R Z6146 u71 71),Z816,Z816⟩,⟨Z1653,Z7504,Z1653,Z1653⟩,(R (R Z2908 u116 116) u119 119),(R Z4751 u8 8)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z6570 u35 35),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2063 u102 102),(R Z7788 u35 35),(R Z2063 u102 102),(R Z2063 u102 102)⟩,Z3167,(R Z5014 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5043 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1106,(R Z6590 u35 35),Z1106,Z1106⟩,⟨(R u121 Z2102 121),Z7807,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3178⟩,⟨⟨(R u68 Z397 68),(R Z5439 u56 56),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7028,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2389,Z3372⟩,⟨⟨(R u10 Z689 10),(R (R Z5779 u36 36) u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1512,Z7337,Z1512,Z1512⟩,(R u98 Z2573 98),Z3696⟩,⟨⟨Z821,Z6234,Z821,Z821⟩,⟨Z1658,(R Z7513 u35 35),Z1658,Z1658⟩,(R u121 Z2930 121),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5115,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1128 85),(R Z6893 u71 71),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u44 Z2224 44),Z3204⟩,⟨⟨(R u10 Z481 10),(R Z5544 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1381 91),(R Z7079 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2435,Z3441⟩,⟨⟨(R Z723 u74 74),(R Z5847 u56 56),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1542,Z7372,Z1542,Z1542⟩,(R u52 Z2649 52),Z3794⟩,⟨⟨Z901,Z6294,Z901,Z901⟩,⟨(R u68 Z1851 68),(R Z7634 u35 35),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2953 57),(R Z4819 u8 8)⟩⟩,⟨⟨⟨(R u68 Z187 68),(R Z5168 u56 56),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u55 Z1157 55),Z6947,(R u55 Z1157 55),(R u55 Z1157 55)⟩,(R u37 Z2296 37),(R Z3262 u119 119)⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R Z5647 u56 56),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R u91 Z1421 91),(R Z7125 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2451,Z3545⟩,⟨⟨Z753,Z6046,Z753,Z753⟩,⟨(R u91 Z1584 91),Z7426,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2776 u38 38) u56 56),Z3854⟩,⟨⟨(R Z935 u66 66),(R Z6368 u35 35),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z7675,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4865 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z5297,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z1233,Z6986,Z1233,Z1233⟩,(R Z2353 u38 38),Z3292⟩,⟨⟨(R u10 Z672 10),(R Z5748 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u85 Z1482 85),Z7296,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R Z2483 u108 108),Z3613⟩,⟨⟨(R Z803 u8 8),(R Z6114 u71 71),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1634,Z7462,Z1634,Z1634⟩,(R u55 Z2821 55),(R Z4239 u56 56)⟩,⟨⟨(R u68 Z1021 68),(R Z6500 u35 35),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z2045,Z7722,Z2045,Z2045⟩,(R u121 Z3132 121),(R Z4903 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5063 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1110,Z6609,Z1110,Z1110⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7834,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z3184⟩,⟨⟨Z406,(R Z5450 u56 56),Z406,Z406⟩,⟨Z1329,(R Z7056 u71 71),Z1329,Z1329⟩,Z2404,Z3378⟩,⟨⟨Z700,(R (R Z5784 u36 36) u56 56),Z700,Z700⟩,⟨Z1517,(R Z7344 u35 35),Z1517,Z1517⟩,Z2585,Z3742⟩,⟨⟨Z826,Z6248,Z826,Z826⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z7521,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,(R u121 Z2934 121),(R (R Z4780 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5123 u56 56),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R Z6900 u71 71),Z1132,Z1132⟩,(R u44 Z2233 44),Z3208⟩,⟨⟨(R u91 Z541 91),Z5587,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z7087 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2439,Z3449⟩,⟨⟨Z728,(R Z5853 u56 56),Z728,Z728⟩,⟨Z1549,Z7389,Z1549,Z1549⟩,(R (R u52 (R Z2673 u36 36) 52) u56 56),Z3813⟩,⟨⟨Z908,(R Z6313 u35 35),Z908,Z908⟩,⟨(R u37 Z1881 37),Z7640,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2976 121),(R Z4835 u8 8)⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),(R Z5179 u56 56),(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 Z1176 85),Z6953,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2311 101),Z3267⟩,⟨⟨Z618,Z5661,Z618,Z618⟩,⟨(R u91 Z1425 91),(R (R Z7140 u35 35) u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2455,Z3551⟩,⟨⟨(R Z771 u71 71),(R Z6066 u35 35),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1591 91),Z7433,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2780,Z3875⟩,⟨⟨(R u91 Z970 91),Z6398,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1986 101),Z7686,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u52 (R u44 Z3069 44) 52),(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5376 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1239,(R Z7001 u35 35),Z1239,Z1239⟩,Z2358,Z3300⟩,⟨⟨(R u10 Z677 10),(R Z5761 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1496,Z7302,Z1496,Z1496⟩,(R Z2487 u108 108),Z3619⟩,⟨⟨Z808,(R (R Z6133 u35 35) u71 71),Z808,Z808⟩,⟨Z1644,Z7474,Z1644,Z1644⟩,(R (R u55 Z2831 55) u56 56),(R Z4659 u56 56)⟩,⟨⟨(R Z1037 u116 116),Z6504,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2055,(R Z7770 u35 35),Z2055,Z2055⟩,(R u121 Z3142 121),(R Z4917 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5083,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z6617,Z1114,Z1114⟩,Z2170,Z3194⟩,⟨⟨(R u65 Z447 65),(R (R Z5469 u36 36) u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z7063 u71 71),Z1355,Z1355⟩,Z2415,Z3386⟩,⟨⟨Z707,(R Z5788 u36 36),Z707,Z707⟩,⟨Z1533,Z7350,Z1533,Z1533⟩,Z2594,Z3747⟩,⟨⟨Z830,(R Z6258 u35 35),Z830,Z830⟩,⟨Z1811,(R Z7536 u35 35),Z1811,Z1811⟩,(R u121 Z2939 121),(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5146,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1136,Z6924,Z1136,Z1136⟩,(R u44 (R Z2249 u36 36) 44),(R u55 Z3219 55)⟩,⟨⟨(R u91 Z550 91),Z5601,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),(R Z7110 u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2443,Z3470⟩,⟨⟨Z734,(R Z5869 u56 56),Z734,Z734⟩,⟨(R u27 Z1554 27),(R Z7402 u35 35),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2734 101),Z3818⟩,⟨⟨Z918,Z6326,Z918,Z918⟩,⟨(R u101 Z1895 101),(R Z7655 u35 35),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2980 121),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5189 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,(R Z6973 u35 35),Z1206,Z1206⟩,(R u101 Z2320 101),Z3274⟩,⟨⟨Z643,(R Z5702 u56 56),Z643,Z643⟩,⟨(R u91 Z1429 91),(R Z7147 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2469,Z3570⟩,⟨⟨(R Z775 u71 71),Z6078,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1598 91),Z7439,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2792,Z3883⟩,⟨⟨(R u91 Z979 91),(R Z6460 u35 35),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7702 u35 35),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R Z3101 u108 108),(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨Z326,(R Z5381 u36 36),Z326,Z326⟩,⟨Z1250,(R Z7008 u35 35),Z1250,Z1250⟩,Z2374,Z3308⟩,⟨⟨Z681,(R (R Z5770 u36 36) u56 56),Z681,Z681⟩,⟨Z1503,Z7309,Z1503,Z1503⟩,(R u121 Z2525 121),Z3666⟩,⟨⟨Z812,(R Z6138 u71 71),Z812,Z812⟩,⟨Z1649,Z7482,Z1649,Z1649⟩,Z2905,(R (R Z4741 u8 8) u36 36)⟩,⟨⟨(R u85 Z1079 85),Z6524,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z2059 u102 102),(R Z7782 u35 35),(R Z2059 u102 102),(R Z2059 u102 102)⟩,Z3155,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5091,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1124 85),Z6686,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2217 u108 108),Z3200⟩,⟨⟨(R u10 Z472 10),(R Z5490 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1377 27),(R (R Z7073 u35 35) u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2431,Z3413⟩,⟨⟨Z717,(R Z5824 u56 56),Z717,Z717⟩,⟨Z1538,(R Z7365 u35 35),Z1538,Z1538⟩,(R (R Z2642 u116 116) u119 119),Z3754⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6272,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1815 u97 97),Z7543,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2943 121),(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u68 Z177 68),(R (R Z5153 u36 36) u56 56),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1140,(R Z6937 u35 35),Z1140,Z1140⟩,(R u37 Z2284 37),Z3247⟩,⟨⟨(R u91 Z558 91),(R Z5614 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),(R (R Z7119 u35 35) u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u44 Z2447 44),Z3489⟩,⟨⟨Z747,(R Z6032 u71 71),Z747,Z747⟩,⟨(R u27 Z1565 27),Z7408,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2753,Z3825⟩,⟨⟨(R Z930 u66 66),Z6356,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1958,Z7662,Z1958,Z1958⟩,(R u57 (R u27 Z3012 27) 57),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5270 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6979,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2339,Z3283⟩,⟨⟨(R Z668 u69 69),(R Z5716 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1469 u21 21),(R Z7164 u71 71),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2476,Z3591⟩,⟨⟨Z793,Z6098,Z793,Z793⟩,⟨Z1622,(R Z7455 u35 35),Z1622,Z1622⟩,(R Z2802 u102 102),Z3891⟩,⟨⟨Z989,Z6484,Z989,Z989⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7709,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u57 Z3106 57),(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨Z393,(R Z5408 u56 56),Z393,Z393⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7015,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2380 u102 102),Z3315⟩,⟨⟨Z685,(R Z5774 u36 36),Z685,Z685⟩,⟨Z1507,Z7315,Z1507,Z1507⟩,(R u52 Z2542 52),Z3690⟩,⟨⟨Z817,(R Z6148 u71 71),Z817,Z817⟩,⟨Z1654,Z7506,Z1654,Z1654⟩,(R (R Z2910 u116 116) u119 119),(R Z4752 u8 8)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z6572 u35 35),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2086,(R Z7790 u35 35),Z2086,Z2086⟩,Z3172,(R (R Z5017 u36 36) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25055 ok25055)
