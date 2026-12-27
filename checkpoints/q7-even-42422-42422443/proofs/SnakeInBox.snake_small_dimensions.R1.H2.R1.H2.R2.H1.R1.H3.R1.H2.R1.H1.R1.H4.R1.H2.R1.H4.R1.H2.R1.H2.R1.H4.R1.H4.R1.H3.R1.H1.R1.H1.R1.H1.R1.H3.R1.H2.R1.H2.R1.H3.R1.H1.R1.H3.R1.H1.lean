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
private def s40652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 9445804952201567518828) (lf 57349)) (node (lf 6789194545579406164104) (lf 6346391613663047041048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125358554284164) (lf 1071955126732570632) (lf 125358554284164) (lf 125358554284164)) (node (lf 1957999) (lf 8781496932788888633356) (lf 1957999) (lf 1957999))) (node (node (lf 1206988891270258692) (lf 3277145) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 62126769446959) (lf 9298122867041077215256) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376054855) (lf 990882085961695268) (lf 6376054855) (lf 6376054855)) (node (lf 2056403) (lf 8781587012478017601562) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148690) (lf 1080987063388209219) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825639449) (lf 9150449844055423057960) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703452) (lf 5682227753418909384712) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792886373586534460) (lf 7674638258362913259556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10625756967207516225564) (lf 116560312827956) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472885) (lf 1135017069743407162) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772475619) (lf 8707754990291166740488) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002337) (lf 120958896275516) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 89070240841860) (lf 3440943) (lf 89070240841860) (lf 89070240841860)) (node (lf 3288702989) (lf 6420241640352802766872) (lf 3288702989) (lf 3288702989)) (node (lf 13490512009) (lf 1112503466565697548) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485231) (lf 120955675049996) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812127763) (lf 3391845) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 8855193845887406506012) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120885273) (lf 1071960077420576828) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 936838887815544864) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236557) (lf 136349643374616) (lf 18143888236557) (lf 18143888236557)) (node (lf 9150449853405299277976) (lf 9372026945722454507560) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195679) (lf 6936669400828223897608) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104127525053) (lf 8117504231320823922724) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274414894044026257412) (lf 123158187999296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 9298276011418640646208) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260004) (lf 8781650052977196253192) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506747171700960) (lf 9445669823322025230406) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 9150368770466037219352) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 1112503467505221658) (lf 7449731143) (lf 7449731143)) (node (lf 62129722499121) (lf 990876586591125530) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838725143) (lf 3342703) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 7084387479601361141788) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357961242) (lf 1112511167710609488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 1062952873400696864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6241361933) (lf 117658348077086) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026781) (lf 9150449846254446313516) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051105) (lf 9127067656) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358756543) (lf 9445795905419894161444) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412526040113757855906) (lf 136353804124246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 9150666047623862812768) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 738667307118886924) (lf 8255283307) (lf 8255283307)) (node (lf 3178761) (lf 8191345275000580702288) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972292462395396) (lf 3342663) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877763625100) (lf 8855301930079440338968) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 135804584968224) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107209818288) (lf 7305757414586021543962) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 31338296188937) (lf 3375485) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515687) (lf 6420241649148895789096) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 1153042462899437660) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 999920069864292384) (lf 17114816731) (lf 17114816731))) (node (node (lf 10551960982613844549654) (lf 98967589650476) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723570810909) (lf 9372062976718496792620) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010214945) (lf 8117360100739585015816) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023743073) (lf 122057602613296) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503581351) (lf 5829873772398985314328) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 891787497708085256) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314358828) (lf 8191093036038052151308) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293461) (lf 8707863122861712195676) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286727) (lf 3260709) (lf 286727) (lf 286727)) (node (lf 828759099802173576) (lf 8855148807692109463576) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027736550504854511682) (lf 135799081533452) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 69826438291503) (lf 8191246158425383026700) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11543879812) (lf 3195229) (lf 11543879812) (lf 11543879812)) (node (lf 62126769446953) (lf 9298167903037351002136) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631447) (lf 1071955128611618852) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 8781641055673546145818) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 92369177608216) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825541145) (lf 7896161319033439420456) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 6936606350433440595976) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 7305757420083579682852) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 303139) (lf 136351522422836) (lf 303139) (lf 303139)) (node (lf 103915996946589) (lf 9298113881832055013440) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 8191291192222633558024) (lf 1876069) (lf 1876069)) (node (lf 141304358904001) (lf 122058407919676) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 7822194189957278826520) (lf 7315234853) (lf 7315234853)) (node (lf 745551) (lf 9395658764) (lf 745551) (lf 745551)) (node (lf 1144046262788374702) (lf 122055186694156) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 945853788618670227) (lf 3424615) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8855301943827497320616) (lf 7822194192156302082076) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967193) (lf 1112503470458011718) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 1062939679260966944) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878299) (lf 94568469331996) (lf 4093878299) (lf 4093878299)) (node (lf 4228341787) (lf 9150368781461153497132) (lf 4228341787) (lf 4228341787)) (node (lf 140202699612375) (lf 8191047997842755108872) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513899808129212) (lf 8781587017975575740452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499043) (lf 136352327729216) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 1144031966519083094) (lf 8523341871) (lf 8523341871)) (node (lf 13208400238163494748198) (lf 140746616209416) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 9482770504547611443392) (lf 8781641079862801956934) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1122439) (lf 3277117) (lf 1122439) (lf 1122439)) (node (lf 130304007577765) (lf 8412526029114077249560) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756686) (lf 98417296834592) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107217) (lf 1071941381091754010) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 3359091) (lf 10268893319) (lf 10268893319)) (node (lf 7852171301) (lf 7822284264148849655836) (lf 7852171301) (lf 7852171301)) (node (lf 14832853147) (lf 16577593424) (lf 14832853147) (lf 14832853147)) (node (lf 136905708437688) (lf 990900775847247904) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506572230797) (lf 95668786282536) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 8265096202707324796972) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 6493992579054663139336) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099734106302) (lf 8117459201921619902512) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113757855876) (lf 131956428636256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567457) (lf 9372063005305799114848) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906726115) (lf 936825693675978764) (lf 15906726115) (lf 15906726115)) (node (lf 3293449) (lf 9445723872015111913552) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110511187370117) (lf 3260747) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449485359) (lf 1008916277895102488) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 2023456) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8781496940485470027802) (lf 811091) (lf 811091))) (node (node (lf 12349284502) (lf 3539325) (lf 12349284502) (lf 12349284502)) (node (lf 1466535) (lf 9150359772062875484200) (lf 1466535) (lf 1466535)) (node (lf 139103322218715) (lf 1112518865231642718) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 1153042459476590624) (lf 2072701) (lf 2072701))) (node (node (lf 14966579355) (lf 116559775957036) (lf 14966579355) (lf 14966579355)) (node (lf 95509714830349899919622172) (lf 900822192135553076) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345474257) (lf 8781442887394336833544) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889590849) (lf 130853695766576) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 26940786663433) (lf 6641530511643681980440) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151792) (lf 936847137911209992) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139104127639781) (lf 7305703363693911605260) (lf 139104127639781) (lf 139104127639781)) (node (lf 3195163) (lf 130856648556636) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3408169) (lf 548899) (lf 548899)) (node (lf 1342104577880981538) (lf 7822176175558769311768) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 127008023060679) (lf 1112492471449255948) (lf 127008023060679) (lf 127008023060679)) (node (lf 110621361578709332567638062) (lf 9445624755439914237964) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11678236806) (lf 3342685) (lf 11678236806) (lf 11678236806)) (node (lf 11216124835161333678124) (lf 9150666008041444212760) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108003719927611542) (lf 16577331248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 8781650062872800903194) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073901723) (lf 102264782405656) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 8265105207707556298792) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 8190984947447971807240) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 9445579732637779984420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 8855446067257749012544) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1603345245797105700) (lf 9445669789237164769288) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 141304224751809) (lf 8781713131959281877052) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 8855211858086892765208) (lf 33538393350181) (lf 33538393350181)) (node (lf 876635) (lf 1062947927746248716) (lf 876635) (lf 876635)) (node (lf 70926084202605) (lf 129751768203276) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5704687645) (lf 3244397) (lf 5704687645) (lf 5704687645)) (node (lf 1080969475564863656) (lf 9297933718055750565916) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1794139) (lf 13289021510) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 936845484885409824) (lf 974951) (lf 974951))) (node (node (lf 51131384569883) (lf 116558702215196) (lf 51131384569883) (lf 51131384569883)) (node (lf 855787295844221082) (lf 9150395803058917769260) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008928926708973726) (lf 9445426594857286320136) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023726687) (lf 8707854084876131860516) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 95119098552453) (lf 16107765872) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 8855446078252865290324) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 693631310576697356) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227907) (lf 8781650087062056714310) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 9371756720948718764056) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271053890756686) (lf 135802974158880) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507191877809) (lf 7674584209669826576410) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (node (lf 846777897163571364) (lf 8855301932278463594524) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569883) (lf 1153035865829670992) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 1071965570347876384) (lf 8389615675) (lf 8389615675))) (node (node (lf 120956816408716) (lf 13423149096) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738221977645) (lf 9150548925446248644652) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838173) (lf 8117306057544056471560) (lf 8657838173) (lf 8657838173)) (node (lf 2105473) (lf 8781541988576371720240) (lf 2105473) (lf 2105473))) (node (node (lf 6912548903) (lf 131956831289446) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241712) (lf 9372081028500401651824) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1126030764565946594) (lf 1062926485121400844) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244301) (lf 9445732879214366670928) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900812293645844612) (lf 3211601) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040468655) (lf 8265096191712208519192) (lf 16040468655) (lf 16040468655)) (node (lf 6241820755) (lf 140749501890592) (lf 6241820755) (lf 6241820755)) (node (lf 2007267) (lf 108861986488346) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 6862999535715749363752) (lf 2023615) (lf 2023615)) (node (lf 139103053766813) (lf 16577822828) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889361469) (lf 1153043558988234784) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 18144022470681) (lf 136350985551916) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472891) (lf 8265006135112823734324) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564942032) (lf 103363220307976) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926621089889) (lf 7674737350748855124028) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10920724715757726105608) (lf 7895909108658213191704) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 680003) (lf 1112511162878771208) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 96766418878476) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326235) (lf 130856782774366) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 1342130966965370914) (lf 8486258962213521129496) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 126457260597382) (lf 1112497969007476748) (lf 126457260597382) (lf 126457260597382)) (node (lf 132507192090799) (lf 8707800028486463782924) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11678236806) (lf 3277151) (lf 11678236806) (lf 11678236806)) (node (lf 132503030849709) (lf 9372080980121890029592) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885333) (lf 999902483382517820) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 8781713113267584204826) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983818403986) (lf 117657945423896) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 9298167911833444024360) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186910) (lf 9445363544462503018504) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304224522429) (lf 108862657576996) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808193998979228) (lf 9298194946625347829824) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 8781641045777941495816) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250849) (lf 8191291226307494019142) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1155205) (lf 3408183) (lf 1155205) (lf 1155205)) (node (lf 59927477755949) (lf 6641611576436974796824) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465223) (lf 806234503587856410) (lf 5436465223) (lf 5436465223)) (node (lf 70926084202545) (lf 9445795892225754628108) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10182981059645284696068) (lf 3162479) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 417811) (lf 7084360458003596869660) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 1071965574978715718) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 891816085010481184) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477261) (lf 136349911810076) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004372998078618) (lf 8855274919476792344620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 891787497707929608) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 9445732855025110859812) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 99517413499013) (lf 138552693194836) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325179) (lf 9372081013107238862932) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720617126) (lf 8117261023746805940236) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326211) (lf 140750776959046) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 846773498580074636) (lf 9371783742546483036184) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15034097864) (lf 135803645329440) (lf 15034097864) (lf 15034097864)) (node (lf 141303419117745) (lf 7674638252865355120666) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143619768329) (lf 3449251) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098981675319574692) (lf 8265105201110486532124) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725718605909) (lf 16577691740) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 13959299104) (lf 16980599019) (lf 16980599019))) (node (node (lf 120958896808076) (lf 131952670539816) (lf 120958896808076) (lf 120958896808076)) (node (lf 68723839311917) (lf 9150611975841031946284) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010313249) (lf 8781388844198808289288) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841345) (lf 8707800048277673082928) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503532199) (lf 139654083887216) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 98415417753608) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788193594314408036) (lf 6936714439023520940044) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178773) (lf 8781713142954398154832) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 936847139790258212) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 8117504225823265783834) (lf 2023651) (lf 2023651))) (node (node (lf 10404224882845128286226) (lf 10201096216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9076653869361316282518) (lf 7084387486198430908456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 17181892736) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419772) (lf 1071986461069115424) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53330676293657) (lf 123156980039726) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021037) (lf 9298167918430513791028) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778806307) (lf 7674737322161552801800) (lf 6778806307) (lf 6778806307)) (node (lf 116061638510497148122693696) (lf 8707755018878469062716) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 101716705222821) (lf 8855139800492854706200) (lf 101716705222821) (lf 101716705222821)) (node (lf 15369576581) (lf 16577003528) (lf 15369576581) (lf 15369576581)) (node (lf 1080994218402152620) (lf 8117414146134136815628) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3211553) (lf 9445804944504986124382) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 6862900447727854010392) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15302557828) (lf 1071931486091722760) (lf 15302557828) (lf 15302557828)) (node (lf 69826572574823) (lf 9445579719443640451084) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 3342681) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 9371909843336049639448) (lf 35737416605737) (lf 35737416605737)) (node (lf 47834326425623) (lf 12013830180) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056371) (lf 9445669799132769419290) (lf 2056371) (lf 2056371))) (node (node (lf 87421711769747) (lf 1135030259721961539) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639541) (lf 9298023796645367906344) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471708) (lf 630578716770140168) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224768237) (lf 8117360116132747804708) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756967207516225560) (lf 117659824472116) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557073053) (lf 9298167921729048674362) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007331) (lf 8781541966586139164680) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002305) (lf 8707854098070271393852) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 7315267629) (lf 6641602569237720039448) (lf 7315267629) (lf 7315267629)) (node (lf 14027399305) (lf 990890333708189708) (lf 14027399305) (lf 14027399305)) (node (lf 140203773452463) (lf 8707854071681992327180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 6641602571436743295004) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967253) (lf 936857579513495603) (lf 8120967253) (lf 8120967253)) (node (lf 16980549845) (lf 990882084149297184) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537319477275) (lf 138548666662936) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 9298275998224501112872) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 7305604282303086018568) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131228) (lf 8191291207615796346916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 95119098552483) (lf 125357211287616) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341807) (lf 9372062987713613070400) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 9445732839631948070920) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700928) (lf 8191345269503022563398) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 6862999526919656341528) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 12013748250) (lf 7449862223) (lf 7449862223)) (node (lf 70926083956785) (lf 999883785980084250) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 84023517438318590189256710) (lf 3441009) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 900822190524940316) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 13959299123) (lf 14967087323) (lf 14967087323)) (node (lf 140754200477940) (lf 1071960072789655584) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6241624093) (lf 123155906297886) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 9298023798844391161900) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 1062924286098145288) (lf 6510338129) (lf 6510338129)) (node (lf 140204578824415) (lf 103365904662576) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356162593) (lf 9298240000213807661152) (lf 35738356162593) (lf 35738356162593)) (node (lf 893035) (lf 792710503452639244) (lf 893035) (lf 893035)) (node (lf 3211529) (lf 120960238452816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709976289488437388) (lf 9298023787849274884120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 417824) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731607728) (lf 8117414153830718210074) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2214797321) (lf 3391869) (lf 2214797321) (lf 2214797321)) (node (lf 1515671) (lf 7822194198753371848744) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 14899634270) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 14764703776) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399830) (lf 102266124582956) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570745373) (lf 9372080991117006307372) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212113) (lf 8191147077034557440008) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023743041) (lf 8707863098672456384560) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15503515783) (lf 6198808653873847435288) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 891811141637423112) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507057873125) (lf 90169349013516) (lf 132507057873125) (lf 132507057873125)) (node (lf 3326229) (lf 8781650099156684619868) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 548871) (lf 548871)) (node (lf 828759099802157192) (lf 9371657641756916432920) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12027664488512300269574) (lf 806234502648332300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110621361578709332567834702) (lf 108861046964236) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11544002701) (lf 3244381) (lf 11544002701) (lf 11544002701)) (node (lf 11215908654132681343016) (lf 9371954879332323426328) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976533143) (lf 1112497971423395888) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 9445723842328297963546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073885339) (lf 94568200896536) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639529) (lf 8265096200508301541416) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 7305541231908302716936) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 8117414159328276348964) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 319523) (lf 138550545711156) (lf 319523) (lf 319523)) (node (lf 139100905971885) (lf 9371900858127027437632) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162520101) (lf 114358336749576) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358772929) (lf 129754989428796) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 106501) (lf 3309873) (lf 106501) (lf 106501)) (node (lf 4094009357) (lf 7895981166252251250712) (lf 4094009357) (lf 4094009357)) (node (lf 876623) (lf 12013633548) (lf 876623) (lf 876623)) (node (lf 1144046262788341934) (lf 8707863078881247084556) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5704458259) (lf 3457383) (lf 5704458259) (lf 5704458259)) (node (lf 1080961229026328744) (lf 7895981168451274506268) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1549291054145634328) (lf 990900781685899334) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443416757) (lf 1071946878649925664) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241361947) (lf 98966515908636) (lf 6241361947) (lf 6241361947)) (node (lf 8254873627) (lf 6862999537914772619308) (lf 8254873627) (lf 8254873627)) (node (lf 122610245099679) (lf 84671522357256) (lf 122610245099679) (lf 122610245099679)) (node (lf 9335178535360133824700) (lf 9445669804630327558180) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692565667) (lf 138551351017536) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341855) (lf 1117015866312949856) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526599) (lf 8781713103371979554824) (lf 131407143526599) (lf 131407143526599)) (node (lf 9482761497348356702400) (lf 9445723866517553774662) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10134560903) (lf 3309885) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 8486313005409049673752) (lf 103915728511117) (lf 103915728511117)) (node (lf 184724396580942) (lf 103366105989152) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 1153006175592382490) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429659287) (lf 3391859) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 7896071240443822080028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 1062963873282097232) (lf 14967070931) (lf 14967070931)) (node (lf 140754200477880) (lf 999907975236206624) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121508719730843) (lf 98967321215016) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064438813) (lf 8855392013067104190508) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332689952801) (lf 6936714436824497684488) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099733975230) (lf 8191246178216592326704) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2751782947) (lf 136354475212896) (lf 2751782947) (lf 2751782947)) (node (lf 35737953509409) (lf 9372081019704308629600) (lf 35737953509409) (lf 35737953509409)) (node (lf 16846266603) (lf 990868890009731084) (lf 16846266603) (lf 16846266603)) (node (lf 3326217) (lf 122059750096976) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567662002214) (lf 1080973871933161496) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698569875) (lf 129754385448992) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 7674737332057157451802) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165338640520) (lf 3359103) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466519) (lf 9371720700947792756776) (lf 1466519) (lf 1466519)) (node (lf 123709890977949) (lf 1071978769118249054) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019293) (lf 14898937888) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966579351) (lf 117659287601196) (lf 14966579351) (lf 14966579351)) (node (lf 95509714830349899516968988) (lf 8264979113515059462196) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1153045214564942032) (lf 7305757404690416893960) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889525345) (lf 140749300564016) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 26940786647049) (lf 6862891440528599253016) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231119024) (lf 1112503466297262088) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307900350637) (lf 7674638245168773726220) (lf 130307900350637) (lf 130307900350637)) (node (lf 3244315) (lf 140752253354076) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 9518817198302440767492) (lf 3457321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966160048162) (lf 7895963151853741735960) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 118210990497927) (lf 891789696731340812) (lf 118210990497927) (lf 118210990497927)) (node (lf 110621361578709332299202606) (lf 8117504218126684389388) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1294470) (lf 3162463) (lf 1294470) (lf 1294470)) (node (lf 11216124835161333661736) (lf 9298239960631389061144) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1108007568553853078) (lf 891816092325429308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566565) (lf 129752707727386) (lf 8389566565) (lf 8389566565))) (node (node (lf 837756402579759250) (lf 105563317338136) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 9150548923247225389096) (lf 16711622837) (lf 16711622837)) (node (lf 69825364353055) (lf 76974940848136) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304224719037) (lf 7674737337554715590692) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15235080355) (lf 131953878499386) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808194401697948) (lf 9150593972437638709312) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906676963) (lf 8191345235418162102280) (lf 15906676963) (lf 15906676963)) (node (lf 141304224686305) (lf 9445795918614033694780) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074084997) (lf 3473717) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 9150359763266782461976) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486246157188972610) (lf 1112518859728715788) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129856946257) (lf 130851279847436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182836931263069306884) (lf 3260781) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 434227) (lf 7084333436405832597532) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 16577511494) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 990888681219162144) (lf 974935) (lf 974935))) (node (node (lf 2214830093) (lf 117658213859356) (lf 2214830093) (lf 2214830093)) (node (lf 1126004373065261234) (lf 9297969755648862617644) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144037465621479582) (lf 738665108095631368) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 69826438225983) (lf 8781641061171104284708) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 125905692598437) (lf 17047289982) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 9150593983432754987092) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720846534) (lf 6936669403027247153164) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260675) (lf 9445732873716808532038) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 7084387477402337886232) (lf 130304812884133) (lf 130304812884133)) (node (lf 184725470445649) (lf 114354578415648) (lf 184725470445649) (lf 184725470445649)) (node (lf 141303419347153) (lf 8117306067439661121562) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429708439) (lf 3375481) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 9150449837458353291292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 1153057308252569680) (lf 16846119067) (lf 16846119067)) (node (lf 8523833435) (lf 1153030364848504864) (lf 8523833435) (lf 8523833435))) (node (node (lf 120958896808090) (lf 116559507521576) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221977629) (lf 8412724198492798189612) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321697) (lf 8191093033839028895752) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841401) (lf 8117504237917893689392) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6912598055) (lf 136354877866086) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 806221308240166920) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 1071933684510359564) (lf 1941613) (lf 1941613)) (node (lf 3260685) (lf 129756331606096) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7379454317793297612932) (lf 3244369) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 8486457120597125791768) (lf 16040452263) (lf 16040452263)) (node (lf 7852499029) (lf 140754065293344) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 8707755000186771390490) (lf 2007251) (lf 2007251))) (node (node (lf 32437539397651) (lf 3539327) (lf 32437539397651) (lf 32437539397651)) (node (lf 1368215) (lf 7084360464600666636328) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 15973376110) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 15838576672) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 35736342749209) (lf 138550008840236) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665325) (lf 9298023803242437673012) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589668560) (lf 8707709954294892953608) (lf 140752589668560) (lf 140752589668560)) (node (lf 70926621089857) (lf 8117459208518689669180) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 97318121824421) (lf 8264843990133075312664) (lf 97318121824421) (lf 97318121824421)) (node (lf 811075) (lf 9127223304) (lf 811075) (lf 811075)) (node (lf 139104396091565) (lf 8707655913298387664908) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440927) (lf 140752387571806) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8855193843688383250456) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789254) (lf 936825693676134412) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507192058031) (lf 8781587004781436207116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 3293535) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 6346436651858344083484) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167513) (lf 12617932860) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 9445795899922336022554) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983952621714) (lf 123155503644696) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 9371954888128416448552) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 693629111553441800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527069) (lf 8707755005684329529380) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528894308389) (lf 13423345728) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 9150666030031676768320) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 9445723832432693313544) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956250817) (lf 114362497499206) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 59926672416781) (lf 6862972505321892069400) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 891811142845382682) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 846761396367786010) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981059645553131524) (lf 3211631) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1482931) (lf 900818891990007836) (lf 1482931) (lf 1482931)) (node (lf 6376087635) (lf 1153030368271532102) (lf 6376087635) (lf 6376087635)) (node (lf 2023639) (lf 990895278289027104) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521677) (lf 138548935098396) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 9297996777246626889772) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 936823494652723208) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985951) (lf 129753378816036) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 9150593984532266614870) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 84671790792716) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 8781713137456840015942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025444) (lf 7896071238244798824472) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16107839688) (lf 120958292295712) (lf 16107839688) (lf 16107839688)) (node (lf 1153054011731837136) (lf 8117360110635189665818) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2214797321) (lf 3473785) (lf 2214797321) (lf 2214797321)) (node (lf 93696104730989123072213014) (lf 8855401011470265925660) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605853) (lf 1112518865097424988) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 1062963868517138464) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 9371972904725949218860) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838161) (lf 9445471630853560107016) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808625) (lf 8781587024572645507120) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11745419427) (lf 138555109113976) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 806234502379896840) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429734148749317144620) (lf 7305649320498383061004) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195157) (lf 9445795929609149972560) (lf 3195157) (lf 3195157)))) (node (node (node (lf 147336437276676) (lf 3359063) (lf 147336437276676) (lf 147336437276676)) (node (lf 62125695688749) (lf 8265105198911463276568) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443482325) (lf 936838890433151012) (lf 16443482325) (lf 16443482325)) (node (lf 2023635) (lf 8191291202118238208026) (lf 2023635) (lf 2023635))) (node (node (lf 10404368998033204142098) (lf 1008889885857701912) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 1071986465699643500) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658288700) (lf 1153051255569743904) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625612834976808796184) (lf 131953073193006) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021021) (lf 8265006138411358617658) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 8117459179931387346952) (lf 15504023779) (lf 15504023779)) (node (lf 116061638501487749844697152) (lf 8781541995173441486908) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 97318121808009) (lf 9150287705672744402968) (lf 97318121808009) (lf 97318121808009)) (node (lf 15302557896) (lf 1062947927477813256) (lf 15302557896) (lf 15302557896)) (node (lf 1135039063399415980) (lf 8191201122429109239820) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3244321) (lf 130857722298476) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 792726454291169416) (lf 7084261376612771282968) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630279) (lf 1112519958971924488) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 7674737324360576057356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 94568470126724) (lf 3440987) (lf 94568470126724) (lf 94568470126724)) (node (lf 62125695672361) (lf 8855446045267516456984) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038389123694614) (lf 16577232932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 120956614574106) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 85772107743256) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543145) (lf 9371810772940340330536) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 96768029491236) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10625756967207516209176) (lf 123157382692916) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 1135017070146060352) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772442787) (lf 9445624753240890982408) (lf 15772442787) (lf 15772442787)) (node (lf 141304358969585) (lf 8781641074365243818044) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 4094009381) (lf 7084324427007554584600) (lf 4094009381) (lf 4094009381)) (node (lf 114362699792520) (lf 1112510063635562508) (lf 114362699792520) (lf 114362699792520)) (node (lf 1144046262788374758) (lf 8781641047976964751372) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 6862963500321660567580) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510256153) (lf 936857586157355078) (lf 6510256153) (lf 6510256153)) (node (lf 16980549813) (lf 999889283538255904) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521691) (lf 139648178307096) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228358203) (lf 9372080988917983051816) (lf 4228358203) (lf 4228358203)) (node (lf 123710025162911) (lf 7674539163777948139528) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131196) (lf 114360215797796) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517145063587) (lf 126456722931776) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341791) (lf 1008923977697722454) (lf 4228341791) (lf 4228341791)) (node (lf 61029808365639) (lf 129751499767816) (lf 61029808365639) (lf 61029808365639)) (node (lf 9482770506747171569856) (lf 120959567364166) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764917767) (lf 3178813) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511141) (lf 7084360455804573614104) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1071955127940530202) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323012656) (lf 10335027226) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10268893331) (lf 3457393) (lf 10268893331) (lf 10268893331)) (node (lf 4094107701) (lf 9297996768450533867548) (lf 4094107701) (lf 4094107701)) (node (lf 14832853203) (lf 13960110160) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284664) (lf 1153024867290284064) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569869) (lf 139648580960286) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 9371810775139363586092) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838175) (lf 1071931485487104008) (lf 8657838175) (lf 8657838175)) (node (lf 140203773386943) (lf 8707709976285125509168) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526037914533249156) (lf 139652339056726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221944865) (lf 9372026976508780085344) (lf 35738221944865) (lf 35738221944865)) (node (lf 909419) (lf 846753699786391564) (lf 909419) (lf 909419)) (node (lf 3227913) (lf 8707854109065387671632) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972293469052932) (lf 3195211) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 9371810764144247308312) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1466400) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597390000) (lf 103364428267546) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 101165338640520) (lf 3416479) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023609) (lf 8264916056523206393896) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 16577708126) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 1062970465587003424) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579287) (lf 105564659515436) (lf 10671579287) (lf 10671579287)) (node (lf 95507501207548606221221916) (lf 8265006131814288850990) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490653) (lf 96766150443016) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023611969) (lf 8781650074967428808752) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8486285992611741450374) (lf 6346382606463792283672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 891787500996575240) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091627) (lf 8707601870102859120652) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277079) (lf 9445732885811436437596) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3326245) (lf 286739) (lf 286739)) (node (lf 3959791651) (lf 6346436649659320827928) (lf 3959791651) (lf 3959791651)) (node (lf 12027736546106338197510) (lf 1112485874379390988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361578709332567834670) (lf 8707754992490189996044) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 94568470126724) (lf 3277149) (lf 94568470126724) (lf 94568470126724)) (node (lf 91882494649641645491191848) (lf 9150611964845915668504) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1108007568553951430) (lf 1112503468981616688) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 122056126218266) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008776339) (lf 95667712540696) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 8855392010868080934952) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 7674476113383164837896) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067049149) (lf 103365099356196) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 811043) (lf 105565599039546) (lf 811043) (lf 811043)) (node (lf 139100905906333) (lf 9298122889031309770816) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745918501) (lf 8707800026287440527368) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304224751857) (lf 130854501072956) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 7315365933) (lf 8264916047727113371672) (lf 7315365933) (lf 7315365933)) (node (lf 745539) (lf 9396215820) (lf 745539) (lf 745539)) (node (lf 1144045712696983726) (lf 8781650055176219508748) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3557007385) (lf 3178861) (lf 3557007385) (lf 3557007385)) (node (lf 1080969475564880044) (lf 8855211860285916020764) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1549304248956272664) (lf 1112510067527876678) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 991351) (lf 1153011673150554144) (lf 991351) (lf 991351))) (node (node (lf 33537051025421) (lf 102265050841116) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 7084360466799689891884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612319) (lf 8707556831907562078216) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872510601273245884) (lf 8191345250811324891172) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125906229436579) (lf 139650862661696) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 8265105231896812109908) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526567) (lf 9445795890026731372552) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162371) (lf 122059079008326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3326269) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 8855247886883911794712) (lf 130304812916909) (lf 130304812916909)) (node (lf 184725470322766) (lf 135802302988320) (lf 184725470322766) (lf 184725470322766)) (node (lf 141303419363537) (lf 6936714446720102334490) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546515) (lf 3424627) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 8265006121918684200988) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846151899) (lf 1112518864292118608) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 13288128544) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719730829) (lf 102265856147496) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860077) (lf 9150539918246993887276) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329633) (lf 7305649318299359805448) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881518900173848766) (lf 108863462883376) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3154452519) (lf 138553498501216) (lf 3154452519) (lf 3154452519)) (node (lf 70922862534689) (lf 9298276037806919712880) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040943843) (lf 999876089398689804) (lf 16040943843) (lf 16040943843)) (node (lf 3178765) (lf 8707863116264642429008) (lf 3178765) (lf 3178765)))) (node (node (node (lf 756688309476966532) (lf 3342667) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879702695) (lf 1117002668952191000) (lf 11879702695) (lf 11879702695)) (node (lf 981902380739747986) (lf 135805524607008) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023669) (lf 8117459189826991996954) (lf 2023669) (lf 2023669))) (node (node (lf 101165338640520) (lf 3383707) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564839) (lf 9297942731852075089960) (lf 1564839) (lf 1564839)) (node (lf 139103053766869) (lf 1153057309192093790) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492573) (lf 1062971565098647584) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187757) (lf 8855274923874838855732) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709958095056) (lf 8117414143935113560072) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889525313) (lf 8781713125362212110384) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 31338833158153) (lf 7084252369413516525592) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620096901296) (lf 990890333439754248) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 139104127639725) (lf 8117360102938608271372) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277083) (lf 8781713149551467921500) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370924) (lf 8264898033328603856920) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 126458200129735) (lf 891811141905858572) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507192090855) (lf 8191291194421656813580) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1425542) (lf 3211615) (lf 1425542) (lf 1425542)) (node (lf 97318524526761) (lf 9298275989428408090648) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 1112497972228702268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 130852219371546) (lf 8389566517) (lf 8389566517))) (node (node (lf 981871590655615122) (lf 13423018008) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 8855446054063609479208) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 8707493781512778776584) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 8117459195324550135844) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1017911383462019235) (lf 136351925076026) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401632412) (lf 9298167925027583557696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 120955406614536) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224686273) (lf 9445804925813288452156) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1122437) (lf 3522869) (lf 1122437) (lf 1122437)) (node (lf 59926672416805) (lf 9297933715856727310360) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 1071955127001006092) (lf 1925339) (lf 1925339)) (node (lf 62129856946225) (lf 140746884644876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981046451145162756) (lf 3309933) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 483379) (lf 8855220867485170778140) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 1062958375723958342) (lf 6241869907) (lf 6241869907)) (node (lf 2040055) (lf 11811553312) (lf 2040055) (lf 2040055))) (node (node (lf 4093911069) (lf 123155772080156) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029082) (lf 9371756731943835041836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465621446814) (lf 792708304429383688) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457138711704186634747966) (lf 122056797306916) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 9298239993616737894484) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846502) (lf 7305604284502109274124) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293443) (lf 129755660517446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1630343) (lf 3522881) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 7896044216647034552344) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 114361222430752) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 90170288537626) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642887) (lf 3408249) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675520925874) (lf 9298023790048298139676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675162) (lf 999920075568562268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 990906273405468704) (lf 8523833403) (lf 8523833403))) (node (node (lf 990895282651873420) (lf 117659019165736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 8855446056262632734764) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313297) (lf 90169080578056) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841393) (lf 8191291214212866113584) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11745435815) (lf 136355548954736) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268019740704) (lf 1112466082901360648) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930661) (lf 1152998479010988044) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293453) (lf 130855843250256) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294652502150) (lf 3260753) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040583343) (lf 9150539907251877609496) (lf 16040583343) (lf 16040583343)) (node (lf 761941) (lf 891811143516471332) (lf 761941) (lf 761941)) (node (lf 2007219) (lf 8781541976481743814682) (lf 2007219) (lf 2007219))) (node (node (lf 32437673615379) (lf 3211649) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023591) (lf 8855247895680004816936) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 16577839214) (lf 123709890928797) (lf 123709890928797)) (node (lf 68726792364093) (lf 15972810784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 53328528793625) (lf 139649520484396) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665309) (lf 1135017069340753972) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589652176) (lf 8781496930589865377800) (lf 140752589652176) (lf 140752589652176)) (node (lf 70926620958785) (lf 8191246184813662093372) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 92919941079177) (lf 8412417942723020161048) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369674953) (lf 12013600776) (lf 15369674953) (lf 15369674953)) (node (lf 139104127590573) (lf 8781442889593360089100) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522847) (lf 8781713150650979549278) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 9297915701458217795608) (lf 3288703013) (lf 3288703013)) (node (lf 126458200121478) (lf 936847138179645452) (lf 126458200121478) (lf 126458200121478)) (node (lf 140203907735727) (lf 9445669791436188024844) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 188435) (lf 3318163) (lf 188435) (lf 188435)) (node (lf 132503030849705) (lf 6420223628153316507676) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967255) (lf 16577429564) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 846766893925957664) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 126454038577176) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 9150666016837537234984) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424395685918) (lf 6051225685288554807304) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527037) (lf 8781541981979301953572) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88253503491431971867082756) (lf 116561118134336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 9298239982621621616704) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 122054918258696) (lf 15906676901) (lf 15906676901)) (node (lf 141303956119745) (lf 8707800060372300988486) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 7822203197156533583896) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 1112497969947000858) (lf 7449747535) (lf 7449747535)) (node (lf 70926084186193) (lf 891797393312579610) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10182981059645553180676) (lf 3285391) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1532083) (lf 8855247889082935050268) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 990906279244038224) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 999902477677985824) (lf 2039929) (lf 2039929))) (node (node (lf 51131384602653) (lf 139648446742556) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 8265006130714777223212) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 990866690986475528) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887647) (lf 130852890460196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 9371954913417183887446) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 8707556834106585333772) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 9445795924111591833670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 3227975) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062946280693858444) (lf 8265006119719660945432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16107962577) (lf 135804450734112) (lf 16107962577) (lf 16107962577)) (node (lf 1153054011731837104) (lf 96767358402586) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 270361) (lf 3187075) (lf 270361) (lf 270361)) (node (lf 1515699) (lf 8855446047466539712540) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 1071977669606621276) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 1071971067906097184) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022454295) (lf 138549740404776) (lf 18144022454295) (lf 18144022454295)) (node (lf 33538661785629) (lf 9150666019036560490540) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510223393) (lf 7305703361494888349704) (lf 6510223393) (lf 6510223393)) (node (lf 70927023808609) (lf 120958090969136) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503515811) (lf 139654620758136) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 1112485874110955528) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788193594314407980) (lf 7674584201973245181964) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227925) (lf 9445804936808404729936) (lf 3227925) (lf 3227925)))) (node (node (node (lf 147337511018500) (lf 3211609) (lf 147337511018500) (lf 147337511018500)) (node (lf 35737416622121) (lf 8855401009271242670104) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 1112503468176310308) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023603) (lf 114359544709146) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426501156891) (lf 1080947480969371672) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362543157) (lf 8265006128515753967656) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 1112519965682810988) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672121417788) (lf 1153052355081388064) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10625756950164884652056) (lf 102266661453876) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 8855301948771138011194) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772459235) (lf 8191246156226359771144) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002361) (lf 9445624781828193304636) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 101716168319113) (lf 9297861658262689251352) (lf 101716168319113) (lf 101716168319113)) (node (lf 14228717700) (lf 1112518859460280328) (lf 14228717700) (lf 14228717700)) (node (lf 1135037413930598572) (lf 103363488743436) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3277089) (lf 140753327095916) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 828755251310133384) (lf 8486213926217247342616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 56630687948871) (lf 806229005090111500) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826572574767) (lf 8117459182130410602508) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10470137988) (lf 3178845) (lf 10470137988) (lf 10470137988)) (node (lf 62126769446957) (lf 9150593950447406153752) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 1062947929356861476) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 8707854079378573721626) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 86871619387416) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 1008916278968844328) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 6493884492663606050824) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 8707655926492527198244) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 8855392024062220468288) (lf 139101174472861) (lf 139101174472861)) (node (lf 1053968771944571042) (lf 8117504215927661133832) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304358969569) (lf 9445723861019995635772) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 73733) (lf 3211569) (lf 73733) (lf 73733)) (node (lf 3020201997) (lf 900814493674995736) (lf 3020201997) (lf 3020201997)) (node (lf 647235) (lf 999897532962947084) (lf 647235) (lf 647235)) (node (lf 1080995317913796782) (lf 9445723834631716569100) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161240211) (lf 3408231) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 7084324429206577840156) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120868889) (lf 936857582130823238) (lf 8120868889) (lf 8120868889)) (node (lf 16443547861) (lf 11006148640) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378253) (lf 92369446043676) (lf 1946378253) (lf 1946378253)) (node (lf 4094124059) (lf 7895990184446622285868) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862815) (lf 8117261021547782684680) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 8707800041680603316260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905424130211) (lf 131954281152576) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341883) (lf 1117010368754810966) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012121219110) (lf 130851011411976) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 9482770506746634698944) (lf 8707854103567829532742) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4765048839) (lf 3195197) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 7896017195049270280216) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1112519960179884058) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363565) (lf 1062934181702795290) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671562903) (lf 3482023) (lf 10671562903) (lf 10671562903)) (node (lf 4094074917) (lf 900825489059872796) (lf 4094074917) (lf 4094074917)) (node (lf 16846135515) (lf 13959618640) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 936857579513495584) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 94569274638376) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504349) (lf 7896161321232462676012) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338081) (lf 1152996279987732488) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099734106334) (lf 7674737344151785357360) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526040113556504708) (lf 125359358771296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567473) (lf 9298276029010826690656) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040960235) (lf 891789696731185164) (lf 16040960235) (lf 16040960235)) (node (lf 3260681) (lf 8781641085360360095824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 110511187370119) (lf 3244363) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228259887) (lf 963880281621315608) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 974880) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 8707709964190497603610) (lf 1007733) (lf 1007733))) (node (node (lf 10268885128) (lf 3441021) (lf 10268885128) (lf 10268885128)) (node (lf 1564851) (lf 8855211866882985787432) (lf 1564851) (lf 1564851)) (node (lf 123709890978005) (lf 1062971569863491678) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 1071977664975962144) (lf 16846119099) (lf 16846119099))) (node (node (lf 12819095707) (lf 13423181868) (lf 12819095707) (lf 12819095707)) (node (lf 95509714830349899919687724) (lf 7084387492795500675124) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 141302345490641) (lf 8707655911099364409352) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889590897) (lf 129754184122416) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1384489) (lf 6420169582758764707864) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 1112497968739041288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057873069) (lf 9445471633052583362572) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162395) (lf 129757136912476) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3375401) (lf 548883) (lf 548883)) (node (lf 7181131821) (lf 7084306412609045069848) (lf 7181131821) (lf 7181131821)) (node (lf 12027736550504384708614) (lf 846775145632071692) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110620845065368920025317422) (lf 8781541968785162420236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745353863) (lf 3293533) (lf 11745353863) (lf 11745353863)) (node (lf 11216124826914795126824) (lf 9298185917435860516888) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108007568553951382) (lf 12013928496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 8707863086577828479002) (lf 8121131109) (lf 8121131109))) (node (node (lf 120407194820755) (lf 98966247473176) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622761) (lf 9150539916047970631720) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451359) (lf 8117197971152999383048) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719085) (lf 8707709969688055742500) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 8412724209487914467392) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382426148) (lf 8781587002582412951560) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304224751841) (lf 140750105870396) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 303109) (lf 3391797) (lf 303109) (lf 303109)) (node (lf 7315234829) (lf 8412490000317058220056) (lf 7315234829) (lf 7315234829)) (node (lf 876611) (lf 16577036300) (lf 876611) (lf 876611)) (node (lf 1974385) (lf 9445732841830971326476) (lf 1974385) (lf 1974385))) (node (node (lf 5704687641) (lf 3195245) (lf 5704687641) (lf 5704687641)) (node (lf 1080969475564880040) (lf 9150359765465805717532) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1549304248956256280) (lf 999907980940656710) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1040503) (lf 891809487940616224) (lf 1040503) (lf 1040503))) (node (node (lf 51129237069837) (lf 105563585773596) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393243) (lf 8264952087519248678956) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144037465621479638) (lf 8781343808202534502408) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089087) (lf 120957285662756) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 15034024032) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 9150548947436481200212) (lf 12953575599) (lf 12953575599)) (node (lf 127008828350631) (lf 9445804897225986129928) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195139) (lf 8707863110767084290118) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 9297969744653746339864) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271053890756686) (lf 108863664209952) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419363505) (lf 7305649328194964455450) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429642899) (lf 3539315) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 8486367050803601473564) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 1112519963803762768) (lf 14967070875) (lf 14967070875)) (node (lf 8389615707) (lf 1062958370958917664) (lf 8389615707) (lf 8389615707))) (node (node (lf 103364630364300) (lf 105564391079976) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723570860061) (lf 8265105209906579554348) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321745) (lf 7674584199774221926408) (lf 6510321745) (lf 6510321745)) (node (lf 9408965512754617893054) (lf 8707755012281399296048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2751782919) (lf 139653010145376) (lf 2751782919) (lf 2751782919)) (node (lf 70922862469153) (lf 9372063014101892137072) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 9395503116) (lf 16846282987) (lf 16846282987)) (node (lf 3195149) (lf 8781650092559614853200) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900803497552822404) (lf 3178833) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243183) (lf 7896161310237346398232) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 135805658841120) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8191246166121964421146) (lf 2056437) (lf 2056437))) (node (node (lf 12349284488) (lf 3441023) (lf 12349284488) (lf 12349284488)) (node (lf 1564823) (lf 9371729708147047514152) (lf 1564823) (lf 1564823)) (node (lf 121510733455517) (lf 15839158380) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492541) (lf 1071978764487606304) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 999903581552459926) (lf 131952938975276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187741) (lf 9297996781644673400884) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668572) (lf 8191201120230085984264) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889394241) (lf 9445795912016963928112) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10920724719606218145828) (lf 7822122132363240767512) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 581699) (lf 999897532694511624) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 8191147079233580695564) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293467) (lf 129757271130206) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 1342130966965354530) (lf 8412471985918548705304) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 117661167575174) (lf 891789700019830796) (lf 117661167575174) (lf 117661167575174)) (node (lf 140203907735787) (lf 114358605185036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1425566) (lf 3244383) (lf 1425566) (lf 1425566)) (node (lf 106114751783085) (lf 9372062965723380514840) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 1112510066856788028) (lf 6510272597) (lf 6510272597)) (node (lf 7852564533) (lf 140747824168986) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983952629915) (lf 116558433779736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 9150593959243499175976) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 8781280757807751200776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 8191246171619522560036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (node (lf 9298010295745849426076) (lf 9371954901322555981888) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789605) (lf 8707854069482969071624) (lf 15369789605) (lf 15369789605)) (node (lf 141304224555201) (lf 8117504250012521594950) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 9371720692151699734552) (lf 33538393350157) (lf 33538393350157)) (node (lf 1917146) (lf 1153019920293822476) (lf 1917146) (lf 1917146)) (node (lf 70926084202577) (lf 8781713105571002810380) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10182981059645553180690) (lf 3342701) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 417827) (lf 6862999529118679597084) (lf 417827) (lf 417827)) (node (lf 8255152219) (lf 1112518863621029958) (lf 8255152219) (lf 8255152219)) (node (lf 2089207) (lf 1062946276330831904) (lf 2089207) (lf 2089207))) (node (node (lf 6241394717) (lf 131951865233436) (lf 6241394717) (lf 6241394717)) (node (lf 1126003273486450842) (lf 7084387488397454164012) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144036915530088606) (lf 846751500763136008) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711704186634616894) (lf 8707863092075386617892) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905424130181) (lf 136353669906516) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325087) (lf 9372026969911710318676) (lf 12819325087) (lf 12819325087)) (node (lf 1108012517094375590) (lf 7674539165976971395084) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 130855172161606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 8855274908481676066840) (lf 130304812884109) (lf 130304812884109)) (node (lf 131956429430984) (lf 114357195898912) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057660081) (lf 8707601877799440515098) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 1135017067730141212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 14765416540) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 999913472794427424) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282651873420) (lf 123156577386536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221912093) (lf 9150593961442522431532) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555735073) (lf 8707601867903835865096) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841377) (lf 114361021104176) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11342766215) (lf 138554572243056) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744829) (lf 806229004821676040) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129722662957) (lf 6493992581253686394892) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326221) (lf 140751448047696) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900812294652502148) (lf 3293521) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176731410598) (lf 9298113859841822457880) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 958549) (lf 936838887815667748) (lf 958549) (lf 958549)) (node (lf 2056439) (lf 9445624763136495632410) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 3277185) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023575) (lf 9297969753449839362088) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 17181335680) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 17180917792) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 53330676293661) (lf 102266258800686) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399599773) (lf 8855401024664405458996) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913040483) (lf 9445579717244617195528) (lf 6913040483) (lf 6913040483)) (node (lf 70926084087873) (lf 108864268189756) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 97318121824393) (lf 8486204919017992585240) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295834757) (lf 9127780360) (lf 14295834757) (lf 14295834757)) (node (lf 1135039063399416036) (lf 7305757406889440149516) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178785) (lf 9445795937305731367006) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335443) (lf 3326251) (lf 1335443) (lf 1335443)) (node (lf 4094042157) (lf 9371702677753190219800) (lf 4094042157) (lf 4094042157)) (node (lf 14027399367) (lf 936825696293617676) (lf 14027399367) (lf 14027399367)) (node (lf 131407411994799) (lf 8191345237617185357836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 221203) (lf 3342687) (lf 221203) (lf 221203)) (node (lf 132504104607919) (lf 7084306414808068325404) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272537) (lf 1062952878165819452) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 891802890870751264) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214830107) (lf 131951596797976) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 9298239969427482083368) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 6493947543058389352456) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664395965) (lf 9445624768634053771300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274378863047984037892) (lf 117660629778496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 9372026958916594040896) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 8707863076682223829000) (lf 16443547813) (lf 16443547813)) (node (lf 141303419248833) (lf 8781587036667273412678) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 59927477723173) (lf 7895990173451506008088) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989319) (lf 936847139119169562) (lf 6375989319) (lf 6375989319)) (node (lf 70926084186161) (lf 936833390257373210) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2080579607) (lf 3309935) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 9297969746852769595420) (lf 1466531) (lf 1466531)) (node (lf 6107586587) (lf 999913478498795600) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 12616957984) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4093878285) (lf 105563719991326) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026797) (lf 8855301941074556616748) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329693) (lf 999873890375434248) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887615) (lf 140748495257636) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6641602578041397330052) (lf 131955757547606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9372026971011221946454) (lf 17114325151) (lf 17114325151)) (node (lf 7315742819) (lf 8781343810401557757964) (lf 7315742819) (lf 7315742819)) (node (lf 3383707) (lf 9445804931310846591046) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188963496369373188) (lf 3260743) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877965025420) (lf 8486367048604578218008) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6107619411) (lf 122057803939872) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 8707655920994969059354) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 204809) (lf 3219847) (lf 204809) (lf 204809)) (node (lf 1564857) (lf 9150666010240467468316) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 1112519964609069148) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 1153035862406725664) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165851) (lf 95669054717996) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 9298276000423524368428) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838113) (lf 7674638242969750470664) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808577) (lf 8707854091473201627184) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745419399) (lf 139654889193596) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 846775145363636232) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788191944845590572) (lf 8117306059743079727116) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277077) (lf 122060555403356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 147337511141389) (lf 3227993) (lf 147337511141389) (lf 147337511141389)) (node (lf 62125695688745) (lf 9150548914451132366872) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 990890335318802468) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 8707800036183045177370) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426366930962) (lf 1144000075715338268) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825639465) (lf 8855301938875533361192) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 1153051258992459884) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852565098911132447113276) (lf 7305703376888051138596) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87046201075363972919820312) (lf 105565196386356) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557138589) (lf 9298023806540972556346) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789603) (lf 108860778528776) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002353) (lf 114361826410556) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 101716705222793) (lf 9371648634557661675544) (lf 101716705222793) (lf 101716705222793)) (node (lf 15302459524) (lf 1071931485487259656) (lf 15302459524) (lf 15302459524)) (node (lf 1135039063399366828) (lf 8707709956493916209164) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3293473) (lf 140753461313646) (lf 3293473) (lf 3293473)))))))
set_option maxRecDepth 524288 in
private def p40652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b400a8053211e100a8abc42b04ca45561938214a2a7130c299515191be209c8a7c29104ca025a8a6cd7d1b0636148a4c4c30e7a4522888c43b087a10ac7698ecb1da2444439e8ec92297130c8a4c5650a65451e10f82231ef145162b08452a28704f4270511f8856447c2ee88af11be21c489d5141804a441288fcf79078e447c3a8827907d23b3c2b089a0a27f3de413c8e0d224e237c4138291052609940f380990036005400e80491b0200940f5807d1e361f5444e884b227a04740a2812d1f4e1cb4739513d86d60b0c12f81bea277156c2295127a24e44d60248092a23f3de43a882790a7244dc7d3913507d23b3c45a911f113a38343ea9139827201fa89bcf79028610a4270888d117a21d422951358a7210ac2ee8f790ea209e489683e9223e383409c807f22671f5c898c84f10f2114a88fc3c7085644bc0438031006e447a897c4f7135544ae2158faf22563dd2896c42b1d9e3ae4895c2390bb944a630b8660a24f1f3c457842b0bba36047069125804a01f288fc3cf0ac2190c88f88df115e17746c08f1b03d6448e2298293224343b443b511f90e2114a882c42b2209447635d86b70a6d446e35d86b70a5d44661938ec2a22f0ba434385b4a22b0b0c0e25113804a0182888cecf2206371a887c1691c7942f609090bd21cd1fb645e87eca21b193c314510b8f9a442646e87e7220f0c9c07e5105a1ee01f2881c6f504860514880c5dd21ff404403f50fd8bba43ee86e888ea1f30b0415f8020a1ef40442ee50f5913a22d42ee50f38a9e157477050f183ce0a4a877c7ab0c3a1e92876c89d105543ae43c8891089610a426f50e9a1d243ac2a1854f1fc943ae8748fc90a763f42874c5450ab615447e0408d802e0232873c02b026601ea18dc07100de0c6c07450e5806a0ffa871c1d1200543862ab8452a1bf00ac04090110bb5437644e88b4a1b700ec20050d9863603b286bc4350a61185e30b8436a1ab033c247474b8d6e1d2a869c31d0411181e36686af0eaa181c39a50d185760c4416a4331857a0cc2867c64d08b93ace6e1812f1d65433603e87cf11be1f0c02f486d90da10ca865c07d2193112c863c7d7109e21e2198c3b7066143163e88061218723443e250598d6a4162365c6b50d95430646f88aea17f031c07448ed8276396a196c2b5065923ae47688eaa17b1f3485dc8dd0fce42e604f80faa16f03ec85ad0130f9942ce06990b188c2124242ac85510ae23a2418c8d9106120f6476883ca15f04bc68d50ad85de0392363c6b5063a1b1a362c6b50d8942ae321863f0c723f62854c6b50d8d40761de86268bdf1a842f7483583de0b6c80e880e8f7b1ef441a50a78d6e1b5c3a350a58d72423a409c8c71025428e2f9872891af236446b50a19e0a3c3411b8de285b30aec16c509f8dae1c9284ec2bb061a0b522f7c5ef0e49426e41788d4a13305f484bc7cf212b237c3fc50938d4a1c9a848ce851c42048477148ab918e22aa464c6b50d3e0c4c36247bf8f7e2324335508f8af616da417c8e5105d20de3df883705b5229647688a4a11b078430d85b8918b231c462508b8d060be2844c6a905ad0b4e15d82d285af0aec16b5087844e08a46f94dd79e0e08bc6eb5085845e170c2ee487b91da21ea841c6d70e91420651984a3145107960c781e4a0ff22f43ef472d89920452168c2bb05a11ca6396866f0e5141f654f8af3068e2be283dc2bd0dba0cda83cc6bb0196118424750778d421cac83ac67f0b4141ce15e8330a0d71ad483550718d461caa1eac39d07aa0b6c80e885096271ad4589506f8d7207742c185b4a0db19bc1f6c68108f903be07782e301cd0fa61f682df07d12c065828afd0eba2c02835c31d0d3a1b22834cb97178a1dcc5e4506785be0bb41034bcd97362f343ac8bcea0cb00e4043506386360822830c31701d90f661f083d905f1417e12a905d806e022282dc31504120bb41f2505986321b2a410c03907fd09ae13582db1042236441d50538d6a414a82bc0390111414e18e86ca950f0e8c1d48a589047091c04447398d5e0ea439c826b11e2231c411420b83b216e2102c20505c2082a53fc31d0d9129d68298a7514fe125c5435055863e1b2a589c31f0d912c3e82a8b13162e125c5875055a0aa2c4424c8b0aa0ab12742518b08a0a7414453d849914e1414624e84a314dd2a5e54b8a83093229e2827c1e10af616d2826c69b0d85412e016823300fa0a3c824c7cf11be209a805c093012a01c403780d307760c6c805504791ba20523ddc7bb10c1411618683e6a0871f4c820c8bd111940f62e3903d003206542db859d0c4a100c2fb86e10d4640fe231868aa07b07740ed86268f6f1edc40e503b8b8e10da81cc65708b9202e44e880aa06f132c34550358c92171c2fc503391be205a818c4cf086d403e016900f00f940be0f5902d80860182815c5c504d2084a363c6990d8d40a618d8202a04f2394465485991ba2162812c80511be1f0a811c6350bb540862e185daa03f0b6c416901d91da20da80dc1fb00e1406606d817ca02f205446e87cca02b192422d500d877e1b5c806501391ba1f9a808c8b5113a1f52807c19f0fa2201e4688806a01b1adc29387810e95402e35c81d905f106de1dc86e30669069e0d381b7004140260ec85b4a00f032c247500580ae1072801c5770b4d06c60d181b10041) (ReplayFast.packedGroup 6 0x53a8abc89d103a455a8d3c3e904be2a9a7d8cfb11f3e110c7cc4fb1887a10ec7d851a58c3a468e12f8b3ea34309a4148519f844617728cec09f0165427e2619149213e14ca8cdc7450a6546662118458a32f186421b51958e7a18a28c8c64d22ff097c55646dd8dba0cca8b4c031010d45562a984e0a27b151c0718184a25b04d47634afb8fce459a423c8df108d2bde57d833d15ed44ae18b83e2a24f0c9c7be8369102a2374422453f8a7e138287ac429115a22d446e889d0fce1f5407d800301013df621591549eeb1fc42ee884f116d3dc623a84e29cc3009c02f4e3d84be25ba5bec6e30665144e5be82790856398487a8e3d1eea3de475c8f71228e177445788b311be22f43fc88f5111a449c2218f7b22563df41e7854d0ef2144c0c0512b8852193422e85390ad213847b94e3da1ea09e471e9127823a42ee043808b006e096a71ecb7d21ea463c730842b085238f41e2912702b644b485d913d11be22bc4238889225617741b484431ce60c8c7dd913f09c23e9c0a484c9010e005c08c513d8ff2209c0bd8181052214e4132845d012a00540248087227a110c2a6854122a205247d5864d1f51454673a864d1ced44f606d8d7ca17743d45be8e611c7a449c0ad912d078a463c2158429217644ac2ee84431f7644fc8b4512d878a463c2158f991f3a177445788df0ff2151c0c051279c7a0f1487a918f1cc210ac2148093012e005413280870522209c46f88af102e222489585dd22ae39cc0a48fa70a82138271ecb7d21ea463c73082791d8e44b476588ad115e22cc22188dd11be22f476887e7102a209c446912702b645fc71e913d07d23b4c1e3892f13560524394513d8852193422e85390ad2138476451278852024c04b801504ca455c04382911c7a05241e38ec91da61384326853908b943d621590f51ef237dc11d9141220a17746b58005115a012446e8095102a43fe1328212a1eb46248c58e6116fa10ac87f83c521ea056c893913d225617742218e0d1f7601fc3e788df0ff2060489fc5390a9a433c7de513d878a22bc46f87f9104e05ec148826522e222d444e87d500fe036c685512788563e748808e04a1eb462c215912711be209c148829304ca026400a801d009243d40f3918b04f222cc45a88bd113a21243ea807f1a1607ac89e8ddaa1eb177489f4e61a1ea454408e91911d72021c00a811f012605a473051939d8e048c7355191a2a204d4766517d812600540435151a2a23dda8b9c00d2055454687a842b231e45440ad816d02d245cc1e2919122fa39cc2ee88af11be1fe48b25191878a09e48398327131a264c4cb879507d142ee21490bb115945ce8a8815b085244b48b9910ea2a343d48c78ecd078a45428c7c21b046208e482e8f1aa2a310ac8c791510bba32d473984cf0126025c00d811b086e0ed43728332a31f025c1328291104e237c4239184a2a34544457518d8ace117287ad0f523123ae40998df6a31304fc09a8dc6a1eb10ac87a8f791bee08ec88050f58856462c87f83c521ea056c8c48e0d0bba22bc46f87f9104e05ec148826501c645c46855189a31643fc1e2842b00fe1f543e7889d11be22d441587f90bba0a440bd826501c645c46c050f5a31643fc1e2842b224e462446f88270522099404c801b21ea36d470684cf0236177419188b306d2460e45e8848a1eb462c89388df104e0a441328099009210ac03f91830faa43d46c0518b847208dc70651898856449c46f882721fe0f141488265013201248c48d0b220236028c4c42b230638342ee88b3117a461e4249185864e0da28c1d141227d43fe89690ff1b8d460642787d6a2ff10a48835161825a01fa88fc15b223d457e214916096fb2df40ad91470876457c7ba8f791d7205a4730842b0bba22b446e87e7023e459e21490b8a2bf451c21d915f1d9644ac1e288af11be209c148826522ce35f48b8c0490129459e8af843b1d9644ac1e288af11be1fe45be815b22cd45b645e87fca2d306048b687f8a2bf45a48a38b7d02b605a48b883c522fa048c8af517d885639cc69185dd009222bc04a88df04ca45ee4138290a2bf0f14215915f0bba3604024809522f309948ab829122ef20548bac8dd1049457e1e2915ea2e744244565171a28e2df48968d39221e22b402488dd102a455c04a516f91be22228b4cb7d228e10ac8b485dd1f6945b646f87e9217145ae1938992a2d3056c45688af11ba237c3fc9163078a459e09a916581b605ea8b1c7e702b610a48879161864e027c080515f915e237c3fc911f8aba06025bec43d228e447c21d842b16fa3dd47be8f791ef617748a488b31ee622f44468eb90852155c8aec13709c1456e0288490a2b31aec2484c51802a024a5bec43b18a22df489588af11be450e43891378aba114a5becc5116fa10ac8a391372286177289bcfa70aae44da8a1c429116622f44468fa50aae450a89bd1371f4d32ee459904109c12df662883c5087a451c88f82790856130c8ad8fbf1f7a0fa42ee88af11be209c438829104ca026400d84370b9e456465d87450c2e0ccc5be811b064e39da8add14b0e7a3eda628c43d228e447c21d8ed3225a3b2c768873d115a22bc45988dd11be22f440a8871111a31448acc533211f14e42294c5188763b2c21e8ed10e7a452c7648c51085210d42678e3d0262138c23791570132)) (q (ReplayFast.packedGroup 6 0x39c7da451382d20552073c51301ce1bd47d2474185de0f8a073d13d01ce144c13c87410ad20fa4769913f1d9d3b4e2b486ef1da644fe06e83c50072021c27a83fd08aa108c0778a608e8344f407387410a2609e422e91511f5e110c7dd864d1d9e0fa41e2913f1341454622c845d0dde00e42118087023a05247d6844322a2474c3268ed323a236128e9c4431da2360c8e8c3c502be44c28c5c7c511a220a289ed13d1f69456e23d847922e944f68c5874101ce144c377915b0a7215a47698e111f660f1409c807f0f9e237c3fc8181227a056c89a8d84a2b7144c073874122b5473e0639060a39b1f4c8b68184a2b71bbc22e915b1f6e110c7d651cb8076100a8e4c4fb08f6471e23c91bea38703740bd50b38e7a14bc35d90b2a31f44742988491019e463a8e0c0dd016946f63d387a106320f8a8dcc52f0d7646860698490a31f4474298853309221cec17580d50d1610dc2c28020a2b719347dc47dd91a21f7273ac09f01fd2bee1a48a528e83039c2b184c30a261ba427d87410fbe056c8c784ff0292047473a8ecf1ce60f148988d8115f645c273ac0e70ac6130c28986e909f61d0422c87df02d6056c22e918f09fe052408e82790dde39d43008ecd078a11e421180ef0cba46845f3849101ba456a8d0d13101b630f448984910f1214ba8adc52f0f12244a8a3c1d504ed297606f8065804e01923efd11d0a621f7c0494741a316144c37480e70ac6130c27d84ff023a1d047678e0d078a01fc3ea889d10560a4413291a9196e130c2b1853101321f7e230915a8e83144c37480e70ac6130c27f91a90a261bbc8c580e70ac61ba426184ff023a13ec13c842b0a6214cc52e83c5226a1d047088d8500fe1f5444e88b51056176c14882930b1209940f381eb0132447c78f47418986447413c91490e821f7a896c01b0236443e15e83328fbf11843ef4a5d8ac6130c29884610a66447476991490e821f7e24882f300a209dc04c40e78a261ba488787df1f3a46dc11c86ef1f4229743748ec7078a039c8a38149099244b427f514d93f24184568512da25a24dc3cf892ea28f056c76383c5232639ac73691711af244c606d91671f6305ec73bc7e71cdf23743fb4e6d82b62bea073cec71f6244d46bc80e71f323b1c1e291931cd6057c04b8afb1cd529767d08565098613fc76383c5029239ac08e84fb08de2974736815b22ce1f9c46e88250fee0a440bd826501b645c46bc4e6d829239ac04f8ec7023a44d46bc80db004e02d43ee88d11052468252ecfa10aca130c27f81491f3e45240ad816b1ce91f7e289843b0fbe29747d186f51f5d297628987df14ba056c0b48fb50dea3b2473681230aba470a52ec5130fbe46e489a8a5d1d9e3e9c6c083c50aae04f407191bd21c1297621e86f51f523eac7648d7b0e7a0f1452e8e6d099e14cc09a91c094bb3b241e2843d1f521cf413c8123238214cc29a84cb1d9232b4248855d01c60b8c17780cb07c629723efd10f228e10ec28986e90fbe3b2c7d78e7702b645347378149099213fc29c9131026a46ca8e2c049006201c28a6c3c50876048c8a651c3a36644c68988800a29b459c3f388dd104a1fdc149817b03ce035c06d914d1af939de21d8ecb1f6244d46be8e771cde039e0a484c9022a006c0518099086e039c30c813501b627e273bc43b1ced470629c80e308a646f60c2918990f2458e42788009cef048c89a8d7d078a10ac214809f01b6009c73b88d10fba02cc1618349058e03fc78b87e7006e237445688250bb60a44149858904ca079c8b181c49cef1fac8c447df887a451c88785130dd210a43ef815b02d205ac73a86ef1d9e39cc2b0812323661fe446f87e9220d39d673a91bb1da639dc1e28123237946fe8ba8436a37b459c3f388dd104a1fdc149817b03ce035c06d914d1b0946ee26185650e7a13ec8dac52f21631aec85851758b9e17343454afb84ca0a448ba8afa9ceb3b4473a83c50246459c3f388dd104a1fdc149817b03ce035c06d8d83229b0124018806c8fbf130c88787df0292045400b80868fbf144c374910f228e1f7c37783c71f7e39ca3efc4c304f21f7c8a483e91da60f1409a914d02920454568801b086e186404c514d9cee3efe8bc80968fbf10f421d9135229a130c7df8ed10aca0f1427f84fb023a05242378e7501b6027c01380b50fba1f7c46888bd10521f1c1488265013200f402f510f8a2610ac88791b51f4a440c7da51b98dde1bc47d351b79f3a1bd47cb51b59c1a1bd470351b3878a06028d8cf7d064e206c3f680fca31310a404f832701fd458e00e8098a2c30d0c10a511f802a007412f81c2a223099410a510fa316443c8888e051d8e3e6489c8139078a1f543e7889d11be20ac3fc829104ca0254024913d1af144468c5843b1d9638241e2913902721f543e7889d11be20ac3fc829104ca025404b804902b645946be510fa316443c7028ec7227204e41e287d50f9e227446f882b0ff20a441328ec7012a025c024815b22ca35e2887d18b04f210f48c491111d9e38347dd83c522721f3c46f87f9221e46bc2b0815b0301444628986ef221f462421e918b0a261ba48879111078a44e43ea87cf113a237c41587f90522099488f8096a223130c7088e0f0aca45248d484fea21f44446e3910f22c21f3446e9162a35f45248d6c3e92357097c4b251a982d2) (q (ReplayFast.packedGroup 6 0x44027dfc6e923913dc6230868a9cc3084c65fc00500bd32ee0a98086971b32ec2ee40ad81ce10e40568f7e9197232c33540ad81ce10fc21c80ad1f952b3e1938367885247e2056c0e7015a0d9a3ccc6f113550d9e21c8fd2816302c407f40ad815a039c1b38799087205a45678123027a39e2567c79902d2056c1e28239087210ac2148acf0bba22bc45988df117a1fe4424888d06d22b2c5c684e297330c9c6924b8d878a0dac057817a959f1bd47e14799826a0f1411c842b159e133c3cc85dd115e22cc46f88bd104e2124148836915bf09941918adb8132006c08d4acf878a08e421c842b159e1e6637a8798959f177445988bd10922b3c1b44ad3864e3a0a567c3271cf92b2e1938e7891eb00740e1479988723f0a1b3c239015a039c21c842b1daa1bd42ee88b3117a22340738439015a3b540a180e7087202b476a84291ee102b665f87990ae61e640738cbf1f7e14e405683c506ce04d421c8e611b1a44d40ad81691cde39fa1b3c0e7197e3efc3cc80ad026a0d9a3bcc0a7014612421b3c0e7197e3efc3cc827907d202b41e284c3088210e48bc836702b605a4292877915a22b2c21b84070c2a2b3a3bcc539087213dc3bc86ef173a2e3421b84070c2a2e623bcce6f1d050d9e1e284c304f20fa489a911d06ce2b4421b91290c32173c29b809900a2124433984610e4a14021b3c3c501de44e46c8810181c6244a056c539087210ac2148edb1dbe08e437783c70bba22b445788b311ba237c45e87e7102a21f447a88490ef21cbc564836906ce02b40ad81691c7e0404058c00d042d02b6261853708fe02c405684aa9593130c19183271c7e05a47e8479981ce32fc7df843f0872159476b8135087210fc2b28ed7078a33042208fcf0a7209e489e815b15b6453c26284eb09ce12345688ac915961e6424c8ad295b715943cf879d07620f8c171831702de124c0a48adb13f2128456f514f8aca14e476b80dd1cde39ec0a48ad113da10dc077861922e139be8b3817f81ba1f9c737817ea27b0f1421f8439226a3624730c04301c606143fe88bd0f8e398289cc6ef225d3efe29c8fbf0aca10e489e83c5234a386411b8139229e44e28d2c439088214e47df8565227a0f142618279085608e48f7815b02d2469437785dd115e22d446f889d0ff21f5489c91b323eb048c6db51ef87d2025c09a917904be465c59f51799fba19843778ad109ee2e727dfc43f087238547e68ed7047604e41e28fbf229f1f543e7889d11be20ac3fc8291030239b6132815b012d32fe0738e6d197d3f460a48116997f45e413c83e9087e10e4215914f1fa23f3476b86ef078e08e42ee88ad115e22cc46e88df117a1f9c413884923de056c09a843f088210e47e78369197e13248b38e7a997f0c8c6608cbf064e39ec0a48ad5023213f421b80a70d4645d28a7c439229e3b6c1e2821f087211047ec84c3085247d40ad81691cfe048c8fb86e9064e47e61b480fd202621128fbc43908823f646668ccb239147d629991a9812e46163108436a29f130c2158239230a0f1466985dd115a22bc46e88df0fce1fe4413914f02b605a421c91a8a3e7110421c91671d01334e22084390dd21bbc6698fdd19a247228c2c4391db145e68bc843f087210ac70a8fd11f9a08ec37790f71f7d45e621c84c3227a0f148bc8e19046e44e43ea889d10560a44132809702b605a48858e7ea2f30f1421c842b047245e40ad8169234a1bbc2ee88b3116a22f444e88490faa44e46db81232309469670e910b1d0545e611c83c504f2110421c842b012e14cc13291790dde177445788df22f545e61f491a51fb944f62158edb1dbe372411c86ef0bba22d444e87d5227939b60738441087e10e47368fcd1fb23b6c8a483c502b605a473f812322a21ba48b387e711ba211410f9184a217048c2148237221644e2736c0e71cda10ac11c85dd115e237c41387f9087e10e48bc8ed7026a0f148f7815b052205ec132917101c636228f7c3c5229d45e621582390bba22bc46f88270ff222b446e87e7088210e48af91792292056c0b491a9826a0f14148826522e205ec8b380db1a4945e61e2829104ca45c46c7809702b605a474081232261457e22084391dba45240ad816922be38fa7dfc43f0872385489c8ed69cdb46a437480e71cda10e421f8ed723de0f146608cbf08823f3c11c8fbf02b647242648e7b22f245c48988d889f7f10e421f83c5198232fc2208fcf04723efc8e451f18b12176a8f7c11d024613fc2648e7a9f7f13247df8e7a9cdb08e422084390986454427f84fb1dba04740a483c51d02130c22084391cda363c898815b231f00e423d8479231d39b689a8e6d22e146a607386e90472110421f8439085246a47e78e15197e330476b83c522721f5444e882b0522099404b815b2392132485e8e7aa353130c27f91511c363b741e291390faa2274415829104ca46a404b51d18e7a47428f6c8bd0f8d47ae23a84dea3d3031c18d51e7879e47964d384551335478e0718064a3c3151c80c51df879e157c8eec0dd0309476e26f91d9a2de21c28ebc58923ab11bc20151d3915e237c43851d18f4e1e8418c83e302da09d429984350c51039e0738f76a37711fc2555151a29205ac8dd513f8ace433a89ec13f00fd42b6071891f134e3b4e18b90ad07c51f6e46f87da8f8b23443e2806481cf) (ReplayFast.packedGroup 6 0x31ce29c842b08523ccc2ee88b3117a22342708ee9078e2e12457c335015a2bec89f827907d222bc29a816d02d231cc1e2913f0e5241cc74589ab0de22cfc7434e8b878a2cfc74d4c7384f202b457d83350a6a22bc89f872907d205a40b683c5227e41cc6398e4b8dde26aa639c3c518e6346e37a89aa98e70f147458b3f864e263229ac53508b922be0568afb066a44fc394827907d222bc1e38b3f1dca1bc42a88b94967f0f1c13c913f07d23ccc4d54535812e2ce4049861d099601448ac8534915f117489f842b08523ba477d86f50472177445688dd0fce2054457815b02d2441c72548af812e2ce413284cf1efa392a424c67f0b9e16dc3164335815a158c261833515f609e422e864d07d22ce40ad816902d6212445783c5232e45c421b86170b9e14bc85884fb0e4a1a6459f8c71935a26843ae89a8967f3a6c8988dac915f130c2b1845d167205ac0b4815b0c9a3bec72383c7232e459c04a87e7002a23740448617108a086c29790b1064e13ec374836890932bec19a84c3015a158c22e8b3902d609e4326842b047221241e29197012a005400e8089086e185c2e7852f04b642c427d86e90e4a17bc2ee86a5038a22bc0f388df104e0a4a424c23915f60cd426180ad0ac6117459c816b02d2056c13c864d08562cfc1e386ef0bba22bc45988df117a209c424836b0586465c04a8015003a022421b861704b6173c29790b109f617bc87881c4967f10ac6388c731c96459c3f388dd115a3efc2ee4b39812e18742994ac78ab2138219ac3351a362bec0568b39078a087c0568279158e05a40aa9191234d2b1e13c910907d22cfc56391a31697465c04b4b3f84f2440a59cc2791dca374411b8b3902d205548c883e90e523bec1e386f115a92ce66e882371dca09e488483e90e523bec1e386f11fa10cd610f8279015a2bec59f833516720fa41e2827923552ce60b683c504f2454410f825f0c9a158c8d1919116aa0f8c27c8317169612945184335967e056c05685631a362bec13c8dd102da05a411b8e47066a3bec1e3914f0dd22b3a19ace4718d645443268705066a097c1938b38967f02b42b184c31a362bec13c91490a660fa487a83c504f2087c59f50f584f20fa46e88efb046e447a68dcafb015a346c87a910b22fd463e2ac8b94a217056c1e2823904f205a40aa919107d21ca456a86ef0dea389c8858e8aa2ff0f1411c82792206159c1f4917e958f133c0aa8ad108aa2b1a8bfc729078a08e413c8fd10dde1bd47f55103a27a0fa488184cf02aa24ba881cb3f0a6543d687a80ad0ac6130c68d83c504722bec13c842b02d2440c1f491a3229e1ba42ee88b5113a1f5403f825f167a10dc30b85cf168a1c9434c8b410eba38d28a7c4c3229d440e2b190cea1eb02b42b184c31a360f1411c8afb04f2452429983e9167d346e11c8afb015a09e42158d1b2206056c0b4815523220fa43948f3315aa17741e38e4b21ea3752881c23904f244d488191098ace44f2881c42b221234f48818d02a27b1cf43268533099e05548bf5109847209e41f487291e6645046ea83c71fa3097c5a14f338dde1bd47744d1b95f602b47e8815b0ac6130c11c842b02d2442479985dd08ba346c88cc049232e025268dcd0321ea346a799c56309863cca884c239085610a488c85dd228222b48848db0a233130c37486ef22a231cc88c4fd18ac6130c8a48533223a08e42159135227a340c7e88d46a27b09e41f48239223245046ea911f878e2cfe12f8617167d446637486ef18e24722799c6e9229d2bee07384411e66056c57d913d22323be40b48e99223e36ac0188cbaa23f0f148985119888244f488c8169223d2e165ce84551709461e0028212a2f30c9c697511fa23e08e421585dd115e237c413915504ca025400a8cbaa23308e40ad842b08523b9c0b486f51c92177445688dd0fce446407e513d82b644f477c8e3702d245e289ec15b047244f40b482390856461c37a85dd115a22d446e889d0fce1f5403f91671b7d461e712910b1d1144f60ad842b1ba63b9c0b486f51c9243d42ee4afb81ce02b4799856302b611040b4845915f63be474c83c52262108c6d54afb815a039c799913d02d605a40b6815b088209e42158239230e0f148c78afb0bba22b445788dd11be1f9c41391ef009200c48b88265051a079c03691f981d20b8413b51efa2ce34ba57dc0e7088202b4799815b02d2158c22e9187231e05ac13c865d0ac6117426186e909f60f1422c842315f546963f380b511ba1f6257dc46f098630046028d2f01de459c04f80dd08f21f9c24888dd0a5e1f643c481b715f602da8c7c3c522623a528c3c4411de944f62b184c302b611040b4913d1df238dc8bcd10b1d3144f611c84410856453c37485dd227a22cc6e98dbf117a0f148c3514f829e13fa799c0e7229e3ccc2208093012e00541328ffb0112086c88f842b0bba22bc46f88271dea45561e28290a23f1bd47f44f3381ce11047fd914f01ce11047998239085610a42ee913d1166374c71288bd111a4552799c239226a110413c842b0dea3b9c7128d99078a01fc3ea889d116a20ac2ed82910526162413281e703d6026488f8f32a29f1dfc05650838986463a3bfc4c3223a158c299845d012e1f7c1de84fb0efe420a89ec42b220144e68938c3e915323644545129827e050c7094fd18dde)))) (q (q (ReplayFast.packedGroup 6 0x4ec73147cf9d7604bc71d45359c023e1409d8ec28a2705d407385130a691dfe3e1874391be1f3a29ac43f1f11144e05680e702ea1dfc3a1913f04f20fa45be851308aa14d47608f93079e266a29ac2230a721d0c13c913f07d21ca459c85350fce3e3a676c1b3040914d68f38f868a2702b407381750a261dfc3a18279217614d40b4815296fb09e43a1913f07d21ca45be8ec11f260f3c4d34b7d8446116c22e853904f20fa459c8ced08462df2676c45d0a722ce402d8b8c96fb35dc5be8d6c971b038c077891e967310ac2148b388fcf0f3c37689aa8eff02b4289817504f2130c2b1845d0efe42ec89f8b4b0292056c0b586170a5e42c427d86e922321f9c7608d731f262e3473347e78fce086c11a905d1e2239346a58e9d171b0f3c89847e78856177445688dd0fce2e32639c02720592e368b38e648eff02b42b1845902ea039c2208ec30efe056c0b48e6922ce1f9c46e87c1116a108c6ba48b58086212601383348e8711047c64513909205d405680e704f21d0c45a8dc51bf237fc111851307d21ca470183cf0dda3f42289c5670a252df61e786ed173922d607380ad02ea21243a18279116a3b047c18b7d0c9a0fa47c983cf0ab247944d04b7d84f2088471e48b581ce02b40ba88490e8644fc45a4b399d762ce45c648b5847610ac03f87d5113a22d45be85dc8a274644289913c970b00ec1ff4b7d9f1e1bb47c04b399d8a1bb475d4743888210ac7c88ec31c023e1411d807f0faa1f3c44e88df116a1f0c2ee86ed1f2a159c3a1484982ea02b407382790ac62df489f83e910922e147608f93079e157c4d04849898602b42b1845d167205ac13c913f07d205d46e28c111c060f3c8cb8617012a14bc02990b1109213ec392869918e12e1626180ad0ac6039c0ba8b7d08ba2ce40b4842b0476453c374910096fb11047c88ec31c0208ec03f87cf11be1f0c3a1c743233235d23a1c0430e8506de15e81b696bb130c27e4b3f822a2c8e00d809296331b843a54afb8dea17724d2cb2316321d7459248af88ea02d240ac533077a09da203d04905210cce2c481c482eb05d419980e7087e09e4203811d102a04e409e90bb1c3d205608e8ee1028a42ec6e6440782ea0ccc05680e7088210fc13c8407078a20547fa88af0ade193422d842304f242b46cf48af9fc2117432683e90e522bec7fb4815815a039c21f8441066605d420383c504f208e440a85391d163f8c4d283e90e5222ba4d2c64d08b6108c13c90ad1b2520562038279102a0fa439483c51a3622be1e28e4b1fc9205622e82390c9a20547f1482b8e7e09d431448158aa63a2a203cee11dde3bb411c8e8b0a72117432685511de105d60ba813504f205d408e80e7087e0ccc85d813f1b9905d619980ad01ce05d421f844104f215a41f48407102a42ec0a484f709d620ac29c843f115e31cc5a5815b1d2222743ff91b2915f08e47788b3f078e1bbc0ad8b4b1739205621f82790ad20fa440a882b9d0e3bb240ac43f04f215a41f48e87047210ac6e68ef10dde17748a088ad116a34fc46e889d009220543ea8095010209948c344079d0e3bba0bac0e7087e11040568333115e09e441590bb0292117432683e902ea056c2038eed1d1e3fdc1e2855f1cdd101e0ad864d087e08e459f83c5080e45c474889a5113a1ffc8b24407887e19340ad8239167e0f1413a861b02de034c20349a59d2222743f791671a51101e4d28407133d2cfe2158e431de2459c3778f7482eb09e422e864d07d242ec0a4843f012e024c13282750c32186c00a9073086e022426284f1043605d47768e8f127f0f1459f4175887e2d741e2843f127e26844d289ab02ea101c3778913133e33b48034b5d9c863bc41e386ef224d20ae07380ad06662df45c28b5d078a10fc7158e89046e01fc02487d5012a2274132882b05212d761e2843f088222bc13c823916ba09e432683e904720f148d54e91847210ac45a85dd0dde3fca5aece9102ce468c12f83e316aa0c6418b8b5d095228c2748d1a307620f8c171816e970b039c1998b7d226a2e14744c43f1c56367c11b807f008600943e788df0f860cd25c2c0e7015a0ccc21f8441115e2df41e282790472117432691ac96fb10fc77548af84f23bbc7fa83c5047222bc716845916fa056c5c28e91029242ea5c2d131084636825bed135012e024c6d08265007a036c01382912316017a457c239078a01fc3ea87cf113a237c41587c30ff222bc0ad91c2915f0a4413291350132368401e8743804a0cd6071805e866702b4073844104f20cd408e88af0ac62e1485d811d1b62133c0b4911d022a045c00d82c1014e028c04c849104ea14dc3a18332915f09e44578b85023a2df485d8db19b6204e4091813d1b712df62678169022a045c299919b05822df26d8ce89028a04c46d84e899b9604b47204b85823a2e14744816922f93a267be8123027a3a227becee7026239225c2cb851dce05146e94b85827204f471248af823a130c27f84fd0d462e1484f90b30e4a19dc3408743115d3cce3a191b4970b04d43bf81690252392257dc6f1231d22be8d0852e866b0cd40568afb04f244fc1f488af1d0e2e12745c42b08521bd45c64b85a27e1ca413c83e9170a3bec77283c70f312e1689f872904f20fa411c8b849d0f0f148f24c73878a269a5c2cc731df63b941e386f11709) (q (ReplayFast.packedGroup 6 0x2196466866a89832214260443390d210ca431c867086520ee43284328fcb21ac21947b390c610ca16dc83b05b5030e3f280c280271ecc00947af8f5e004a3dcc7b900251ed63da80128f631ec400947ad8f5a004a3cdc79b20b1181e1d486069c9b11a486a4e4b8d72423271ec6b520a938ee35a904c94ff1ad453f4db38d72413a105c6b904151d1e35b874686730af419c4337857a0cda3a7c6b70e9d1d2635b87488d931ad436446c38d6a1b0a3a6c6b70e9902a616080a885ab0aec16a45b78d7216da2d9c6b90b6535de35c90088b6b1ae42da45b98d7216e20cac2bf032935ce35d9006891b1aec24644958d761252247c6bb091d124e35d84928cfb19f488b4899917a226268dc127013e42dc0404cd3884201c2668c03b08f62df62cf8402888f131c2234b3f890210cc205886511be216a59cc26d03c92b4e13682f8917f227445f4acb884a0ffa564c5c3045e437a026c7310c21012e025804c911b08bc03e404d809a0be241cc7cd102920762de8610902f16242f04815845e020203bc02700ed1f2e42787ca8faf1f5c4278879089901de06f805e80eb01d400a8076900315a422e47fd8dea13823efc043222507260718553030905d6021833481cf05d40738f7e83830b6c33590271071039e07384390c823de20bfc1c9003207020bac17501ce05fc7e5843f1f351de602982730129144e23184d48923059417c4447898a1a2a213c00d01fd0d9e004805c82ff10e421d86411f5d05d607381750a2610e459f813501ce05d42898439088236cc59f83c504f20fa41b3817f081e087c59f83c504f20fa421381690fce05248d74427878a130c497912f0a66056c59c417f887211046d98b3f078a09e41f4817f081f1ca44d5417f967e0f140bf815b02d22ce21b3c0e702ea144c21c84411b662cfc13c83e9103a205c2618367081e05a404b80930a6e447413a805109221a04896440f887211046d9881d102e130c1e289ad086e1d542e78cd115a60cdc4c643678872207440b84c3088236cc0bf85270dd2334c8fb417f898646a20bac4470fbe05d408e87e71c8505d607387df043e111c214840f02b605a40ba8539084e0f140bf880106cd05fe1e284290ef20c9c0bf80fc8ef339e437a8e7e884f392c2134175888e1f7c0ba821f081e056c0b4827901ce18bc8e886e9084e0f141b3855302a624d229ad0fb0bbd0d9e73c8acb06cd109e21487791c7e0a048d8440f8a6a039c0ba873d0fbe111c40a8539226a18bc10f8427078a223420787fc911b46dc7cb8dff1af1109e89a821f1d8e392c21348158126005439e8533099e32ea29ac21f088e09e429a41758fbe111c073817508823f1c76e8fd9027a0f1411c86f51ae63f1c7ec86f51dba0f1409e91351c751f7e07384390c823ed229ac25f02b224a2223c0e70c5e09e42618565088e205439e91d10a5e1c4429a87df086d2226444813923e922266e4812d1c7d14d62238815043e45240ad827901ce18bc2b291d10dd205a439e853502da22245648779098614bc35d816b111a096c01b8b7d009245c4132827322720be40fe806d062e0c7c3d44b7d843e35dc692804301b6009c71e817a959310ac14083c51592457c567c21512d31edc3f74889a0e609e412f8889111b24a44b2896d09f20f8c18b8969094a242a444c3c512c60c9c71f48158a6a11042238edd1fb2205408e81230fce3a0240ac44104723b741e2881502b605a47408acf088220540b48e8102b608e476e83c50dd2222468d91f31b1e1fbc8ab91709113110476e8429217a386a40ac565098609e404b809300a6205229ac4470aca039c317827902ea452410f91d102b605a437491930a69111e2b280e7087219042238175229205b40b490731ce60c9c4c7481d8de21bd47ed48179f8a18fc7e448018302380c2704779959e38fa213c42708721ff43bc47e991be1fa23fec4290ffa13845be88888ffb10e46c38e4d01c609fc0c280650f7747b43fe47798852316476a84e1111e2274425836906460c9c71f84cf02361de429b4427887210ac214828905020f1476a8d3b09c2010c447888d113a22f440e87c7230e0182207c439043e392c1e2840f04ca205a207c439084e0264314862b007a10d42d1853708fe1eec37a840f1b191eee6c3840f81c6061420787bb1001205e21c842b1c9a1bd440b8d8c9c9b10e42158d87102f010c07181850ff21ff446f88bd102e1f1c7304e4b9db61bd476a4e439c8604c409e8e3e9c873b540918e789c7b1ff48f6805e9c77363c6ffc4290aa637fa701d095111137fe270888901c6237c6fdc7f903092ce610f8dfb0c7e2ce26fdce8315a60d9a6d9d0ab1fb935de1e2836722622e626b9c15b02d22b3c7404d1b888210e42b284c309f613fc0a48e812262056c8414b7d91be1fe48ee4b3f9db618fc76f4b39959e39fa3efc6bb023a13f42309175026a315229acec71cd60f1456745138a263e743218fbc8a2718fc3208fa082eb05d47ce843d1f7505d631a86411f3d039e0ba80e7087e09e4289811d0a6a42ec6fd843f02663af229ac513023a05d405680e7088209e485d811d0fce14d43ef87ce8fcf133c0b48b3e8fbf130c2b184fd227e13fc22e86a316961c940b58f328a6b04747008ec30a6a0484261856309fa39a40b487de8f9f1f3c6e28db3024a37e23e7c7cf0242) (ReplayFast.packedGroup 6 0x482a471c8e310e14b2e2bd8418a593159427f52c78b8e18a2962c00706694b0e2128820a58309a495952bf80523f4295ec4810a2d4aee2c48820a567170c43687f1103e4aca1d1c3a304d5470e22091c2a5732b4c95bc16b01254ad62bd868aa5674a6c07d52b1899a132c93e52af8afe4ab60ed8194a557170c3d9486390ba218a954d0c10ff14a9e2e1883aa54b44d41dd9170a54705b489a52a18b86088c109529f8b86084a36ec1190dba0452465c04f11954a76018928ca537003410952998dda1564272529786061ab294ac2f304ed4926924872ca5234a4405a529389fe13f435186d90d154a46003805ea51f1b9492f46e3813e48e21dcc6e307721d22946c149010d4a2e0b491349127224c37c5289849e0222943c87f10bd4a162c28194a507118423e47bb8f7605f2940d06d0ba149fe26984d124f949160b484cf0126025c21b801b04de491408d527d8b26166434548af813e22ba93dd041086549e61028908a3d347a40375277892e102a93ac42507f949ce0a49064904700e4411527183ba160c0ca48cb882e232c20c4b4f89022d3a937c0d30925408e2de90229f7b12e491c854120263ef2936c6a10b4146ee8dd841ca4d712f4934c4430f65499e09084bd02be145c44a88970fd2217407d9265800e102a569c09315a60252931c46d0d1549863f18890a4bf0ed4887525d8042061c815525b84e609d417c525982be060292bc0491cdd495624d817ca4a705ac0b682f895a70eec569501b8066012480d525188d24562927c15b0125438e2a090e2a49b099404a524b82b6233a920d24102e93f460ba8043087e12047e8524982ce491e21b8119248b1b948875243898613ea920c7c30e8639a2244c48908d948fe243846ca42300949088174a47b035c0be41ad835a0082421c15f097a42f2335c32d108619aa91dc2df02dd48e60af84bd01f5463e099918f066948de2e28212a46b014402982f8a46700ec26984d11d8a100a248c167092148c6124817ea45f47ec21b522d9cee05f2915c01d038948a62e1822f042e405c03f52278e7a15d2912c77f02e9470623a91c0a44700cc037522180b20be290fc0ef1209487604f80b4a437026c08d52198b8e40c290bc50102321b761db86dca42b03bc06d8904a427167488152118f86483e3a190e6a41b14042c49048a417430c19a52098f6e1ed20e0c32906560702903c255006e0212902c24f0115480e03d9201a0fe1f4a8ffc7dd0fd547f6119807ca3f7172c8fbc5c90d1547d635482d8a3e7217444551ef8902102a8f6c2210b8a44948c0886ca3cf08cc0a09156a3bb111c34591d18b9610da8e1c5c5107546de342848ea36b429431351b1803e070a8d7c59d170946b68c587dea3570c4c16a5113846607ac892877f2225469e110807ca347088404051a18bd210da8cdc4d10d1546663bf807c8b1f229c442858ea32f1c6c2238436a3270ed436e519182b642e609390b8a31f1dfc03d51038b8e0924881518b8efe44928c3c03b0b3a2b2a8bfc7b70fc145f63a18080a0ab00d482a51678e1e1a2a8b2c7150bed457e210859d21c9455e01681890102454680b902aa29f07ac06f8062a27b0c3c89cc6ab05a944c61279056a25f1f34040512d80761674201512787721b8c3a7511f8af616d288cc205128d445e80b8212a2171f448618a5ca213118424751078b8e440e32585f8a20300c404450f58fda10ca878c6ab21a13a1e7438886a1c712cc26f50098966402286ad18100f542ee3e6807aa16f145c859c89910bd42b62cc85fd0d46100a84fc6a30e4d425642c87c0a11b1a7423e508388ca02a282ac421009e01ba828c7b70425413e39e852ea09b027c09580fa81a303340688020a0931ba42ef502d83ce0a3a813c6ed0c7e1782805c1890425402629d84dea00f1a9c2d05003809e00827fbc6ed0c7e17727f2c481148d3f862e181890f731ee44364fd18f8221642054fbf895621ac4454f959f2a084a7dec88709bd012e025806c9f2b207c4364f878436415a7c1c74f0f45227644e88a69efb20fc4294f7984de443a7bac0551e67099404c4f11831e0082778c5dd1dc310c42704ec58b2e167c3454ebd8d3615ec2d04cd3806a013c6694e87a02612e474380fa9d23050403f4e8988de137a743c00f0f6539ce23a84e49cdf00cc0fd806c9cd3009403d4e6784e20252731c4bd1179398611d91249a3708ec46f48f784e2025a472c0550131238e3a188df805601f246ec6e30772443a46cc25f125123460fb81ff05f1233e02a8092919b00ec0e148cb8092402a463c11f226122f60158d1a917310e422648a384764502432c6b121c5215e10e90868d7f12a482846b38d62400a2d4c6b10b51169e35885a6890b1acc24246ad8d5a1afa39bc6af0e6d1cd6357873488130fbc204440d87de1032165c2b30595102e1f7840a8dbb0af436e484390ae210a3fac8570fe9213e46c886485b7236416d47b9909e1ee2426c84f1099207e427881e901b213c40647f1909e1fc23f1c84f0fc520ee46f883a8f5f237c3d7480591be2012450c8c71145227647288ca91272394471488591ca228241fc8e5107d212e44e884a818722f40614881917a23da43fc8bd11011ec646887b090d7234443f485d91a221723d9c8dd0f651eb646e87ac90d3237445c486791ba224a335c8cf0cd5))) (q (ReplayFast.packedGroup 6 0x9942d18612a7eb14f49bf53f383a216a62bb85a8a7e30e1439453ef80aa16ac20c53ed887a18cc22753eb887a1132167c1c302fe0644167868aa7d3170c116832708661f943f687b701fe00349a453e784ae022a149c3c5052547a602491e9226942de0218481216e102a9f2c4b9024a03ea9f1c13d0a824f8625987fca7bf04e404053dda026411c07e8e6d04212b9e2f185eb15cd4f6e11186410b86113c8e985daa7b3107c1fd531da63a1aca206c04308194f5e2b1845894d703bc53553d5847601f29e9c3cf27554f462c98599088e13ea9e7c23b22094906012813b24814f36069848ea797107c1fe431b81960c6a9e4c4e121ab435444853c7899e121c9e2c0a708d94f0e351847ca7831574071939708a54efe071890aa77b0264191826504314eee38b85fea7470f6c0fc82b0a6cb130c2b292dea4434d9403f43a38746085a02bc05724414e869d193a0a77305a408d44518ab611429dbc0ef0d7d4ed609f81331d814ece01c8402a763010c02f53af808220da5abc44108152d265ab84a716914eb62af85451dd94e8e1e493a2a757157c0c253a98896086c96753a7a2da4e9643a844a87cf0ec40b782e307cd4e8e1e38eb6a7433b041e78f44a73f432403d539d8c86114a9cdc2c713d14e5e9708064a727015420b5391862e0f9a498c93912621264499538f80b603ba97fd2ff00bd48ae04f9392909700549154069909601a407750cd887a18ec2264f93804a4332034c84b0d461a847c9806908053e4e35186a107f53dbe0ad80989c7310e44c4c55d0895260600f81c4927f152c225484b8e3e1c6c3888f930d4a1a8c34c866f109638e449f89891302129c487484ba71e1c7c38d87111f261a9435186a10dd204fc9c8802b272e020427b87d510964e6c6d68efb1ede0dac1638f41006648ac0364f6f878a3dbc9ce82c71e8200cc9158e6ea73b243c0bc8984a7371c4438d8efb0e221a8c38d86a50e3e3e4c09f939709ee1a6406d8921122e128c48d5393864e03e29c8c21b047a05fc7a0538f8e3e1c6c38886a50d461a843379393271e00c4201538f9b5a3bec0138f93026a036c9c887c30e861f6c9c753938e3e1c4438d8e39273636b40128f93027e01ec3e890c327254e6e35186a1273300d42015397920a24ac0578930a72b0f144f6539381be4e423e2c7c50fa14e460f38064a71f3e4c03d8e39271e24fe1638f41104600dc7b7808702923bec1f48e9b066e24fa9c7c92b0166052404f8e9aa71b08f4040538b89e61a8c3915389829a0212035c06b08492cb676291ca86af0d5c1ae834b16cd0d4e1a9834115460cf4553434186a60d041a38b2c967709249954b37845e08ac7c54b2b8876150c2254a6d813e00ac53680fe86a72a945958353166d2cce9c48b4316660cf459d5389a7122cdc1a48b2ca7130d0c1aa8b2aa70f03240628020a70b186c20c53838fda21d25d5c64726552e9e0678020974b16ac20e4a6d8fda29a63e9808092db1aac16b496b92da25ac24e897094cf299c5d28a69093a29b25d2c4a1093e2eaa533cba514ce12a45d343d584fa07341ea4b8185ba1b221b0c361068e2e029c0c54326ff10ec228537d946a28c42ea8a2ea6f710d49bcc6470bed4a5e3489296a6ef1ef447452d591ae230a5d9c435175f1ae435b8624975b015c20c4a75852202b487692d48d7f29d435f8bad093e126c5d94bad975e12945dd46bf894e1afc2508baca6eb193422b537388ea4d9a9b8c5bd087a1eca9b7c641089d443639e910ca6db056c23f851ca5cf4b9c227536b847618d42ee53698282378a9b3c141268e4d9682184dea6c712cc21d883aa6c30eec13b535f8aba3a9a9aec54f08954d6e090823b00fd01be037807103aa40a29acc03125114d5e0a6824b011543de87b8080a6ab08bc731535387de4d4678c88cb806a1084465504d897241329a7c47520114d36786824b1e094d2e863844ea693170c10b53478056050403d53458086102a9a1c1d103e14d063a6874705be19bc362533f8c364cf60f085b4a677133c08b46db804243e40ed82f88db31b6436d8436a673005400e81c6a66f09a410a533589661f92999c05501294cc63668734a65f185c3a4532d8c8222e2995c5c70bf54ca636b874a8a7f12cc29f5327898610da992c02d048201f2991c64b0c4d4b7639e862a907f4b7445c4811907e2042990c3bf0e9d4c7e86b852f077e1d2298ec18b03a6084a409c5c70bed07be0cd82cb03de204c4195217a42e045298dc4c30a614c6621a85f8a62f132427e5315886a13f2989c05107b14c462b2904ea41f483c438530f8aba4bfc19a530da30243aa985c025261304ec03d5307a18605d2982c027260710e4980c55d02ea4bfe970844aa5fb132408c52fba18601da97cc12f25ef12e426f51f78bfe17e436c91f6a5eb4024259927aa5e71a142e85115a22a02e2974c74325d221c422552f18b961724977c47b25db11e434552e980861f343e8885921864ba2975c1890f5d4ba602f849f08154b9e3d9886ea5cb155c225480d901a22da971c86f08914b863e58878a31f00948c752df8e2a13ea918c59d2461067e0c4819ea5bb217443951b58b8e192c1388779236a17e296dd1d909c94b662ed91d311714b5e86e92d590ee1132969c0250bb6404403e52d191724b3e863807ca59b12e441d520b804e) (q (ReplayFast.packedGroup 6 0x556e09284de8147031c051872caab309d40b68098aaaf0f3c2a68180aaab524caa9c88727c5554625c943926e221baaa7c0a3023555360a484c90a01552e0a3825aaa9304d40c2554781b61b8c08f809f2349145e0af84bd0a2d43d625e90f50dc543f69f186f521f955162648116aa874a4c21b5361919e4d84999554184d2183a086c3b7021a05baa9fc049006643e2720c26f012e0ec415641bd824e04cc0a08e40835b06f40d651b1802e46c2a9dd5092a760462a9ec11b058254ee05391faaa7304e40a28ed4a56f014495b5537897204bc270553582d22b6aa99c4350bf554c60298ad2aa5f09bc04b552d8d721aec02a841c9d77050409f8ebaaa573b0c0a28ee6aa5310f431b84509a5312e42598d289fc710f421d8fe2aa4f10f421c8d82aa4b10e421d8d7caa47093439085fea59f4b3c2265521887a10e4768551f9dfa1524777551d82823b8aa8dc6b908395466126945ca46f062491b50e38276438aa8bc5f7086a13eaa8ac4412689544e69286e31b1154461138f24aa1f10eca86c4bd0f650a760bf9339053a0252934c4b30b8a49a2a85c0db1092001c05954fb83f253ea95cc049257103f625e815f01f9542616082bd0231541e049816515a554160b48092a337134c8cd537f8a964dfaa81c4350bf9540635282d4a9ff207c43c54fd80fa10f43eb54fb859a05faa7cc57309fd53de35d80d305f153d61c88105073153ce38b9328a9e30aac1568315040d53be3d687c0809b110c02654ed87b60ac29ffc73113b1109e3ab842687ab0c141ea5267887e499a85bc12f27fd0c1e3b4830686af10fc85b434186ae0d0299ac43925c929b60938a6ca2af10ec99a4fbd824a3ef284dc22122ad0c0e181909a90ab1d9c42a442f802210ba9efc02527bd53ae32c8800a8db1614a6b4b3b874251b21d3c3a7167553a634e86c8a13b05b41de809886ff0dfc84e54e780720ff24b6c31112d9539606590b09c9b1aec72654e38b8a085aa70c9dd135a1da44ef54df85aa05faa6ec4c9086d536e1e78290a9b31c84a6254d78dca174280ed01d0c4953562bd8d76a9a71f743fd4013a0fe004aa68c0db0165533e8bf80b2a99b108487254798f6e51e2a65c42321c95326263927ca98f10e420654c58992052c28054c384ae0222a60c547090210fc28b54bf8ac61172a5ec641047652eea1c90c7a18e5132a5cc55d284952de49f9383a7061b8aa5ac15320c952ce12d9056a96315d44d752e3a6e24b8a1e9d3af10a20f4aa57d2a710e152b62748436a95710ec29e844a927f10ec49f54a989661382a14d4290fa1529e94a816ea49305242648087002e4922371c11f0dc5529612a85fca94743ac3e587e32521528606d921d823e4872a4fc05b0849527648d84a11375526e34e86c2a93311e427391bea92f10f4319844ca92b1f1c031549387de12cc21f87b28c4f189c31583bf0b9e149c3a5549181b603bc484548f80861f3a97dd2fb0fa1523602187cd10b21f3a9d2c4df087641049d2548ba5c22972986c54f268e050423a930ca913107c22d548781b6278aa42c65708b5520e01a842107f9520620f8456a04b40940ce547f88c21232a3bc4b324d14f86328842308b547be119808086f30de48c9509ba8ee426c94b4f118a7a4dc444393e09b63016478847cf887e47ba359cdb10f9d074e0e986050d6551f6347947b86161ab2a3cc7d500f9215634686ac860f0c1c34683430da20f4c42a86f8a8ef1a4416547918f220c64854547584523742a39c6990d8551c6368832ca8df0ef43a6546d8eb21cde366873690a70ed419c482f8e320e42213c6cd074220b441787bd11d6214c474873707a6150437d4211a08e404c10a82110862109a9ffc4b927fe42d403f4b3b8daa1cda16bc64b167506d618786a9036a0b5aa35d0c700fd51a634f94688177027c05d546986261b22169c3130d3e0b4a84ec6ab2139519e32a87170bf551960169463844e432aa30c8eb101d517e861805c8f730674812805c841f0ed4839420d841a083c3dc545d8e4217eaa2dc539089d104e06a8413216151662ae94578c76114aa2ac74328a704cc03f54518d3a2c4aa27c38307d14af625992bca89b04ec03f544b80660b340fe81bea8930a3c1828290a88f0534a18544582920212a21c189205547f601691fc8e3f1c7c345543d898650f2a20c12100f5028605080bf01f54ebe01f93aea87f0154010543d8ac614caa18c037286150ee8ba9326a873155c227543787820e42a1ac03704a20222a19c0ef122503fe25c832701fe00349ee543184a20212a17c87922c650b609b9018a66f171499b540b8086502c45c542b86220b42a14d0c323c5509e2ae9416a84b03740be461380aa21dc30988bf0862182aa11c27122e150862ae8448a83f027c3ed87e9108e02cc0b9c0f902e60d92a0ed1d909c1506e24089baa83309c49995417a41e114aa0ac86b10e5504e00a808491eb005447a5411803a41bc20c540f88821032a06c31102fd230640f88c08b6715ec2d9540790e21d0ca03540ba5c20182a04c8b92417482c4395407844e01f21cec39d04d510be216800f085e03fc19394058fde500e3db821681ff0c9c09880fea8030c3c16853ff825e03ea9fec4e127f7410c03f53f98b36165434553f7a6964d1a309c87710de22fc433851b0a2a056c23f8099083a) (ReplayFast.packedGroup 6 0x53f2b5bd4c51efd5a0602480950ba60994b40843d0c665ae4b5b8dcead7318cc21e802d259d5a0670b802d2d015ace340872496a700bc09a96b2965f2cbc572819b16a5533e0179237026a0b1c04f94cead6f157491b94ff08915ad69c19380ad670b1c05940cb8196124aa71c18929c55ac625e8129064e06242e28225280a39d2b57c2c703415ab621e920eacb71d0cb2d54ed849a53b2907d20f1311474e8e9960cad57151c44b566f8452067a44bc48102be145c25e8123112a225c3f4885d2cde03eab54c22d2c755a9e4b480f8ad4b38a46e790f51b755a8e820934eac8f00ccb2356a1844a37dab4fc65504365a1c158969f2d420f6228dc7e9112a146ab50c225181d5a7e1128c10ad3b5a1c38a814f25915a6e44c881aad33099491b56978c6e38d267ecdfd0246373a67dccfb19fa0be2b4ac22704563c32b49c11d269d5a4639889ce8667061c199568f98d631b417c568d820e053ab45c5cb0e915a1e1269686ac6f093432a9636ad13089c64256878caa592ab42c7212c115a0e292848ea02f3b647928fd52a2204cc0409017246d5a067e98ed91e4a04cc40a90172ae91c7e38c96088e1b1c3438f567f823604541b78377056159661179658acab08bcb2a508b8cee422ab3ec7252cf719c42e84f0f845e3c3a2f4c5e909f559e6264814ea15f42bc09d81211a4d31fe624813b18fd59de49b892f0ec624f2b3ac13f024e3482b11c3c906d13c3e1158f0e9cdf07ec47a817f1cde0b0cb11567383f207cc17c56719f1a18dc7c7566f800e1f3a0efc6db03be0be26a5c22b1a9559b6099813f1a6d59ae1158f7eacd310a421580b0accf158c81c56658902598e2a296618e622ef2974c43925d1597e12693baacbb10d4280565b90e226225aec56316b93c3e1138f0eacb3089c78d5657844e3aa2b2ac2271e4d352e1138d4aaca71c842fe50afa15e34f268ecd51025e3472b28cb1516361d8c57e564f863e03a2b26c3b30c51592e1ef82b0ac930bdc17280e8ac8f0aec15f81beac8b04e409d8d6cac870f6415755e9857657a2b20c245029646c4396563f8b1253eab1ec22f29f958ee1939349001a03e2b1cd20f292d58de1ef82acac6b1bbc1e4836aa28b18f48a256338aba3512638c72f18e21d7c3b289caab2719b433b86b72b2558c62e88436a81f2164a07562f89aa10dab16d5751e79589e3a896271fa9565e3779596a9f70914a7d4c47988a311c17c562b8dda565ab14c2450551589e3188fd6886710ccb12d04109c5122e5fc8bf505f1015e02b848b0839588e06b80bcac4304fc7c0561f827e3dfab0ec6b70c55586e25984dcac33115432d561782b603e2b0ac2bb057a0e3ab09c43109b9565e3189596ac234304b07c5bd0c661772b06c5bd0c66176a897c327025a084489740eb85c203aa9bac56926e9582e09d86b0958f04840af95568d631bb456346af8d5e1ac430556098992052c27f560787820612656d52d1959490e2b19242ac0b049c03d54fd8c6653f291ec15b2479580e093926b225d1f160f587c523f958062218516abff151cabb5255892e495288ac00d030e445292cc12124b152a62a094a8aa6b133ca9a55fd8e3215caafdc187042557e60a080ab8dda43da02fc0ab00bd57de7cd8ed92422362aafac6351fa957ce1e78184abe3064401054db8c7e536aaf7c1e10b7157b6264811aabd7048491c55db887a576aaf4c30d05f1579e21d8ff4abcb190c7fe55e380aa1064af0d33303c24d82aefc0df025602d2aeec327266d576e2de860eabb30c9c49654afa95e4fd2aebd1d30891575611c86f50bc1574e13485c503123e52ae8c6f502621382ae7ce4d083957361d78276ab97048c06d919d858e4672ae4c3c71dbd571e37a8e02ab8b048c07e8e772365169e31a85a6ab871fa491c4fb182be3ec437155c1826a02d2adfc5bd08821ecaadec5bd088220eaaddd0ed0b4d56e61e2954981ba5522adbc3b30e9956d613292a0ab671c44a1d55b1826203faad7c4372b5b1b9419b55ab8b621072ad4c12301fb0c9c07e477b879e1bb43bd55a7878a45547ba8182ab4b06442c355a38b7610da8cfc5c3233d56861e285a68b1f079c0e241e983d2163aacfc12303093dbe01e8f6eab3b153c22952c989864b22acdc7b72015566613e8182ab2f16f42ee55958aca13ea778c2390dea04f477845a784d2087c14840ab81561eb22c7c5770b1e169aa2dd45b0a5d564e39587a2ab070e240e251f9ab0647e4036559189724dc2971c54f09724b8a94ac2ef25293c462598f108f531cf42b287a8ab1f0d54181558d864e2b3e56780f8a3f345c495b92a323f1562e15d82bf0389562621c843b1e95561e0a6825aab0b1134890828eab074a8c95b81f4ab03190ca6d557f85e60b84074557d85da05ba0fac1fd03ea0be2abdc2652ae955e62c49020aaef120428b515584724552086c0cd021946ce0af91b2aaeb170c114900aaae721c48609020aae312e409893e8aadf18cc7b4556d8c7a3daaab5c63b1ff555a62a590f2aacf0ed413b55418b8a55027bac15b1ee946ce09191b2aacb05b413a88e4aac70ef41d787a4aabf08d486e85c32abe4082ab0c23915f52c8e0b48b23023551867268020a043088c8105343a8c24d0aaafc7b71016067c13f900aaab712e4aad4e03830a380c272555d84d21842426c84d116d))))) (q (q (q (ReplayFast.packedGroup 6 0x47a402288231c2d0246022901b012210840518ecc83ff4304819960d06664a7a048c1ff008a495c0fd809101462db40248897008a07ec92b8ef31c023baa724d1fb2ca52db606b8ef3225a48c4240854308de43c4255968710fe3bdc43a952881475ab40ff40919c9207fc3198049112e024477592b9009245c413280452a0a00ac1178e45024e44bc564963f1d7d024611786330b7a0fbc02292570092150c9c08983005602444388ee32c0620548608e45023a04fcb0680a316da3afa724d63903fd2db62c494fb01d107fe02481ff112e47a480b41ff83fe2db2700d2b904921674a064b6d8092225c8f4804503f6495c76c8fcb0b8a541495c91711cfa0c44099826500562db49188fd296db08bc40a912f0faa3dfc3db82452bf6512a28ec71929890b26a2a885a83ff0114024889723d214141f78ed90902151c9338e7d005604cc164821b045e08ac7e98f7f225a16740ff846f1f8639bc93487d88593151ca2980918b8a1f543e682c90f6e21640ad87cf0122002487f42c98b8a120422087d50f9a1edc42c88670f9e102428e80090c12084a022d423008a33d45b68045059230ba5b6c0350092011433d86790cda0bd417b93590b4206549d9802108fa4a7405442c9808a3214016804522e25a241329478808b012444b82c9008a508c4658fb691a300b4a038b2a859347a4724804528460b2479e88d128463ccc9ac906520ae047410d824b1f7e2db477c8f91013e0374193917116a609947004fbf9d2a3bd404f818901ba3e341938b5322fe4d22799d4231c65380610887d891a30124a1195051fe10b2602294231e7a392402282c9284610fc1f788d1217d2db66df93591d3123462e18ef521ea3a52023c0470dc50b265b685051c920114a1182c9043608a411290571c02374c71b854b01ba12040ff8e25026e11d47df934e8593508c0228049087e0fbc164809104ca234479990bf9ff64d647194f338312170c7ca84b31fd1234694e8e328593508c0228049006a14140b3816511a201b41648e3296db01145b64e49808a508c7248f291c723aaa724c0451e6600b4024942326a23bbca82917101263924132815b024e42fa9a8c13326a238e6873874310e238e29a8c02d0092508c7e7950522e2024c740826502b642fe1138081117a1f54218959a9e67011479994231de907fe02496850ae65a1c0ff95069e672db45bbd0e70e8621c449f4b6da8463f524c1c1411d22227eb5187d2808b01240228897806a43e2307c4410e621514240851c854700b49c640cb8ada506a022d1e9019601149ac80491e4a3cec753843d0b7a18cc8329057023a086c1258f0d0aba0374227887110f2430481991632c1e05f4aa4834302b63ccc10a40cba3d2011406582a28a2f22b42ed42fba0de06548db841c85474d6415188cb1f690a8e80b8031009216f431990571196086c1258ecd1eee037416382a31f5a4adca8292a3257245c473888d120e60a64193806d06222db2151d0fd1f4a4a74738809f0dc647fc5a941f78afa174433785a08197011482b824b0436419408e93590092032c7e98ef31f1603740fb8fef2a0a45c47498265299d07de2ae844107de225c749929d1fce49a4443934e819716f40229057049611041f780310092032c76c8ebf0c660b1c0fb8eeb256e541495191711c8a23448398299064e01b4a158b6c83ef4e04438886f26c65434771929d1c89032e022905704961104018804901964adca8292a322e22344132806d01ae0a8c319957522fe07da151d57510321edc3ee8877284207de7bf8e7d0383027c5a940cb808a415c125821b08821014018804901960244164806d03ce07fc0fb82a305a2124493781c10c663f2c7bf96ab1cf907060c481c11f1203741638a4c8383070443887e9100a00bc371819d058e3992164d065006242fc06382e105be05bc94e81030042065434286710afe11f420140cb8496110420280310092099414a829900da032ca1582c90c663f2c7bf82c70902260a164d5750f6e21dc0e094211f9507069bf8f7f09020b1c5bb4045a3d24d446f19351008a06d64658e0a808b5a040da93511c2e012471880450129011e28b87f1113d01166e78c2d18520124132826d04de08946fe855d01ba598495b95052572024c468969f1b760bec0ad9697023e027c0c485c5005e11041f7844910e221dc3ed87e923861ebc45f80b301f212fc02380450c1e0b242d281c0acc3373c024826d04de03742ae8035080a508c71484812cc207fc04990bf29ee2462b30ce292d0e01b471a874d0ae6032cb305351ad4a4d44b5284412d725aeab5ec4412d715aee79296a5844e06d2b4ec4a11239405e4658f9a836b06d46f181b5202e5a048b888cb1c62382c2e2826520161edc43b881910d621743ee8dcf0aba06241f7826f087a01247ca84492d2e5a9495b950511a236ecb4e84b91c415a966e780dd0aba0fbc71496a50902455c3e784ab1c42001c237871516a653146fe41b5a02e06d421e96b9a41e3a9a0dad681202e45c4132802d2d723bcc2e2900b0f6e1f5443b80812a52047409f8ef71d7e195438b824d2d0e597c1ef81b507315ae6016843d2cb7596c03e50179c2e405c79254798b8a51e4805501780920254016942304ca405ab40d1e92d0208a41178de2a3d300d421191e8ad035a046f18f250056) (ReplayFast.packedGroup 6 0x160471486330b7a10f430586af01b6174c30082790752143415a94d714a9431e02a86330ba618049c98419282239342d180212bb600ec13290c7279a23928ccd3ed10f2458c06d8850a08701146c581731f36009c06d919924f6384c09b904308ea233c0ad81691b6e027c8d2904ca087384c09b85bd008a38542a09042a4f7466406d813324f6233c02280ef02d24ebe0a88904a4f7036c02280ef0ada246c2a385531f81466670b80db0266439c3e9916d23322142925c5810b69466629c88cf2332130c30085d301b604cc87387d322da1f443ee90c3004e056c0b4817b0782019494881e708de13ec27e814f0e320e3432d82b0a333036c09990e70fa645b442885471f95431e339868508c216841fd50bd8d021742821c443096603bc2b688fb24f64d3a80bc72d02963dfa428d24b02f9143e92590bc8753152c06d8633087a16f4aed860b0752143c39893af02fa060c428813507a13f860cd81992c1920d60c2817d060a0e7c41a4ec182b6478271fd04309c935be01294fc944f431c972420b841616cc83781c283430904a7e4173808a289c0d08d6f02e644c46a14173944e05cc8cc81a11ade38fc82b8029008611041f7821b049e092c76085c50312405c7238f111dda41940a48ee50a7a12cc9b18f9510b621c4a63860508913c4612592449c7f44c47544d6f834201146a081730342289c1f780431ade00a411490650072415c08e824b1d7e405c722928d248a3b8c700cf111dd535be8cc81a11d4d200e2c492c2834346640b98a270342200c0229057049e3692401cd6f0052010c42488030f864d5c3ed906520ae05241278e932b963e2a6b7d1311e7506860228a2702e646646b78e011c7e101482b824b084a068271fd35720ca04740a48229005e35c469582c7064e507c43894969c0335bc0228d549adf18cc1b548b1a262355a401c043088221243e187c12186216443994c725ca200c2e288b10c0a44da458d03303123e1c1094803a2623cc20d0c3ef008a419482b882102a6086c2c492452c1a22b44588807005e06240d082c71ada49a46b743d58496415a1b5c043281105ce0b9836b144e0fbc8329057023a093c1258f7f02a649147e98fc31c023f2a0b9c36b2332289c0228173144e4d5c7bf919907de010c013906520ae052410d8f25202e39f21b5d199144e11041f780451a76314c62b8ea10086009c2e2818920ca00e482b811d0436093c1258edb1efe0b1c80b8e3f248a4a3476b8ed509661bd4adf8f951fc222b44018845013a58ac0ce83d506d5405e0c4901682e7353c0b99064a80f0f6415851999046289e51391991c2d4c060b48098a333289c20280452bed43c63db929e9bcf133c0b48530944f289c0228de72332344c02184411092430c43992e5292e43c47108e311c6a1c54124859d0caa17fa8cccdcf1bcf46646f352b98c66369287fc405230d434601293009bcf289c20280451bce461c6a1802b2c79379e0128de72c7a3bca6f3ca27080a01148c34de18e2a545a513c045144e37847508d4f242237726f0c441008a3784699920f1a093786220804501de5af46e080db004e15740ba8fd12186378443992e521e2377c95c8de6944f43fc8688a26a5d31314a6450d1a1a24ba41138dcea5d34ba46e7535180ee4b84a4b52e980524ba403e52b98aca246a868c02921a1495e3029236944f289c76c521b8986565228dc15f0dc612f428d46d3826a0b1c11f86ef0da5289e87f921b1c2e038c02280ef080a495c12684252a22289a92bc0291efe08f491293dea437486c70b5231888e159427d87a708f21cec345521b805205d43e181330e86595404047ab8e2e0f7cb1b96870f5609b418e8206a1ff43fc0228d12a1ff43fc8cc80451a814666220920ea30759e4281517fa41e350a731c15f1cc543fe0228d8aa1eb0c8c0ad921a95bf0624aba8adf269143c62b0863708a543462209300a17f1104240948f0e62406e42f88990a29405e04f83270f622064a714b6d844a2db20b9c11d26ae05247bf8d25044a0b1c04f832729c6206440d87dd0fda460c0b98b529f7f133c0b481149f231f04424496192c250ac4854f33844e48da737c65908b9380637a81fe96db0c9ca71486389720494358484d87de12cc420c863291d20be3779622812300a404847338496051c04546d3ac6a21342f045a5828611de37a84e4843315f42e841ffa4d2221ca5441b589660d5a051c6a505b102460ba8241233101160518091008a406ca1184211f6d028e04880452846208c71980a30122508c71c8ef481470244a1191e91fa9024604882e505ee011407492568123011404888231b9e01144118049112e02440da81ff008a208c02488970146111404881fb24ae38c4896923122e243c418892b92cc107fe0228823012207fc0248897036907fe1f780a30c6616f42e980451046012444b843d088a024492b80d703f6508c6148c2d0aba1124438887710de21cc3f490332b7a22fc42c886b03fe45c413295db0c22169410c8e292a0a4ae40498dbb062e0c440ad809f023e564407c82b11c420c8c193865b105e37f210cc6d307de16f487a848109761f3c39984ab001211dc10c929f109e08b4199c841065907fe21e8633008a112443890c10092208c92b81fb0066086c122960f1bfa1bd47108cd121a249340ff40a38122)) (q (ReplayFast.packedGroup 6 0x319464983c5133a09e4a3c8259032e0b9c16e83e3057a0aeca84897f131a17d42f685f31346269c34b8347064e03dc32186e9087231944ce81e9180e30dc8188715184e308ca5491d925c907a6a05807f0f9a1f443a18859218621c407b863b18ca174c49f94c90fbe07a4a6354c997ae40c45f74c93a77a2f7ca8594c91925542e4ce8c0f004a4c0c63254c9933a03dc13c947904b2015401d90f8a8f3326c07b8c65281609e417382dd07c60f144b2540b933a03dca058221043e303aa05c99d01ee502c10e932d1815502e11080f6a65b00ec12987a8a5b300c4a614c7585ce0b7415e82bb071e0e5c38b83ea97b719041b5499d933a50d4a1580492856267482b8257265a2f6a624c0e525b12f6e07b8c49190e2f6c320805506d631d2996c99d01ee415c12b942b265a2f6463581eb00521904a058055189d4cb617582dd01ca03dc174827904020b9c24592d983d6327e0718908933b50ac024899d2856327c02a8c92993f03dc13c94c920ae096c4ce8bdf193e170c111864118ca00e415f82bb25b24cb42c48873038a430c0f3806501c62f7a4ced4c901ee319413c82e705ba0f8c341867505d60aec1e2947920ca25fca84872b09f2267407280af1225542615e82bb29c725fc4c683491355322660081eb1911533e5f181eb18e9532607b8c6504f20b9c16e83e3193603dc1e294c928ee320aa64c0f728ee09e417482e705ba0baca3c8201129e07ac2455479809250aaa3bc03904aa1ea2a30d209269150ae01c90f8a84708bc94f50d1857a0b04af64f3388de16249d94cfb8312339e01796ae9957092c0a94c35823e52e243ac71707211ea615f82bb0b3a071a0fdc1fb2c8d03de6328c8f008a0afc160887501ee30d402a802100761ea45e98bdb0266439c3ea87d30aba03743db916d02fa056c472826504e23ccc60047a98f524c3461547a999c61ea42ae8cd71856130c099903b273e10f467947a98cea30d402a8ce305ba1b2415f82c1004200ec2228cd71856320c677855d01c604cca0b800b264a18f43178cf30fa633dc3d4916d2c0d30d66588cab088a05cc0218cd5184e30d442482710f82430c42c88732856531c45c863d0b4618bc96e8c3699ab10e48684cab808a2f4c71c8be29943048464cc55d219131162d08402841b038c48789110692248a07bcc8f10ea03dc7338015251209c499980450d0619d416e82eb057a0394411905704960834591928d17de339c64c8cd50e56036c37a8922841b083406d84451077109448a420d857a0aec5eb8bdb17be0b1c193897c81ef111415f82bd058203dc5918ceb02e620ec65740f7857e0b0407b815b041a20ee02a803900410836022844505ba0bac15e9423041a05cc61d80e501b6244419383d51925083622282e905ce0b741758c47284632e4021804505ba0bac15e80e501b6212448887c3064e1fa4650904d26ae32aa07bc045088a0ba417382dd05d60af44679423041a311c65c83ef0872010c0498015251233ec2e180e528c2036c42489110f8603dc41d420d919e111421e81731876024c04b8015007a4a2465a8633119e508c02282dd05d60af40729461004e036c04f891f11f2244414c80f7041a242a43acc8f088a0b9c175850510ea05bc47b88cf28c2057c6228173187532ae66e8173195551864679423008a0b7417580e501b6241aa2ad2a710b5508e0228c0102e62f8a43acc8f10ea508ca25d4ab10e245bc09b934ea857111460a8c3102e6531c61a85a3264709c42e3932290eb011415e82c1099249ac08d811d0292056c2a5843b273e2f4c06d817d22da21d449f539f80564e7a864d0c91cd1508e647804517da152c282844505ba0bac06d80e50ada246a801c2bf0582400aa0dc14924d550360af84bd06ad502621c804324164b92591c4cf16454ef6024889695ab2b541a48ac0a6e3052c935535181ba243a842d0c121094bce15e82bb125a24ac19e892ea4f7095c042526b8992542291cd1f70e3617fa8d2c6c90d7d466602a9198a17b048485e5199a7265044a3050498b12412427d47bb8f760192821c0552a5a07cc0fc9042880322b444385db09be16242378400a17b404c935800f247111de09e8476a087494c049483582b64062121d4770f99060e1219596801705cc02290430306002cb1c8d0a8017060c821843d02e658e406d8027106a15749a8844b001200f4003800b10e221bc439937121821f6c81990c3096201942de8045217a047408f8db502d24ef408b50bd816602d47f0846f1bb600ec93a483582e6060c8219639004e036c6098c170c6616f402282791c12152c9bf887110e643043ed87e9218621ac3718db501de4d44032800700164d8c7038835026a37dc85e87510e32531423780b9095e431e7f08302a17b38243008e110ae61cc4b0490a7151520d6319937f26a200fc02080db10e6430c032887922c621c43ed90c10a96009ca858fe110691abe15a8436830701140c190432c72344a305c5731509060e82181832c7215748cc811f119e05a46dd43a9883a41bc2c08021217a02a20c1d043008a03bcb1c855d119e4fb443990c310ee22fc43790c70306212421b800b09624dc20c1c0550ba618040c1841d01a60ad6247868125e5060e2ae93ed10e6430c06d806510f2458c0ad8183060a21bc424800b26e221dc45f85a30822) (q (ReplayFast.packedGroup 6 0x11642929392918f154c9b948a39e32110479e84391e4a37fc3288f050c9a3cfc75383cf087e3cd44518f2f09862d2c0ad81691caa45744638d54a2bb45c430c932691473c6421f8f35256e3a9c2208f3d08723c946ff86511e0a193479f862f01fa3cec21486ed114635549458e55024a467c87d86b09147110479e84391e4a193479f8ea70ab23cec37684d70ca23c141e7862f00b6228c6f1915d08aa038c4cd9061122945764d089cd07d24fc41c3808a9bff3a9c78c915d1e5e110479e84391e4a10fc79a80fd1e7647646f1913f1e7e1bb49158d5520ae419408e8dff079e0f249a6522b887247a479251d9a2ba3cbc21c8f25087e3cd407e8f3b085247642b38f3f2c1622448c091e9261635528ecc43908ba3c928aec4391e4a10fca5f8f3481fb3a9c07e8f19087e10e4220915d1e6a3c9479e8de3236719242e38c8519061174a5f85391e5e10dc81892b11caa17dc37480fe81fb03f479a843b08863c9479e86492911143e8b681c881fb3a9c07e8de300aa541472a84290a1d03f602a8ea7236603f479251b39d4e10f479e8c151e5e155c4c7c5c72062395481d84cb099a559402a8c851906233c9998e670a4214ac19c8f05083a2e944c7861b0d160c9c4e48f0d0c86095c38e8bab1e7d03f607e95051ca9457621f843908823cd47928f3d01fa171c770d0311ca9263621e935c81ff04bca9b8891230230e403f80251aaa01141108f0481fb3b848418f0d131a1fe43fb87e920664574044928904363c1419380ff01fa4cdc7978f351e7a158c8bbc64908b9457678680150126056c915508384ae415a4c6cee11e1a26340449101002a3554049815b01b605f40bd8539078a40e4782498d9e1a03c41278f05078a0c9c84183e9131a448619b86e72b5d420e329845d0a72159c8d98f349dc3047409181211e1a4f9c6f14d73804a0202675c14728613386024809899bb0c9c1088583908a0d920eec1dd0b0616da66acee10bbd32d610e95d2995f1a749414ac18ed2563a1a9c6c30d9619c417085b486830d4c1a08ac1156e0cfc55c4ac186a20d145604ba3995e2e8c5c9876317912e8e3b08777174532be3b987710eb62e5a063c0c70192024a649c753135532262e4858681d70bcc0754c7f819a040c8414c75812a0eec0494c6b98d654746e74c6b826e04cc7104c498a3e10da466c59d119930ee38a8baa987304bc03d4c378ab257ca603c469019e02a24e8c69d0d8925264ac894f050225224cec221289902c63f8881f016120fe41f94c691c708bc6b748b980aa1062455d0cd0c7621c4967903310eb001481548658442323a419c2bf058250fa3e2c20300d91ea617482dd0f5211c412482088c470af415d824d10e911c615f82bb0b3a0712213d25719e507a616e82e905ce0bac2454179a2ee0a3a0bbc0df0f8903de17482dd05d603dc13c81e902ee31ac9de8bfb02f243e401d8c87040231220bcc1e902ee4ef45fd8c6b180e015466a8cb482ef4ef407b8c070476238c07b8471180e190486684531172113421d8177226e313a0bbc42b04760b9c34482eb00aa4ccc46790f904ca008c03e93cf0faa437487685db28920a441478693133a109c20e86230c3210dc2958c5f02de35cc0bc8177020e2412311c2bd0576264c4c389d1067a0b2c43288ab1065109e15e82bb0c36188c4c9898713b20cf4213499d80763222238c471133a03dc13c93bd26660b740cb82e90402301c8fe874310e208ec32081e91172533c4d1c25d128d11c607b8c0723fa1f543db957a884f109c16541e983d21d0c43889a308e222e49998cb092ff09a467541e9980e07a4a058c6501ee09e403f91fd12fe0474090937118ea094c61c4c2384d2337260ac4c32075268e07b864319ee18bc23881e913464dc460a85c705ce0bac04b86290e7a05ba60ac0f70c7633ca4d1c0f70c7633cc31784710b8e268c21d86290e7a338a4d1c97f0e8621c463292e519ad25fe60381e92816305407b447183d2502c632899d01ee09944bf84710dd21c844d185612b02209c876916f10ee30dc61194390852457261bc0f718ca502c13289a32b02209c3a181e908e21c8460ac27900fe47f408e8c7f04a631d24d1c1e908e21c8438b86e912fe502c632899d186e33842ab813b289a1f4c3a1904110e21384214943888e30ba407b827905ce09dc238864719ee03dc4bf82652816268c632447188e2301e4ce8c2a88e307a4a058c6501ee0af415d847100fe47f408e8121072e094c63f926b187111c64bf81e901ee502c3ea8743101621c445c8cb100aa11c487c49a38ac25604890845292ff25fc66b81e905d203dc13c82e704ee171c317864319ee1c5ca058c65133a51742fb82530b1230ac641843723fa062499384c90fa6403c6718c4322da0a242a5925892ff502c632899d134625fc4388743289a30aa4d1cc6501ee190c31781e92816267421c8cf70e2e30ac658944d00aa1f5487c880b08e3008c238497fa5ca3192238c2e904f20b9c13b85c705ba0bac99688970bee320c245858903d6067a1a3c471109d07a607b827905ce0b741f18c65133a324c1e281e913460b9c16e83e305d20af415d897f131a4d84467834720765a3497949a381ee31941e2940b133a0af460a813900fe1d0c438898d127e0c9c6578b23187507a607b899d04f251e412c953f01ee) (ReplayFast.packedGroup 6 0x108c79284211e3203fc79e804902e63a9ca828f051caa0884866812128d525e62288de301fa101cb5c8f2492ef013c20c94d500e1101e2288de301fe3cf49eb845908b63cbc75385670c5e3cfc2038f05290a3cec117944d202258aa203c269044226741e7840691f3005402c911f07fd114682b84510ef639544bb814d1e5e12e408e80ff1e7a03f4641821b0496095c7828f3b04d223e46aa913502b64d4c95948f988a225dc0a68f2f04ae3cec07f8f3d04963c14134821b0ef6395425c8ea7023a03f402d80db12f223e404a4979807a015478c83ef2b7e3e4247cd2b7012631d40ad827725660b8407288f892ef11443bd8e55256e03fc0439169011600546aa824b012a31d47538277023e036c17080e512091dee0a387e688a300e422880ff0112021c0a98f110e4f54140b48b2300a6559c04b45238b7a18d4ab044519e1a1c9c7538451253a052490a8d5488a33c3472a845120ae05b40ad8e55013e3c3439384c301fe3cf410d8523012a09942e2958c8a47014c02a808f086e16e478c8e551e1a3cf41939073132225dc30482690c0a266478289930dbe1d2432c817288a31c9c7538c510112086c04b9135012609946aa803d064e08447c840ff8ef63c1407f84511e5e148c6f193571e1a1c9e09a8ea68a4703fc0998ea688a303fc3bd8f0526d20474045824b02863c3207fc77b1e0a03fc6f184511e4a44fc3288f3f08ba52fc7978ea722623cec1ea86ed1e1a1ca41e489d7135641644ed875b13be1d14291939113861284491445181fe378c3bd8f05190a320c2288f3b0b8e093c32591072656305436c84370d4225e41ea872688a303fc6f1877b1e0a174c228862f0c7a3cfc39e89951e5e26e482b824b20ee4ecc36c90709373415c2a7824b1e1a1bd4753847501ba26e47018923078251443d149958e7a1dec78284c30aca26543d387a109f60f84a7449958aca130c8278c85190656cc388868508c216849d9445181fe378c3bd8f0508a23cfc3278937132a3cbc9ab932702923c3472a95ad22d526562e180fd07aa3c3437a822d25ae1772228c0ff1bc61dec78280fd132a3cbc9ab93271e1a16ec377822d0bba437443b8450932b03f43768555089e21c48b790c109c210c425c85dd1caa086c045822d028e3c323bbc3df0f4d03fe07f8f3b045e01fc3e88743218621c44ca8f1917561ddc7924ee182d214ca5d5c77b1e0a4f846aa8025135f05d475349958ef63c143bb8f250ca252223bbc0fd26be112a07fc77b1e0a171c32580ff135e17da07fc77b1e0a192c3748777049a3c345d5871b0e1e1a647978f3f1dc2395483d832701fe264c3b889949dc31dec9228f049757171c77087770ef63c141268f0d1756192c2e38327182a1b64393873d00fe18a43e6826504211dde3748bab0ef63c1432585c7190a320c883892912de1a8421b9031182a1b644bc8e551e5e1c9c79f80ff070e1ddc4b24bab8ef63c1432585c704364cac3748bab1e7e5a543908f2f2062395407f85390aaa40e47924bab8e2e5a524d7c437190a320c958499b886a4ac42fc49798996133421a873d0c8e2eac2fc86250e1e4ad2440c22100fd1dee7538979227e3cfc1e7877b0846220479782791336378c45191b31e75266e6aa80e320ae4194a27943292f32204797877b01fa3c942ab92e510e221bc43c916f0fd221648b1897908423c640249505012639540ad812527ca001c20591352516056c72a925525ed25e607e8f2525ca21e48b188710e86155c6aa84252616038c6f19065023a2142440c77b1102099404a9333009210944408265012a01246aa8097227e158c79f83cf0abe038c4d091cf123522069938881227e158ca5f8f3f0c32157c4bc48818986305479d8223190a320c7928641133621c443b90c121da467ca6d86e91e7e15948e4477b91023cbc60a88811e5e1dec7928c8519063cec320899b10e21d0c4d78de32143539c513d15b264d26be11d945293373c9407e942091031dec79280fd1102378c4cd94bd1e75266e4cd88811bc61dec79280fd135e3cfc321943910e21d0c4ce49af8b8e1cf432387170c5218942fb81e1214a4e4c467852b086d266e4408de30ef63c9413c80fd2142289a4c7c5570c8250e4438916f21823bc2440c77b1e4a155c26b827923e2220478683c523b226bc4cd873d0b8e191c312862903c21e5c2fb898f214947662ba83e91341220644091d91e7d47c6792855701fa3cec95d93daa3b3095c38b8baa91031d44a58477ba27e405422c845b1e7e3cec29c85630c5e3cbc376919f116604dc8b69041110230dc27284a70ef5228e11d944d0faa1f4c86e90411fee10c4b0540fd81fa3cd42218f3d08763c9445180552666107c41ad38508b503f6451805501fa3cec8ec8f25087a3cf475392831e5e4cb46aa88351bc604dc7338f0501c6155c320913710e221cc43c916f2182430c8b18065085610a426f81c908de0a0c8f893b2a65b48ac21093ee906b04ec79285571e764c2c3e9874322da21c441a8f0525e71904229483584e220d44725283a3b23c9421e8f3d114601549418e671e094a0e45191d91e4a10f479e84c3264e173475380fd1e7632146418641044648ac6aa913710e21d0c8609125233e40846f186e90b124ecc92cd1c924af11eca4c522ba99a401ca4151d99146457620f8dff919e)))) (q (q (ReplayFast.packedGroup 6 0x3d0c1118f8a928b3e2c10f8df29287132427d49418a8643ca284c9430a12251428389408a173e3c7c485491efd1426284850b138944be115912eab1f0ec40b7558d80b256aaac1c18f038533f60b98d38992f22247bf4943939e26ec288894298bb317467e8dba98bb317473281391c89317609681211d7d313635a86b70f41019e03380ec984b0564af6814e96371d4c58d4c118c663fa2604cc4d1812309409e8c10989b313464b813918b9313609d8145189956061d6910eaaf7014c0495577804a432aab7c02708ea577aab6c037010d55ae024806caaa7404c3fb8d54aa8f107c9e584f508b120d641a95e2a7cb187413b50d7886a14dc86b8621077a159c3a4528f8b9e10da4dccb23251e025a448c9b91121499626f93e524aa4992a94c02d21955476376853e8bd34bc42f493b2aa231c542b9483580aa20d4999550d8b8e1de41389323214a025c314900d0bed542e3618e3b0d3217da8e6d30b02764732a6dd033254e09a400892a08aff15fc01052dba4de3934246846702354a5e36f874688af192422b48d59d8a2cb434586ab038d23162ab92db25c9224e46788c501251a46348929711262352a6ac02900b9533e07e94c99eba07ac6ca54bd8fd240ccb1d54b1864e56a40c48969269152a62a38895897a057c21f957713be225400395c2a0eb19bc83a45358a6a1382a51c57f032952665bc833d172951e6292926ea8d71a1433f84d499ab45bc8608cd4a8bf589445954559f160c9c7234a958b86213621f884c94ef1e742b74585832a1a1433f85852c5d1ab654a8a7709322a02333c6670d5923c63018734918b035424947358e6a191446288f0a887016c076543f9f1e0c9c74b5439833603f2a19c0b1116d2036b37880d204148be958922ea84b4ac42f58436a843179421b541f8c5218940f085b6a81712cc8f89552a7fb108c80a53f1804a3f428f9d48f23e64d3a95ac09f0972009c95a53ef8296487a9f0d30b0fa21f7486180db026611d494853cf8a8e50329d5c47514e1474e8e993eca74704dc206504f8086413a96ac56308ad421e06e921c96df09d404c48c38fa21c0686187dd25211bf645488c28ccf4b5432243638dfa199c380435d85760c3c17c434d8ec62f2a1a5c34b068a0d7c1ae8ac486970d2c55b836316dd0d2e1a6834b157d2d9e1af834d16cd375e06d95c097a31e2c3a64bcd8ebe1d8c58e4351a10e375a19fc33f06b20d445b74b9d97462e745e68bd1173d4e467c58f0f045237629c2c59323b94dc607187baa05f00a48174073806a10840278072a6d735c4915c1eb01f93d160af922a9cab08ac7a24b9d8e5e2e7259cc75f1ca91ea601d87a883e707cc59c53698c7a589a9afc6412be94d76320956aa6a71904ab7534d8c8255b299fc0272a8d4cb612293a2860f0e6c18351c387de470a989c21d288546d62ca91b488e300ec238462387be188a465d3bd1195494632a965e90ab0054946430b86162152067c0cf24a1315607b8c54999703dc6654a758ba629d2309c4430c254bfe09a941ea523009c94842cfab160b3a949c43525254bde36f8436a01f07ac01291fd201e1f44004945ea5af154c91052bb81ba12ba95ac47523d64984aef51eb8a9e47aa941c6a708f948b63e08076a4571b8c2a5811f01b648b290ac5671f1147c61f795bea3b31d0c438959ca39f11bc8754f45845e08847a2444f889e11bc8ed51b78c7610f411092cea29f00a48a751b5832216ac64451b3804a4b3a8b5ce6700aa46d285ac0ef2167037c48550739cce1de4989504f88724bfa206c0270a9e037c2064f918d0a168279fc625203a2c6279ec3cf1f1d3cee2de936a97731a14338847c976f0f3c07193aa976b089c6b94b8b882a2eb48844b89976a2e245c5876d17712e263aa876317112ed65da8b870eb22eda79ac14127f93cbe25994549e4b08bc4c142a3828a0a8a78cd58303853c4630e8f0d877a1d22782c19b0eae3ce2753cc7504ed2e86a708b9d97422f345e88b9c97431d6c3b1875517412f463b9875f17a12e763ad875317392f463b48bd09cab1d4c3ae8b949bc70bac344848e9aab151ca1240ff804e3f4207ecde31e3203f479280ff1e6a47a44308d549bc703f4792841f01fa3c9407f8c84913f4d1c0a0889e90c3010ca4788610f9601da642d39300aa106422d88cf012a034c8db933e9907187c0f0924a9373460498440fd81fe3cd44dc8f2f295603f46f1906510e245bc4dc8f2f01fe5a4c79a4c51a99a108402792cb245526e64dc8ea6975700ac85c90b52c0926e607f8f35137252dc72a49df8f9e42cca6049c38266426487349b981fa49cc6f140fd81fa5ae24d7c149240926669d9808b0bea140202fc02700bd265693e8820932354cc27f49798afa16823d5c15926751dfe004884888a3095c9c4440d88ea528a07fc40d08a2378c4bc8d55004a03fc03e4407a5e210da07fc9791aaa03fc7928407083e3c642288de3004a1f4486189ae881b25e46aa80ff1e4a101c20f8f19008611446f18025045e088479d8f052cce3a9c79783350efe4c2a07fc4511bc625e46aa802501fe21c43a18e69023a1f9cb028e5481ff03fc79e84511bc625e46aa80252c7a3cec07e90cd08961134a948f050a7218bc79f87ab1e1a4914b4a8e5500fa44bc3e682650c0a2164999840d1e3125e62288de312f2) (q (ReplayFast.packedGroup 6 0xb2a362c3190d892b2e1d98b1894cf3054b458c4885971a541aa82ca8d3f1a7c8d549d3820a0cc206ac0d5174d075e0eb81b093474a5c85385fa9323481c2ce912d25e213e4a52497fa0ae561c832495f84ae0534390899090cb05349f3485d8a8a42fa344c5c5088221b2153cc8f008a323c15382e905ce0b74175848b01fa00ec07288331962484463242a7abe60a9c647442789724dca153c19701ca04bc343867505d20b9c16e868905d60aeca44845d22b232c42db848b040e1b2442e80ed18ca024407182a719de243c48f89092a1a0664213485d808604bc40c87b710ba1f543e78ce3297e335c9858c6485830af416084cf277119f60128c390fa21f7428bc09f2add11c62128a66857f12cc4ef42a793a65a744de40e581ee039461541e98e62146a072c6750d1200e407291311046021c0f481fb09ea11f20fdc12f08b907a634386751889039601c8c55008a415c5f488232512086c1258c7919963dfc0c4802901ca30fc193934910321f74ae540e59efe332c5f48c550d0619d416e82eb0576506c65e872b01ca1bd406d82c7149d060e3e18076825f060c647812f043a03f40f48183025e086c17482dd04120afa0f4c183025e086c43291011855060e09795f30cae145c0c181e9045230c20f4c12f2be6195c0c1824119dd060e28b95f305ba19d432c86c505ce1a0c32887490cae04bc10d82e905d60af415d818319fe321c61881fb057e2fec153822b1f160e441c7968f0e4613dc072867c830757cc32c86570d0619d40c187230306145c097821b08e20afc15395f303d204bc10d82bd05760e3c27895f30cae194434186872c6119f606d8c711249060e28b812f04360af415d867d057e0a9c1c8822f03050afe15f82bb007606fa33ec51708e204ba28bcf87025d11c61178c0a830708b4607412f825e060c4af95f283d31a0c33a86570cb21c920c1c5d308e204bc4d186870d0607a414c93330a2e196433e8cf7196230ac1f7897f048a174464d8437030612c4adf88ac92ff174c0f4867d01fa30ac0978299266632c416e82e905d60b9c022848b0122319233ec12f13461a1c34186750d12208c83285a10ba24ecc21b84ef08f9145e66285d3025e07a414c9333008a11c433e82e905ce0b7417585168cfb1a1c33a82470072168456541e9825e415c022847105d20b9c16e82eb03d2145e2458d6f185507a66629057134619f423885bd0ba618bc343868303d2162457985d1086e12c465883ef2b7e145a0f4c2dd0cea04bc32c86c5008a0ba415d829d040e25fc0f48cf692ff2d645749439166107a6097804505d20b7415d829d040e0b9c34189a30cb21d240f48b5b166a50e457541e9825e011417482dd05760a7410384710b7a18bc39887530eba07a415e82bb01fa30ac6718029165e43dc59185632121257e32b8cee88e3268c679412f934604bc679428d84ee025a097c9a305d20b9c57b8c8f2be604bc16e82e9041211c4aef865319ee0b9c34189a32be604bc3298749191e0a3407e4243960226943ac87690ede2f22097ccef05ce268c174827722e2310c647862f26c2025404b801502b657d41218c2b025e2fb46118e610faa437487690210b12257a097c4b9025e0b9c4d182e904ee45c4647897f258230024bfcc8f134639843ea90b70f6e00348158cf28487268c6478c4305ce0ba413b91712bea025400a862f18560ba49b085c3057a25fc6008bd717da2f645f18b23133a0fbc1218bee92ff0ba49b085c305ce09dc16e82eb057a39843ea87cd21ba43b4810858912be308c1348c47164632e4a49897e92bf0afc15d895f051e163c12e55f585ce268c1748277012e1a0c34385d1086e132417584c302dd310e4d186870d06174421b8cef05ce268c1748277012e025400a8087020e12c462152c1a5822f8a621c2e713460ba413b8095002a021c04b811d02b64d846478cf31962310c960c3ef08824b02576caed16052bde13b917095e7107c45c4af1a24a404481148a78aee221645388850b212bbe8f887cc95db0af415d8af306922be2570c2bd05762bdc15e82bb06860d54578428d934618bc17482e704d24c4c13b8ae115de411c2f9882515da1d6414649a3abea268c32895f29347268caf955fb8ed23e3aa84c41f1041268e32689a3191e1a0c33a95fb286a5422afdc6870cea1a242d095fb20ca4ecc0a6847cabf719d434195098e4a09e416e82e707ca33dca848c9aabef1f5486e90209347268caf98651191d268e4d195f58c9257ce07b8cc4abdb209c819900aa5a700ecac549a385ba09e417493bd04124b4c01d89a2a5a74ef467795ed0b864b4aaf6c2dd05d209e410482bf057607144d1d5df13454b4e9de862f0b122fd49698c2aabbf48ac0f455db8be2415a41ac41f1069265e01592d09317262c19e8996aa130f1ca84522f8b3248baae9c9cb139a1d4c4e749798bc625e2ae1c22f1c8f049c0998e46ab8308a471855bdacba5172781c15b19c137b66f68221044e3c0aad9cf29044e386aad7c63f0c7a3d4a33dc67b08f90d461118350ab573d6410e8f268f3f1e7c332559180565642acdc22f2cad51d61d883af19c13706a3a8dc0ab2f132426280a8ab2b08841a85091a12256546dd813b1c895656aca9090aa630bd4a985595824a04bc6e74ded9bda08746ef559182824d1c90080bca1e7) (ReplayFast.packedGroup 6 0x3bd475a8dff20be3bca6ffc3ef20ca415c6ff8ee51d52096c65a8147246137fe2e283ef20ca047482b821b0072530c6ff93130f6e3b8c75f9157016245847754dff9bfe3a8ab5dccfd1a813a7698994771d39583e25c84b31c8a4a2c7654dff8b8a0fbc31d90cd1bfe21c481991c3262612e47529161a516391253ac2690b7a18ec8668a7510e2430481991612c1d5ae666883ff07fa165c5b056b391161f7405e40b18b8a12e419380b10d11587635c961ca713092c9c44cfb844a33eab57c4252141489e9138536ad571094a7356a5a4a648d2b51c24704e20aaab4fc4c508f24f12988c4c3262122164308eec8aef15dc442931c9973088c65c569d8b3a17fa1d1c1890452170c1d19574ad2f3bd431d8eb4a20f441c5b18271264640ec8d586d9214a49f417982e105da134475947fd828a1ff2aebc6f50bba3a2caeb569382b605a48268e44ad1f10944a8568d8c7605e2918c4b91c8933f602d883b888a03bc06f883a8f43011467e8d4482f309a40f5821d02f10ae60e1817f03221aac34542b7856e0ae43d641d983b2429239dc53901ee195438a85930b32313422384fb08f249f439d92f10bf6086ca8c84ff023a16742ae858900fe1f5440585431f1233ec752473b989a48c41f0873b0d921e827b8c6a71ee14d9e9fb842926cd2ef61e4812315992eee5dd875f17795a2e3ac875f13b502f605e8003016d0bfe3f486e283df0bfc0f7568984be28b2b41c47909f95a0658c92f70e9559e6240843f0a292cfe1f784b3167d3ace0b7923491db3acc09088ec9d673acc722566f88424e4a47cc41f082e23e420a54afa4563d8237cc3550df1431601290c51ae51d061718740a6ef12cc21d94ae8df31a5416593770df1390e7218f7eacc3051c93d565f85e20faab2bc37f0f4954061729500a1470e348514c61a2363182b2ac2e505e20f8ab26d35d2c8f4d4c7b3563f9b4a35c437a8d94ac7b18cc6fa563b8baa3d9ab1cc6b50d6e1e8aaffd43502a5577617182f304110f468ac80d30a650c16182839b06860f426ebc0271bad4c7e21a931e80af0bac02b53e5877a4f92a3bc21f2bb9519e12694668d130fbc3444991a8ee2642acac0451ae1019e18b806696cf0d645b352b582564ad2922c43f2bfd2f46399924487670ecc5e841f380a607ca5a2c423168940f63c595948a57119c2954a75888a29d25d9cbb320792b7e1148adeaaa318ccaa854f9898a53e2ad8d0132b6157e601595f880af0b8c02b51c1826e4702a68c02729a1068601681a0ab271ad4ac955cb8052572a7d8c11f1f6154f621a953caa7710d4a9d472388aa15d236bc37711b91a6634c86d70e450e061c09044ac6f0ebcb2655bbab7621da165c2fd059546b611091aca44b0094117922500f958d63f490332d510a6e18a829aac5f19043eb56278d560b62ae0c1e701ae01b2947c63b1ffd06e6266928e835306a40dc8020a50f4a1c2554ad59b6e04ac7094ac595aa0cf41aa8ac49e1f3c3cae080fcac4719ccb59560d897204ac8f5560b8ca6463275dcd991cce35826e2cebb026a3712b04c1e1214a1892b03c4cd27f1581627484f70db9580e8d583fea82b10e4255941508953fde860916f0aaa1bb4b098ff69d773aec6e281431b95420684084a509522d326e1c2231b8557d665c8eb69bf308bc76d4dc59b8a04cc09b8df89b8b3aec6e24ee1899e3b821d8c3b1075e025a14dc3af05360faa1e8c76d05120f42af6c0d32d0542fe2e190beab7f186499946fd89f241c2322c37713a50a8618a82a107c51816186837d07c5074e30281d30dfa1912adec4c309fd1f5e3eb807ea65f4bdc9975235a46a0262acac51f1595274618c89d083c318940f08628ab0f16742fc4de583ba008242bc3512b2a215c6f250f3845a43ca551c34915452d1601a83fc96832d045a2556f8b8e2ebcaa1c4472075163e0c3858e9c93094c724550d898e1b64280541b97822f0c3b48b90a59727344e587691341400ea41847908f653340278421006a131c981900325961a2a9f3c64104764b3a9e6ce3b2936100a9dcc543045e432a595d1a70e8621c459541e38b72392c0f18094a74b540c27f5385888e550a981c6bb0d721052974d2e92a054b9e39087190cb9049e09981271c894b0693e85f6a01f08cc80751c797922f2c3b48b9696c7192c9954b61888e471a5afc02b236d2d0e1c88b331e852d065af8b430ea62d025afc75f0eb22d7a5a2cb63168a1da45b051db8e4256f28d5d2b1207546561868315038942feaf6828ea03f0bb416f82088a5714ac9e64dff8a7a12cc9734dc1802a0a6404a4cff80524c0a08ac4cf022933de29e84b327492bae20f8aea99e759cc1574977806a25da677d2f122c9338ea7f90cc99af566c6e04cbda0da4eca65cc21b0442415c6e84cab890e1072647c4cb086d321e20f91ae990b19344004c6598ea05ba623c4792709106636c938a80b301642d88418988b476c2244c438d46308e231847c82f305e49894c0f90e240cc9894bfba70e03a25f6c13f273d2bee2e1822d15f52f661ef87a2974f13d427784f923912d6e2e3864b2a312d6682b8cab20c92cd60b783bf0c5618a4598c5810b6d2cbe32b903904e24ccca864875844221d48d34b018c5e114a57bc4d703792bce32391948557025402882ab1c8259ca575cdff19090ace159839f203e))) (q (ReplayFast.packedGroup 6 0x529a1ead47505410ade2b0854b1ff103862b0854b1e710366320963c80c31a441ea843910ea4acc968855701fa30b461480611a26011425a8df080c330b42ab83ef088a010c99a902f005221c443788731be2413c8198859218605cc07080d9298e01840e882b6a5c7026c8e052d18d220f5471052b38d220f547185265808a45a4aa59100896b263c25a5259806201248b8913504ca056c14795c102f9485e438887922de1f6c8b184e5017a0d540c243d5a42e0f5421c887522d2047489a815b25ca21e48b194b8a42f0f547f380451eba190407e8439242d339e0068ce6a48b15749ed5217a2e20994aba94ff08990f5690b887501fa48c46d2855708720fbc2e183d5131e55c4aaa8d651a562f446ce43d597ee2fcc6b884b507aa359225ac43907de19049b784b510e148c667f8874856f0adc1d1521781fa21d467f8d94a3f3051c83250eb8aae11d406e90eb0fc602f244ec4cf0cd741b45dc96308b1b09c4b0e458b81de037448f44b5a066430411a81890b8640848cf9575254e4d24966858b0b1a1bac13384b50cd512ee29994f70a5d1026240840908720fbc95384bb20664304320823508720fbc9ed919f0b864a9c98e858b0b1a1b3c44e51eb878a567a8b5c269254131be0b98daa8d231a44022887518de1a448988d13266a21bc42c94c70b4640dc9918e32a06f11140b94c6f8d2244c47104c238db240da5ddc24f22d52c1e021920a8d2321d43488b07184631bc07e8df1185e21d421c92e510de219c42c887721da21c48b785570b8e03dc222903b09623a24714856d248a120428a8dbb08121cbc26984d10b4618b493e848d0c4a09949cc862f0c8e526c10e8291177638d2744d03b096246ac90c939921223a22637c0fd19fe344a611cc2325b221d421c92e510de47ac8fc910118de086cad88e5ca3f321d48f5843925ca21e48b185572b7147ae21c92e510f2458c437885910e21fa48b7855722d244d481d8c6f023a056c25892651cc9308e22284251042539c81d859918452c1e3488e21217e21d407b844519b20814a6784250072580c2ae856d160d34d669a8844918b21e48b195488d2321d48fc843907de21d490b80fd25ca21bc3488f69118a397494592691ec1231643884b923851a4621c92e510f2458c439886b10e21f6c8b785570ba604dc23a80dd23d602f446284af186e12dc1638690a42f21d421c92e510e240cc07e8cff1b4e4c4c6b251f981fa3fa47ae8c0f981e51628cec02f210d458689b9157878a56ea79ec3c51e7901be018804900de45c281bcbaf206e10da817d33525c240ba85fc03122d231bca61815290eb21d476650b7848a592a43ac875008a5aea781c249225a167423c92f10bfa1c2415c4d3f8252391269bc54321952e7604f815b216d265e36c84d490eb3ad443a8b9d1a6e088469f89970c5e03e481d85c7225a167427685f69a7f34dc11089970c5e03e4771903b0b8e44b4258958708de153c1299221028a3afa69bc22101ee34dc01592d10c5e03e4321903b0b8e31a477b84c5098e34f693e91649a6f088421c8ee301fa153ca944875973a3ad4b4b8874915708844554d33a1824a9c810919f096216243749259080533f611a90be99c70ffc4b385f1136131b61df8c618a5a5a025cec0d71b9d21d611089968f431d0c819887483630524053921681f3190477940d799fa111406b80450f4234e473383ef002a00f49448d4301f234f49ab928d1046022469b8e451a66086c193809f031200bca3040f999fa035c02284450f42399c00a92891a8623dc69c80f907aa34da07cc5c308720fbcab886f51c8a05a469f84b30a7a524c44384e101cf047404340d781ee035c01c905720ca086c08e96bb226a45c402492a502b609940d8929d0f8a0534722897f01f2170c0738f430fdf0c9c67140e79c8a09940ad811d0436111407387ef1e064acc75c8011001e0c9cb5393488fdf391407b84b1097a46143f78403174e13d463047ef8c8216240d5902101a2008486e816f180e21dca2d40f999a239140a6811d18da51545d3809f276603e42cb87ef088e1edc21b85bb042906c6b5d913502b641940d881471c8a2e747714f0387de10e49594b9da09a404c443960c8363035cb5d92a5009245c489a905720ca00e422294b5251631bc083810304b610dc8c280210362173c30c81ab00da100c89594510ada1bf43d18b9d1ded3b2e2378cf69d5f40ec26284c724fa4b0a74ec16915bd338e04f8ace8f8b4a749528049006244d43bc905f182a05bc17180c70f8931be89a903b020e45a219bc6e7066d035e832811d0072035ca9096bb009231bc7578ed11d3a3b24946814d1c8a338c75c4e9d8c82415cb0794db10e23a74722928b27ea3b2a74ec21b1c023ae41288e9f2626206c820960c9c0310bcab84c6f8092419408e80390ba603dc1f78e01251a25fc0a68e4518de3ad475f8ce3a8ee0c9c04f881b0fda338a637c04918de3b0c9f484bd23f23bba700ceb507de419408e8ef51d3a4a2c0a38ee31c023afa74ec64107de39149718ee29bff09947814ce3ac2e024a06bc03920ca37fc946814d1c8a338c0248eb51dea18ec779826920ca047482b821b0072417c74e8819208e1f74412828f03ce01b407e8ebf01ae00bc8ce4d35a08e085a671ccfd1a6a351469b8ce328ed37fe76696bb2a42) (q (ReplayFast.packedGroup 6 0x311671c887495e7171c5794bdd847658ba3a2c4252d7102360a484c92d0a13fc2f6808d0db90dae699927306d51136053811a88131d14314436b9cb6208c1b5844d1cb90dae260930506d6208c72d436b9a6601e4202836b288e10221b5c44d1e86130471794b7023e2f741b5822d064e35a4a4b8871188a21ba6b4cbfb1ec90dae6b4863306d52f762268f43098238bca5b811f013e03dc6998445080a2f742e1822d064e45c489a826502b62b3a5eecbdd2d5e358a73ac4c32236289a717c079080a0184411840500f20184226905f1ecd300e3d6922c8983101443a444d9a6610e473a8641089a21e48b18c03080a21d403c8061288e13047324c039cea190420288750872113443c916310e21fa42e982791a661b8c60194471c5e3e2408f844501ba157461a818502b630a42b291490cbe2722717c40510ea19047174e759cea396c82f8e929fef05348b44e75880a21d46998e5b20be511c7c5843901ba15749d391ea9cb7101403c84089c5f03742ae9137231247aa6ffc643227534ce03c80b7880a02da149c21d005e0a4c163832725fe209a622d4bd1bfe08423dac7b50862500a607c80320412f6e2dd95609583050c20648b58aae21d2354c6a9276522a601792ea8fd700c4a618cba8d9f04a404f8189064e1ec43f58e7489b70c9c9ee445fa182409c8eb8ff682e31bd4b0995608197133421b40b1826202c205bc06110ea032c05b845f09b601140b844d98c9e4b720b8cdf1032e10e41f792e510e243040b884d91c6105c621c92e510e621ac437886710e245bc617855701ee171c8968e89086e11bc71484b1090233dca608171095515de32089c889b31904953919f09b238ba26dc45f00c2032c05b88752812344a22fc0610196388405bc82310ea02dc622843907de4b94438845f0b864a9c966936309b63d849458e5c89b721c486085570c82088c8cf84db0aed117e21c92e510e6430c300845f116a359222fc3ef087221c42e192cd032e263c22f8ff91ae1117e320845e8aef21e48b1887721da496222fc8710b864304810919f04461bcc437885910e240cc2bb94c6816f311443a86010872208c7ae864104461134438887710f243048769163204216249d9846f016e45a42ae811d24b102de0cb84390d9e1904226887110e621e486087db10d6458c8cf845f0aba037404f811f095e02dc41fcac10309117e3678bdb19d6117a367d3051ac1117e2e1843907de1904111844d10e221e486092a722c6467c81086cf08be35b4260c55d2b71117e21c844d10de21644389033107e303c9a2931d0a0a117c45484c097b7349c5ed8e5a988b21d4699855708723114a048da522d250d408e8f8b25ca037423a9216988b171c81d8255240e44b4ac384b1023a11bc3178c4486d70dac6b24f399e6611da535c46f2765032e03083ef10ea29ac79c902f0aae032c71993ed10de49a471440cb90ea40bc2ab806114d63ce47198e29096611140b980cb209e37ca065d12d28fe032a827d04f28ad40be0308a6b1c423ce643a8f39205e065c23a8e2ea05f21d479c8557104640bc82f8f671fde515c259904fa38621c2817d05f1ff53ce669988231fd23d7431988751fbe4dfc43b943521da56847c0450d84d24a9c286881c9a67417c7f34c0faad2010c6074a758fb640cc8b58005222929ae0308a6b08720fbc43a8e2114ea38cc68992e50b8a21c4966928b1b7529d643a806114d650247104a6b94d621d44118f391a6636547f48f5d220250d410d8a751f0134ce41184391a6635944c7843907de369c6b895511ff333ac6954f3990464d4c1b54e2f8aba10e4225887122de11dc439886b026e037494c8e2f21d52c1e2ae8b07089538be18184ae9a6745a494595fe94d710e443a855d104629ac82f8fe71b4a59347b392e519ff45a4880887710f2047410d90ed22c64962535c8751046111402d80e3084a46bc32f964d14d5303e905845280c310e443a80f700c21024607855d1c5e112c43880fd19fe344c01a8c2f08720fbc0228df10c8234ca717ce31207630542648e29296e36ea607c40910ea03f42228e33181e05cc6f84d2fab7237f22b0c5610a9638ba204c06108123ce42e98c6f10ea03f467f8d2f0aba11146ce84250902539c23780dd28293ce6697887501fa3ce47f792bf18de369279ccd2f10ea03dc2228f3901ee11145dd87c517f23aba79cc05b257e12d2697c87501ee111407e8d2f19fe01142128bf921413a762268d3310e134be60a897e99c7171c8b2485590aa399a25acce51d5d0bfe49f84c910e20bfc695440980c212d420485d3088a05cc4bf440990ea174c6718cff18de1022601c5d317ff09e44bf44098872157401c844b10e240cc2048d6920ae092c10d928d1aea06242e19179042d102606e802f08721574225887120661f6c8608641046a10246d084c3264e16ec2ed8589276611bc90e8e9d1a5d102621c855d089621bc42c887117fe300c2044ce3887221d42ae844b10e6430c45a8d5918df01144bf44b580c212d407e9231088a25fc0228c6e918b18ec1e288c508a512d607e9057049e48c4671929d17f612d266ec2c7078a09a466e4ce3849e086c2228da7084a359401c863b19c530b62a595c498533cf47b583c91e852fee0188691a54601248b88277228e0b840ed8bfb00d912d689a9171254a) (ReplayFast.packedGroup 6 0x310c07e91fd0fa21f4c86190411766362c2c387de976740ec2588fc30b8e2ecc9cc85f90bee11bc12c86e90e2e13742a88fd697674ef402480352076164c7118bb3184d310e2e38c432075388e2e3903b277a2ebcb0486e1256249fc26a4d2f8c8e174c03785c7086e01847eb8d2f1f85376609d92d69a5f12c42a893729a2b577480f902c9a1318742968ce0986713542c28c2788d600822ecc5d917a7427c8964b198f024ca2442c4d101ca4ecc3ccd3c30bed039693f843680df0394202806f008a09c458c8651012a1de404b8015007a056c3cc8089010e1174125811d0a72054c0b48107086e17342db862b0c4e1e2c15781e717a64dc44424bd39b2e350c15f8d9e8f3309c404a803d012e01147118d15004e037c23a886100ee38ac3e181690fb6374490e8dbc80df039458c8e3100de1e64a1a820501fa3d9c6d281eb01de037c4844799a0ae41946d28799227e21847f747999fce513c3948ffd1f164e843cc406fa202108ca65806f0366471258cc0611fa52c1e8ff904c912b4dac7a147b98f723dfa2c3c5871b151ee661495c91d6103960728bbb165e302a072c5c701ca101444a903b0f72192482f8b071632081461990152076417c5838b1920ca45dc2e38649175e58241fa88dd1892054c077927f25b60a9caef895312aa126c4844b078c92171c12b9035203a2c1a3dcc06117a6309c3dc4d078b3217d416c8c448f7340ec58c80611efe03f47ab8d8b1db207ac014804303120b1c06d87b8986730cc9d94c4592ba252c1a4894c984f095474e4bd38072101412b96612202461c03083ef01fa3d5c6c58ed91cfa07ac01780430312036c04f94ef29a92c6689a9169020e054a493c585004211ac05448958b8e039460586492076310c44a903504b2171c32488950bee40d48f4903b1886081438e8717070a03f46f88d131c6a07ac4ac894f0d861dcc4ad48958b8e19245d791e92076310c1028405203a22540ac8dc504b22a6c1678d12912b192420285c72c121b84621820517a642440a88339112a533c6878dcb01de521a44ac649080a171cb048c43040a31142fa909102a22c6439e8895059e249a44acd031a2234042a0889496332c648d582bb05ba0fac1c94bd3a43249fc5e98861184d3116995871729e646ac90c82bb057a0b740a883eb071d310e2ce912d1867310c2fb450f8a1e1f1a605c0611c2d14ce39e85670a65161e9158f56859f48ac6f840e58436018420282cf0b0e039482b804504e216b470c86510ef253c22d6d3230d72441a2c3c0612426415c1388e19186230cc32882aa859f0b3c2c3821b20ae215c10d85ad20ae0a9c0308deb181a40d48d588611bdd16b610d8061080a415c2e3821b0b5a192481a8baf2656582480e821d181646ac10f94f31bb1161e1678061080a161a611cbb92765161e10d8d09184631142c390571a0d342610d905710ad308e10d90570b8e086c2d68649206a161c99596090b32164c80e8d0517a6308c11894f31a1116b610e8ddc8b0f34bc89a42cf9d4e086c167905d201a38c2167c21b00b6018482b821b007637ac6108e19183a167489685c7215a10dc10f85fd08c63dfc36c82cf0d16577480f81910b0e16b4816c35d038d407617690a520393a9e030821b1d4e41748f48d15201b167481a4ea784363a7671b90571c3138de01d912d0b8e42b406c4d2f8c9240d42e391772c1240349954c459abe44046f54b078c9240d42e391772c124cac62494f28bb3171c129958689e31f7416180bc80c3311403044c18282588221cc13b02723e121b5cea7012901ae2b590e900d5036623e8463207502de2ec83592a91018603084f109820dac21c8445160e476a030c36b1be234bc05b836b292e21dc87688712182130427880d900c200ecabc840308de03741348223205a29d2697c36b09e238ca462c55d118902de03084f106d6111420280b702e601148c38e36816f13c41b580b71c6618ec6f840b786d638c41b58df11d3a018405b92310b3a334426080f706d638a42a5845310f2458c6178e491a5d3a76030912d016e03dc1b584c3086e30bc97844f186d6018407b80b709e238c401d8439088a0fbc2028c2f1d3a01143a24e9d81ee30bc01d8df10c823a72197c4c9007609140a596410e5a045c2cb801f014e0cbc46a510380761d1262ec7510ae52b3626193110aca1c6435d91c889e3171c05b84c100c20dac2ce92ff0c5e17dc2ce910319c6171c97683e9185240ec60a94ad099213c47148c5d0a962b3297fc0b7182a4bfa62ec5c70b3a4bb462e52ff816e0dac2608e290a964bfc9c18452a5ff40ec2648dbaa5db094cb2952eb8b3a17f296ec4251361476e0b991daa2f3094c8bc4ce38c8e338a968ccd10076100cad292eca57714f4b0d52b38972574292cc00922d548c623c912ca45b130c2034981802e2602065c5cb0195485e2e495a4a4171714aae520788ce12328f5c475257501ae0359053293a272a8edc0451a2d475e0228d58a3131c8432a83df28ce476cb1c92f0a2f3191c9dd4061880a311403046dd89921b742798017080544562b589c8a1d7005c36e50a1808a354a84ac0451aa1413e2ad8dae988b1014622502f8aba518a813c2c712c11c0e38187a29ff312044df4f658d5611f272dd0952a2938e62ae88749c5f00ac9f34d698eda0612699d20f10e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3c02b806f00be035c81d8f7717763d340f58337040a419482b894d1a0e16b49d9894f08c60dfc26a86d91889035e02f8057059e2eec69785c701ae186c0f589271f4a035c1e2813d0aae03dc2e391230c5e2ebc7d680e50b61249e16780d701ee017c2e38f731f12325407293b308de04dc67b461b81ee322c7a48f431e96039409e85b19d964eca2c2c5c70c8e20ac8de45298a56233a02bc06f0aaa0b3c81d89c700aa0814a9680f70b8e00e42c295652356132c9d9847308fa03bc32386ab0d3a0fa419085b1083a015c2948c0703be18b22d8d5652a5a16c430d96a48b0b0b3c01c8055138e40ec61985852bb632f22c2c2cf2076271c02a803918661b64370866f0b8e07842fb8585124e0b8c9c380d527260fd42b691a4938f01bc2aa8b5b040a191c167903b09a2133c82b85f1276643a42b5847d0d56271a5f4d22b1d692d6e16780f71603171c5d788852075271e4c289570336271a2aad131059f03f4167805f0aaa3e6a468c7510ad5155616785551c2d1e9e06888968b5b0cf41a1894b014625722aac06f059e089c6c5806f28320b3c2c3802d221601f2167c0fd00de017c1678d7f0aaa0b3c2d645558aaa0b3c037952d2076506460a84c7098a367421d802d01ee359493e823319c64b3c3218da8859f0b3c3d38be8859f15543d388d12a5a506481d84c7098a0b3c07b8df124fa338c71a854901be4e5c9ce48d18f4e155460a8e288f4f1e9c2aa805f11a210ec5ad903b0052131426380f719663d3493e823316024b3a5adc43b00522d6c61f8d369603190c74e48d18f4e155402f8c151f591e9e3d385552832171c21b8c15098e131467280f71ec247f493e874319c621c46ff8ff28f4f10ec0148c1c8aab03f40378e891b2a2c04468806f0aaa2c047448fa31fbe4ccc1328ded224a1f5487690bf0a721e9ca648f5d1e6a3faa3d3c02d0c8e1cf47708e8529923d74897828b1f020f0438b87a6a17f4ccc1328ad89f47192c7ef82712076239429692c69e6b190c8254e89a61a2c02711c7d322da4062613c227005a01f43ea87b7201610ac8654ad9805a0624113912521962b643ea4b019c422c042d68555283252ac43990c3059e2972580c5ad0b8e10dc71484cf256a36ea579c47f0a292b6621590508b5b01bc689455597d2155402f806f1af616b40bb8f488b5b00b42e3864b04e218a421b85ad18ca3e8a2d6c543087603dc9d485ac8aab2fa42aa8ad90a9e03dc02f85c719663d347d691fd235648643e987431ce2410443895370dd22c042fb4ad995b22fa22aace8904e203dc02f8af30aaa192c2e384370b5a309c25885f70436388a744c4b30a7a03dc113864b0b8e309c2fb8e238dd23cd2632c52d012d2bce7d68af31f712b6629e843b28c923b602480450ef22b6444b406f9196017c7cd80fd008a01bc3e290be912f3194049406f9196225c02f8e23182a3e9402f804510ea382c016806f23fa1f4c82080f70aae30546598e8880df305443a80f719163d2447680352356155c03784032302473a711c05f10ea382c71191fd0e8621c449f8fac9c47382c01680451e9656242a58e232195225e2e3903121fe171c44b8beb008a017c2e380f71e9a32cc7058fa51f5a08cc2ab813b096600d407291d5244143fe2e38875112f013c44b8437299a1084981927ea15b03742555093a4e2107282ac8dd0f5540b609a8d54a053513c49b500d985224ba753c2e107c53a766718fb89c47089c10e8de89a5f34bc77f821f1e1134be112821d1e8530fe61f8ddb04563c2261fc2272d4130ce61984d508ce563260ec2271a6d302e02f8f9a97d3017c7054059884241546698059205111ce2e38baf086e46ac2394ad9809231d417180c70406012a3ccc87122de4aea239c4cb0f32100a1a3c473068d1fde16c86ab0b324e623dad47f091a131428046cf8db2424a260c02f03120c9c11286cf013e1ed20dbc3c91f61017e2608bbb0982171c32581b72a32017a0dbc05f17d6018473e87f70d66055c260864b04e24b1c0db80612bb23dfa3fbc5c7264e130413c82a7080a192c13892c72076171c6138ce30bee5a0427683bf0806005404c44c197d2417c26085c7264e017a260c4c100c2017c3fb8beb1b6d1fde03084c100be372470a8c1d1bd62fa40af86e3023e404c3fb8d2f15b12fa602f8be917d7132481d4be9898201842028e2318162fa463c8c7d1d5d2fa62608c0b10ca10140308e230982302c5f48c41187e3aba5f4c40500c2388c2608c0b1efe2fa40218029207612c41f786ce97d32fac5f48eae9c4713043e28c0a98ab151cae24ad9aaae3872260c4c100be40ec26384c9098a171c9938061080a12347118c5918aa3b5c240803524fa100c6718ba724ae3b7c2a2812715b1388e02f8e232076132403084810a8e499c73e4e238b8e4c9c0308fca9a5f338c32385950b3655ba260c4c1032e018420282050b0e5a3a260c061098243fc6a74c3981ba24225d9c0d50925130602f8061080a171c8c38861264e3c8a02fc06100be3f0a037cc392612391202fcbb30b8e174c03083ef080a01bc1538f570c96484c2d680452076309c07e824d1b1612c42fb802d00861304374807b03121f343e887d32186410402f84e2984f192c13885c7175e4c8c8d580e5203a429417982e11d652ece13c85d300c2101403780791a5e) (ReplayFast.packedGroup 6 0x7842f9817f119a077406c87090e42540496840d980be01bc02b81a302ae07842f9912d068a05fc35280d884ff118c21b41e180be01bc0d1815700ae44b481d86d909da17620d1c0f71949055e037805700be171c0d1815705ae191c39e96372c12078431294a519c645e41b085ff03ba16dc33f910f054218140e281590066109413f8f7685af055c02b85c705ae0d142fe825307d10d8632582490bfd055e0d1806f0b8e055c323873d2c1217da0abc1a300ae171c1b08345294a166c0248c152ab215d40ab9053243217f40dc903b0672094c0d78d0902aa1acc4a7415780ae0d140d1805f00de171c2fe8253243244b4a528c15086e132c19b88dd02ae3d94425415783521acc0ab89a51eed23767b289808b37171c2cd481390ea3b1a3b1d5f124c5166e1a285f68347068c1a28a9e83471d8c02b836100de017c2e38813009240ec263859b0bee02547258cb325a1012e024809318ea00cc17182f7018e03440d1804a8b3716542cd85f12add204e02b85c725d51d8e02b834500de017c2e3912d0bee526c2b590e91f72574c3b192ca892b12547a182211bed1dc64b889730ea625d224ac21f045637a2234c46909290d86037842506c11d8e5658616892b035424a45618ac237342a28dd480df57cc02b806f2a5a334402b806f236a550a037c05722be01ba38ecb4914591c2e1438f6a860f2f041838bc28d9f2f045d884a715090a0e5c88b5505062c522fcc6cf0bf21db43b989da8bf326a43b389aa80df1d8c02b806f04a646d42e383450bf217f4097871d0e16323ca96868a8ed3132cb0347638ec6015c0378253236a171c81d952d09a2134c3d4919b27f225323b1c05700de094c2e383450bfa1c2c559903a8ec327544ec875313ad1d7e5e28bc30eb22e4234fc7710ec22772037c05720be01ba25ac3411efd01be02b859d00dd0d6654d8aad05122a9a183c753178901be55a806e83fb00cc0fe831100d901be02b89c700de1b645e941d7896a075c3b9876313b90a4e8948f7e83af27543af89d880df171c0eb815700de042c21b406f83ae055c03789c70d3e414c80f905b00ae171c2fe85c7035e40c41cc9681125a3e3a0ebc06f138e1a7c829905b00ae174c149892d11ba075c359900d060d0a4e7c7829306b224bc49d81af06aa24aa0ebd053203e416c02b81d7022e4ceca819681035e24b41cc8f8e86b33e3c149892f12760d6449441d780ae171c2fe901f20b606bc81d8399021e31847c781d721a624b2367c9d713aa1da44d3469f80de271c02b881307d237140ac892f18523afc367893b06aa24ac34f89390ed23bda367c5f30d9e05fa409c9c700ae2a744094ab5a2be015a559c4d508c644b24e3c05722be2a7c32389c69563359406d8eb4953f171c9bc494f934a253a54ec6d90bb1271e36c85c7086e015c8da8baf0bb21c3c3d4903f22590d868d78056869f301c010427f938e0d845b4834f16e909f613f8ad1154209f455a427f953a0a0413f8a9e953b2a741448ab2954b506c5528bc70ee62e52552c76d0ed61d9c5c94aa38eaa1dac5cb49c795ae2b0c1a48aba934b2b1455b8abf06862ae2496d4e12d16324c4d44307925a24e449d8307125d26564d28b1b162d262e1df968092fb3dac10f8f8e929f3dfc7c7855b0e4518a61cc862890cb059c5b74723a38e2ce45e3875917251c0e35d951a8c533e3c30dcc7129c1161638191670f4515562aa9499170515562aa835506922dea2aacb6b06862dc225ac9a713521d6c4d6447388c210721ccd4e313160d0c1aa897c872b0efc1dd8628868b167402b433f86962ac45518aa4859f2e8c8348bc10ebe2e42149c13f0286389a042c08516662d9c5b9834516fd02161e0833f166501be909805780de015c605406f859e021481d84c70b8e53740378257029a1c84b29829306720a4c16f83ad21120e62149c397072a0c34844406f859e00e402b8f7f00de02141498587040a40ec26284c70b8e5374a96883324fa0cdc67193b30f720fa45d3847b05b241f2149c279054e253a042c61b0526155402a82cf2856015c0378587040a021423981531c8612d2042c2cf0072015481d8057186615b437086d90b0a021225ac7b907d22a7a149c2cf2076134426984cf00ae01bc2aa8587040a0154a96942b160226543238723010b1ee41f490e915f9015e167805710ca01bc02f82cf00ae02145dd80f7052612d44e38eaf10ea30b464a49c780ae2fac04280f7059e01bc02f8c3d1d5d12d6167805700de021407b805f19163aba149c2cf00ae01bc0428c1501ee12d2042c0fd059e015c43282cf00ae01bc04280f7129e171ca6e8c151ae236746958d65185a3502042c2cf00ae2194167903b0b8e015ca6e83372a5a01bc07b894f040a13142638c15007249f42018ce30ae62e9c042821b138e07ac14949c787d23d0c7b58e5d1ec23ad42a48bbc85270fa414989c71d7e391477b832715f10a4e7c48e8d1dd63fcc321829295f30f1c57c49c78a9630a457c91230c8650fa4a7d03b182a171c325824f16c62ebc61d91970b563cfa4a6c71d0bf9249e373910e88e70b3c323803908e5015e02b80fc8f330f142a591228c37420c1674057859e420c02b45b1a916114a2d6cf611d6a52dc72e40d78f3252aa02bc0d700ae0b3c07b806f00be32cc8d592c281af015c037805f1afe)) (q (ReplayFast.packedGroup 6 0x4eca3fed3fb0ff92a763398f9083672c340578af480e7030454e807303664d7c6628cc91db2362c559846f156a11e423d91bf09924cfc73e4ab59db2151c2b68d8b11a63b62559cd8b1db2038c2a38cc9198a4ecc2c48ab515663344a2385971efe111cae291bf036239f255aced90a8e15b47e18d8b1db2038c07793aa9567362c2c380fd00ca00a4aaf87c8836706cc76c4aad81de037c50d41b38b1601ce54e80c10366013c21094cd2906105c6288e4d20f201ca0d9cf9b090210fc76c8547007244d493789bb008e15b49468e7c82af520ca66905719a606cc0ab4aa5a8ea44aa54eca9d154a385c55680ef123e037406f8d3a955b08ec76c8d8b004a39843ea87d10fa61edc861916d00aa0254467826502b64a7c004813301b60174144817a954b232c54e41b38366016254ece1701822a7476c8f9b27e2362a54ec0c1153a2a9470b847908f62ab49af8cc519923b647cd91750a8e10fc240804729ba39f2556d47f047611bc7fc88130a8e237c015813301ba1f343e887d320261f748b686e3016a3554adc8e6b0136056c80b4aa59c2e2a7401a84030b12030476c8f9b0902151c9338e7d099210dc2dd823b11be1f543e990dd22da177cadc86e92d6d2a8e01595f727a92a760608fc3113e385a25ac38f096926c627a906491b71fe43fd87db21864a42469c0e3114303bc48d44dd896614ec37a84dc90f7038c2a384aa8f4f04d49cd46699e5e523a2c8c4b31bb115e621f83ef25551216a468e6088d3007c23440c19ec203047f741a78af6401a039c1a700e503063d38fcb00c23eb44658d9d1dd61904030855d01c64f040f5913710e221cc43c90c1206621ac8b19021233e162434993b308de12bc255947d11a6236c43d88a10b2219a42bc848525420304acc47a79fde3f2c4d887a71c5208ec7f88d6f1b391e9e7e589b11c52190496e88cf00aa54b44e380f7047625bc12e825f0f4e27242ae8eea8f4f00ec2b992570e32100ca6281ab0f4d26c67e58641153a10844d84a9d8c82018443a94271c112a6e836835094cf4a5491a49dda3b239824edc0ef13ab037c48f49d199ce2d4a4e5c641138f15b44a089c89353036c48f49a3a56649dc271495fa4c2138a287c043027a0f14287914e929f18d40bc492b847609744b74903a8d241ac0e248d1a26a4404952929d009605ba3c8c02b210d1cae395907116f91d9e86e919e8ebf09e4153824919a21d7a363c7310d8d1d7e2ce923123ed1b1e2a2895e8d8b4f44a8b45f99e3a0b1c7bd434da99a055ca41430780ae1d442fc90a7069a4ffc362806100ae17e418388d109e6520c7db43078d8a015c2fc834d060e2344279912d040a3da42cd89588d8b0d3449545f980ae0d343a889a30bf21d82244c7511786257c3af875320b22f021a6c30700ae1c22183c94f060e15243a880570c6e59c477a83c918ba0d3485385e90ea2191c46486c70f2203f4b288b71033606645c785f516790d362a48751069a56dc244434d8c6e15243a8834d12063fa436289a917961d9c5e449a98eaa1d6c5e346c593a21b142cc9516920715241a6843b0ea212cc378813d09c22f2c48188870eb61ecc5e385bb0d8a26962cc85f693471d4402b949b1c76542c36586c3279a4e641fd82e305c219cc00a8425091e25c6925841c92bf1d445e295b7214e12222fcd5b70bf11d7e3a8875f09134d04552434d89120d345ca430792be1d4402b824d134615244b88573060d25c64af87510a9244524afc75100ae18dc4d28ef519ea25c44af8e95108638ca4d2c63700ae269439993591dea3a547a28da6934b015c31b8e33113e3fa24c3c02d2791260631c8977879e25d613482210f4245ea4b8c279054e09344b84307849a1c84a99875109f60c1c4e8875e92e7052404549718e4253640a5945d0bfe53e435391fa92d356a44b48b6c8e8f4a5c3a386e1086d257e2b9895e929f1d442b9892b8a922722309c0550e6210ec2a4886f1256184c43382650b4623949b6841c929b15ccb42412d846e04b404087d50f6e51da308c2690c2124b69898dda9257015431b854908861cc443b886f0c2622fc43385a3009a10742188af2924f1d4488a46118b8a4c4c46086108f8b2bfc5e68b208e131c243e28f568e3b420438e48d58442260a3bac4f322591d767c4950f1cc90b3e5d182cf0eba1dd43b28bce8ebb0b3c5d18b9f0eba2e6a3e2c6391fa91c2e124969c8e13190c31b8f688d3f1adc5d08cf88d2f11bc896464b924e10da30ec61d13ad191ea4d912c8c3b269c1aa89868c0b1db4385440984ea10222f4c5e90d3e27543ae89d88bd3273c4e5875b139117662a991ea86c30d8463741b1898a06c20f7c69703dd166e9158da6856f0adca8f4439887254aa234c01708d112263b68aa286c34d643e243518d763dc2037c2e900dd0326265923e80cf0324033405f8996017a1a2c595242d0bf630b864d0c3a31b404b42d780762352159c5d321e50a862e9835083c30bf415941dd886a17a20d1c56514cd055e1fa897680df0bcca98406b845252c202fc0a50911015e02f806f0346015c0ab806b0c8e1c54621406b80d6017c03781a302ae015c0dc8c150bb217cc71b40d985ca0bd4104406b80be01bc0d1815700ae44b403584ed207501ae02b80d900de46bc896947f00d503661a2805f00de068c0ab80570b8e) (q (ReplayFast.packedGroup 6 0x55d41328b008007000c003930e96eb10bc5bd4ab38072021c3bc943516ea00840548c7f15652dee9d18eb496eb0654a518c2296e737d43098dee96df054484880ef16a92d6e94a80552a5a2d6a5b5d01f228d2da65d08f6a96b74d84af082e1083a39340ef46e58c26030231ec4450c5e18f40a2442f8dca10bc4e5c0611afd10be372805516b6415c01c88232262399c10d824b010e565408e854f04da10bc37a89cb2572369a217cdab087a10ba136c039010e233c02a8e67104609b25adc6e516b52d9e0b488ce822b05a4971811496c708bc45e442f9f1634b42178d5696b74c3468948fd845e23f259ed46724a216648fd4b1581de2afe06e890484db2f44081826d00411b9655f8b14881f1b942074abf957e263659e93a3119e263443887e92d252d5606f890496934e8c7794b3d888a135c2b6894101de037c48d4b39a67a320c58dd46b086d192e2cc8b1a85f7443c372864a84db015499988cf04da059417d4b33a4c2556a595c5750cb6272255fc445157e2ccc82b821b16552cce2228abf001621d2595c8b51006474a55fd037157d2c862e2884d1c512afe55f91311f692afe55f8e0a963747ec0724abf957e4d1a58acb15162f4e8c77a4b15a8322c1a586c0e302fa1fe43fd87e921864b1407d4b07a74621d2580c0e3066a3dbc0be4af987de1302579c6d90dfa41dc9d94ad98dea050c11f89ca95af153c56c4ad1aab6498490e4ac5826e5acc23b442f897217145b682250f6e10bc3f24ac3845a380255fc74310e22632552c23d2365103e373843687ab0fa4207406d80920f54552806c957b08dc11c8e188fd74a2c3f54839a55620e229ec0611f490d6e29e84b306b52ad601981f500d92ac623084fa9543008434281948c231cc430846658cca015c331492d90e240cc4964a85916e460468d4a75847625ba4e5d5d71d1610c4a0e8448934700b41209325220a4d2a499c7d32082050473949018a924dba47ec1410dda3a44afc87d308625892469c0611f6d21ee32084750a9e4d9a1a7c41728220d3a420d04908051ece37a83ef09724b343d9885b110e268a40bc58929991ed601691ee828b05140398f668183030403981451eb210ec6f9848da41e3ada0a2c0731eae16b40a280c100e612347ab857911960a9ca968eb50a8610ec257c4c9086e16ec01c9445043605240778f6b1aca2ac422580270f6a21c4439930f21821f6c861886b000e0194257920d276512be013846f24ae375c25780b9218e3da23dac4ff13e61c6409a8f42891b01cc060848d1d6a512c7ae448d828a01cc0608eb11ea615042b6848d1d62234c6af448d8072232c8808f47090226ec55a848c8d7339dca1640d7a95621c4860916f0a7a12cc27080d7023a11bc04593b30436205a2bcc0611e9905160398df10182051403985790d7119b607189c28af303040a288cb087634ca0a2c14500e63dac0608deb1d621ed46af85790266439c06d87cd20261b8c9f78e588af303040398f6b028a1ed46af8eb11bd63d4c259813b26161f343e9916d0af219b23daceb11bd6210438c88cb1e8e151c21f84810266011c72c814b0f6a24ca420cdeb113e3d4a0a2c073018205147ab8df10d7308bc21d85432aee35920a2cf57028a3d0c1538061108237a42a190032906533423c847b0b1208b460691d3237e37d220dc6b90835210621d8f430a862fb2336cabf1e8d05160a28df11e8619b47ae41459bd608bc7a18f53096614ec0a2466d845e12cc29e81448b1719049e0450d80fe1f4c8b685472b71060621f884081f30b0ca68407381f2060403981af80c23ed207cc50d02ae14342c58181199601cc06085430cda4d7407c8ffd007236940718cf10a8603bc7a28e93288a19ec10281af04b62b0c50a467ba9ba1734264944719a246fc5b081b08cdb3694229887922c619b40d793c11de519b6a238f8b2b723bca2c5c50d03020304039843b0b1603e47f38da525ca038c43988792186458c0328289035e072408e813d28623e2a2c5c5430ada03bc542857781be03746a1450d919614322a5c05526c25784ae78db08a1b06047188073030203046d2802516550e1e1c38112835f48ac6d2418180e603040d781810b1621d4320937f0a9633fa227c66d0cf506be0c081570b15060603980c10b1606040d7435b889e4eca0d7c6410876150c9b788712182303a0c0c58b030225fc0c080730182190410289410ada240458a9377299d05c6aea8f3302e106062c589cb018201cc21d8543035e088c21d936f10ee43b443c916327b616249d9846f10e2430401c9447106654b43208577158a03bc0c0843b26de21cc4358877117e21c46b886410876038c43d8f8d11fa14320c0c3c522aa0994472815b026a06020d7d36f10e2430401c9447106654b43208cb90aee2b149ed919f0b124ecc23784f501163afc0d781e71a823bd406f8a74835f448c1ad8355154206bc55e4ac599a2495c9d985890b2e176c22395a29397272c039458b80e62b142c58acb80c2382a2c5c8cb00e62b143208acb0b16340a565cdcf0c822e32562c0c1158a01ca449d26f11252b1621d8e2e95871c6492b94c4957f3b044674abbab7200ac8be87f8957308842c8407380e63f4a0d9c1b314352ade58385168ffb0b1c7904145828a1ff255ad47f09264ecc0d580d4891b51fc2468ab3953a) (ReplayFast.packedGroup 6 0x8bc4468f930faa0024828466d80d237c20d0c42f00d206840308de91ea210f469941a183423da421e8df1004a03f460e8f608343068415383a91ecd06867b48df1034203f2322c00900ed18de02b897e8c6706248128a5c885f01a42178f5c853b12f44ef406980d20a744e545258646444214ed419053a10bc0348d951046149205bc5bd0c6615749f691d310e221e48609163016d14962928d4100724e2420880ef0c6e14f4458463780724e246b8453d858e4d4219eca4d14c20cf452b45259a8200e49c48da70aba03749f6887922c6565409a88508a1708a407e429da8320a9c21780691b2a1494a96829d1a2614f46a2850b23ae03746138f75138514f61d484450a7a10f49cf86298a863672292cd130a4a36ac21e917e8a4b1114292453d823a1c0cb36450b8a16413a292cda700163502070c5431b2501a621780e100d2149429e8823088a4b0c02b82a720ca5aac5d38679200d1496a0c80688897208c07e406980d220ea208c2d908f61aa2034c06901c10e8e127896280d3233c9999057104644c4832821b04960a5c3228299023a0cdc07783a301be3e2c48989111de60d0c19e83c91246243c03482d88747233c0ad933304ca0e8c20880e30aba05f43fc90332c59104631989a887473bd431993eb1326269c4388ebf0686584219bc26d16b10cbeae587e10f6e2db2070c0e104e20cbc19b88750aba038c8c78f6f13850cde22282a7085e0384197827100ae23940ad83370746104421d85251dd91046222805704e223941d18b7b004a432c22588710e8639a47238133023a54b402a80571dca132421b93b519ae17346688b61171e57f427e43a382b605a4208844500ae3bcc6508e92866f038413888e502b60a9c217832f066e0e8c21d85251dd50e8e012920f27723baa19bc3a3066d10462148525082116063a191428ac30094117888d22821d0c3748871211e47221d1d52d144e09c4472816902b60e8c214841111ca056c292c55d0cd90e8e01283a3045e596a1d1c4c3045e432c29c855b09fa3bdc566814e866f09c4472816902b6009419b8429074510465d58e4487473b8c8488e850aba2c3219bcee321223262197c0e1085e38842229419054e21d40308c192206376c01480e3088a015c0308e0d182e304c300832f1c1210ec49f930f10e221cc020803f2066430c1d18064865f00a42ae844500ae01847068271065e056c0b48db5023e2c34580842913110cbe222805700c2383404c9149007a384419a92e1228903860708acb10ea0184b568fb6860f22a442d42b7a91e07ce240928681c310bc1538b7f03e61044183832f01c20cdc292850b056d0cde21d8ff081c3111402a952d053a0cdc21e85250a72142c2b080e10c6e483c77b4561849a1c845c14525888a0154a96829d066e00945bb93a90a4a15cc5be93168a4b195455243e191ca0bccabe433788f611e497891dd086e164c26484e709de13b43818b930bfa17dc16c83370e8e526c1528628865f00941f0952d00aa2dec22590cb10e221cc10d8743218639a408e80df0a4a4ed4032803b03ce4664ae184c9065e10dc0b286af083a41bc2c081c30ba20fd4a86452587c22dec22588710e86009486590e72b350f8621e95e6860f0a9ca968e31060e0a7666892310ebe09242ce8525053a392416a4307aa5a10441f080ef060d0f8629c85610e2a19545c686c4860f54b4222873b099210dc97883e10ae60c1c4a1942128e61b3a1f0c73b2a5a132421b92f129b2172c38a865501fa373c6fe80e3058e2e7c16f83e105f61d3c3d194691747293c522834314852e7ea9680552a0d2e4e38a8655171a1404a86965d098a34f25c6c47b08f24bc48ee859322c9149601d81f91e05104620883a90a492dde5c6844a8a4b3fecb568ef2882338c41d4c4c3086e54b497885c9098654b402a9333119e320c20e84870a4a477438d84fa83e72dfc1538b9f03e6238c77a8b771fe107ce2e98055098610dc5c9803b119e05ac0b4834f075205a4668803b098654b402a84870a4a10446038ba303e657c41fa9253270a53ec0a74b93972608bc77a91250fa645b4467815b02d230d474a4bbb8e1a053a5d8c00b1c651abe29586ae97472cb436c84fa973f38cc222800b1b9d2e5621d90ca972700942e98445087a002c3198cd7259d2dfea9682a716fe38845c98fe31fce25045ca844b007609242ce88710e8639a48488dc5119e53ec0b38165092259ccac14b959fc600944a090cb089621c43a18e69044e04cc7514b939c4254b402a8b9520862e4c5cf8fec972700ec0658b92973f10f49078ee4972b38847f4843d172a483c7514b959dc610f4012902e97270924896859d119a0ae48378caa96ff2dfc5c980251dce1574446874310e230442294b9391c62dfe2228e250016372a1d1c1ed0745106e35d841a8a934bec2a44aa58e2a142c2ff85fb2a662a942808b7d823a4322552cb7d25e10c1e31784451c520c1c71a473b9b9e36ec7a28e288e071c8412691890ae62dfc9d2450b8a721c5432a873b22ca31349788de081c311140708aa50a1517f62fe870323f52e3e2808703088d2e3643887430a912e0e97484fa96ff13fc28192e916fb0fd49814549824e39a2070c0e11d5a15247524b7b8a863fba5bac3b505f510be2178b751ac92c06014887110e621e481990c322c6)))) (q (q (ReplayFast.packedGroup 6 0x1840418e0d02ee3c6a070c061010602e45838fa68173000c0308083088a015c07080b9043a00e482f84511e3a009c7bd85f903d608c4319421d817203840018061010609e4222863b258600e482f8451245608146978ae700c209e4697863b264e21d40bc8f090f323c5a070c0610106111402b80e1160e3ea2070c0e120be02e2070c0b90106000c31d806101c205e478a40e180720184b46840d0286047493d8f08819b00f404940b9888a020c8c3844500ae000c03080830172383c222805700c23c748fe87d1218607ac8f188748173000c04180610c762d7c0bc8dda815f320c21b4083810602bc6d24083817203dc2228057000609e401c80552a5a41949998c7520ae2d6ca128083276502e605780f71b4a02e416a80550172111402b803b225a16740018279019a4ccc5b58bb9267a107424388dd1b624d8205cc0e10752111402b8055000609e405c872101264ccc63a95e3252a2d6c0b783f7298902e622280572a5a038405c80030752087402a856126661324132843706be4bc4641841d1c9a0ae401192cf1a251586001821d00aa111402b924d01720d7c2b040e1800608742cd80e0843b088410e8d0481c3038422280570172344c89988de8b37111402b80b900064ccc132835f16ce166c1108d128b37344c3eb92cf005a34722b0cd132cea1f5a1afc0b9000610f468b8d590b36412a05cc0030c76369a057c00301ee54b4057835f0b56182c2b094470cf63e2c05c8b7b1fde3bccae28e9281730d7c2d5860b01ee54b42b0867b288e448466880af000609e4222943b01be03bc24393110cca579405c945514ad1586057835f0b56182ca9680032456187c2b08b7b0b61187e0018279040a48ac07b8445264e130c51385cd276649b48e4856501be03bc33295e51435182e1af85ab015e000c30594471f164d747fd91611de5182e057800304f21114915820526ba197c55645ab815e16aa1afc0af00060d7c7188fef16f600941108b9486bf02bc00180f706be16b43058cd10341182e5b38b6e8bd342449d745ad84f2215c12e922b22310d7e00180af1ff638c401291b683674a5404c40af836602bc16ac445000609e402b803b0a9507768378d770b6a07140e182e10d56094c16a40af836603dc0018279040a48ac222805700aa0774049933318ea578c9b0929516b605bc17080eb07ee5364168890912a602bc4a542b988064abc01041dd888a15b44a0895683670ae482f82b90072111402b952d01ee000c13c922b040a16b41af85e90c164c9c22881dd25e2104407785650cc606ca305d3c11dcd17a622280570c5e190c9478fe9171a4d921afd22b0072111402b82790c7617a499384c308a2077497884110aca4ecc33193cd07d246845738b1d15ea2bfc58f835f2bf517a631d817927823a8a2d6c5ad088a015c58b45ad8572000c915863b0b5a239486688710fd24f04b4945ada456099482b863b087a086cac242b98196111402b80552a5a000c07b8279266616b401d80cd0b3a44b45b58bb9267a10742438caf0572237410d8db104ee42741d7860b0bd23fa421e91b31c4117a62f4930d1c65182e22280570c5e190c2c2928e8bd300ec02a952d087a18ec866887110ee40cc45f95410b46107424382b911ba086c92e45ad888a015c07b83a90b5a3fa4222933304ca03dc2d680571c662b5c07e45ad8752000c21e863b131a05e44558dde8b572d247f3457984f248ac10289588ac309e4222862f0c8601ca041c0552a5a020c99988cf26c231d495b8c7f05c21b6a29ec1d5246903862a780e0895f032c0b4877b1646497c04b448da52a225a217c4c902924a3487584fe88570c9c11696688543493c0be406980aa233c44b80d321260342001c06900063592060c4872621000e0348445054e030401c8003085e0a840308c8b0e8a111431b42a1888a015c7b382a1054e54b433d85ad288e3d0c668952d00aa111402b82a7264e06e4a1d848701be03bc20e93110c2a3dac9a687250dde2a4a150c44500ae3d9c22280572a5a0a8431e80df1d6a03bc22282a71ec215742d6843b095e1d44332860a8543111402b952d054e130c9938a270b9a4ecc93691c90a02159407780df029a3dac332934d15261bbc7a14003818201a4217800320be591c222865f13b502e61f48c2914c1000e01c80031ece114420880ef1e8603f429e8eb4800700e422285d30006197c0a28751279a1d1c2b985e880073da422285d32c8e197c1029327292e037c0778871143643043ed81f7276611bc21e80fd1d6a009c7f0800301710306034842f018215e42228057054e0a846f9842b19a206847b1843b091910ae222805710ae187a150d52d054e37c41508cd1034208bc22280570c7a334401282a7224a4b3c3ea842b21ba176c2c48561086a131c22385ab25a10a8622282a10c3f015c12e90b4834354b402a9327266650ec30f8caa818301a40d080c1088a01846f48f5111c6461c7a740c1854e01a421781a1019a030433686a8819b54b402a8cd1007644b491892f123ba10dcaf8959705c60bbc0668a668d5311147b696470cbe3d8c37293ea8cdb54b402a8cd1054e130c99984371906107424391fb1be63db421e848c818301a422285d326a6197c33680c10d52238c7b446a99bea2dcca4b466d885e130c999843704ca16ec336802501be) (q (ReplayFast.packedGroup 6 0x3d0a17fc0e10342000c22280f70cbe02e406b939917f645a40a284f50ab613e424442d590ea439c6f4426781ee03844bf81a1817205de43a96ad1c1505c61a7919881ef011400140e180c2038405c8fa481c3018405c8fb700c205c421e80b90006011443a80d702ee038407b4177800605dc05c804501ae05c421e80350fd6415c0369065023a11142b69057116a21d44e389a10be20d6c7c483c51e9503de06b88b510ea37a407b8df682ef02e4001804501ae05c421e887502ee1254a5d81a082ef02e4001804501ae05c421e88b510ea4ef401a905720ca01b412d811d089221e48b184450006011432f804902ee2cac95192b70126564c91e8ab4834321d46f48df7131e38320b8c0610172000c0b8804501ae10f445a93f682e302e4001803502e20684a618e0a834310f40018045116a382c8329435028e3bfc78d8e4f28ae12e416a4171800600d40d094c30006065c05c804502e1068605c8003008a593421e8003008a22d4224887120664c4c7a64171916a37a4496945681ef455ca2b40e1892a52ea06bc63b1e9902e61a68002815b411c20040838842013c20b848710424a0ca73407d801a4a82001c07d088a018406b80e104ce35ec0418d390aba000a041cbe717c6440a001c0e100fa000c05c806117c605c4a928445010619042e980ad01ae099c6bd8acd1b0a34e41e7807904f2130c11d8d4d04ba268c53a89650dd2185c1d883eb06321dc2070c0e105fe0c0406b80f7017201e40018279010619042e9933303424c9c668861912550c0603e8d9504cf000c05c887b0105035e0b8843d01ad05c60b880e0843b197c0a2417180c201f417f81710aba34e20b8c0b916ce049c0018bdd0105035e06b80e1800602e4041823b11be000c0418641226502e605c807d00c2342c71c806100fa05c46bd8d3901c2020c001821d2a4a4dbc43890c11afa2f9c5f1864127b6467c2c486e927662e9c92b96b509fe1324691421d80fa01840b88d7b01c22f9c5f180830006190451393b308a61624ab941718a9e01f40308be517c2020c001864102e20cec10e8d391afa4fd443890c10106000c320919f0de6099a10ec21d02e3018403e8083000619042e984451ad602b40b8421d80c201f404180030c8234e410e887122de0c046a68ceb2c1a348a180c1890b86088c8b790c120664084aba82170b12099419193b32a6a11bcaad8d2281c321d42ae806100fa360ca93800301064dbc4388877218240cc45f80830006190498980e085ff01f431442678dd6099a06bc07d2c6502e6a96807d0106000c3208d1301720c046ce938110e2430406b8d9500fa35045fa808300061904810919f0b121ba49d98ba724ae0bfc27f40d7810601f40018641270221c42a1843b17e62fdc0b880d70dd61bcc6a08267896640cc860843b0106000c320822320424a9c2c4801107e60fc41ad92a12692213c092826706650c0603e8bf50106000c3208d41226e21c48b790c120660d7c6ca8a2706010d7e03e855d0106000c3208ef11ae240842c493b308de556c6958ceb02d2133c56f80fc817301f400182790106174c2228da70cbe4334438887922de4304819916306be02e46ce435f80fa369c0018d410aba0d7cadc8d71288e4c4c07e435f80fa35042ae8083000619042e995791b2a35049d9846f2ab634ac8188cbd1772174211ac43d248901f603e883a82ef249c0a240c1891e14acb41407da66609940bb823500fa334407b80c10006020c3208dcf0476009496794fd08763bd40d08eea82ef000c04186410446170c89b887102ee21ca03ec0c10006233c0ad80830c8201f46e789dd1dc501f61af80c10006020c3208e21047600942c0807c86bf000c04186410aae50bc87042358182000c04185d30b5903060608061196232cc22282350752440c22280c12586162400180830c8248ac07e802910190c06abc93b2846b03040308fa5160e0306a9680550752000c0418641285608d41808cd1288e19ec111835f1d7e391419383d3270244ec7758ef7018250ea1e9c0830b8621c443990332186191410b435f80aa50ac1d482352a5a0c0433d94470006020c320855d226e038c438887710de21e486090ed22c6569c04180030c82170c81085892766289c92b80ef11f61d72180c30106be3b8c5608ebe86bf0c0400180830c82157489b887922c656e49d18f80860350d411ac3a90006020c320922b01fa00a411a8055285654b467e880d04ca162447293b308f611e45b091bf0a562e9211ac083000603f49158641046a0c041af8ee30a9e2b62180c083000619049e08ebe846b000c07e922b00720cec0148083000608d4320835f1dc6319c631854f2b3a062467e8267224621c4439880508be430c0ce8065229e0c041e9434f91720d3c6d99300875303bc22280830ba6000c13c865f0c82275205cc0b902890d7e041858b00050b56a6d887084ff41b423e85d104fd0386810919f0d2645acaa0818b01c10ae689c884a82e3020c001864126de21c48b790c102e1087600192f3010505de81990c30efe084a070c8a70b5102e621e86410c262402041c061010635fc05c817701c20874a238f8b000601840418cb701ee11148818875118a3eea10ec003017205dc5ff80e082ef05dc05c800300c2020c70680e1196e03dc2228b5f22063eea0bbc0b90006) (ReplayFast.packedGroup 6 0x14bcb11846124852f265e28154978f171c2908436978b19242e38aa5071a17da5e1c6572a45269623189a49783015c67187150ad24dd41fa8502932f265c21b49a5a786269423e478396ba158c3a087830f2a14bc96a841f21612ef606e8912975b037468d802b0fa21f7490e4bab827621fa13fcbb904fd2e9609e855301ba11d45c146158c2a10da5cfc55f0aa6366a5ccc02d01012d6e22c8b5b08b52e568b786f51e7233525c9c827051d2d261ee832086db0db4ac044b788ea04dc2a980dd26e656449a38b49096e1f4c0cb916d208230dc0c286f909c92e3e2b6891b171b151c2a986c49717158c26191b928792e0e1e295c696ff0f3c3768e028363132421b85cd14ce06c48ba4b7d925619b41e988e300d618a25bdc2c701f9102e240840a96ef43ec94c4b738db21caa5b7c55316de170caaa80b908752dbe2a980b90a9d2d864118039010e02241258153206212b45afc1f727652d6e326856e90ff426403f44ad97724a02205c40b10be21fc2564b498fee04cc01580dd0aa64d1c9b987d50fa21f4c21884b10f6e1f748b68227031247040be90f5042d220e06e9026903f207c4414b3fa13603f2597c13321352cae092813b10e52c7e1e78b1e960303745804b1f81c6154c8e64b1d8abe154c3674b1791c625049c64333883e4f2c19983fe961b38eca4d83fa960f47d416c86ab27652c0648f8915922a115448d4aff88ee08b4878888e95eb48547c74ae790460d1a56cd0d520112b5e4599041035d1b1e30086c680e718bc855807295ab11d428b926109c92b2e29186f528bd2b1625c8d2a80db0e0c036457980b615e2395c03b0e5506061f78180809f4ef402741778aa605da560c43f257901ce13c8072957b4ff402b406f85c201ba55ac4d127892ab65978056954b40d402b445788ae015a54dd17700ad29d680a80568c93192402b4763a1f21d8a36ec4f70db9299e23d8b6094bb10fc59f4a5780765ae246ec46511b9012e175804a93bf526c71d91ca93bb154439141c7838644f40e349db9e4a19ea4eac89f0b3527369a78887111649a43ee800f0169069e20f93cb07fe069c5c541f3a91e11d406f853b03e51e9e7c488611eed1a960a488e30d4a1e9a1d7c3af1d4d1a9616c86a50d5655324e5c0dd0f4d271e0778c3891f3194c40045b5883e2e1401d88f92796165c230848f05e616d45d640eda70e03b24e1cba1010a3e3a38fc5690e3d26ee2af89569363195ca4449a38902151c4dd49938ac656f24c7c9b129cd000e0018abc896b000c25a47fd80061ff2149c0030525161e00185868f73000c3dc498d80062e624c4c0031bf126160018ad483a7000c0e949658006325a4b1c0032b65256600195aa8e6b000c39a46678006199a478c00311e1252e001966a9283000cb0f493f800654e2496c0032a25222600188889257000c7ec492780063f52480c003198d23f60018c4091f7000c66648e380063dfa46fc0031835234e0018e1a9197000c60f48c58006386245ac003194d22c60018edc9157000c65148a9800631da453c00318a521ee0018c7a90f3000c62b48778006343243ac0031b9121ce0018db690e3000c70e486f8006333a427c003198120ee0018c58901b000c7e94805800636323fbc0031e4d1f5e0018f9c8f33000c7e6477f80063f6a3afc0031db51d760018f588e8b000c7ad473b80063d4a381c00319191bce0018e128dcb000c7e246cf80063f22362c0031f811abe0018e148d53000c76b467b80063622336c0031f9d198e0018d8e8c8b000c7e3464380063f72320c0031ea918f60018e7c8c77000c76f463780063b52319c0031cfd18a60018e808c3f000c728461d800639ea309c0031cf1182e0018e828bf3000c69245b1800639aa2d5c0031cb116a60018f568b4b000c6c5459b80063f2a2c5c0031fad16060018cc28ac3000c664455d80063e7a2adc0031f31155e0018d788a9f000c789454380063e6a292c0031c0913fe0018f96892b000c7a3445f800632a2229c0031f4111460018d868893000c6c84445800634ea21ec0031abd10ee0018f228837000c780441780063caa206c0031a9d0fce0018ea087e3000c79043d5800637721e9c0031e510ea60018c7886bf000c63e435b800637aa1a7c00318410d360018ed8868f000c70b433397722a6a18dc0392a8e419218cc0031f850c060018eb085ff1bc41ea42d582f6534c05941af88ea169205bd301029605a4292954480b32acc0a940038006232c02c8445016d013e0278421083600d4b5c8c5080c30d1c47740598006016443a81af00c215743209416835f018456588750c8215740018cff226d03de0b492271bcd01662108035009e016416a8416816f02dc02b81ae80c3018407b8f4c85ab0c6c9114059816e000c07b805884cf11d447e4235800a068600691c082ef11d485640b988ea0b1c06e8ac4816f02e405b88d281c319548b240b780c202da06bd1f505b211ec9cc40b7816e02e407b80d701c206840bb905f10ea10f42ae845310e221e43a1916305aa483cadc8df682ef000c07080b7017203dc0bb81a10fee21d406b80350aba45a4880806d046a17c42fa861d1eed08d605c800301c24e6427c84f5130a27344d083551eed0686001803508a205da05bc0b91f6a038413381a1288e03dc05c887505fe162411a8875016e))) (q (ReplayFast.packedGroup 6 0x4c047bc87aa8543168c06e813b0aa6015498587d322da0a82239c67d0aea2cf46418473278d19f6065952d1bce3b842438b3d0e91168e02a84df008a22c4222802508ea050406f89cd2a0a1aa226fc4df065a109c278858f91a605cc2924427808a109a278c02526161f449838bdc89bf424402284df10ea21dc06e88730aa611d40138ad089bf011426f84450bf2139623a80dd0056154c56844df89be154c98580e30fa645b442844df8cfa3912213c66302e6155a196c8b102e6204a148c66d02e6156a11cc0e3171d07762a99018822b08ac11283d480fb01f418c40ad82f20fc2041c23727bd01f608a81dd00fa0c043ae855308ea04dc06e80ad010616ac0a3916901de1f944f940838e8a12e404f955b15a23ef444380270c8247c421e8083092902b6180835b015a01240d0c55308ea03740158ad10b5604dc56c93470c821f543e893010f6e1f7413291c1001a508a095c1750f961a22056c35b087a009411c407d822a04ac0568ac3015a0774095834d009210040d088d30056346c44f87d50fa219b43db87dd26024704132807c8343077408a812b069a02b42008635006a03c42a9805b0676088c23a813701ba2dfc0d08269084e0f5427884e5269e137c3758429065a02f43f090ed117e0a3ca24954126860a42196c2690c6a16f4161858f0ffe06141e182cb105a20f4475832d0e6e0854460920a89e3223c44584f10b1d109e13486350b7a00bc9898c1b1032411c41387dd115a0a3c05e819b0bb506860ee834d015a1004015823b1a361f543e887b70fba068481540ad822a0774095834d0aa600d4056916920ae1a441c6865f00e615b42448144815b0d342a980ad11a6109c31440ad83ba04ac1a684b7006a04dc111847501ba02b443981af2b220b0c56b40ad81ba11d401a85530972556c9b9888b09e202b225bc5530c66109c462412b83ba0454077812b01ba203425b91f90b451f964f7889d0ad9168e09585530b46198c3f286288b47077440682230b451f9623a8b330a2d168e08a81dd0256203431a813701de037425b85a304a21faa2d1c65f146112de2f48b8f0fce24fc111890a880312dc462412b83ba03bc08a88b10ebe111431a8401025639146758aca8257077408a88b10ebe11140778401197200e401380df08ea18d425c812b0a2e27343f087d90d5243743db901323e25a4c810902b2626204c4728589030e0fcc02a8b6b004209448d84401888a037c43a82210282227c4858905127e1aa2056c553165602b443984b904d2237c46582230c6a16f43f2858f084259bc45c888f1136100423f85a30d621384aad904710d20844b00860d0dd645ac1d3818d00c102b643984b9044618d42de8c1f07aa10840569312852318d41488b3b10392b5e56b807e8fd716943f580e30aa62dec2de894f0c3e153c25c8b7104d20fbc02184410f8632fc7ca4b7b8fee18cc60e87d68fd7038c2a987eb129e03f25b8d16f2182556c79990228fd71fdc0f587ea95af163c3ea4acb82f20fca0eec1dd0b5108e6180835b0276154c21e80e326161f443e990c322da05d461041dd822a08e40ee92d9068d077608a823901de0d3406e8acb2106234c2f4826902d22c8c0ee890c95970d3406e80ef171d24fe1bb8b2302a108e611c80350d22275226ed09b0a9d08e61a6813b00f203bc06e8c2d171e1c9c0a841ddaaf6559a0d7d09b0c3d050e110890a822b16a40ee811511c6050c2a981af11c6037440683c5027a154c11c8b951bf506be46288d315ae148a0a1c8b10ebe24fc31a88ad116611d40a1901310b221a48208acb09ba06bc21484b90d5214e472296931dc24a2c6f3872f088a11fc40e826511ca4d1440941dd83ba16a23f5c7bb00ca056c3e188e520665a620eec11511c60d342a983c503ba0d1c88080310fd645a482f806d0ada2c1c5bd8b7083bb0d340ee80ef01ba461c61941dd80aa0d34471813d01ba305c07783c50aa606143fd886b007230cc2ce912d08de2ee40ee91ba9867161c93c4c27845e2f4a49fc8b10a461d7a08ac07902b224fc180802b0aa6439c44f93730fa2190425c87dd022a16aa49fc8e3046e24fc03f87d322da309c1a64c2d81de241406e80df0889309e2a995b89843214424a47e58b7a21cc292822309720fbc220858f0fc9307e43983d50a4a307625c83ef088232d22c7c2690c6a437487687b720460a3c81585890b1d060e0c18c1b8fb640cc94d80b4983308840128443096647b48d3801122a1275e49b838d13ad305e4718159078a24bc76989049827171c5d780e498232fbc5f8864b1b3d303e08583989587051c8b448a39b5235944518d94885710ac561476b8266170c1178ac90bbe1dac6b44b7f8ab22dfa17fc75d0ebe238c1e286e505fe1dfa4d5c8e30e520fa44a989aa981b04d469f45b59a621bbc69041a7807216d40d34c0b8dda2f4a603c72109da44b412c4bed8c92171c5f3d609203a5a025f2c2c716f12f86a4d8e3b2765105620a948892bf12e423a895f0a2d256e317863f02892556430854e92a71bbc37a86ce8953255c4ad84a3093a12a44a9895529ca24225eec67d0b611546376855117a7050423a8e3f1d2124ce9a386ed0aa224ca3b3c767111d2f3e06f840a8c2b456ca6e4415825e542420f94e70d4e00e423e833308c6185420a4bcd81be351a5e5c6171716) (q (ReplayFast.packedGroup 6 0x162030c07d00ae1804022856d092605bc932825d10ae031c02280d511520fcc43d841b07e2153c21d83d5027601844ce40d58b86035426689010b020d342a183470b3604ec27040d5800200b4379852514ba1aba063c75f0fae1e645c68b4e818b033c5509158814b029417982e3008a080c01a80c72ad50296068807d256e44b417b82f305c603449de8035008a520c20190a50b3e15b436480a5086a48cc90380d50ea2051406b87950f1218b40b580c503564e1c35f40c5808a1d0417180350806167c36480d10ada44040a88049072e06b406286be82d71b9c42940d7a90600d420193bd225a167c068856d05c61b24052843501aa035c877917081af4ef417b9233086a00d4201912d05de012436c8b73132e0ce42358021035a06ac1c7910102a10356022866517cd029617b82ef05c60114024843722ea029423680d3013218648c281450ea20fac16740d1a77a00d402293990afe0b8c17782f701ae19949e683eb01a233448968597088e035421b917500be05aa06ac2e3008a0bbc1f5866501aa1d342b9885081ab0bdc17982ef05c61c92068c2e3008a0bbc1f58035279a199417982f7277a034439280450cca1d342b982cf0b150346171804505de0fac17980350092015c068809929460354434816b828a15ccb4082ce81a30bcca5180d081af065402b87510afe0bdc01a9399277a011402480d70e325314566814511da0bdc17982ef05c633442cb8447086e18642e7917501320294a7b876281af15fc177819505f6015c3a8804522e2035c30c8621028a05ac8a540d7808a15fc17182ef07c6015c17b93bd086e537426384c5165a0d8413180d7029e12d20cac7510afe0bcc01a9399008a1c142b2821d225a164c3cf819501a233823cfc04525291c163a8857f05ee0bcc17782e327324ef40228705043a1c9694a96a48e0b1c549e8457fa54a15fa350c75f0fae1e64a5486328aff00d49cc8045009220f42bf87510cca4f343848093008a1d441f487b917362e1c35084a317211a86022875107d215cc29384c317421b6435091a10e4915fe41e88e3006a520c9cc93bd008a162c89a889d092605bc2648ab50afe1c1489687150b26166406b8501020a1e4c03683988f270214b2a91dc8e0b0124264929d008a22744719399028a1e7c3c982fb04be14040428103035a035a2bfc04909924a7401a93990b124ef4022894309fa1c143888715023a040c0a2857f0c5e1a2c47d8ac9069d227601a9483273201140b484c30aca4d9421b84fb09fa15f438885a1113a033c0a7931117f522760248021035644040a7483da26a20f42c5889b8e32531490d816e907b3fdc02283470b523fdc9cc85892906226c493834d0a86227440694d9225a03f441e909a913b056c11d9023115a22dc43391810c1e4d6c2cd81690c79226e2c48057101a011455187098e12015c406863f0b5121b641e812710e921a62618437263614dc2b286210f561d22428c2cf043920f608f812710e50c06022835b0b560c040908495808a16ac3208301295212523f8c7f1136a270425389188fe31fc44db84a1122d1fc624d849912411faeaa986e28b83154c06e802f0b7f11d4568451b878a053c49745158e62110c2a6851a88a30d0c1a48a4483bb4c2c3e9916d03b91116354800b0cd91036206881d10091036228840d088a276c43b44458cf612cc01c905720ca14544718251028e1114034892d0b86155c3f883ef087e21b228ac67b0a2a4f8c2224515a0ca047433d888f110e43743db90130b8610aca4985f90aae41942e988cf04da041c21e895b17b610da270c08100c310fc240853b09661f343e988672926410456085150b7e1704804951d09c20eac0309330881b103403e444997a22d62206c44920ca1fac04b8275107a114423a840c907b051c17d8b228fd7114423a8169081b11140a985f90aa60374a1a8ad1005e1032224c45110ee20f43f58448907b015c49988048fd721dc015845100ae2014416843d04763a443ea87d10f6e1f743f58265254200348e084448fd7025c0b487ea905b1de413884d928322cc4886481d80ae01f23ffc049226a4adc559807c8fd705448488c2c8ea72a4c3a98a908fcb1d1c5df46eb84761baa3f0c06f092205942b781f9280d1f2e240901b0f9d16be22a8ba88b2b365430091e900f913368f48318868b086c372823b20ae1bca105c4cd086d023604694dc83870d140c88595041616bc68a81c2899b4c7c3d5852e861b5004168830d05610f4634084cd0f560f4429747ab899a4bda3bbc6850ba2323a026c5bd00991cde36c967c8dd701fc8088f3a8cfb08bc3ae41e98a9a07a2026c6310099148e978951888ef25241578f4288e72c7431d433788ee43ec291407d80fa0c62150c4bd030101f603e82a122620cdc239832d10461ccc5e888e316de168e49581730fad11ce03e8b59054301f423984df05420cb4213802526161f4486181750aeb157400587d689bf21d45d888c485430154150807c88e711cc2c7842727c20cb2239c4df04f20a9c02a952d0b4621d406e855308ea04dc2ba867d260240c413784728cfb234c02280ef0ada1abc538906d119e4c84545873110e2195438b87768b470154150c4df008a168c09d80dd0542198c23a802b139a541433d4575808a03bc02a815913e627bc2b6906d02d2) (ReplayFast.packedGroup 6 0x1f4442c87dd01ba00ac05a921d000e16c43e7861c80e7015c9de8079008a01643818073018e1cec0278a27060101ce02280570eba1c0c9de804900b218540d0873a80db011c09981af008e01cc062806d0b4a00ac44080dd00b211bc02287d10fa61f748b680b527a6026c7df821c835f15842d280c500fa0164036926b25e25372039c0730b4903162d2804500fa011c03c805908de21b49de80c50e0616ac04f80dd005602d43ec907f20261f4c3718641245a071c04040c58b4a011c03c886d01ba07d42d280c5008e037402c807910da11bc8d7802b0c7a03f490e92010f6903162d2804700b201f423d8479277a01e4436802f11c610841fa820f018a055c2ae8e4909b903162d2805908f611e49de802f11c60314437862925e252a40fe40c58ac2392459f406d8b4a016403683f5008e169408e802f11c601f40a5806d0842031402c847b08f24ef423780dd0056083c0d7921d20fe1f4c8d141af8296047447e86291c9206ba107c0dd03eb00ac02c846f008a071c04087d50fa21edc3ee921d016a45cc31440c5a77a011403e807900b211bc38185ab06020374015921d20fe48b40e38a6880db169487285a500b2011c08e802f11c601f40a584f500da01e48d7805908f24ef435384ef023a0114025843708d60d7a036c07d006a439410b8045038e162402c807d08f611e49de806d0b2e158434585a9018a0f4435040c5a6be0312036c045038e0164237802b00da07d43ae85ab05a648048ce41f58102426c3ea955f125501b620d87f707a618d456440478b4a00bc471804700fa3fdc1a340478b4a00bc4718047068e015c01a93bd00b245a41b08147089e1ffc4764047805e238ca1a85a500ae4ef402c834f118a01b4357854703ea013c23c847b0a4a45d421f848129ba011c43941f58d5e01141ad81ad0b861bcc09b934f111e221c86e94932042205c292406d80ae23142d280dd008a02941ad834f006a4ef402c846f0092289caac8bb920da1bcc2a9820f10e6133c07b8169260211fc230835104ca11f4355806d0b8608549508323030e553c0fa81c4841f0164237955b15a2223c44380050f6e404c94f8e6d2099071e110867c832301e4350823b060101b640f84aa80971a9c6234031875e5732017c5a5000700bc19d8059008a00c4025953f006601b403983c5041e000c10b83470272087c2b08abb08f214e42af821d264e0f4412f85d11d8a06440e3421f80b2011410f82f705ca5954074825f01ba289210fc0332a7e011452b8a6707ea064412f81c6842f012402794cd084205c2107c04b00e601b4a9f8059068e04e42b081ab25e24c9c2cd41fda64e19b20abd52d08bd01ce02285a880db00cc0228059253a45a482f813509ea13e40ab80730d2201b424a4073a2d213d4a9f8e7511a101b6022865f0d220514039855f0911012e02480450676106c10f804b253a187c09a9101064e027c12d805707a609a42e2924f159d012e022841b043e0f141d4835f00b20f5409c802b157606ac040853908761f5473a922d21da0f4c2d387f6806300bc018820f0676012c2168159008a0cec40e88d8809700cca9f8049008a016419d916920be054c945905700da01f4836844f0ada45c44329071221e012c92d81fd171a1552107c0450436415c0e0c22b043e0d6a018c3f1008a106c03e8057174a1fda017c33b032e00bc206807d00b20114024805720da589c838825b18ea415c887842d02b20cfa017c02f00b201140e0929d22d200c427c808900da0cec0cb80592c4e0e64198820f19c1070602284010676065c12c833b032e220a017c231100a08fc0c485c3005e17e44c6821710321f7406e81c085a700b440a402f899208c4402823f032e0cec06e80ef0d4a04d4163802f10ee098440a8a230faa0b4c16c96270f6e035438e86732bda2b7a118c05707461324118842729ba03744d7887708da2d9c33d446d8b7610f61128189005e0cec58b87d50fa21f4c3db87dd22da085c5a9902d0646026c0ad8c25022d08c61d1843d0462065c19d80dd01de1a94163825912c10e8e02b86630bf2048c1d1843d046233721d1c5f906762634890822508da0e8c43b446d80ae198c5b687b70faa08940918b9888d7015c8fd886f0e06426c1a7442d827204f43794401844e08c41ad419d8c9e09c4733809720e601440b38cf2817b0b1c09a802f046207ac06d8401017a067483f80092929100606d8809101641fc3e48b53000e53521ddc5410dc6057c35c4397899e05a40a389b9086d098e2e18afb097250ca101d0d9120906b62e9895a801f003c21680fa835708dc28641958fa645b406bc55f2a91034622186390c210166024803501a2016406b91692766415c89a943503560084081815281af01649cc858901a213341a38045069a04ec89685a9101a08ec03f87d322da1f4443587d521ba065c2e185df0aa604ec23a80dd0bb220fcac840c789ca16aa062c5c321bd01c602280710eb902961ad8223118901c63af8401096d018602480450776451c0384059806a0ff4068807d226a0294024842100b221940b4806080b3011406880a5226a01f402b805910ae0974210803500921de406280c681ab03545158b51094e2d1a06ac0d5145212845a640d58936126451940c790da05445558aa9093612644f2964f155d0166024916924ca))))) (q (q (q (ReplayFast.packedGroup 6 0x13140729165178249f408e8bd717c652a45f740e5a076171c556864900062fb45528c070bed00061988d41000600046808d0f1a16344409294a880030cc481d920728d6171c324941f0dc2144c0008649154a4cac5f687810efa4eda000c21b066242bc81d946b096219242e38d4106a2507c39780e50002001c04087cd2026219caf58d230a8e59e2072d41f0e5e0ccc0728d7b2952349a072c541289a1f343e9886722da0394691815f24aa14621a8d03b096235044638d92866716441998d7a868b36742c88d948667151c072433197d640ec2e38aad0c92000c41a8a9b14ea15bc41583310126043c1998a9f154a2c6438b862504b200ec6f243338c92304c1fc90f886632a6c29c8aad207620d426884b10c92171c2e9803d0662304c608960917c61cbc0724331802a19242e38beb2076269420143238f9e35ea096c02b02590a362a2828c8603508427d419388f611e402591dd0326322216cc2271a910b4e24087e4851b1cc431780d085070bcc028836a84c705b4a9742318532092c118425582d22c8c3bd8b75012d085626781690a6507f631385cd0b6d06be29c937282e31d240b681fc81a3273c4d9845513b102f632882ae80e30c9c131406d93ba1c8c2a28fde80c300748ca83e5041223d41be884a80b3295c199402f883e015401d81711709000e030805700fa000c097802f253a05244b984c90be2266406292c2805f018402b807d2262019c832805909de13d4017899111fa1c0c41d911b18aa213a017c0670676018402b807d0822016423d847908de44c4068802f00b603bc038806d042a02f2068c06100ae01f402c8003025e019c45883f31076391497896b1264e1aa2001c06100ce034402d800306990346033833b00c2015c03e80d1035e0954208805908f611e4237913101de0d34017807100da0a0c05ec0bd0e890a0e030805700fa034402c81af04aa019c077833b082211ec23c846f00e201b410ac32f005d06be030805700fa034402c847b08f2419427c913100ce0cec2ff85fb0b2616748fa95ad2be61e4a02cc06100ae01f401c93b300b20ff42c98599084a54b44198447086e17ac82b40d180c2015c939807c818b54b42034061807244c4033833b20be021c030905715d603449d9846f035e49241cb8b07018a03bc10a845d0bee14e42b785c70506025404b803d02b603f414682d31d9a02f46bf42d385a63bac6a081b51dc50b4e07e82d30a1e0afc6ce42d3840a533c64f8d94851b3ad47b08f5d057e3d320e9c0dd058e28e419e8a4903a6292a10ac33b0bce194c21b83e9181d06be06893b320ae00e40438067067606bc2f3843709de054a0d7c039010e03449d980670676117427a8152818b17b42f984f90189064e00e819306d5039621f87ca81a3415c2f584370072021c2f8845d09d617d4575913100c2417c1028067067603445d79609207a054c07282a72bbe2b8457640d180ce0cec82b85eb086e17c422e8039010e13ac0a990570bd610dc01c80870be21174275806706760e5c083856f0506025a033c039298600e4471808700c203447c788f902a6019c81d88e300c203447c7865308ba44c441a88f90b8e06bc3c0937b175e417c44a820501ca03bc5ef8c9f189506bea0f96091845019e471806101a23e3c329845d15ea14e422d88f920be44c444a8205106a3d0c1418095012e2524033815b035e3afc10a84b306ae35c2141c653231a23e401c80872262087cabd80932ace09dc00d82f105ce054c08d84351109087e94a808f112e0dac08181db0041018601c913522e22af4211806081a31d4447190570072021c82f9131040a2254068821f1f120a0c32485e70be617c43a3843727662084277949b08aa3e1429d89948507087c82f9131112a08143a883e908ee2f840eb8243877a5a0210fc8e320be00e48988895040a1d4404384af07d2087c118d4bf02a50346471905f2262225410287511e86180431c80d11f12032c1f48be1043e1f147868476843f1d445f080cb20ae179c2f985f1086e208422a82431e223192068d1311e86180482f80d0843b214c19c83b70131085e2468094842b3c2c6b692bf1ee5083e990874f03fb0ef404b40d181fa03447c641f586d601440b7828c835f3ae464f8d6a834316546cc4191a4560a0c572828715f9058e50f8a190c06286a063cb050eae2c0a062c9a5086d02de21f840a813b526ca39924280e719648c64071806a187c06d82c7017a0894511824f0b5501b601a835f075247ec99f93270875013e44890e2808f2ddcb1540358b4a01240228059005e238c023806d00ae4ef4039804f006a052ca6e86150b761aec17b82e511f6055c0e380e91a36037409989f10faa12043db80b7109d00d6099804f00e6015c02c846f0056031c3ea87d10fa61edc3ee916d006a037405a800d00e2056c0b48b8d02f901c602b86e52b6a025a01ac05700e604cc06387d3208245b43e887dd005601645dc804f01e200d403c846f009201c4871823b01ba154c8e09591175606145e9809b013a056c1cf81630042025c3f992ad1062065c165404f80e6015c02c846f018a013c03c886d00ae0164237804901ba00ac06387d10fba487431986130476154c9278baa818f01fc9a38344818b23ec5d688fc809f015c02793bd00b2289c03c886d00b211bc0c8807f0f9a) (q (ReplayFast.packedGroup 6 0xbec0d08b23054634acad887cc861b04e432b9489035e40e40a48893061a15bc19880950126056c6ce8da704ca08f46bf8da9246e5a6c30743319b3a005413c82a71a822fe46d3831b12d234aa18dd4dd2d3e4bc43258402861b05240d7813929d606846ce823d130504e60a48d410272359484d824f9b4e06be55680008253359400081a70bce0c3418d8d41025236842a68437049e11540d784c90add04a66b28001061a0c6c00281291a221cc43a389ad289e24f2094c30d1aca000418d8d4103a60cc40d0855902521cc43a380d08663069c1868d650002179c18d8d41043601fc3e9916d29ba34ac56381288637074c6d7800512ea3462186cda9034e179c99381a71a82179c81881af08aa00040d08559049f2684a278934834f069c22e41d383a636a2112c3cf1b51088e08e822504460682112d3270bda264a0d3c005034e344a111c1371a81069e00081a70ac606846a08d65027636a41e781d3205247920e9c6391b4d069e6d480011b4e35946a083cf000218e43a381a70abe47945c841a7a0b20fa41c28760800319242e381a70bee074c00041a7800a000490c85c7034e4c9c5e481d38b8e192454d8bc71892233cb0441a7834e1c8437480011a8248640a48127227e19242e38baf2076102425881d30bea088c1f582dd2561088e90c81270c92171c5d78d652c2a1da410282d906b1074e55282531b2a03f45cf8986834f00046a092190292049c89f83308293001468941299302368a058d2190e4d00c617d8167076a025a002c00503a602c401880031acd02c60e98003100900c605888230062019c81c8aad0cae4814127928906760684a5f880102920c3400a912104460f9c0494031904602c40e980051b2e355c9ab94eb24e606240188dad1a5a30346a082c7044a0f24193812906ca10c469a40b189ae103441181d3000a000c153905720ca355c5fe824b15e600c458382c715d602c46d5865111ee112422e89d30ade03bc2bb9073174502c630081d309ae000c4118d57000a415c1258031058e2c1c10d8d81016234b45e881a683a700142e9831b20ae074c0d0836d049600c46a08b5916c209b46d38d7f281636720e9c31b081a415c10d800503a618bc328864d106a35746b08f6b0b861bb42ee88ad1166524c8208d631a8209544318d2a83a70c6c206877920ae00e40438005054e116c22e9489082a0fd41b68823049609c447b8e67160e11245dc844f0062056c4e9803d00a215bc2db8d4101de0f643a881d31a9a428415f8d50882b00146b2831b081a52243bc80390806429422e9057010e00142e98823049609c447b8b0715e61124018862b0c4e274c937878b0f0e350407780dd0d5a1bd42289095058e290a18dc005054e00e46a0803506360db4a75806f082a194413888f708ba5874213c62724ae429420144159a8200d41b688230072021c2e9841508ba13d42758b5f086d10566a0803508760db4a758be10072021c0a6882308224a348908005006203bc18d90570ba61154152840111261afc27c839886db00146b243378e6e52b2111c08b09ee021201bcc0d0fdd00c6aca8f42800b000c0188d41006a03bc00282232ada054c12a80371b26037419b889308ae35ea19bc279106900de0028031044655b40a98255000a350401b8d9f174a3e2201bc031000a11d46a080dd006a088cab6905d01de09e401b8f8b078a20d47c588931b0212045378a5b20da1bf41bf836d1502291c1a48a54806f001423a8d410aa6088cab6811d006e09e49a7888b10d610542a58337090205da19bcd6b066e360a20ac0311a8200d4111956d023a4d3c445886b02ee120420a8d7e8447109c002c45f0062350401a842d286a355c6a880dd0aa611d41119065028e34ac568809f2ab600147de888f1aa61edc89f902b1ab1117e0188d41085a117ca1a8d571aa2356c09b84750c7e1bb43b3929888bf00c46a082791e7a0fa46a0872901de0374b1f8a628063350401a827901de00c46428bff2ada50d482e944f1e7a2ef2018c03920ca4a340a68d2b224203bc6a082791b4e35c406e8327078a09a45298031147510b613c8197000625fc21644578902246221dc98f1a82116401a442d885a09e4a648197040a271c6a041a79b3e10342bb80ef034e224c7f28d80885b35042169065028e1704695442d8006065c213c279296504a6094832709b6160a20dc22104d2106a0b0c0bf02c1108e20f840088371e845c944018986082c1e887770801101e261911b16ba11849494401a2b22e2c177874887e3588c55843e58a7a0be21dece5b0fbd0ebe7b38f691eba3d3472e8f430b7a11043d940ab8b8602aa0e3c127130902960e380a4875b0eb41b782fa8753416436194730d96283c3378a1d05be1d643a58a1e827f04d409f8dd48747016c0718bcc872f049c40a4351844e3c7a199c0350c75031e063876f0eca2c920d7c0350ba611646d28a75006a34ac001833327ae068468984b9035d0cce1a883331b390d8621a90d70f5614da1afc6971bb10d6e1f7843f25e90d4608e9065023f049c08f8d0086673504695815f0fd50cc61f4900c85b3088416c4001800619242e3903b175e0cc4000841f2726115c2338333132e4cac10d8d411a2636747318d2a8667107c9c98467098e52b46f192c080030cc432485c7175e40ec6a08001098e) (ReplayFast.packedGroup 6 0x14bc5c5840721620fc4077856324860e3438e40fb9a82321401a40c3805a35940b580c31a8200d409c80dd0056346c09987d10fa61f74435916d27a636bc07d8d2b013e421c8e0846f03421c6492140fb9a8200d42b38de70e3e11fc0bb81a0818704e45428bf717e604e431a85bd1a8214142ee85db0d26074c0938d2b00fe1f543e687d3117e1edc80989750836426c99b902b06560ca41e783cb001200340c6818b03e203ec40788a50f7e20dc9f984bf0906057405080c283a704e431a85bd0bba05ac19d8d4101e2346c09987d50f6e25d420d909b266e40ac1e583c328e2062c40881f082d7350409c800102d659146d3963f0dd5070e6a094bf006905ae6a08133005a0004002825f02d6053c494416b9a8200d4016816a81f725d41e183cb04d2171411095410c1a10a403f87d50f9a1edc809821120560e9c00688ef01f6057416d41af85c60bbc179932f097505ae2b194bf02d23b84abd93e5012d00b6000802d1b49047e32881a6802301cc037865104e211740088096805b05ac2068aeb02d609e400281af023e00b46878ebb007a350411782c9064500b608f81af02d610345fa8da717f235fc32882711a8200b407e82ab048a170caaa8d70805b047c0028d131afe10fc1f78141096600b441c411f823e36720d7c11f1b3a0014689816b1e4a16520b5c0051a26074c13881c3035e07e42e1829f0532047ca3782650c5e08bc0ff81fd0c5e2324a39949b279a140c27d8943002a008c08e84b102d6024c87b839102b622f42da41ff83a609c40e18001035e07e414f82990c5e047cb0c8b0d28de09940fec22f1b5236740268b4111761ba484241f983a609c46d341d3835e350401a86511b4e047c6ce81c31b52350401a9333035e35fc398811f038619443a3809500a2000424084932cc658645d441c3a9d616920d7c5a5023e3674a75811f15d6224c0d38d7f1b4e36a4398863105a5069e22e8aeb04f20a9c03794eb04e2399cb0e8097002a109a0cfc40f0671047e6a08035033e2bac08f419f9a8200d40d39419033d069e6a08035000a09c404b815b02d234ac0d384b9227e2d8c68c41a79a8200d432894bf105a366a0cfc06f0ca209c404b875108ba00462908010823f0004076811f0272067c0028d131a8206842ac86ed184d067e22e85671b5104e60008da4823f00040768da50cb206840028d130c5e099c6d440eda9d652fc2b18651080100460fe84368003067c08f8d41006a03b409c8249000206846b2821b029200440e18da0802326743ea87b70f9a40ac00892691b39067e0028d13023e350401a80ed0272092400081a1000a094c11182250ace067c69584b904360d7a0cfc16920aa3b82076c19f034e350401a865700de53c46a0803501da067c0d390390a72195c22d81af1ab2047c6a880051a0a04ec06e802b08ea27345688d531a56032c2b390310fce2c8c0b4950521ae05c46ad815906de0dec2098b88834f067c0768d41006a06bc6ac811f1aa200146828d6505b226743ea87d10f6e1f7411a902a833f05240cf8d65034e09a408f8d41006a00040d08221133a1f543db902b030e350401a8001225a321c2ce803b119a240caee901f228e43648588b291442128459341a79a8200d40d3811f033e00040d08d65000a345c110835f097202c469541c389660d7a0d3c11f1a8200d40cf800103423594896846f1b3a2ae40a4419f9a8200d432b8e41023e067c81c856f035e06840378279000a0a9c385912d2b0e1ba438787970e2e11bc2dd82b105f607e40d383ef0386110468985bb023e350401a81af034204ec0ff843317e234a4248953c838706840028d1708720d6c6d041a79a8200d464380051a1635ac6be822b1305067e6a080350cae40e403780cb0ace390495b870b225a167484f94fb091504e607680fc823f03b407e8d41006a047c81c865702531dd4385411f9aca350401a80010272074c0768005023e34146ad89771ab1047e09c8d41006a0004002912d0c8e33442ce803b24621ea48d781a708aa067c9788e4929ba30a408f814f0252070c9c2419f8272350401a8d65000a1aec5ea819f044225aa0d3cd41006a1ea4918859d19a2069c5fc91f68273350401a80ed0ca615a438a8c4d01fa44b42ce87a919dd03b6076824f2c161692076c14901da169409c80010342359411e909b1b4d04e60a485a5049e03b409c81970ca606bc0d0830d1f12352c4c1430d80de1c5c126946707be5a1c72085cb040e0c747c1424f800a344c11385a5061a0cc46b2806f049e195c575826301da16540a0802d027202043ea91810f6e0d641268d6b05f61a245918ac486b3065cb4c94f0866303b412791e70b2908966a08d65044a04a2186c0ed049e16541868d65047a426a186c5a501da0a8e2b79038849f35042d2824f1aca195c01680ed0272065c0d79039034230046028d7500de04ec12694f1044e099404087d50f6e15bc805899b2b45093e2d282790002369a11ec13b1a8103b62d281af1b4e00140768d12833f35046b285e7044a04a4a6e812681db03b46b28b2f1a8103b609c8d71000a344c01685a50cae01bc0cb824d29e209945e194a329d640e471d8589047a116c2b18227246e2064403819f03ce0fd457583f929da2ecc07680d4847b093c2d241398b4a052411e833b035e04e418682632cce))) (q (ReplayFast.packedGroup 6 0x54944826f00623094089426f84de0a6c32b90d10a46536214dc2310cae024c0288257054509be11886570126014412b824d00362ab40378097008a0b941378cf90536081c1588371070d0a6e35a8747003a00540eb829b070206fa137c2e50cae024c126801b00de0114a99967f0e16081a12bcaad008a0c3431196870e2e0f7cb1c9672846309bc0b3809683fb30240ac86b5126107ae8ae80ec83c30784ab6408b810e370404540bd84e202f20f0c2552bfd060e0bb815082db47a4009c01302ee093c000816d119e025c1328093002a022404381530462037ca1a825704360e0c1c4838d06ee047401e80ef004e0b4c0c181eb1cba027c0b58f49031255d41f792088307009c0f08e5308ea170c0c141e1804e233c0b58f151902241c491890f122607f40ae818b83160782169c0ef00020b4c7838f311cae154c56a8911121e244c19583cf0df10b4e07781eb1ebe170472f41eb800207ac93c401382ee093c000816d119e025c1328093002a02240438153286a095c08e803d1c8a009c04f82d31dca3b3c754851707de062400942d385a63a8c74f84b90a2e1f8c4af86890dda3aac89f8eac85a7027c01381892aea20643ee87b10a2e0fbc764416d8002037c127906502da03bc000824f256e05dc2828153067650d40338b5922ba415c1c6838907060b4c22e820505ae4ecc54e91590d7e2f8434d8ebd0ea244fc3c286c905c209dc16c82eb24562854179c49714250bae23a8f5c85b329e45088a73147a48ac0e886090e710b5e22e92b721620b5c29686170cd50b5e227812f0a5e132c23e869d06421e9492987790cb90b4e0bb8153049e415c1c1838d22ba2d6419d8067286a03bc95b85670a4e148421b82c9177212b43bc85b71566401c047882108aa18aa164d05729ce4ecc22a8ced17c20aac5b442c180de422c2e886790d0e2b4a155c91f12260a24484419f833e0e42127c2b30556037c12742b3a3d203ba155c1770bd106f60bb81bd049f47a400041bd849e3b8c12781bd1c8a00949018516849f05dc8f481bd00f2054458a4215808a487a0b4c4cf086e05a46f3853706c2159c1dc8ada82ef033c07dc1df0e4d03de72a82b31289033e07b817716ce03ec13a928b042a077c2678169086e18641b080cf1f7e046c12783ad05f60ddc07782ab1216248c4898605123d0aae071800084e728c45008a35144a28dc50683ab0d9a1db4915873481f705dc13a80f72516000410a921903be133c0b48437230a18641b080cf1f7e046c12783ad05f6051c1bb80fb01de4adc8ac86730d862e841d1890a83734adc8ac417782d2025a084c0df000103eeafa822f1b8503de08482732516133c07b816901f602644728051084a42c4a7340fb899e077c90c8273086e17340dc8169223a0b0413a81770436022c0a388e305f608b407d811b12b2007c16b417784ca133c21b85bb2516000407b847f069a0c6406e813708ea009c0bb8c1b10f909ce1a384cf01ee48640ef816900f2025c13a80a504e64adc59188cf0fce4564212868112ce0ddc887427380b6098e01a834c849f0dec8c941df8212077c03e816911ed077e0b4809704e254140288015099e447400d82c104c6077c12a8fbf023a046c02a803d008a000421b840f00e60bec86b874906f60dbc1ba847f22b242c407786730eee44b420186c312f20c845d081e7074638d401280630f861f043a18859049e2d5c9088efc849f0d446b9410996461f9c0848fbf029605a42678031023508f63408776846b233c999815b04ca1fba112c24b1975088ea5685f6843f08ec578413d827a2e0a108d2a9233d07e6a6581f883ff010c2a440e981de2d14b24925705d60b7407441fd813e009c1f78043180507e64308000838752fc2b184c3219e2f2a0d9c731241506be85e90ba831b449c284416b8aa616fa0a4d681174102ae11780aa813b04ec0ee407f812602542488273043d00b663a86db012900060008d95013a36740a4816b13050016a62814b0e1a5a7c053926f0e5900066a08001000a0524015816b0266020407787d322da00b47318d2b0a8e037455f818502963cf2016c09d23be368a000c005029205ac03f809d005a00046b18d671ed63504099945301ba1f543e687d321ba1edc809916d0dc6347c2648d550ed6056c2c48adf23963522002c149005605ac2d28d41026602043e6901301de15a404e802d000200140c68d63035e151c06e871f2d1106366a081490b4a00ac0b5813301021f34809809d031a1c7c6ce81ab1ae1063604e81af1b3901fe03f8da7000236940a4818d047607e40e181b3031a1f543e687b710b249643e741f98292514c6a041f189622bba0d9c18d00fe027400081b30aae36046be8d830c6a35040778547160106ce2d2807f013a00b402a841f2726118424780d30365074e3988a82838702746ce41a1826627ca03fcbf5029235040b5846f034201fa0d7c6e31a5506860d08bf90c2901fe0938d2b00fe1f443ee8790834335040a4816b08de02741a2418d805a35920b5c02d000208bc1108d6682230edc088816e827319bcb3d40fb82d2113204ec0051a2604e4117809c81871ddc8ac409d813a030c6a08035227e04e46a0802d114502760618d41006a158c993809d2b7e520204ec0c31a8200d499385cd01f6027426185630002070c0978617035e) (q (ReplayFast.packedGroup 6 0x1bc2dc801f0cb2077c4498279054e1d440538231008a023c14b81030212046c269820f01de04445328a5f14c228140878a5a822309e40888a0b1412281c50186d5074223c2088c91f12322474492810f8a22180c7f8410986ee00c2081c7510226449c1bc87a32c720be418f89e113da27e44fb89ff13fa0e7c078c6cd11e1008e00f865929d600640788045012a008c018810310462dcc0878297052a03bc0848dc502b227ac4fc89fd13c627b41cd830506863df4a38410f9046024c00f865908ba09e415394eb03be029c00c82310fc20b9460482c1086e041c4948b37185d040e011806f003e53ac00c8045020603bc084810e8207024c8328039020e040c0109285086d043e1308dc502b23c3c4f24023812a024c0ad8aeb003e196422e853903be224ca7580a7003208c402280010e66043c08e810701de042421b8139058212b499681f70806008c08881e7052a29fc06a87bb19ad044699683df0a72011400082b104360e2419086bd0f0e03f408c80b703a6044477541199c163eb44c18fa48223024405b8e28821f007c1ef873315d601bc32c845d04f20a9ca7581df014e006411880450002043c15890b702221e3c1c580ef06420be413780fd18d230bc0488cb28223007c1ef80930cb209e415381df014e08c4037963905f2046405384d30222083c1c983130f450466022801915d6007c32c810901de043c85b83df05621ccc19d806f0b7253ac13c843703ee12b4201801702320dcc63589e313d227d44fb81d103dd043e00f83df0e6602540498aeb0cb211740ef889329d6029c00c8231008a436414a810f071e044421b82c1265a53d400087070f1e1c4c2e8868508fa035466b80e318d627c44f7849913f5043e04980a7003208c40378045061e0b04103843700760694087802085a716f452e426f85f2336c67481f3196d04362a381b4803f077c00f8651023e09ba00fc01f0462077c5758893021a0b4c3a68019008a0004175832306520c6c76643299df23b4454a8ee6864715bc022800101c6151419196911f6d0c8e2a28893008a12040778a7a85d72bac08682d303be006402280010ade3bac071855f1fbe3fbc7d686ed248238a439980ef0e522a22086caeb021a0b4e00f82eb05a50ad602a82b508390b4e77b81df1fe6011400080e30a8e0b4a175c01f24e608c40ef874d008a0004575830d051a3bac2af82ea86371cc424085af2cc90c367f88e331dea4fc47db40b7808602da175c00101c60b4e07789148547010c21f8481081629f43ad8a8283a73bb47d78ff501c624940ba891f0f82180ca0740a780a20594049401f84f20a9c00f80930036005422e80a705461cb427a8402814f006400f80930036029c22e81df29ba15ba086c1df1fe601140008feb03e63ee2053c4350afa535c08d401f83be0064118815b02ca007c08682a329ba1174169811d029613dc8e5804501de15f471d845d0a72208c3a680010ba21a04575848f05ae1d8416c80a7166e074a16bcff31c6a3bdc9f88fb885a7537400c950d0432472a086c01f02ca006402280ef021a0a8ca6e82d705a50b6677a86311de5029e0778001014e35cc0e9c0e303a50b4ea6e801905a604e436142d7802a07dc20142d3a4e6537400c8231012a0b0414a829704c20c841c594c48547077c137410d808a007c0b281df00de53c4047810d04df15bc22e410d808a01bc077823103be1d3400c800129ba49cc22e924b058204e4361810d02960f6ca8685d10d0a123c20e81d7008a03bc0008ff3074638d44858cd727e25962086d4dd02721b0c0fb83371e1e1dc41d1937d1ff9007e0ef845d0ade13d400f801b25fa00c4022806f03be059422e856f09ea007c00d92fd081e023c01e94dd08b60fdc04384f3293608c43a680190002174433c82f907b60ab45d082af04360e8c0f38e35004a462c031401f83be11742b794dd08b60fdc00c801f021a51b4010401f82ca08c400c81df08ba15bca6e82c1012a132427a845b07ee021c1fa84f315d6526c3a68119003e09bc172808700de0a8c0a495e9232a0a5c3b8834b27210a8e02280011f1e04fc1d1821484df526c022800107b64cb45d082579c6a03f47fe8ef701223ee200cc2310cae40e4a4281df04de059400c82570ade2f0c1fa94d883fb134c8e84019803207f414dcaeb1d99006655686570462077c1378019207215bc0fe8c6904f20a9c022853900021014937969f0c960c6c91c86dd002a025414b8ef702921af477a8eeb0882010c5e741fda072077c13780190ade056c29c8657008a04a414d813303f90a6e13781df15d649bc81c80190ade01140778aad24e61d1c00080e31c6a074e7058e331c5212040e941fd8002029cb4a8d72814f388c0004019a9d608c4a428657155a01bc13c82a715d616e400c83f5014e000c0ac9247086a2692053d4eb04de05940ef8657155a08c4037801f014e3224227847d20da0f6417c86c1041e161200cc26f03be2bac937800304f20a9ca758031225a2ad400c80170206043c2018dc523ea10dc8d0864b0bd60cfc64e401984de077c1188aeb24de2ad4556806f0b72000c13c82a729d640e432b8045000207f42018159002a00649238095191210d426993190bee083c14b878f0b0a32cc14d8cd883fb2ad400181fd0c950a6e6349241185d09be0ef80930036) (ReplayFast.packedGroup 6 0x506401fc019007e02469ab807c811f023c00c804500020d349088542811f023c138801900ae0014022800100aa2394980815b013a02f400c800521d215c402280ef012218ec31b898918161d7a05ed0e9004a047403d87d322da410405e86e5285a1d7a05ed0e9203218ec354951d0c6d0276047814b099209c402a93012a5a00640028279054e15cc30a84fc8123001400c80dd01223fcc3bf8133045e151c43f409181ba157c0d0408f80f200fe00280190122052c0ef809d0cb600fc060808f0ae6151436381031161027600c809103be00144a64091803201f2047d369101900fe00280190c7600fc321404f853e4cca020c025009d00fe005877e80370c641a3809d0699001613c8019054e001403e864f04e2587405e81df0ada0114733941911ee1de4078926f02ce041c04840058032001400d84c903be09e41538045000203bc01f808f0caa04a4020806309ea031429196270522238c4e58954811f49cc00c8045007e0374002801b03be000426f80c127e204cc2ba808f0a3a233c237815b11b64782047c08f0a72238c022800100f24f7c4a080c10fa64fc48b6817d02b6233c2ba408f8436415c4a584de8083006c00c80030caa536409488e3022a132438a8501023a0064a6c801b0caa04a400183470032238c022803f01ba001400d85390992077c00080251ae61f443e990c322da05d40be815b119e0a442a7843d0b8a157201fc0190699001626481df04f2006415380450002180402b82710c9e2154b0e80bd0c2a10dc2dd810910ea229c43c875f1312009406f800500aa2394432889b111a238c4a08f930faa1f440048007008200fc3db87dd2452084c0598325011d001600080df00ae132443a89890d5210dc2e680ef0c2a124c8818813000a09842408a2a8213132421b85cd008a00640778279054e193c138961d0c2a02f442a8057003614e40ef800101ba0424087849322060014b4f826111c625044a5917527be1c443e98a3522da06141e0835505525004511410f80aa2394432815b1136238c4a0894b02fa425c9ef4109803221541a34103808a000407184df01de0682060c4450f31023e162826a8037040c26481df0032006c0a5808f014e011407780c100aa01bc21b924b083a0ad488492de81830114000832d0522038c2a3891a811f09e400c82a700ae09c43278779014e587404b83d902ce023a00dc1df04f2006415380450036059406082710c9e399ca0c8779112658740788491020f436418e84708183132400d816503be041c0378055018225c421b41078032077c0228001065a0a4407185471141006e26481df0032233c3968117003611a4733818d0521040e9ab842e817302e440640f180a6590a05ec2e305de059491a40b98016249a048c4912469018e0ab81730b1a21ba011c15702e621ba00fc093012e005414c80888033007c32c94eb03be0114000845d004609c404b815b0122018c011801f0cb209c413c82a72c3a067407e801f0cb2008c733803d008a00040ef94eb08ba14e41388279054e5874053806f07b202f40f380910032463c63987c110b21f3c7ef80b91f121ccc71440198046399c01e801f0cb202440228001014e01bc13c82a704e258741ec80bd03ce00640ef8c730f8221643e78fee812300645758fb5003e53ac575865908ba14e40118e67007a09c413c82a72c3a067476680fd008a00048c78e0b1f4a1ccc05c8f7680c73b8c29c81b51dd5008e00f8aeb29d6077c00c80450002008c01e8063023a41940488ef31d9a3b8c18682d31dd5024603180f1020e007ca75811d20ca2bac0ef8019008a00040818109021e04ec9f880911e59043e00f94eb00c604748328e210032007ca758aeb00c60474832804503be040c08483ef00020c3471484410cd10426705813b1f49040e0818e0d02763e9a083c0a700de09e4153823105f2007ca758659023a41949968dc4820700047f793f11c6103c600f94eb00c604748328019008a000433b86790ba210dc2588c69185e009409d8cad0256337a031c0450002037c031408f855e0ab4b39826080c701bc00c80a7003e196413c82a700c6040c011823101e20f7c156808f020e1ad418e83e4820f077c011801b003e196403180f107be0ab4047810f008a029c037801904f20a9c08190d90212041a087c20f224e1b8408d4109803e008c00d8aeb0cb2077c44994eb17b20dec08d84d127861fc2083c01f0cb2018c02280a700de006413c82a70406040a078c01f0cb2117402280a700de006413c82a715d616e4031905702064364011875103be00c40878097055a04241e083d90f2e0ecc54386770cf2174421b8107229a27dc4fe80f113fd043e00f801b29d6023c0ac81128207011400082b107be0f648308c9d19e231a411693be80c7086c011803d15d601bc00f865903be09e415394eb014e006411880450206025c0ad810f055e079c08882f92ce60c74031873320ca2bcc08387a3086e1b7c1074063800203f401480630f861d0c6b98e291c16388415f8dce822301141729593048a081a087c3df07b2327467a8cf118d23364659940b19c90426053801f0cb2042404b81df15d6224c13c82a729d600640378a3f13ce041c21b810f07b219dc33c85d0821f04e41578a7f148212642568a3c8213011483090d9055d040e011801b15d6)))) (q (q (ReplayFast.packedGroup 6 0x10c3af85a30242490419a86e50f86440c3a18bb50fed01c603580450002003c012808f0fa2430c779812100e2077419a815b0199023e03580450002003c01294411de501c60388fe701da3fba045c5630986082a038c06b097a14140078045000201c400f87d7291e216c3f4919111ed01c67fd80711d9e01ac044c843001d01c60228001291e216c03584bd238501ae0028e92809b04840d7401f8ca2022a00cc22707e5003e0078019009a399c00a811f003d003e0358019009a09c404b815b1cce00f455694190ca25874007806f000a36f46188e0d1ba2494c14e8e2a80d700640268e67002a09c404b8651000a023ca5f801f049d0136026807100d5013600c806b0112000c411800f000a011400094eb26ae3e2c06f804d01223a6477c81b720010246007806b0032208c001808926ae3e2c026804501de000406f94eb000a024474d8efb065e3d02048d1211f161d1c9d687311516296419b945515320f241a48a6514a20ec48224089800607ac0b6406b801e38c400c806b2cce093a035ce29000a006403786572072022401f94eb0a720114000806b013a02446dd409d803240e4002806f0cae382c01fc055119e4ccc44b803f01a64012048d48f10be226424084bd2c0221746ea4089808a000404880891c5a383c0f98e24812326c400c40899c16006481c8539000a011400080891c3e36e425e835702be372a044c04516420002026c005008a00047478ff51e6e0cbc776403fa23e492c1118b3880235064008400f801e00fc026400f8112003c714403f801e022400c803f297e38a2044c03f0032522400c803f0a0a022c044800f008a000471a94eb00d616f405e8091013902f600c8005001e00fc282808b011238d4a758045000202f46da8db9021a391205ec00f007e1414045806b0b7a011400084bd030202f2035cdd30a8e01aa05ec019007e14140458089001e01140008e1129d62adc703409d800a36ea048c15f1b9621346e3408b80de00141388e67012e014459a40898ea2141401f800f0032001422e88930a7201ac22186310e621f942408dc703d236d2035c005008a00046df8dd3281a383a01fc0190ca2196401f8747001e38a4719828d1c6900fe00c803f0ac619649eb86510ba6108a026c00f049e006201fc00f0032093c00c86510cb2003c0028e291b9e38cc71a8dbb1c4242442de844302be3a1ca8e400f801e112a01bc03f060600da01fca8d1466175c5484037944629242eb8a4c801f00642e9800f08ba01c401b8015010e13ac27a84371046069c5af403780e252fc0029357224253ac114804508ba03bc41185d300020254733809304ca0cdc0ad808f07ce55d41688819103640cc40387ed117600dc06d803f1f121b8c0028e64807f0b1c67d833d0baa293a01bc5c3000a391401b8ec31f1201347c7401f800a0894044400f803200140078e4500e24d5c32c8823008a00047328e9707920b1c06d9057082203bc1528a44801f01c49ab82290312007c0ad808b023a194432c85d315d6415c0768299012a00f401f83272692206c3f6800f098100fe7c78f8d1d7e14547c44019803200fc573834700e22034002935711c601ac1f9861f026a170c2858091046a03fa048c0050c3e0c9c32788f7082e056c37783c9018101ae9ab88e3101a18bc00280450122391404e93330b6205cc03588030da5027614c9056812302441a6935711c603cc4934091a6ae238c406823f0c5e0014022864f11ee399ca0c815b002a00f407380bd0dde200c2f088ad2026411cb544071800a2d62031c13100c501ae00286290c9e182a031c22d00e100fe00c803f000a024404e882301e202440318279054e001403585a30c661d7c3fb88f71cce1de40c4808f00a20be472083950436092c2dd88e3064e5014ad4406b81e2024400280f5065a415c12588e316fa05cc03540ff87a605cc2a740f58122018c13c82a7000a011413888f701ea399a035c8130b6201ac2a740f18122018c13c82a7000a0114078829104e223dc73396a301eb1de4047805105f2563c83382ae81e3001404ec823007201a2048c09d01e2024447140f19046027400280f101ea0fcc1e9861f0b8608b40b98123046a153a07ac927069a001431e80f3808a0cbc00040f1800a0114000892b0c661d7c19787f681830da44229013208e4d24b5481890c3d02f6229841715f2182a04ec06304f20a9ca0c8005008a5abc5ac403f808a0004013809d007e163c13888750a4a0064462800510e60d3c13c82a7008a00047e881750d5e1f0c3e3916f22da02f421291030de6049425c855303921ac4aad83c110e211bcb1484d903b2436a05ec84720661fa443a887312ca238c193822d2c6a10ac417815b0de64524438409d807e163c02280010a4a0064462800510e609e415383d504520624014887501c6010c1f792bf02ea1abc3e187c720661ebc8b69349064e03d407988e302fa154c2af86f3159a21c2047c2e3247500fe00c941909bd00660018346800b023c00c803f000a01142c5834d00020d1c47183c9129606549ef408f803200fc47180050006415c123927304da2f4458387290ae243a4047895316f21ff45b7834c811f1dfc3fb86e50de22f9201fc03f011e399c0a3824b2825023e00c808f013a077c357409d811e006443a809d0a4a011407f8000813b) (q (ReplayFast.packedGroup 6 0x29dca34856f0f1e013421b85bb0d7a532c077811d0a7200041c8821b04ba00ec5c28f191096107c0c3809504ca001488b80df023235cc15580b71bdd013600284d102160e4412e908d239500f600294cb01de008c0a8801f0ade19340ac8bc5009a113c3a88601000201743bc80df009e00f478c801d00fe0b345a4404f800a097442b804f01f90176002803b04ba215c07e80df009f28345198a2f146248ac0f6804e809b001400f91cb27b2224c12e885701a9008e01194cb0099013e3478666809b15a4077800118d62d52011c01f004611541ff83fb002a025430c843709ce15ba011c005003e008c8e593d90806224c00a8c752d0215bc07480e504ba215c02686710d860352026d41f2cba51cc06a40458b9a2c6a01fc67f0b9e507a011c0230cee1a0c33f8a6720d9008e01f801f299615bc00284192936011492b82bb057a0b7417383eb2d020ba410492d30045011600282e52cbe1a7a01ec005007900fe81d85c709ce269200fc01f0ac605b201ec2dd0412562a011c005271609741c989c2803f532c00f91cb276603bc1278005019e2d749218c15029e1c64a39838d10ae1c7200fc16d03f639d200ccef31fce38c42c88fee802300145f4400f945a28bc51b8a23146a28ac2838f0480170974002c01909ae004400590390a72003c03c8005008a00040a8801f1c8a145c23a87dd11164be200cc011001640e40118657008a599c00c8893155a03bca758747001e01e4002800101be00f427a84f7029e548c71d8a970d5a01ac16b403d808a000406f80110016008cb3390390032224c0378aad0b7203bca758747001e001409385390cae007c4fb89f913fe180c7778ed105463bf2011c00f00f200140a88ee3003f003c0028127008a000406d821480330044037800b0cae40e45568005007d0046008800f009a007c01e8018803f007c008800b155a01f4007807912c605cc0118279054e48b41fe83fb002e48bc0648542807b0114000800f00162ab406f807d003e032c0028069043a008c13c82a7245a130c01e88e30e4213ec29c824d00f221b4012842500e20fe4a91804f119e0e440ad82c320321fe43fd87db21860174059407180162ab403e803d11c601142128001001e013406f8069003e008c13c82a7245a130c39084fb0a72093403c800510da03bc9b28011264e17240128403279a48bc2f1848701921074356809b2496320c6bb82ed01320aa40d1815b07822a5c3dd82d50332105c035c7550ea501a60058aad00fa007c0118279054e48b4022801500aa49d2026c00b155a011400080df00fa007c0118279054e48b4261803d11c61c8427d8539001e01e4002886d01960d346b987d322da05f40ad8069009a214c10e88e5002a49d2034c00f008a000403c800510da35cc3e890c300bb001c03b404d80162ab4022800101be01f400f802304f20a9c91684c3007a238c39084fb0a7209340078079000a21b40128d730fa21f4c3ee916d016606141619436807b011400f80ef00162ab4011807d04f20a9c91693270986003c03c800500020cec444822b029e140406f85ed13c9007e008800b155a01f413c82a7001e01e4002801f00aa00f47268529086e03142e5804d043a22e402e814f049a1c8427d857324a20f7c1fc83910042422417094a280bb007c0058aad00fa09e4153803d0a52031421b85012a224c5201ec01f00aa0044002841d2726013421b803d07ee01a2026c00b155a00149258c8307c100f600f8055083a0114077952d00162ab403e8279054e10d426384c524fa03842b983530d7d007e008800b155a03fc2cd8071008a00042a1809f07de010c183948e80374e4c45c9333119e14ac057401180162ab403e8279054e01148c3912d24621674668824900aa031427685fc801700441a6800b0022003c03c80b880170044007804500d609c4000802500e6048403d87d322da1f4486187d50f6e01e4005804d02ae007c13c82a701c6006c2ad88b51156022427f9103264e153c2dd82410312402c914832711c62b34229855f10fe06140ad815d079a02641ce803d039a0172044c011001e0114000800509e1006e02280010022003c138807911ca056c00d800f00d60114000802500e6048403d87d322da038c13888e502b605f429c80110faa4374026815704f20a9c03c8005011202442619327144e023c8e484fd0b9a005c0648bba8123007c008859a811f130c9938a270b762102044c06b045e003a039c01100e3001431e404d801e0114000800503fd007e0228001009a01c400f80110112204a038c8cf02b6007c007935500d5007e0028011008a000400f85b1009b523c42d8743000a01ac0078045000200941cb401fa8320014008806b001e01e4314800b1c890046575800f002203b40de401180d600442de8005003e3914022800105360a847754011803e2bac0088ed1000a3914007806b008a000401285c305423bbc03980ed1dfa3b9c16c8af70155007e0088aeb009a3edc038806a80232bac008801e809b01ac0268071808a0004912800e809b2bac0028e71008a0004071806b0b7a18040078aeb004a0484026807b0fa21f4c861916d066a00f4049815b03ba05f429c855f1cde3ecc2008faa809b0114000800f004a0132035c06b15d62032035c0450002003c012827900d601c415388fb0fae) (ReplayFast.packedGroup 6 0x38d403984811fe501ce4df899f05120ef2023c30d1d9a373c7758481077a26f44df82890c72180c4cf8ef70f162712021c029170a005422a94cb297e004a01bc00500522e140078aeb239600b400a8455299600047a68043006e3d84a5f81691d6a3d7472e9241024a37c40019435075d00de0028aeb03f23d32014c00515d6005429c94cb000200a401b85670ad23d3475a8f611eba49040718df114d60ada01bc00500523dac0028029001e2bac00a8f6900e63d9c01b90572766419410d846f023a13d475a80471eb900dea65803680e7532c0018037800a37c47a6800100e2093c01b8f5c80e300147a680010ac63d849f88eb4809b57bc2dc8053012900a600294cb000248ac1028aeb005252447664029a996000407e8029001e010c0268071222638cc31a86391c6238d4b058e291fa2373a038c005000248ac1028003292201be77a86351de50136002801529960004102922b12a211542bc4015800a532c0008459083e005435a80d9009a01a491584a880d30014648404d800a532c00a80d90d6e1ad417a82f108ba003c01d804d0ea219741b5807300c201c2026c005002a324400291cb00761164a65801501b21adc35a8677083e1174007800119f232cc67a865319e201346179065286a1bf4b2b807e809b1adc35d80691cc207c42974015800a1164007845d083e078c09794cb00020054001865300ee021c02691cb00de064c71a8fff1fd6093c60c8ff2809b00143298001040a48ac0268e351f723ffc4ab84a9077a127ca4d8e3d092e2842026c005000248ac102865301fa01344dd8dce809b01344ab84a90be641640634087800a003c22c841f08ba005432980770c5e532c7b58f691e9a021c449831b1ec1021e0028f6b00024adc75a80e30abe246c0688e3d20c231c203bc74707a205c2037c005002a1164007845d083e078c09791cb0326194c323803b299601bc03f88dd00e606a42f980530c360ec40304073800a01da037c005001e117400a80730ca6191c01d94cb203e01ac037835d00c24ce4038c5f30c3501361198946807b00149158f66805b42c495b947e803b007450a4021894a127c584401d85e6284200ac00508b2532c00e800f08ba1974010801500720fdc63a809306d6215c12e80eb0e3a1e6c3c6802d28d201c2016c2fb00790086002800f00e61164a65801d08ba197420f84032162008412d905701ee00b416f82fb12d600f600280f704b60004a34879b0f1a16b45a1402da9d225aa010c005001e01cc22c841f080642c400e802d012602541b581db05c20084a748c7f010e0132016c005001e007422e865d29960004029803d05be0f7413b8097005a022442b825d00e225b48594089800a41944bf814702da07d2038d4f5033d00f6002807308ba197409794e905f200b41d8808e805b001497386a304fd0076002800f08ba1974097803b239601c400e8073007a53a403f8089005a014c47a82f906fa0e2c047d5630f4a0efc04b408991ba119438f80a880ff00140e2884b031e0daa01ec00505c20b34425836a803b001403891cb00761164007845d083e078c097801d00e600f4043825f00ef560c47a836a807b00f415c8c7480e70014141403d85f2014cabd81e518fe1b6a00ec00500e2472c01d800f08b2107ca65800105c60b84858836b003a212c4818311007901c600291cb08b2107ca6595dd20d642c403590632996000401ec0df007901be002806b001e0daa035c05303aa0252034ccb319e21214672405d800a3ed411d8f4c809f38846e78e291c16154c07182b680473f447d2401f800a0b8417683ea8033262c1218096801f001400f801915d6224c54d90cf0046532c00080ef01be013c829946913be1b2ca3982df2d02097442b800f1419013ea65800100322bac06f80ef003e224c01e404d84ba215c4b5403d9242246c24e89188047006400f803908ba4ecc832812f004613bc9468ba716960bdc178816e804700148328019219e415ca2793b308de007ca84947f08ba526c17e94cb0002428c30d8ff307460004011853b056e3ee2011cee913463eaa00cc0052996007c00c80031042415ca8493b320ca1de401184f504b615bc22a8039000203bc5dc85b7009a079c06f803d0ea213d423782ab0f160dfc31581c504ca061c013804f1f4a3b8c7e88fde809f14e402781f31f6a3b3457f8f76809f14e47f78eeb15fe2bd2026d4cb0002542483293b309ea01342b787510006013c7d28fb51d9a2e947bb404fa0ca047482b821b000614e40218c730f861f0442c87cf1fde3bac7ef8b9515e90136002803d9eba3d3401bc1f31ec1008e00284f508aa0004a1a8383071a0e240778205004600dc01e80df055500f600280df142e58ec50d4037800a0004a57922b299e07cc7a6402392ba037c5479439149d00660028023003e532c00080ef003213d4275856923964f6481d825d10ae224c102825701fa035406f94690752288c0cd8a2e803300140118159178a0cec00f856f0c9a1d44a6580ef023a000401e81e7040a577480f80d9032e2e148e5841f20d611bc3bc835d0032086c08c8043218a38a40f98e208033001406f803700323d9c1108e30807b0014011815902a22f1400f856f0c9a532c0778601000200f453b94690f1e1e1c026810506ee05fc42b80df04e50136002815902a2))) (q (ReplayFast.packedGroup 6 0x51c0538015003a008c8f98028803b013c02280470a8212cc37a85bd0a69001e0038013003a05b4007803b00062bac2b1932707a2086201dcaeb005e000c832816d029a070a017c013000e0072009d1e901de00448f480010026007c9158c9e802700ec007859d0022001c009802f1c622e94710402f801e167419d8b73002247a4000905720ca06ec0a9803107320ec404e820c802700ec8f4800100260784a1a8aeb0f4d004e0038013005e382a009c03b000e38848f48001002607cc714403b801e165c00891e90002001c017803b007a30ac6178e0b1bfa009c43081751c521f1c2b183d122da4bbc9218b5d0e3204745db8e34807b00bc007859d0b2e167c8f48001286a3ddc64d8c9d10c2111c7c484370ac6070c1e885d0807700448f480ef0002038c01d800f06760f1401e9057251a244c0dd912100de243c488880106921e54491403d805e00448f4800101c6003c2ce85970b3e001c6158c2f1c16009c09a844710c205d471487c70ac645b41e8817b01ae3b14977815b1c6a017c298913f0185001e00780070b3a165c01d801123d20004012803d005e01042b1932709860f442dd911b24223ed4658803700ba4f54977901110810106008813323d20004012807b000e00f4017800f0b3a00448f48001004a1f443e990c322da05d401b8fad00ba2edc0d58e631f723ddc38f8e70807b003c003859d002247a4000802500f231ac017801300f61f44861817500ba0462003c04323d20004007922b054e001c0348041009600f2020c03d008647a4000922b00d2003c00385990b260a9c2238437234213ec2f1948900e100f68f48001008600449f080aa800f00448f48001008648ac87387d10fba1f5440587cd004a003c01e800708de401ca50857d010e537481880ab008202e201ec01123d2000420f9211006d001e02191e9000248ac0078589002203f406d803d048227440539013231e48440038037117215ec93680eb0152490ca6280b90dc6021a075c01123d2000401291c0808700448f48001285203aa017c043005d03ae873801081d34b7c38a918281cf130c9034005800a07d2072c005042d038600281ac81b300141b540d5800a0702058c0050161029600280a481a700143c140d1800a0bfa066c005135503260028144818f00144be40c5800a1c22060c0050b0d02f600287b881730014a5740b7800a1d02059c005228d02be00295ae81570014a6740a9800a5322053c0051e850276002912a813700147b54091800a4a52047c005289d02260028664810f001472e407f800a198203bc00504ed01ce00283e280df00141f44063800a16a2030c00504bd0166002825880a3001412d404f800a3d22023c0051ea101160028f4a806f00147a6402d800a0822010c0050401007e0028204803b00146f84015800a3d7c7b181f31e9d00468f48001003e373c002801508ba003c008859f006e0fd420f91e9000250d400e889300420acc35f86bd0d920b8416f81f52492037c7668eeb1dc614ec05b4021a3d219344ef93b6803b00140079057002250d4832801508ba04bc317859d0b2e167c01b841f07a20954722801d099608f430b864d0386277c2f7944f0c363bec0108ee8803b31a43454015a3d2007400a402180c63e3a00ac03708aa00540088037083e003c2ce8893000a011c75a4015a3d2000400f8dcf000a003c0089057037647a4676943520ca00dc20f8779214a224c22a859d0b3e0fd41fc80ef002a00fc315960904ea006440084f7279a513c0a48bcd059100662b7872b02a62ad400c96390f462e048ba4019800a59541f182dd22e900563bc91e900021adc00c878b0f0e321439f832102a6029c17c8c5b18be07cc6274011800a003c01b83f5083e47a40008011040a00b4001905720ca2a7483a804d002a1154010804f12fe096c2b780ef028e0e0c1c4838d09aa0114b1c85a10cea1a6c3d183210e7e461475980510129013e0028021006e003c1fa91e900020044102841f005a000c54e804d002a115483a85b3041e03bc77a80df02c500860028037001e0fd48f480010022081420f802d00062a740268015003b158c0094015961e1a6c589801d00420054585404d8372224a01bd1e90002007c01b80391b9d00de6348459006e00b44c7804d086e013c0f08b5a809f003c01b845907fa1a9c2ce802d131e165c1f685d0809b116c007803708b20ff4353802d20ca50d44c78597025e466c0a9403787fa47a4000801f1b9e116400786a708b625e421b84e708c6000c83a803702da135201bc00520ca415c001954a805b47a40008dcf003f2bac0168079001e00dc2ce922b003d00de7798037005a003c2c480fd01be403a01bc037005a39843e890c3004a010c06f93b11d99010e01d952d083e4e4c4198058806f003c2c4802d043e3bd2016c0051d6900a60028f60804700147ae401f800a3ad476691ad1b9d005624d8b10801f00a45c2800f15d6472c016846f002a115429c94cb000200dc021801f00064194a1a84f50046011e7668eeb00de3fe2011c0e300460adc7d28fb5027a3dda011cfdf1fde04f47c4401f808600dc0148b85001e2bac8e5802d08de005422a804d29960004023801f0ad2013c0128023248201047d6402380463f7a00fc005007600044ef874700e60ec400f806106d501ce0eb8fff1f72) (q (ReplayFast.packedGroup 6 0x2c02e890a8017001400680df00024e3c00e84d7001e002c0cb806106760e341c183770712248c4898911121e1a5436882cb0f7a23a437d86ff0ea218fc3ac876f123e249448d807f005215ca005c0010015003e1a68005001a4e3c06f890502660d1a006c0010011001600382628003001c00080050c92000c008801d271e037c006834d0266241401182370466238c0a5800f00aa4ccc0488896801f527c8d780fc801b00040018011003a4e3c00280df264e179c0a140018002011400d400180860014324800104c6194c0248c7501b20084059968508aa55fc0234001804e000447c8262800302c4002864900de000400e8035116202f419985730d5209a4398854516ca51bc5cb400180de02c42648043000600143248049001a07f40078437003231d4018804b0bce1794035957f002e186c0008f8f00660b4402040278086000c00880050c92009c3298020804f007401a88b111c604b47224021800a192404980e501160014a3c80e7009a11841804011800e0d1a006c01100910016003800d0b16001419d806700ae0034010801d0442009c4588035079e04cc06d8d730fa645b40c2817b0a7215340ad866d22a6032c0b84027803a001419d806700ae003401082210c720d3401a801d04d2015c0bc897b12de012c0488253288626a41f94021803a21c4469887500b618e413480db12f6247c0258091288500361a6800d000a007401a805700c6038c9c78021123e094c143890a8043007401a806301c64e3c155891f0502243402581d5004100361a680050676019c01a83d70ea2015c00e87210ba6135c071938f1246247c1b188e711c2235c47580272d0a21b44828383121609ec142800c804f1e743c58921124a0c2c303800d921202cc48640058ba6135c002800d000e00744718035078a009c01b87510072038c9c78923123e00f43ce878b1242249434686cd0dee239c47088d711d651ec3038909121a0c54016403d806a4e3c071801d0006238c074891b08de151c35781331186020a01cc00d000e007447183c500c500de0068007003a238c1e2806f00c5009e001805701f621b40a792c9003f01bc497401180961b2a002c71500de0044002871511c6162c00e83c7018a2e442af834c80231174002c01f09d240ec27b871b0e2a10dc8d0806f0bda004435a90a905c20b7c17d953b0009007e27b87150ac64c9c03780bd0006238c2f680d5009e25045534011803e00dc38a8aa50e36004404a804b007100463a38027002100e6a6f802d83aa00b201bc05300864ce447a830f0059007e38a8aa50e8e007c01b82cf0022026c0c8922b007213e4063805080731c547c7803901460d0201cc7151f1e026c83d9193011a04fc13e40378e2a009e0038572803f007c021805880230b3c22e833280130024006c00706990026003880d000e002401a801f003a48ac9c78c9e8013001c01a805d002200242e1805f0ea200e400680c9006e04bc2b0859b004e100c2cf803d288e33ac18c83bb0c7900f600e88e3078a43f47d88319036218f2013c03508de4cfc31e8ceb0c2a238c87e8318801b033c31e85612be600d4013803d0632334452b93112876121ca4f4009800e00d40718065000e00d400e805d001201a44934009924e00d40f38039003a18d400488490f861f243ed903321da45acad0800d030e238c1289431037e047407c4009803a00248159047104a5684471944700f90196003803500ba0194036801d129e249a036c035003a0f4c034c63504d2009c1478827105240cc861836722d5019601a922b0039017e07180348023001c832905700be0044128814700be007403283cf0d9e105c2e0860a80cb415c832808f00c700d49c7810080bf415c832808f006a0534471938f01c600741e2891280bb3e1c00380a480b301ac06c404180e6443c0424017aafe1b2c023800108aa005c019960500b20b44020404f82ee013c003801d10ea238c444851a80a32ba42518ae2809f017405b804f00a2238c44480df029e2412028c051029e01bc2b284c301a656f2028c051016e017c02781550d662d5202fc16d00b50146028805d800e016e01a887480a34e3c0aa86b3003a001c43a88e301be4e52027c317288500564828015125d012e17082df00ed01260218094805b016c016402180b6008200fc05b003d0006ab58000808f01d4000404588420002019c0330001010e02480008047016c0114011817a0042020c391138500fe49f8158807b03740b5403180624482009c013003900ee3be8698806f038400e402f806a1d7a014c51f0a4e46a2011c027000e02043e890c30e020194237912d018100760038062803340ec06c401587620272009c22110e9004606680d0801f083c36f84d3086d001e575802f23d2415c8328003000e004c0088001001e01440a3801c801f003c017800720ae41940018013286a06ec053801916e6008c22e80150ade1e2c36b8398803300448f48001005e001c57580132492007200ac007005e1174007801516b60fd4a1a80030b2e167c5758779214a224c832941f007e18ac13a8018804700bc00a800716b6415c832801308aa193417e8be10136023c0364015800e2bac009801123d2000400a801d806e021c9e78028802b001c0178aeb20ca047482b821b0072000c009801123d200040078589251a) (ReplayFast.packedGroup 5 0x1c0018001001200141a680350016005c3798871026e003a005c05f069900160008079001600d431b8013028200ac04087d10fba0044002800d115e3912006c001001a0022008c001001201e40068150800b0004004800b006a0014722800d819e01f2002c0050006000403c8009001600d400980430c6e050401580810f9a404cb4987d521da007404c826505160c2443c88a70666141404f84b914da42e405083a502c21fcc3fa82db11e6073c0e583a70f5a01f439e88fe8017000c00080790012003431b863b028205dc0a880df0015003606f80010266002403c800d001f05dc0a8800a801b00140008003004a04cc03d87d322da11cc0c2400b800a24bc00492b7002a24141ee9442801300244ea800a8013000418c40058002001c40e800900020014003803500fa038c9c7800d0306033c0e38904801b00040028007006a4e3c11c400b802e0d1a002c001000e007400586a90c6e003c004801310ea3a443e690132d261f4c82087d10fba1f543db802b02821d7c43c8005019e025c722826508ea12e404f88bd2aea4a7c27180bb016a02fc0c5400b801e002c00488748017000446a86368007001c000881d0002002c372801d00121bcc11d80af00061d44044896e8017002400e800b118a00bc58f875e8017007431f80090016099c43a400b8dda007431f81370ab200d41e780db04220612002c00100f9000e00b875100060014062800a8007000c006813710e900360a0800380020014008801d0ea2003402b80030c8a18e400c88e305260f1c00f40198002015c322801d04a602b2006c001000a4194379800d026618da006c001000a1b9405787510017022449b40058002004410d811d002e003400286f30d8a35cc3ea88bf0032018400080050022005c379800d0d8a086c08e8d730faa22fc00c87510112002a00cc001003a015c3228639088606ca002c001103a0012007c001103900160028017001a0474007801d118a1abc31f87670a7d003e0028017001a0474008821b224a1f4c820853f0aa21e62002c017001a0014376889f0f31002e1c1811d001e002a008c011002f000c0044011800200d4021821b0ea2004400b800d0031004610d8011001a000401a86a900b6260c31b4011800200d4021821b002200663f3809300b618dc5ce8e44802300043a8801b103a1d44044801100322b7200dc00121d10066000803500b6050431b4017800215aa008c01d0c7e00ba007c001001e1ba41c689d7125e59dc3b9803b1271003e0048c5d001a24dc497876d12750036000803e801703144d389d70ede2722002c0010de61bb44624001800e0014000938f01be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40652 : (runProg 6 (evenMask 217) (s40652,get4 s40652 0) p40652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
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
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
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
  have good : Claims4 f s40652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,Z7852,(R u1 Z3 1)⟩,⟨Z1036,Z4922,Z1036,Z1036⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6022,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2806,Z6990,Z2806,Z2806⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3729,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1210,Z5034,Z1210,Z1210⟩,⟨(R u44 Z2175 44),Z6379,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2940 121),Z7375,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4659,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1397 27),Z5370,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2380 u102 102),Z6715,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3184,Z7504,Z3184,Z3184⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4829 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1539,(R Z5670 u36 36),Z1539,Z1539⟩,⟨(R u121 Z2525 121),Z6853,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3293,(R (R Z7719 u52 52) u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3539,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1098 21),Z4952,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u98 Z1848 98),Z6072,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2847,(R (R Z7023 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z417 1),Z3776,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1238,Z5084,Z1238,Z1238⟩,⟨(R u44 Z2233 44),Z6526,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),(R Z7403 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z673,(R (R Z4748 u8 8) u72 72),Z673,Z673⟩,⟨Z1446,Z5414,Z1446,Z1446⟩,⟨Z2412,Z6768,Z2412,Z2412⟩,⟨Z3204,Z7540,Z3204,Z3204⟩⟩,⟨⟨Z908,(R (R Z4852 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1560 27),Z5750,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2589 u116 116),Z6876,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3311,Z7775,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z4976,Z1114,Z1114⟩,⟨(R u37 Z1970 37),Z6264,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2875,(R Z7301 u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u27 Z531 27),Z3825,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5127,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2299,Z6612,Z2299,Z2299⟩,⟨Z3091,(R Z7441 u80 80),Z3091,Z3091⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4776 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1503,Z5461,Z1503,Z1503⟩,⟨Z2439,(R (R (R Z6789 u52 52) u80 80) u116 116),Z2439,Z2439⟩,⟨Z3247,Z7565,Z3247,Z3247⟩⟩,⟨⟨Z931,(R (R Z4880 u8 8) u72 72),Z931,Z931⟩,⟨Z1606,Z5847,Z1606,Z1606⟩,⟨(R u37 Z2708 37),(R Z6932 u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3351,Z7803,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3651,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1146 u85 85),Z5008,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2093 121),(R Z6332 u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2909,Z7344,Z2909,Z2909⟩⟩,⟨⟨Z582,Z3873,Z582,Z582⟩,⟨(R u91 Z1380 91),Z5313,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z6670,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7474 u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z749 u7 7),(R (R Z4800 u8 8) u72 72),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1519,Z5507,Z1519,Z1519⟩,⟨Z2455,Z6823,Z2455,Z2455⟩,⟨Z3272,(R (R Z7678 u52 52) u116 116),Z3272,Z3272⟩⟩,⟨⟨(R u91 Z980 91),Z4904,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z5993,Z1650,Z1650⟩,⟨(R Z2779 u38 38),Z6954,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3418,Z7834,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1040 u116 116),Z4933,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1786 u36 36),(R Z6044 u80 80),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2824,Z7004,Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3743,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1219,Z5040,Z1219,Z1219⟩,⟨Z2209,Z6394,Z2209,Z2209⟩,⟨(R u121 Z2944 121),Z7386,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z650,(R (R Z4735 u8 8) u72 72),Z650,Z650⟩,⟨(R u27 Z1402 27),Z5382,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z6720,Z2389,Z2389⟩,⟨Z3192,Z7513,Z3192,Z3192⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4835 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1543,Z5723,Z1543,Z1543⟩,⟨Z2541,Z6858,Z2541,Z2541⟩,⟨Z3299,(R (R Z7723 u52 52) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1102 21),Z4957,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1879 37),(R (R Z6085 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2856 u103 103),(R (R Z7027 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z455 u74 74),Z3787,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1249,Z5093,Z1249,Z1249⟩,⟨(R u44 Z2242 44),Z6572,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),(R Z7408 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4753 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u21 Z1461 21),Z5428,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2420,Z6774,Z2420,Z2420⟩,⟨Z3208,Z7544,Z3208,Z3208⟩⟩,⟨⟨Z914,(R (R Z4856 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1571 27),(R Z5767 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2618 u52 52),(R (R Z6880 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3315,Z7785,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1134,Z4985,Z1134,Z1134⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6294 u80 80),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2888,(R Z7305 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z546 91),Z3833,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u10 Z1327 10),Z5139,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u101 Z2311 101),(R (R Z6616 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7455 u80 80),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z706,(R (R Z4785 u8 8) u72 72),Z706,Z706⟩,⟨Z1507,Z5474,Z1507,Z1507⟩,⟨Z2443,Z6794,Z2443,Z2443⟩,⟨Z3259,Z7654,Z3259,Z3259⟩⟩,⟨⟨Z935,(R (R Z4885 u8 8) u72 72),Z935,Z935⟩,⟨Z1622,Z5851,Z1622,Z1622⟩,⟨(R u101 Z2732 101),(R Z6938 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3357,Z7807,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z182,Z3666,Z182,Z182⟩,⟨(R u21 Z1152 21),(R Z5014 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2106 121),(R (R (R Z6336 u52 52) u80 80) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2926 57),Z7351,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z3879,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1384 91),Z5324,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2358,Z6680,Z2358,Z2358⟩,⟨Z3158,(R Z7478 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4804 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1524,(R Z5588 u36 36),Z1524,Z1524⟩,⟨Z2475,Z6827,Z2475,Z2475⟩,⟨Z3277,(R (R Z7683 u52 52) u116 116),Z3277,Z3277⟩⟩,⟨⟨Z995,Z4908,Z995,Z995⟩,⟨(R Z1656 u80 80),Z5998,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2784,Z6973,Z2784,Z2784⟩,⟨Z3443,(R (R Z7838 u52 52) u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3509,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4943,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1799,Z6060,Z1799,Z1799⟩,⟨Z2830,Z7008,Z2830,Z2830⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3749,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R Z1225 u8 8),Z5051,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2220 u108 108),(R (R Z6480 u52 52) u116 116),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),Z7390,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z660,(R (R Z4739 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1423 91),Z5390,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,Z6726,Z2401,Z2401⟩,⟨Z3196,Z7521,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4844 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,Z5734,Z1548,Z1548⟩,⟨(R (R Z2565 u34 34) u52 52),Z6862,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3303,Z7730,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,Z4962,Z1106,Z1106⟩,⟨(R u37 Z1885 37),Z6090,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2861,(R (R Z7031 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u10 Z478 10),Z3813,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1253 u72 72),Z5100,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2276,(R (R Z6586 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7426 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z681,(R (R Z4759 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1494 u85 85),Z5440,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2430 u103 103),Z6778,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3219,Z7554,Z3219,Z3219⟩⟩,⟨⟨Z921,(R (R (R Z4864 u8 8) u36 36) u72 72),Z921,Z921⟩,⟨(R u91 Z1585 91),Z5798,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,(R Z6917 u80 80),Z2639,Z2639⟩,⟨Z3321,Z7789,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1138,Z4990,Z1138,Z1138⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6316 u80 80),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2895,Z7312,Z2895,Z2895⟩⟩,⟨⟨(R u91 Z555 91),Z3854,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1354 u74 74),Z5144,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2320 101),Z6626,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),(R Z7459 u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1511,Z5485,Z1511,Z1511⟩,⟨(R u44 Z2447 44),Z6800,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3264,Z7658,Z3264,Z3264⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4894 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1628,Z5871,Z1628,Z1628⟩,⟨(R Z2748 u85 85),(R Z6943 u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3375,Z7811,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3690,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u71 Z1184 71),Z5022,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2118 44),(R Z6346 u80 80),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2932 121),(R (R Z7366 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,⟨(R u91 Z1389 91),Z5340,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2365,(R (R Z6692 u52 52) u116 116),Z2365,Z2365⟩,⟨Z3174,(R Z7482 u80 80),Z3174,Z3174⟩⟩,⟨⟨Z778,(R (R Z4810 u8 8) u72 72),Z778,Z778⟩,⟨Z1530,Z5601,Z1530,Z1530⟩,⟨(R Z2485 u80 80),(R (R Z6835 u52 52) u116 116),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3281,Z7697,Z3281,Z3281⟩⟩,⟨⟨(R Z1013 u52 52),Z4913,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6012,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2792,(R (R Z6978 u52 52) u116 116),Z2792,Z2792⟩,⟨Z3449,(R (R Z7844 u52 52) u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4947,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6068,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2836,Z7013,Z2836,Z2836⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3754,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1231,Z5056,Z1231,Z1231⟩,⟨(R u44 Z2226 44),Z6514,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),Z7395,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4743 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),Z5401,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2405,Z6730,Z2405,Z2405⟩,⟨Z3200,(R (R Z7535 u52 52) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z894,(R (R Z4848 u8 8) u72 72),Z894,Z894⟩,⟨Z1552,Z5745,Z1552,Z1552⟩,⟨(R u98 Z2584 98),Z6872,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3307,Z7771,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3574,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1110,Z4966,Z1110,Z1110⟩,⟨(R u37 Z1959 37),Z6238,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2868,Z7035,Z2868,Z2868⟩⟩,⟨⟨(R u10 Z483 10),Z3818,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5116,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),Z6594,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7435 u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z685,(R (R Z4765 u8 8) u72 72),Z685,Z685⟩,⟨(R Z1499 u85 85),Z5450,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,(R Z6784 u80 80),Z2435,Z2435⟩,⟨Z3236,Z7560,Z3236,Z3236⟩⟩,⟨⟨Z926,(R (R Z4874 u8 8) u72 72),Z926,Z926⟩,⟨(R u91 Z1592 91),Z5816,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2645 u116 116),Z6926,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3327,(R (R Z7793 u52 52) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u85 85),Z5001,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6320 u80 80),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2905,Z7335,Z2905,Z2905⟩⟩,⟨⟨Z570,Z3861,Z570,Z570⟩,⟨(R Z1358 u74 74),Z5165,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2335,(R (R Z6660 u52 52) u116 116),Z2335,Z2335⟩,⟨(R u121 Z3136 121),(R (R (R Z7464 u52 52) u80 80) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4795 u8 8) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1515,Z5496,Z1515,Z1515⟩,⟨Z2451,Z6804,Z2451,Z2451⟩,⟨Z3268,Z7664,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4900 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,(R Z5970 u80 80),Z1641,Z1641⟩,⟨(R Z2774 u38 38),Z6948,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3412,Z7815,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z247,Z3696,Z247,Z247⟩,⟨Z1201,Z5028,Z1201,Z1201⟩,⟨(R u98 Z2148 98),Z6370,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2936 121),Z7371,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3975 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1393 91),Z5352,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R (R Z6700 u52 52) u116 116),Z2374,Z2374⟩,⟨Z3180,(R Z7486 u80 80),Z3180,Z3180⟩⟩,⟨⟨Z796,(R (R Z4819 u8 8) u72 72),Z796,Z796⟩,⟨Z1535,Z5636,Z1535,Z1535⟩,⟨(R u57 Z2497 57),Z6848,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3288,Z7702,Z3288,Z3288⟩⟩,⟨⟨Z1026,Z4917,Z1026,Z1026⟩,⟨(R u98 Z1754 98),(R (R Z6016 u52 52) u116 116),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2802 u102 102),Z6986,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3470,Z7848,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u116 116),Z4925,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6023,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2811,Z6991,Z2811,Z2811⟩⟩,⟨⟨Z290,Z3732,Z290,Z290⟩,⟨Z1212,Z5035,Z1212,Z1212⟩,⟨Z2185,(R (R Z6386 u52 52) u116 116),Z2185,Z2185⟩,⟨(R u121 Z2941 121),Z7376,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z645,Z4667,Z645,Z645⟩,⟨(R u27 Z1398 27),Z5371,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u102 102),(R Z6716 u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3186,Z7506,Z3186,Z3186⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4830 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1540,Z5691,Z1540,Z1540⟩,⟨(R u121 Z2529 121),Z6854,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3294,Z7720,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R u21 Z1099 21),Z4953,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u98 Z1857 98),Z6078,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2850,Z7024,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1240,Z5089,Z1240,Z1240⟩,⟨(R u44 Z2235 44),Z6569,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2978 121),(R Z7405 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z674,(R (R Z4749 u8 8) u72 72),Z674,Z674⟩,⟨Z1447,Z5415,Z1447,Z1447⟩,⟨Z2414,Z6770,Z2414,Z2414⟩,⟨Z3205,Z7541,Z3205,Z3205⟩⟩,⟨⟨Z910,(R (R Z4853 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1564 27),Z5751,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z6877,Z2594,Z2594⟩,⟨Z3312,Z7782,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1115,Z4979,Z1115,Z1115⟩,⟨(R u37 Z1972 37),(R (R Z6278 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2879,(R Z7302 u80 80),Z2879,Z2879⟩⟩,⟨⟨Z534,Z3828,Z534,Z534⟩,⟨Z1307,(R Z5128 u36 36),Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R (R Z6613 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7442 u80 80),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4777 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1504,Z5462,Z1504,Z1504⟩,⟨(R u44 Z2440 44),(R Z6790 u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3251,(R (R Z7639 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z932,(R (R Z4881 u8 8) u72 72),Z932,Z932⟩,⟨Z1614,Z5848,Z1614,Z1614⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6934 u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3352,(R (R Z7804 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3661,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1147,Z5010,Z1147,Z1147⟩,⟨(R u121 Z2096 121),(R (R (R Z6333 u52 52) u80 80) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2910 u116 116),Z7347,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u44 Z583 44),Z3874,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1381 91),Z5318,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),(R (R Z6674 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),(R (R (R Z7475 u52 52) u80 80) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z750 u7 7),(R (R Z4801 u8 8) u72 72),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1520,Z5508,Z1520,Z1520⟩,⟨Z2463,Z6824,Z2463,Z2463⟩,⟨Z3273,Z7679,Z3273,Z3273⟩⟩,⟨⟨(R u91 Z982 91),Z4905,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1653 u80 80),Z5994,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2780,(R (R Z6955 u52 52) u116 116),Z2780,Z2780⟩,⟨Z3420,Z7835,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1041 u116 116),Z4936,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1787 u36 36),Z6046,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2827,(R (R Z7005 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3745,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1222 u8 8),Z5041,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2214,Z6460,Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7387,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z654,(R (R Z4736 u8 8) u72 72),Z654,Z654⟩,⟨(R u27 Z1403 27),Z5383,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z6722,Z2392,Z2392⟩,⟨Z3193,Z7516,Z3193,Z3193⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4836 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1544,Z5724,Z1544,Z1544⟩,⟨Z2548,(R (R Z6859 u52 52) u116 116),Z2548,Z2548⟩,⟨Z3300,(R (R Z7727 u52 52) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3550,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1103 21),Z4958,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1880 37),(R (R Z6086 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2857 u103 103),Z7028,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u10 Z463 10),Z3789,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1250 u72 72),Z5094,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6578,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2982 121),(R Z7409 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4755 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u21 Z1467 21),Z5431,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2421,(R (R Z6775 u52 52) u116 116),Z2421,Z2421⟩,⟨Z3209,Z7545,Z3209,Z3209⟩⟩,⟨⟨Z916,(R (R Z4857 u8 8) u72 72),Z916,Z916⟩,⟨(R u27 Z1572 27),(R Z5771 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2632,Z6881,Z2632,Z2632⟩,⟨Z3316,Z7786,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z4986,Z1135,Z1135⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6306 u80 80),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2889,(R Z7306 u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z548 91),Z3835,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1329,Z5140,Z1329,Z1329⟩,⟨(R u101 Z2313 101),Z6618,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7456 u80 80),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z707,(R (R Z4786 u8 8) u72 72),Z707,Z707⟩,⟨Z1508,Z5477,Z1508,Z1508⟩,⟨Z2444,Z6795,Z2444,Z2444⟩,⟨Z3260,Z7655,Z3260,Z3260⟩⟩,⟨⟨(R u27 Z938 27),(R (R Z4886 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1623,Z5852,Z1623,Z1623⟩,⟨(R u101 Z2734 101),(R Z6940 u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3359,(R (R Z7808 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z187,Z3668,Z187,Z187⟩,⟨(R Z1173 u7 7),(R Z5017 u36 36),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2109 121),(R Z6338 u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),Z7362,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3880,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1385 91),Z5326,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2359,Z6682,Z2359,Z2359⟩,⟨Z3166,(R (R (R Z7479 u52 52) u80 80) u116 116),Z3166,Z3166⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4805 u8 8) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1526,Z5591,Z1526,Z1526⟩,⟨(R Z2482 u108 108),Z6830,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3278,(R (R Z7684 u52 52) u116 116),Z3278,Z3278⟩⟩,⟨⟨Z1001,Z4909,Z1001,Z1001⟩,⟨(R Z1657 u80 80),Z6000,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2786,Z6974,Z2786,Z2786⟩,⟨Z3445,(R (R Z7839 u52 52) u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3512,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4944,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1800,Z6065,Z1800,Z1800⟩,⟨Z2831,Z7010,Z2831,Z2831⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3750,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1227 u8 8),Z5052,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2221 u108 108),Z6498,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7392 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4740 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),Z5394,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2402,(R (R Z6727 u52 52) u116 116),Z2402,Z2402⟩,⟨Z3197,Z7531,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4845 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1549,Z5735,Z1549,Z1549⟩,⟨(R u98 Z2573 98),Z6869,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3304,Z7731,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z4963,Z1107,Z1107⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6092,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2862,(R (R Z7032 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u10 Z480 10),Z3814,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5104,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R (R Z6588 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7428 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4760 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1495 u85 85),Z5441,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2432 u103 103),(R Z6779 u80 80),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3231,Z7555,Z3231,Z3231⟩⟩,⟨⟨Z922,(R (R (R Z4867 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨(R u91 Z1586 91),Z5799,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2641 u116 116),Z6921,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3323,Z7790,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1139,Z4991,Z1139,Z1139⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6317 u80 80),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2899,Z7314,Z2899,Z2899⟩⟩,⟨⟨(R u91 Z557 91),Z3858,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1355,Z5145,Z1355,Z1355⟩,⟨(R u101 Z2322 101),Z6628,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3117 57),(R Z7460 u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4790 u8 8) u72 72),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1512,Z5488,Z1512,Z1512⟩,⟨(R u44 Z2448 44),Z6801,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3265,Z7661,Z3265,Z3265⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4895 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1629,Z5954,Z1629,Z1629⟩,⟨Z2753,(R Z6944 u80 80),Z2753,Z2753⟩,⟨Z3376,(R (R Z7812 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z191,Z3691,Z191,Z191⟩,⟨(R u71 Z1193 71),Z5024,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2129 44),(R Z6348 u80 80),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2933 121),Z7367,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z624,Z3886,Z624,Z624⟩,⟨(R u91 Z1390 91),Z5341,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,(R (R Z6694 u52 52) u116 116),Z2367,Z2367⟩,⟨Z3175,(R (R (R Z7483 u52 52) u80 80) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z783,(R (R Z4811 u8 8) u72 72),Z783,Z783⟩,⟨Z1531,Z5606,Z1531,Z1531⟩,⟨(R (R Z2486 u80 80) u108 108),Z6836,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3282,Z7699,Z3282,Z3282⟩⟩,⟨⟨Z1016,Z4914,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6013 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2794,Z6979,Z2794,Z2794⟩,⟨Z3463,(R (R Z7845 u52 52) u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z4948,Z1095,Z1095⟩,⟨(R Z1815 u97 97),Z6069,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2839,Z7014,Z2839,Z2839⟩⟩,⟨⟨Z406,Z3755,Z406,Z406⟩,⟨Z1232,Z5073,Z1232,Z1232⟩,⟨(R u44 Z2227 44),(R (R Z6518 u52 52) u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),Z7396,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4744 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),Z5402,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,(R Z6764 u80 80),Z2406,Z2406⟩,⟨Z3201,Z7536,Z3201,Z3201⟩⟩,⟨⟨Z898,(R (R (R Z4849 u8 8) u36 36) u72 72),Z898,Z898⟩,⟨(R u27 Z1554 27),Z5747,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z6873,Z2585,Z2585⟩,⟨Z3308,(R (R Z7772 u52 52) u116 116),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3575,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1111,Z4967,Z1111,Z1111⟩,⟨(R u37 Z1960 37),Z6258,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2869,(R Z7296 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u10 Z484 10),Z3820,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5117 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2287 37),Z6598,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7438 u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z686,(R (R Z4766 u8 8) u72 72),Z686,Z686⟩,⟨Z1500,Z5452,Z1500,Z1500⟩,⟨(R u44 Z2436 44),(R Z6785 u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3240,(R (R Z7561 u52 52) u116 116),Z3240,Z3240⟩⟩,⟨⟨Z927,(R (R Z4876 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1596 91),Z5820,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,(R (R Z6928 u52 52) u116 116),Z2700,Z2700⟩,⟨Z3328,Z7794,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨(R Z1143 u85 85),Z5004,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z6326 u80 80),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R Z2906 u116 116),Z7337,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u10 Z576 10),Z3862,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1377 27),Z5168,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2339,Z6664,Z2339,Z2339⟩,⟨(R u121 Z3137 121),(R Z7465 u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,(R (R Z4796 u8 8) u72 72),Z724,Z724⟩,⟨Z1516,Z5498,Z1516,Z1516⟩,⟨(R u44 Z2452 44),Z6805,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3269,Z7665,Z3269,Z3269⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4901 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z5974,Z1643,Z1643⟩,⟨(R Z2776 u38 38),Z6950,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3413,Z7816,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3716,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1205,Z5029,Z1205,Z1205⟩,⟨(R u98 Z2160 98),Z6371,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2937 121),Z7372,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4095,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1394,Z5361,Z1394,Z1394⟩,⟨(R Z2376 u102 102),Z6702,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3181,(R Z7487 u80 80),Z3181,Z3181⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4822 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1536,Z5656,Z1536,Z1536⟩,⟨(R u121 Z2516 121),Z6850,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3290,Z7703,Z3290,Z3290⟩⟩,⟨⟨Z1027,Z4918,Z1027,Z1027⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6018,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2803 u102 102),Z6987,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3471,(R (R Z7849 u52 52) u116 116),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1038 u116 116),Z4926,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1765,Z6024,Z1765,Z1765⟩,⟨Z2813,Z7001,Z2813,Z2813⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3737,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1214,Z5038,Z1214,Z1214⟩,⟨Z2196,(R (R Z6388 u52 52) u116 116),Z2196,Z2196⟩,⟨(R u121 Z2942 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,(R (R Z4733 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1399 27),Z5372,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z6717,Z2382,Z2382⟩,⟨Z3187,(R (R Z7508 u52 52) u116 116),Z3187,Z3187⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4831 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1541,(R Z5715 u36 36),Z1541,Z1541⟩,⟨(R u121 Z2532 121),Z6855,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3295,Z7721,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1100 21),Z4955,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6080,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2853 u103 103),Z7025,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3784,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1242,Z5090,Z1242,Z1242⟩,⟨(R u44 Z2236 44),Z6570,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2979 121),(R Z7406 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z675,(R (R Z4750 u8 8) u72 72),Z675,Z675⟩,⟨(R u21 Z1449 21),Z5417,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2415,Z6771,Z2415,Z2415⟩,⟨Z3206,(R (R Z7542 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z911,(R (R Z4854 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1565 27),(R Z5761 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2606,(R (R Z6878 u52 52) u116 116),Z2606,Z2606⟩,⟨Z3313,(R (R Z7783 u52 52) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3598,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1132,Z4980,Z1132,Z1132⟩,⟨Z2011,Z6286,Z2011,Z2011⟩,⟨(R Z2884 u52 52),(R (R (R Z7303 u52 52) u80 80) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3829,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u10 Z1319 10),Z5136,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z2307 101),(R (R Z6614 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3100 u116 116),(R Z7443 u80 80),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z691,(R (R Z4783 u8 8) u72 72),Z691,Z691⟩,⟨Z1505,Z5463,Z1505,Z1505⟩,⟨(R u44 Z2441 44),(R Z6791 u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3257,Z7640,Z3257,Z3257⟩⟩,⟨⟨Z933,(R (R Z4882 u8 8) u72 72),Z933,Z933⟩,⟨Z1620,Z5849,Z1620,Z1620⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6935 u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3353,Z7805,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3663,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,Z5011,Z1148,Z1148⟩,⟨(R u121 Z2100 121),(R (R (R Z6334 u52 52) u80 80) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2911 u116 116),(R (R Z7349 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3875,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1382 91),Z5320,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),(R (R Z6676 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3149 121),(R Z7476 u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4802 u8 8) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1521,Z5535,Z1521,Z1521⟩,⟨Z2464,(R (R Z6825 u52 52) u116 116),Z2464,Z2464⟩,⟨Z3274,Z7680,Z3274,Z3274⟩⟩,⟨⟨Z985,Z4906,Z985,Z985⟩,⟨Z1654,Z5995,Z1654,Z1654⟩,⟨Z2781,Z6956,Z2781,Z2781⟩,⟨Z3427,Z7836,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1047 21),Z4937,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R Z1788 u36 36),Z6056,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2828,Z7006,Z2828,Z2828⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3746,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1223,Z5044,Z1223,Z1223⟩,⟨(R Z2217 u108 108),Z6464,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7388 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z656,(R (R Z4737 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1421 91),Z5386,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2394,Z6723,Z2394,Z2394⟩,⟨Z3194,(R (R Z7518 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4838 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1546,Z5730,Z1546,Z1546⟩,⟨Z2559,Z6860,Z2559,Z2559⟩,⟨Z3301,(R (R Z7728 u52 52) u116 116),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1104 21),Z4959,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1882 37),(R (R Z6087 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2858 u103 103),Z7029,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u10 Z471 10),Z3810,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1251 u72 72),Z5098,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6580,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7410 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z679,(R (R Z4756 u8 8) u72 72),Z679,Z679⟩,⟨Z1470,Z5432,Z1470,Z1470⟩,⟨Z2424,Z6776,Z2424,Z2424⟩,⟨Z3210,Z7552,Z3210,Z3210⟩⟩,⟨⟨Z918,(R (R Z4858 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1580 91),Z5789,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2633,Z6882,Z2633,Z2633⟩,⟨Z3317,(R (R Z7787 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3604,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,Z4987,Z1136,Z1136⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6308 u80 80),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2893,Z7309,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z550 91),Z3837,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1344,Z5141,Z1344,Z1344⟩,⟨(R u101 Z2316 101),Z6620,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R (R (R Z7457 u52 52) u80 80) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z717,(R (R Z4787 u8 8) u72 72),Z717,Z717⟩,⟨Z1509,Z5478,Z1509,Z1509⟩,⟨Z2445,Z6797,Z2445,Z2445⟩,⟨Z3262,(R (R Z7656 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4887 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1625,Z5869,Z1625,Z1625⟩,⟨(R u101 Z2738 101),(R Z6941 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3372,Z7809,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3670,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u71 Z1180 71),(R Z5018 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2112 u97 97),(R Z6340 u80 80),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2930 121),Z7364,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3881,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1387 91),Z5338,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2361,Z6688,Z2361,Z2361⟩,⟨Z3172,(R Z7480 u80 80),Z3172,Z3172⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4806 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1528,Z5594,Z1528,Z1528⟩,⟨(R (R Z2483 u80 80) u108 108),Z6833,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3279,Z7685,Z3279,Z3279⟩⟩,⟨⟨Z1003,Z4910,Z1003,Z1003⟩,⟨(R Z1658 u80 80),Z6006,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2788,Z6976,Z2788,Z2788⟩,⟨Z3446,Z7840,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4945,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6066,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2833,Z7011,Z2833,Z2833⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3752,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1228,Z5054,Z1228,Z1228⟩,⟨Z2222,Z6500,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R (R Z7393 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z666 u69 69),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),Z5399,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z6728,Z2403,Z2403⟩,⟨Z3198,Z7533,Z3198,Z3198⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4846 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1550,Z5736,Z1550,Z1550⟩,⟨Z2574,(R (R Z6870 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3305,Z7732,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3570,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1108,Z4964,Z1108,Z1108⟩,⟨(R u101 Z1901 101),Z6094,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2863,(R (R Z7033 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u10 Z481 10),Z3816,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5111,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),Z6590,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7430 u52 52) u80 80) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4761 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1496,Z5442,Z1496,Z1496⟩,⟨(R Z2433 u103 103),(R Z6781 u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3233,(R (R Z7557 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨Z924,(R (R Z4868 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1590 91),Z5812,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2642 u116 116),Z6923,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3325,(R (R Z7791 u52 52) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1140,Z4994,Z1140,Z1140⟩,⟨Z2054,(R Z6318 u80 80),Z2054,Z2054⟩,⟨Z2900,(R (R Z7316 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u91 Z558 91),Z3859,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1356 u74 74),Z5146,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2325,Z6654,Z2325,Z2325⟩,⟨(R u57 Z3118 57),(R Z7462 u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4791 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1513,Z5490,Z1513,Z1513⟩,⟨Z2449,(R (R Z6802 u52 52) u116 116),Z2449,Z2449⟩,⟨Z3266,Z7662,Z3266,Z3266⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4898 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1631,Z5956,Z1631,Z1631⟩,⟨Z2764,(R Z6945 u80 80),Z2764,Z2764⟩,⟨Z3378,(R (R Z7813 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3692,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u71 Z1194 71),Z5026,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6366,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2934 121),Z7368,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z630,Z3888,Z630,Z630⟩,⟨(R u91 Z1391 91),Z5348,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,(R (R Z6696 u52 52) u116 116),Z2368,Z2368⟩,⟨Z3178,(R (R (R Z7484 u52 52) u80 80) u116 116),Z3178,Z3178⟩⟩,⟨⟨Z784,(R (R Z4812 u8 8) u72 72),Z784,Z784⟩,⟨Z1532,(R Z5615 u36 36),Z1532,Z1532⟩,⟨(R (R Z2487 u80 80) u108 108),Z6837,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3283,Z7700,Z3283,Z3283⟩⟩,⟨⟨Z1018,Z4915,Z1018,Z1018⟩,⟨(R u98 Z1752 98),(R (R Z6014 u52 52) u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2797,Z6980,Z2797,Z2797⟩,⟨Z3467,Z7846,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1096 21),Z4950,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6070,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2841,Z7015,Z2841,Z2841⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3756,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1234,Z5074,Z1234,Z1234⟩,⟨(R u44 Z2229 44),(R (R Z6520 u52 52) u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),(R Z7400 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z671,(R (R Z4746 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1429 91),Z5412,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,Z6765,Z2407,Z2407⟩,⟨Z3202,Z7537,Z3202,Z3202⟩⟩,⟨⟨Z904,(R (R Z4850 u8 8) u72 72),Z904,Z904⟩,⟨(R u27 Z1558 27),Z5748,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2586 98),(R (R Z6874 u52 52) u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3309,Z7773,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z1112,Z4970,Z1112,Z1112⟩,⟨(R u37 Z1961 37),Z6260,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2873,(R Z7298 u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u10 Z485 10),Z3823,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5123,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),Z6606,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R Z7439 u80 80),Z3052,Z3052⟩⟩,⟨⟨Z687,(R (R Z4767 u8 8) u72 72),Z687,Z687⟩,⟨Z1501,Z5457,Z1501,Z1501⟩,⟨Z2437,(R Z6787 u80 80),Z2437,Z2437⟩,⟨Z3245,(R (R Z7562 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z929,(R (R Z4878 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1597 91),Z5822,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),Z6929,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3339,Z7795,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3645,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1144 u85 85),Z5005,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z6328 u80 80),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R Z2907 u116 116),(R (R Z7339 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3866,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1378 91),Z5174,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),Z6666,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),(R Z7466 u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z725,(R (R Z4797 u8 8) u72 72),Z725,Z725⟩,⟨Z1517,Z5503,Z1517,Z1517⟩,⟨(R u44 Z2453 44),Z6820,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3270,(R (R Z7674 u52 52) u116 116),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4902 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,Z5984,Z1645,Z1645⟩,⟨(R Z2777 u38 38),Z6951,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3415,Z7817,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3726,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z5032,Z1206,Z1206⟩,⟨(R (R Z2166 u74 74) u108 108),Z6372,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7373 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4107,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1395 27),Z5366,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),Z6704,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3182,(R Z7488 u80 80),Z3182,Z3182⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4826 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1537,Z5659,Z1537,Z1537⟩,⟨(R u121 Z2519 121),Z6851,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3291,Z7704,Z3291,Z3291⟩⟩,⟨⟨Z1029,Z4919,Z1029,Z1029⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6020,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2804 u102 102),(R (R Z6988 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3472,(R (R Z7850 u52 52) u116 116),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1039 u116 116),Z4932,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1782,Z6038,Z1782,Z1782⟩,⟨Z2815,Z7003,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3742,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1216,Z5039,Z1216,Z1216⟩,⟨Z2207,Z6390,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z7385,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z648,(R (R Z4734 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1401 27),(R Z5375 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z6719,Z2388,Z2388⟩,⟨Z3188,Z7509,Z3188,Z3188⟩⟩,⟨⟨Z830,(R (R Z4834 u8 8) u72 72),Z830,Z830⟩,⟨Z1542,Z5721,Z1542,Z1542⟩,⟨(R Z2537 u97 97),Z6857,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3296,Z7722,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3546,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 Z1101 21),(R Z4956 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1878 37),Z6082,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2855 u103 103),Z7026,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u65 Z450 65),Z3786,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1245,Z5091,Z1245,Z1245⟩,⟨(R u44 Z2239 44),Z6571,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7407 u52 52) u80 80) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4752 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u21 Z1455 21),Z5423,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2418,Z6773,Z2418,Z2418⟩,⟨Z3207,Z7543,Z3207,Z3207⟩⟩,⟨⟨Z913,(R (R Z4855 u8 8) u72 72),Z913,Z913⟩,⟨(R u27 Z1566 27),(R Z5765 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2616 u52 52),(R (R Z6879 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3314,Z7784,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3599,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,Z4983,Z1133,Z1133⟩,⟨Z2019,Z6288,Z2019,Z2019⟩,⟨Z2887,(R Z7304 u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z544 91),Z3830,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u10 Z1324 10),(R Z5138 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2310 101),(R (R Z6615 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),(R Z7453 u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z705,(R (R Z4784 u8 8) u72 72),Z705,Z705⟩,⟨Z1506,Z5473,Z1506,Z1506⟩,⟨(R u44 Z2442 44),(R Z6792 u80 80),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3258,Z7652,Z3258,Z3258⟩⟩,⟨⟨Z934,(R (R Z4883 u8 8) u72 72),Z934,Z934⟩,⟨Z1621,Z5850,Z1621,Z1621⟩,⟨(R u101 Z2729 101),(R Z6937 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3355,Z7806,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z176,Z3665,Z176,Z176⟩,⟨(R u21 Z1150 21),(R Z5013 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2102 121),(R (R (R Z6335 u52 52) u80 80) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),Z7350,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z3876,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1383 91),Z5323,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2356,Z6678,Z2356,Z2356⟩,⟨(R u121 Z3150 121),(R Z7477 u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u71 Z764 71),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1522,Z5587,Z1522,Z1522⟩,⟨Z2469,Z6826,Z2469,Z2469⟩,⟨Z3275,(R (R Z7682 u52 52) u116 116),Z3275,Z3275⟩⟩,⟨⟨Z989,Z4907,Z989,Z989⟩,⟨(R Z1655 u80 80),Z5996,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2783,Z6958,Z2783,Z2783⟩,⟨Z3441,(R (R Z7837 u52 52) u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1051 21),Z4941,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1789 u36 36),Z6058,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2829,Z7007,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z343 71),Z3747,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R Z1224 u8 8),Z5045,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2219 u108 108),(R (R Z6478 u52 52) u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2948 57),Z7389,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z657,(R (R Z4738 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1422 91),Z5387,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2398,Z6725,Z2398,Z2398⟩,⟨Z3195,Z7519,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4842 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1547,Z5732,Z1547,Z1547⟩,⟨(R Z2563 u52 52),Z6861,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3302,(R (R Z7729 u52 52) u116 116),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3564,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1105 21),Z4960,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1883 37),(R (R Z6088 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2859,Z7030,Z2859,Z2859⟩⟩,⟨⟨(R u10 Z475 10),Z3811,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1252 u72 72),Z5099,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6582,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7425 u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z680,(R (R Z4757 u8 8) u72 72),Z680,Z680⟩,⟨Z1483,Z5436,Z1483,Z1483⟩,⟨(R Z2429 u103 103),Z6777,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3211,(R (R Z7553 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z920,(R (R (R Z4861 u8 8) u36 36) u72 72),Z920,Z920⟩,⟨(R u91 Z1584 91),Z5793,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2636,Z6883,Z2636,Z2636⟩,⟨Z3319,Z7788,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,Z4989,Z1137,Z1137⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6314 u80 80),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2894,Z7311,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z554 91),Z3841,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z5143,Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z6624,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3111 57),(R Z7458 u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4788 u8 8) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1510,Z5481,Z1510,Z1510⟩,⟨(R u44 Z2446 44),Z6798,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3263,Z7657,Z3263,Z3263⟩⟩,⟨⟨(R u27 Z944 27),(R (R Z4888 u8 8) u72 72),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1626,Z5870,Z1626,Z1626⟩,⟨(R u101 Z2740 101),(R (R (R Z6942 u52 52) u80 80) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3373,Z7810,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3689,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u71 Z1182 71),Z5021,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2117,(R Z6344 u80 80),Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z7365,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z3883,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1388 91),Z5339,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,(R (R Z6690 u52 52) u116 116),Z2362,Z2362⟩,⟨Z3173,(R Z7481 u80 80),Z3173,Z3173⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4809 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1529,Z5596,Z1529,Z1529⟩,⟨(R (R Z2484 u80 80) u108 108),Z6834,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3280,Z7686,Z3280,Z3280⟩⟩,⟨⟨(R Z1011 u52 52),Z4912,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6010,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2790,Z6977,Z2790,Z2790⟩,⟨Z3447,(R (R Z7843 u52 52) u116 116),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4946,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6067,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2834,(R (R Z7012 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3753,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1229,Z5055,Z1229,Z1229⟩,⟨(R u44 Z2224 44),Z6512,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2955 57),(R (R Z7394 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4742 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),Z5400,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z6729,Z2404,Z2404⟩,⟨Z3199,Z7534,Z3199,Z3199⟩⟩,⟨⟨Z883,(R (R Z4847 u8 8) u72 72),Z883,Z883⟩,⟨Z1551,Z5737,Z1551,Z1551⟩,⟨(R u98 Z2577 98),Z6871,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3306,Z7770,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,Z4965,Z1109,Z1109⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6098,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2867,Z7034,Z2867,Z2867⟩⟩,⟨⟨(R u10 Z482 10),Z3817,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5115,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2284 37),Z6592,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7431 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4764 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1498 u85 85),Z5443,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2434 u103 103),(R Z6782 u80 80),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3234,Z7558,Z3234,Z3234⟩⟩,⟨⟨Z925,(R (R Z4873 u8 8) u72 72),Z925,Z925⟩,⟨(R u91 Z1591 91),Z5813,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2644 u116 116),Z6924,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3326,(R (R Z7792 u52 52) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z4998,Z1141,Z1141⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z6319 u80 80),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2901,Z7317,Z2901,Z2901⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨(R Z1357 u74 74),(R Z5155 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2329,(R (R Z6658 u52 52) u116 116),Z2329,Z2329⟩,⟨(R u121 Z3132 121),(R Z7463 u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4792 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1514,Z5491,Z1514,Z1514⟩,⟨Z2450,Z6803,Z2450,Z2450⟩,⟨Z3267,(R (R Z7663 u52 52) u116 116),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4899 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1636,Z5966,Z1636,Z1636⟩,⟨Z2766,Z6947,Z2766,Z2766⟩,⟨Z3380,(R (R Z7814 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3694,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1196 u85 85),Z5027,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6369,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 Z2935 121),Z7369,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z634,Z3890,Z634,Z634⟩,⟨(R u91 Z1392 91),Z5350,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R (R Z6698 u52 52) u116 116),Z2371,Z2371⟩,⟨Z3179,(R (R (R Z7485 u52 52) u80 80) u116 116),Z3179,Z3179⟩⟩,⟨⟨Z793,(R (R Z4814 u8 8) u72 72),Z793,Z793⟩,⟨Z1534,Z5628,Z1534,Z1534⟩,⟨(R u57 Z2490 57),Z6838,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3284,(R (R Z7701 u52 52) u116 116),Z3284,Z3284⟩⟩,⟨⟨Z1021,Z4916,Z1021,Z1021⟩,⟨(R u98 Z1753 98),(R (R Z6015 u52 52) u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2800 u102 102),Z6983,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3469,Z7847,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3525,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1097 21),Z4951,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u98 Z1845 98),Z6071,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2845,Z7022,Z2845,Z2845⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3757,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1236,Z5077,Z1236,Z1236⟩,⟨(R u44 Z2230 44),Z6522,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),(R Z7402 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4747 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1430 91),Z5413,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,Z6767,Z2411,Z2411⟩,⟨Z3203,Z7538,Z3203,Z3203⟩⟩,⟨⟨Z906,(R (R Z4851 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1559 27),Z5749,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2587 98),Z6875,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3310,Z7774,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1113,Z4971,Z1113,Z1113⟩,⟨(R u37 Z1969 37),Z6262,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2874,(R Z7299 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u27 Z518 27),Z3824,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5125,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2294 37),Z6610,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3074 u52 52),(R (R (R Z7440 u52 52) u80 80) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4773 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1502,Z5460,Z1502,Z1502⟩,⟨Z2438,(R Z6788 u80 80),Z2438,Z2438⟩,⟨Z3246,(R (R Z7563 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z930,(R (R Z4879 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1598 91),Z5834,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2706 37),Z6930,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3341,Z7796,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3647,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),Z5007,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u57 Z2076 57),(R Z6330 u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2908 u116 116),Z7340,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3868,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1379 91),Z5187,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),Z6668,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),(R Z7467 u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z728,(R (R Z4799 u8 8) u72 72),Z728,Z728⟩,⟨Z1518,Z5506,Z1518,Z1518⟩,⟨(R u44 Z2454 44),Z6821,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3271,Z7675,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4903 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1647,Z5986,Z1647,Z1647⟩,⟨(R Z2778 u38 38),Z6953,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3417,(R (R Z7833 u52 52) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3727,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1208,Z5033,Z1208,Z1208⟩,⟨Z2170,Z6378,Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z7374,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4187,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1396 27),Z5369,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),Z6706,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3183,Z7503,Z3183,Z3183⟩⟩,⟨⟨Z800,(R (R Z4827 u8 8) u72 72),Z800,Z800⟩,⟨Z1538,Z5661,Z1538,Z1538⟩,⟨(R u121 Z2523 121),(R (R Z6852 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3292,(R (R Z7708 u52 52) u116 116),Z3292,Z3292⟩⟩,⟨⟨Z1032,Z4920,Z1032,Z1032⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6021,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2805 u102 102),Z6989,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3473,(R (R Z7851 u52 52) u116 116),Z3473,Z3473⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40652 ok40652)
