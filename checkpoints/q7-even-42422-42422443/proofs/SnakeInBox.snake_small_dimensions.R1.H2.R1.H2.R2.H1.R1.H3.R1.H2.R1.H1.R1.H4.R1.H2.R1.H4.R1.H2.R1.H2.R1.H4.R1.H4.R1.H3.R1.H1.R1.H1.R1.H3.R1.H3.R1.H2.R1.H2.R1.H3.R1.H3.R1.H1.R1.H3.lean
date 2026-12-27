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
private def s15463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 792723704705744922) (lf 57349) (lf 57349)) (lf 15906349229) (lf 53332690051105) (lf 7084360458003596869660)) (node (node (lf 88520417976457) (lf 990895283926433852) (lf 88520417976457) (lf 88520417976457)) (lf 12953526425) (lf 2023651) (lf 108863664898074)) (node (lf 18143888236557) (lf 141300197728433) (lf 3162371) (lf 6936669400828223897608)) (node (lf 8264866511433774596240) (lf 1108007568553951430) (lf 837753103238774808) (lf 108863463456780))) (node (node (node (lf 2483134469) (lf 129756331982874) (lf 2483134469) (lf 2483134469)) (lf 104465417232550) (lf 15772459235) (lf 9297969755648862617644)) (node (node (lf 188435) (lf 140752387965022) (lf 188435) (lf 188435)) (lf 33539064504365) (lf 16443547861) (lf 103366106939452)) (node (lf 6241624093) (lf 963883583378350214) (lf 3244303) (lf 108863463424008)) (node (lf 125906229469349) (lf 1794139) (lf 1144001176435408926) (lf 990906276626792460))) (node (node (node (lf 1122313) (lf 936852087323983904) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 1108012517094375590) (lf 9150593984532266614870)) (node (node (lf 10671546515) (lf 120960239321180) (lf 10671546515) (lf 10671546515)) (lf 106115557187741) (lf 16980599019) (lf 140750106288188)) (node (lf 1302559) (lf 15705260238) (lf 3277089) (lf 999913475613114376)) (node (lf 97318121824421) (lf 68725987057693) (lf 1144031962760986710) (lf 114360215437326))) (node (node (node (lf 106507) (lf 108863463653412) (lf 106507) (lf 106507)) (lf 1564851) (lf 1925347) (lf 108863664783372)) (node (lf 828750302635278472) (lf 12953575611) (lf 9445872513900345131196) (lf 792710509358055432)) (node (lf 999903581552459926) (lf 14430150867) (lf 3277149) (lf 891797398010150924)) (node (lf 15772115119) (lf 69825498701911) (lf 1117002668952191000) (lf 120959567364110)))) (node (node (node (node (lf 77978150488493595035746308) (lf 114361021710362) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304007577765) (lf 141302345490653) (lf 1008916278163537948)) (node (node (lf 114909770817677) (lf 13960265904) (lf 114909770817677) (lf 114909770817677)) (lf 1531963) (lf 1859795) (lf 990890334647713818)) (node (lf 4093878299) (lf 9445602264933595480224) (lf 3211529) (lf 6051252706886319079432)) (node (lf 11208532131) (lf 6510272597) (lf 774704907478728732) (lf 129754184384524))) (node (node (node (lf 1122437) (lf 1062971568185655322) (lf 1122437) (lf 1122437)) (lf 97318390276241) (lf 1053968771944571042) (lf 7084387492795500675124)) (node (node (lf 14161207443) (lf 999907981544636476) (lf 14161207443) (lf 14161207443)) (lf 68723570860077) (lf 974951) (lf 16577593520)) (node (lf 121506840682651) (lf 14027399367) (lf 3195157) (lf 129754184351752)) (node (lf 8412490009117514285188) (lf 14967087323) (lf 954865385248292922) (lf 8191345237617185357836))) (node (node (node (lf 9740061028098481635332) (lf 1153024869437767712) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 103916265447589) (lf 991335) (lf 1112466082901360648)) (node (node (lf 14429642887) (lf 999920076843630684) (lf 14429642887) (lf 14429642887)) (lf 139100906021021) (lf 17114816699) (lf 16577822918)) (node (lf 34636831121423) (lf 14027448519) (lf 3359031) (lf 1153042460013461512)) (node (lf 97318121808009) (lf 12839492374438441811996) (lf 5829873772398985314328) (lf 13288996878))) (node (node (node (lf 1206980094170578948) (lf 129754184581156) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1564823) (lf 138554371817700) (lf 990890333708189708)) (node (lf 85231410240267290920763402) (lf 12819325087) (lf 141304358756543) (lf 1062926487000285192)) (node (lf 10625756950164884652056) (lf 14430134419) (lf 3309929) (lf 891800696545083404)) (node (lf 128655344107682) (lf 105784551419033653416149022) (lf 9150539907251877609496) (lf 120960238452750)))) (node (node (node (node (lf 1204359) (lf 936852086921330714) (lf 1204359) (lf 1204359)) (lf 103915460010125) (lf 141302345490593) (lf 1026930677478359080)) (node (node (lf 114910844559497) (lf 17181491376) (lf 114910844559497) (lf 114910844559497)) (lf 16845873339) (lf 8389566517) (lf 114361223086112)) (node (lf 2214830093) (lf 15369674885) (lf 3178765) (lf 8117288043145546956808)) (node (lf 1351717) (lf 6510272537) (lf 1008892088102420508) (lf 8191201122429109239820))) (node (node (node (lf 1105927) (lf 1062939682750627872) (lf 1105927) (lf 1105927)) (lf 864788446912544936) (lf 16443613413) (lf 1008923977697722454)) (node (node (lf 10182981046451145162756) (lf 999913479102775356) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 35738221912093) (lf 2023655) (lf 17181335728)) (node (lf 103914654638221) (lf 114362699792520) (lf 3162395) (lf 1062952875279745032)) (node (lf 11745435815) (lf 14967070931) (lf 126457260146790) (lf 140753327194124))) (node (node (node (lf 92919001325701) (lf 129755660943392) (lf 92919001325701) (lf 92919001325701)) (lf 1098979476296319140) (lf 827433) (lf 135802974699528)) (node (node (lf 204809) (lf 129757137731676) (lf 204809) (lf 204809)) (lf 139100905971869) (lf 139105067180253) (lf 15839396019)) (node (lf 105014166282395) (lf 114912858284177) (lf 3522881) (lf 96766418599948)) (node (lf 828759099802173604) (lf 139103322218709) (lf 900812294651707416) (lf 15839133710))) (node (node (node (lf 85771571798148) (lf 990900780679266340) (lf 85771571798148) (lf 85771571798148)) (lf 9076653869361316282518) (lf 138554371768492) (lf 13960110094)) (node (lf 120409073885339) (lf 17114325151) (lf 1148555360443547838) (lf 96766150164488)) (node (lf 106113677910169) (lf 14832804051) (lf 3219847) (lf 1062937482385162252)) (node (lf 11879686309) (lf 9371954918371161194702) (lf 8486529178191163850776) (lf 129757136781326)))) (node (node (node (node (lf 872488965) (lf 990900780008177690) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 141302345375905) (lf 9150611973642008690728)) (node (node (lf 936845489248239752) (lf 17181573296) (lf 936845489248239752) (lf 936845489248239752)) (lf 35738222026805) (lf 16712114357) (lf 1112510064977739808)) (node (lf 51129505521677) (lf 125358554284164) (lf 3293453) (lf 936838891573641224)) (node (lf 88255274414894044026257412) (lf 8120868889) (lf 109961767157790) (lf 990900779068653580))) (node (node (node (lf 13355786375) (lf 990888685782925344) (lf 13355786375) (lf 13355786375)) (lf 434227) (lf 1099008066820260004) (lf 1117019164847833190)) (node (node (lf 10268893331) (lf 1062970470955712572) (lf 10268893331) (lf 10268893331)) (lf 68723570810909) (lf 1153058410315284664) (lf 990895284127760444)) (node (lf 846764701413228684) (lf 12175328519692063621130) (lf 3326235) (lf 999907978054975496)) (node (lf 15503581351) (lf 16846119067) (lf 1117009265485086804) (lf 114359946969102))) (node (node (node (lf 7379454313395251101828) (lf 140751448309792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1564857) (lf 1925227) (lf 806229005090111500)) (node (lf 828750302635278472) (lf 9298023808194401632412) (lf 141304224522429) (lf 630578715562180616)) (node (lf 855771900802187414) (lf 1008921229322158224) (lf 3277145) (lf 129751767433228)) (node (lf 828759099802157192) (lf 1008927827197329564) (lf 900815593186639896) (lf 999902477677985806))) (node (node (node (lf 9961593097067773902854) (lf 999913477492162596) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12416622761) (lf 2056437) (lf 17181335566)) (node (lf 981886983818403986) (lf 106115691421873) (lf 1157564759124410592) (lf 990866690986328072)) (node (lf 106113677861009) (lf 12618104422856248672278) (lf 711652313672171544) (lf 936838891842076684)) (node (lf 12684992677) (lf 9371954918370892693662) (lf 6862963500321660567580) (lf 792721505682456602))))) (node (node (node (node (node (lf 155653) (lf 936838892781600794) (lf 155653) (lf 155653)) (lf 15906218125) (lf 6510338081) (lf 900818891990007836)) (node (node (lf 97316510998665) (lf 999902483181191228) (lf 97316510998665) (lf 97316510998665)) (lf 12416524441) (lf 2023635) (lf 135802974847002)) (node (lf 33537319477275) (lf 141300197728417) (lf 3318163) (lf 936833394015420424)) (node (lf 8265006124671624773784) (lf 1108007568553951382) (lf 109961364504600) (lf 114361021595660))) (node (node (node (lf 303109) (lf 140751448260634) (lf 303109) (lf 303109)) (lf 106114751783081) (lf 15369789603) (lf 7084387488397454164012)) (node (node (lf 221203) (lf 17181802672) (lf 221203) (lf 221203)) (lf 33539064504349) (lf 16443547829) (lf 135802303938620)) (node (lf 51131384569869) (lf 1035941177416278150) (lf 3260687) (lf 114361021562888)) (node (lf 125905424130181) (lf 6376104027) (lf 810742500590780460) (lf 999913475881549836))) (node (node (node (lf 9740061028098481635332) (lf 8117414157129253093408) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1482805) (lf 135255433986214) (lf 9150621006130030886998)) (node (node (lf 14429642899) (lf 122059750948958) (lf 14429642899) (lf 14429642899)) (lf 139101174472891) (lf 16980599003) (lf 140754065784892)) (node (lf 18144022454287) (lf 778319) (lf 3227941) (lf 129756331835400)) (node (lf 92919941079177) (lf 68725718556701) (lf 1117015862554853472) (lf 990882084149297166))) (node (node (node (lf 122891) (lf 114361021792292) (lf 122891) (lf 122891)) (lf 1466535) (lf 2056427) (lf 135802974732300)) (node (lf 101165808427144) (lf 12953575599) (lf 9445872513900345000124) (lf 891789701160206344)) (node (lf 1318945) (lf 14698586323) (lf 3342685) (lf 936833394283855884)) (node (lf 102266259734690) (lf 53332690001951) (lf 1144024266716463128) (lf 122059079008270)))) (node (node (node (node (lf 1106053) (lf 990888685380272154) (lf 1106053) (lf 1106053)) (lf 103915728511117) (lf 123710025212065) (lf 1035937875927810076)) (node (node (lf 114910844559501) (lf 120959568052316) (lf 114910844559501) (lf 114910844559501)) (lf 12819341499) (lf 1859763) (lf 1112510064575086618)) (node (lf 6241361947) (lf 9445602263833815416992) (lf 3227913) (lf 792721504474497032)) (node (lf 1351843) (lf 8120885333) (lf 810733704497758236) (lf 140749300662284))) (node (node (node (lf 11074117765) (lf 891802896910549024) (lf 11074117765) (lf 11074117765)) (lf 106114751766673) (lf 1876069) (lf 9297996781644673400884)) (node (node (lf 14161240211) (lf 129755661172796) (lf 14161240211) (lf 14161240211)) (lf 35738221977645) (lf 974935) (lf 135804451422300)) (node (lf 103914386186381) (lf 13490512009) (lf 3227925) (lf 140749300629512)) (node (lf 8412526037914533249156) (lf 14832853203) (lf 1008908580776837178) (lf 1062970467734487052))) (node (node (node (lf 1188972293469052932) (lf 114362498154528) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 846777897163571364) (lf 843817) (lf 806229004821676040)) (node (node (lf 204823) (lf 129757137649756) (lf 204823) (lf 204823)) (lf 106115557138605) (lf 16846250171) (lf 120960239165532)) (node (lf 52229017165839) (lf 14966989007) (lf 3277117) (lf 140753327161352)) (node (lf 101716168319113) (lf 123709890978005) (lf 6641530511643681980440) (lf 13960085518))) (node (node (node (lf 1206988890263601156) (lf 140749300858916) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 2023615) (lf 130307833233580) (lf 999897532962947084)) (node (lf 85232590831888008332066826) (lf 17114325179) (lf 1153061709118619870) (lf 1152998479547695112)) (node (lf 10625756967207516209176) (lf 981902380739747986) (lf 3285391) (lf 936836692818788364)) (node (lf 128655344124066) (lf 123710025195735) (lf 8265105198911463276568) (lf 122059750096910)))) (node (node (node (node (lf 1335431) (lf 1062952876487704602) (lf 1335431) (lf 1335431)) (lf 130304812884133) (lf 141302345474257) (lf 1035937876733116456)) (node (node (lf 114910844690577) (lf 120960239140956) (lf 114910844690577) (lf 114910844690577)) (lf 138001394393243) (lf 16980582645) (lf 114359947681824)) (node (lf 4093911069) (lf 15302557896) (lf 3195149) (lf 1062937482116726792)) (node (lf 55528894275619) (lf 8120885273) (lf 1116978479159509020) (lf 1062952875548180492))) (node (node (node (lf 1006706695) (lf 846773497706807328) (lf 1006706695) (lf 1006706695)) (lf 797232803100295312) (lf 134706081079461) (lf 1117010368754810966)) (node (node (lf 10182981059645553180690) (lf 129756332261436) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 68723839311917) (lf 2023639) (lf 17181892784)) (node (lf 121506840682637) (lf 745551) (lf 3195163) (lf 1153024867827154952)) (node (lf 15503532199) (lf 16846151899) (lf 136352864796792) (lf 114359544266766))) (node (node (node (lf 110511187435657) (lf 990906277968969760) (lf 110511187435657) (lf 110511187435657)) (lf 1098981675319574692) (lf 8120999977) (lf 114361222889480)) (node (node (lf 2214797321) (lf 129757271949406) (lf 2214797321) (lf 2214797321)) (lf 139100905906333) (lf 139105067049149) (lf 16577822928)) (node (lf 122606352326811) (lf 123709085573265) (lf 3162443) (lf 108861046505484)) (node (lf 792726454291169416) (lf 123709890928797) (lf 8264898033328603856920) (lf 17181310990))) (node (node (node (lf 94567664820356) (lf 129755660976164) (lf 94567664820356) (lf 94567664820356)) (lf 4362543157) (lf 876591) (lf 16577593358)) (node (lf 837756402579759250) (lf 1581121) (lf 141304359002361) (lf 846751500762988552)) (node (lf 88521223381137) (lf 16443482325) (lf 3383707) (lf 1153009474932572172)) (node (lf 12685025453) (lf 8265145767599913156766) (lf 900806797361922076) (lf 140752253059086)))) (node (node (node (node (lf 73733) (lf 129755660894234) (lf 73733) (lf 73733)) (lf 3154436111) (lf 1013431976714698912) (lf 9150620980841263448104)) (node (node (lf 936845490254913676) (lf 999920075367235676) (lf 936845490254913676) (lf 936845490254913676)) (lf 35738222026797) (lf 16980549861) (lf 140749502152736)) (node (lf 51131384602653) (lf 15302557828) (lf 3326221) (lf 1062939681140015112)) (node (lf 125905424130211) (lf 8120967193) (lf 954849992085504030) (lf 999907978323410956))) (node (node (node (lf 13355901063) (lf 999895885037682720) (lf 13355901063) (lf 13355901063)) (lf 1482931) (lf 1892455) (lf 8265105231896812109908)) (node (node (lf 10671562903) (lf 1153042463503122492) (lf 10671562903) (lf 10671562903)) (lf 68723570745373) (lf 136905708437688) (lf 1112510066856788028)) (node (lf 990879889489084556) (lf 1794255) (lf 3178785) (lf 129755660746760)) (node (lf 15503515783) (lf 1810525) (lf 1135023663994601556) (lf 999887084514967566))) (node (node (node (lf 7379454317793297612932) (lf 8191345248612301635616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1515687) (lf 15906726115) (lf 1112473779751305228)) (node (lf 87971199107208) (lf 9298023808193998979228) (lf 139104664527037) (lf 5682227753418909384712)) (node (lf 999887088878043286) (lf 114912791167120) (lf 3178845) (lf 140746883710988)) (node (lf 12550774947) (lf 1135030266232520860) (lf 963880281621315608) (lf 129754989035534))) (node (node (node (lf 9961593105863866925062) (lf 129756332064804) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12416622745) (lf 2007267) (lf 806232304564568090)) (node (lf 981886983952621714) (lf 106115691421857) (lf 1157564759124213952) (lf 999873890375286792)) (node (lf 123708011454617) (lf 122609976631495) (lf 756688309945958424) (lf 8117306059743079727116)) (node (lf 11611185293) (lf 9371950412022486253726) (lf 7084324429206577840156) (lf 891800697484607514))))) (node (node (node (node (node (lf 155655) (lf 846773497304154138) (lf 155655) (lf 155655)) (lf 103915728511141) (lf 6510321697) (lf 7084387479601361141788)) (node (node (lf 114908697043081) (lf 129754989985852) (lf 114908697043081) (lf 114908697043081)) (lf 16711622825) (lf 2023603) (lf 114361223036954)) (node (lf 51129505521691) (lf 141300197630113) (lf 3547567) (lf 8117261021547782684680)) (node (lf 8265006124671624773776) (lf 1108003719927611542) (lf 1008889889079164952) (lf 990888684440748044))) (node (node (node (lf 9463472261) (lf 1062970468674011162) (lf 9463472261) (lf 9463472261)) (lf 97318524493969) (lf 15772475619) (lf 9297996777246626889772)) (node (node (lf 679955) (lf 114362498383932) (lf 679955) (lf 679955)) (lf 68723570860085) (lf 16443416757) (lf 13289021616)) (node (lf 88521223397517) (lf 1035945575462789254) (lf 3326223) (lf 990888684172312584)) (node (lf 125906229436549) (lf 6241869851) (lf 1135001673762045996) (lf 129756331868172))) (node (node (node (lf 1188963496369373188) (lf 8191201133424225517600) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 4094074917) (lf 1108012517094375590) (lf 9150621013826612281444)) (node (node (lf 10671546503) (lf 15839396038) (lf 10671546503) (lf 10671546503)) (lf 103916399665309) (lf 16980598971) (lf 13960265907)) (node (lf 52229017165851) (lf 6375989263) (lf 3309861) (lf 140751448113160)) (node (lf 97318121824393) (lf 12839366271999406669852) (lf 1135030261064368224) (lf 999889283538255886))) (node (node (node (lf 221195) (lf 990888686051360804) (lf 221195) (lf 221195)) (lf 1466519) (lf 139104127639781) (lf 114361222922252)) (node (lf 1269787) (lf 17114341567) (lf 9445872513899808129212) (lf 936825697433911304)) (node (lf 35736342749209) (lf 14295916691) (lf 3318163) (lf 6051252709085342334988)) (node (lf 128654538801314) (lf 69825498701855) (lf 7896161310237346398232) (lf 15839313934)))) (node (node (node (node (lf 1204357) (lf 140749300776986) (lf 1204357) (lf 1204357)) (lf 130304812916909) (lf 141302345490641) (lf 1117002669220626460)) (node (node (lf 97317584773257) (lf 122059079680094) (lf 97317584773257) (lf 97317584773257)) (lf 105016045559963) (lf 1728691) (lf 135802974896160)) (node (lf 33537051025421) (lf 15369674953) (lf 3260681) (lf 891800696276647944)) (node (lf 1368227) (lf 5839167513) (lf 109961632940060) (lf 891816089708101644))) (node (node (node (lf 1155205) (lf 936838893184253984) (lf 1155205) (lf 1155205)) (lf 106114751733905) (lf 15906676963) (lf 9298023803242437673012)) (node (node (lf 945853788618670227) (lf 140750777450556) (lf 945853788618670227) (lf 945853788618670227)) (lf 35738221977629) (lf 2040055) (lf 135804585640030)) (node (lf 121506572230797) (lf 114912455614601) (lf 3277077) (lf 936852085713371144)) (node (lf 8412526040113556504708) (lf 16846135515) (lf 117661167124566) (lf 1153042460281896972))) (node (node (node (lf 92919001325703) (lf 990900780410830880) (lf 92919001325703) (lf 92919001325703)) (lf 9002857885867424759972) (lf 8121016361) (lf 1112473779482869768)) (node (node (lf 2214797321) (lf 140752253927516) (lf 2214797321) (lf 2214797321)) (lf 106115557138589) (lf 16846119099) (lf 135804451684444)) (node (lf 52228882915343) (lf 14966972615) (lf 3350935) (lf 720652908340822028)) (node (lf 101716705222793) (lf 139103322218715) (lf 900805697581842456) (lf 120958090969102))) (node (node (node (lf 1206988891270258698) (lf 936852087592419364) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1368215) (lf 138554371817644) (lf 140754065391628)) (node (lf 85232590957988797898440714) (lf 12819226783) (lf 1153061709118619838) (lf 720650709317566472)) (node (lf 88521357631641) (lf 1744981) (lf 3252619) (lf 8117288045344570212364)) (node (lf 1417261) (lf 123710025162911) (lf 9150548914451132366872) (lf 15839395854)))) (node (node (node (node (lf 1335443) (lf 1153024869035114522) (lf 1335443) (lf 1335443)) (lf 130303739076749) (lf 123709890896033) (lf 1117002670025932840)) (node (node (lf 792721505079361672) (lf 122059750768734) (lf 792721505079361672) (lf 792721505079361672)) (lf 16845856923) (lf 16712114405) (lf 135803645984800)) (node (lf 6241394717) (lf 14228717700) (lf 3244301) (lf 1153009474664136712)) (node (lf 29140078370853) (lf 8120967253) (lf 1134992877669023772) (lf 1153024868095590412))) (node (node (node (lf 10134560903) (lf 108863463620640) (lf 10134560903) (lf 10134560903)) (lf 864788446912544912) (lf 15906676901) (lf 1117015866312949856)) (node (node (lf 10182981059645553131524) (lf 140751448539196) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 33538661785629) (lf 2039929) (lf 114361827221564)) (node (lf 121508719763613) (lf 647179) (lf 3244315) (lf 114362497957896)) (node (lf 15503515811) (lf 14967070875) (lf 963886878154211412) (lf 129752707055630))) (node (node (node (lf 110512261243017) (lf 999913477223727136) (lf 110512261243017) (lf 110512261243017)) (lf 93696104730989123072213014) (lf 991273) (lf 98415686041612)) (node (lf 88520954929289) (lf 7084401006900703232156) (lf 141304224653533) (lf 140752387989598)) (node (lf 122606352326807) (lf 123709085524113) (lf 3539287) (lf 114358604644364)) (node (lf 828755251310133384) (lf 139103322218653) (lf 6641602569237720039448) (lf 114361826246670))) (node (node (node (lf 94568470151309) (lf 140750777253924) (lf 94568470151309) (lf 94568470151309)) (lf 4362543145) (lf 1040431) (lf 120958292295694)) (node (lf 981871590655615122) (lf 1441187619047702584) (lf 141304359002305) (lf 108860778070024)) (node (lf 106113677893777) (lf 134155184283858) (lf 109962437615656) (lf 792723703766220812)) (node (lf 11879686285) (lf 9371954918371161194654) (lf 900812294920142876) (lf 129757271015438)))) (node (node (node (node (lf 2483101701) (lf 990906277566316570) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 1153045214564941984) (lf 6862999537914772619308)) (node (node (lf 936845490254913672) (lf 129757137469532) (lf 936845490254913672) (lf 936845490254913672)) (lf 35738222026781) (lf 16980549845) (lf 98418103189540)) (node (lf 4093878285) (lf 127008023044231) (lf 3162383) (lf 1153011673687425032)) (node (lf 125906229436579) (lf 1549291054145634328) (lf 963857191340261406) (lf 129755660779532))) (node (node (node (lf 13356032135) (lf 140749300826144) (lf 13356032135) (lf 13356032135)) (lf 1532083) (lf 135255434215622) (lf 9150548947436481200212)) (node (node (lf 10268893319) (lf 1153043563014766652) (lf 10268893319) (lf 10268893319)) (lf 95507501207548606221221916) (lf 140754200477880) (lf 129754990010428)) (node (lf 990895282853224602) (lf 1925327) (lf 3211553) (lf 140750777024520)) (node (lf 1384489) (lf 68725987057749) (lf 1008923973939626070) (lf 129753109757966))) (node (node (node (lf 7379454317793767399558) (lf 1062970469076664352) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1515671) (lf 16846266603) (lf 806232303625043980)) (node (lf 101165808427158) (lf 4362592303) (lf 139104664395965) (lf 5903588682303826657288)) (node (lf 999903581619609754) (lf 123159329751184) (lf 3195229) (lf 792718206208000012)) (node (lf 15772115117) (lf 1135028616763703452) (lf 1008916277895102488) (lf 140750105313294))) (node (node (node (lf 9961593105864873598986) (lf 108864269058108) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 16711622837) (lf 2007251) (lf 1112477079225761818)) (node (lf 1286173) (lf 106115691323553) (lf 1157564758855778496) (lf 129751498997768)) (node (lf 123708011454609) (lf 122609976631447) (lf 774702708455473176) (lf 8191093036038052151308)) (node (lf 15906218149) (lf 1843297) (lf 900814493943431196) (lf 936836693758312474))))) (node (node (node (node (node (lf 286739) (lf 108863463571482) (lf 286739) (lf 286739)) (lf 97318390243469) (lf 123710025212113) (lf 900825489059872796)) (node (node (lf 97317584773261) (lf 140750106263612) (lf 97317584773261) (lf 97317584773261)) (lf 16711622809) (lf 2056403) (lf 135803645935642)) (node (lf 1946378253) (lf 9445602264933595545760) (lf 3178761) (lf 1062934183581794312)) (node (lf 8265006124671490523280) (lf 1108007568553853078) (lf 711654512695427100) (lf 999895883695505420))) (node (node (node (lf 11074084997) (lf 1153042461221421082) (lf 11074084997) (lf 11074084997)) (lf 106114751783057) (lf 15504007331) (lf 9298023798844391161900)) (node (node (lf 10403111059) (lf 990900782289879100) (lf 10403111059) (lf 10403111059)) (lf 33539064438813) (lf 991351) (lf 13960110256)) (node (lf 103914654638235) (lf 1035945575865442438) (lf 3178773) (lf 999895883427069960)) (node (lf 6641602578041397330052) (lf 6376087579) (lf 1135006071808557108) (lf 140751448145932))) (node (node (node (lf 1188972292462395396) (lf 1062952876890357792) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 93091568025198314593337380) (lf 843877) (lf 806221308240166920)) (node (node (lf 14429708439) (lf 17181573318) (lf 14429708439) (lf 14429708439)) (lf 139100906021045) (lf 17114816747) (lf 16577593542)) (node (lf 18144022421519) (lf 647183) (lf 3375413) (lf 1062970467466051592)) (node (lf 101716705222821) (lf 12839492374438441861148) (lf 1144037460319125600) (lf 103365904662542))) (node (node (node (lf 1155085) (lf 999895885306118180) (lf 1155085) (lf 1155085)) (lf 1564839) (lf 139104127590573) (lf 135803645820940)) (node (lf 32437673631771) (lf 12819325103) (lf 9445872510601273245884) (lf 8117197971152999383048)) (node (lf 10625612834976808796184) (lf 14698602707) (lf 3342687) (lf 792721504742932492)) (node (lf 128655344124076) (lf 69825364418591) (lf 8265096191712208519192) (lf 17181491214)))) (node (node (node (node (lf 1335429) (lf 891816090647625754) (lf 1335429) (lf 1335429)) (lf 130304007577741) (lf 123710025113761) (lf 1008916278968844328)) (node (node (lf 114909770817673) (lf 15839314096) (lf 114909770817673) (lf 114909770817673)) (lf 12685107355) (lf 9224480056518695862450) (lf 114359947124768)) (node (lf 51129237069837) (lf 15369576581) (lf 3293449) (lf 936836692550352904)) (node (lf 1859747) (lf 8120967255) (lf 954848892573876252) (lf 936852085981806604))) (node (node (node (lf 1351813) (lf 8117306070738196004896) (lf 1351813) (lf 1351813)) (lf 7084346957107568115856) (lf 15369789605) (lf 9298023806540972556346)) (node (node (lf 10182836931263069306884) (lf 990906279848017980) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 68723839311925) (lf 2089207) (lf 15839158448)) (node (lf 121508719730843) (lf 14027399305) (lf 3326229) (lf 8191201120230085984264)) (node (lf 3154452519) (lf 14832853147) (lf 123158725263456) (lf 1062971567246131212))) (node (node (node (lf 110511187370119) (lf 999907979665588256) (lf 110511187370119) (lf 110511187370119)) (lf 1098981675520925874) (lf 991333) (lf 1112477078017802248)) (node (node (lf 270361) (lf 999920077514719324) (lf 270361) (lf 270361)) (lf 139101174472885) (lf 2072701) (lf 122059750793310)) (node (lf 88521357615255) (lf 123709085573321) (lf 3375425) (lf 738667307118739468)) (node (lf 6789194545579406164104) (lf 123709890977949) (lf 9150296712871999160344) (lf 122057602613262))) (node (node (node (lf 9887652997285959254020) (lf 114362498187300) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 2023575) (lf 1135037413930598572) (lf 16577331214)) (node (lf 102815008792731) (lf 17114325167) (lf 1153061708849987774) (lf 738665108095483912)) (node (lf 123705863954589) (lf 761941) (lf 3187075) (lf 8191075021639542636556)) (node (lf 33538124849165) (lf 122610245099679) (lf 9150593950447406153752) (lf 17181573134)))) (node (node (node (node (lf 89070240841860) (lf 114362498105370) (lf 89070240841860) (lf 89070240841860)) (lf 130304812884109) (lf 141302345474209) (lf 8486529186987256873000)) (node (node (lf 936836693155217544) (lf 15839396016) (lf 936836693155217544) (lf 936836693155217544)) (lf 9224227824150620029082) (lf 16712114389) (lf 990890335050367008)) (node (lf 33537319477261) (lf 15302459524) (lf 3260685) (lf 891802895299936264)) (node (lf 88253503491431971867082756) (lf 6510256153) (lf 756691608480841758) (lf 114362497990668))) (node (node (node (lf 11208302727) (lf 114361021759520) (lf 11208302727) (lf 11208302727)) (lf 864788446778294416) (lf 16443547813) (lf 1117018065336205412)) (node (node (lf 10182981059645553180676) (lf 8191345264005464424508) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 68723570810925) (lf 140754200477940) (lf 135803646214204)) (node (lf 121508719730829) (lf 745539) (lf 3277083) (lf 990900778800218120)) (node (lf 11745419399) (lf 14698569883) (lf 1008922874427998292) (lf 108862388830222))) (node (node (node (lf 7379382255801213173892) (lf 129756332032032) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1515699) (lf 1621361843396968488) (lf 135799081385996)) (node (lf 101715631349897) (lf 9298023808194401697964) (lf 141304224653501) (lf 140754066063454)) (node (lf 122608365609119) (lf 123159329751240) (lf 3211609) (lf 990868890009583628)) (node (lf 828759099802173576) (lf 1135030266232520916) (lf 900814493674995736) (lf 990895278289027086))) (node (node (node (lf 94568470126724) (lf 990906278237405220) (lf 94568470126724) (lf 94568470126724)) (lf 12953526453) (lf 2023669) (lf 135804450734094)) (node (lf 981886983952629915) (lf 1441187619047669792) (lf 141304224555201) (lf 114358336208904)) (node (lf 123708011454621) (lf 1761367) (lf 702645114417414168) (lf 891802895568371724)) (node (lf 15906250925) (lf 9371954918371161129118) (lf 6641602571436743295004) (lf 17181802510)))) (node (node (node (node (lf 106501) (lf 999913476821073946) (lf 106501) (lf 106501)) (lf 12819243183) (lf 15504023779) (lf 7084360466799689891884)) (node (node (lf 1204243) (lf 140752253747292) (lf 1204243) (lf 1204243)) (lf 68723839311931) (lf 16980549813) (lf 114361223118884)) (node (lf 6241361933) (lf 1035945575865450695) (lf 3211535) (lf 846773496096194568)) (node (lf 125905692598437) (lf 1549304248956256280) (lf 1008893187614048286) (lf 140750777057292))) (node (node (node (lf 891803995751907463) (lf 891816091050278944) (lf 891803995751907463) (lf 891803995751907463)) (lf 1466531) (lf 135255434215590) (lf 9150593983432754987092)) (node (node (lf 14429659287) (lf 140753327587388) (lf 14429659287) (lf 14429659287)) (lf 106115557187765) (lf 17114833147) (lf 135805525262396)) (node (lf 990895282853224588) (lf 1925339) (lf 3244321) (lf 990906276358357000)) (node (lf 2751766537) (lf 53332555767837) (lf 1117010364996714582) (lf 96768029392910))) (node (node (node (lf 7379454317793767399556) (lf 1062971568588308512) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 2023609) (lf 1941739) (lf 1112479277309526028)) (node (lf 101165338640520) (lf 4362592287) (lf 139104127525053) (lf 6051162634893771505672)) (node (lf 999903581619609750) (lf 123159329702032) (lf 3244381) (lf 6936669403027247153164)) (node (lf 12550791331) (lf 1135030266232471708) (lf 1026930676404617240) (lf 13960265742))) (node (node (node (lf 81605370723245044522893318) (lf 114361827196988) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12953526441) (lf 2007219) (lf 135801498451994)) (node (lf 2214830107) (lf 106115557105825) (lf 1157563659344150720) (lf 140746615275528)) (node (lf 7084274890716363292816) (lf 122609976533143) (lf 810731505474502680) (lf 846773496364630028)) (node (lf 12684992653) (lf 6510338141) (lf 6862999529118679597084) (lf 1062937483324686362))))))
set_option maxRecDepth 524288 in
private def p15463 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc5402c842d038a10fc02a49b7840613ba2a9c553116626cc43f49b584f2129412749b3810e26c610784ee935f00bc21a831a899313fc27e84bf897e13c2175c2eb099213c24d6c41f087d154e3ea88a50aa622ca4d5c361070526a6017843508be062c4d281ad0352263e13c824e91b70e8c1e240d781ae236a483c3a3131d015602a83248aa71e3c07e855310da00843968901006606fc4834553868e00bc21a83170656154c4d3c2190951239e17382968aa71cb42a9890081e303c41db83b911ce07a24d2c43108de127418d44e388de127427149a3875226861a688e8933f0cac01c8056933b028c08580ea9337237403449998656229229bc5370a4601a24cbc0330e59265601980d10085264e18a8991894210e24c7c3ff0789263601c80169317020449249898a3e14cc4c3c0a301d5249e043892583ea13ba489c189002d24162178437091d035606a81cc80db047c03640ed874a028c07649018e5a179600c80608adf00cc034419380660112004c193001115ae019807a8ab30534255800500d107360e281cd04e1154e019851111ba01ea2a6c039124d0196032890080ab0d8402a44ab80ca2412221c4af08850de61cd85e4848f12ac1bc40e980ca03a2076c06501d903ae03280ea80fb018c03e407f8472091a03cc06300fd01a6031807880c30184034406d80c201b2037c06100dd14e62a685388a5f153429745258a9a1492280c56b0ab10ce62b78338801315bc00443398aa60ce2004c501001123ce1b489128a9312bc2a44287895a0a1a478c4ad11e1179e25685e691ab12c447941d989620762278c4af09e113b625784ec897712b425d44b7895a12da056c2410159093e11d824e888b12c4222443d896210f2321c4b111a910fe258843e8a5b12cc321438189660e021c1c4b307050e1e2598386890b121449244a983fa14b2253c4a70951076e00a81db01f1261601c832b00520fe402b8059062a0dcc1b88439083e015419249838072009c0e4832b00b125960f884e68ae307c40d445138a2615c44b24981805e0dcc21b831a8abb0eb42ae4927804e249a4bfc4c503d125f601a897c92f302044bc497d806e09c24bdc08711e9017e00d805e92f304cc4bbc02500e125d6094849480bf0344022405d80ba002c02f4973893613824b8c41306b925be069840502d515761d5848e8a6715c429945518aa215724b6c5090d7715c428946b98d721aec138496b803625824b4c02f062d068e11e81a292cf0ea41ec49658a12011214bc23d052d0e1625983848a6314c4058856f0a4d258e28985710a122586069804492bf062c0f4495d823a04843d0495b86c2123a4acc47d09c1255e069804a92ab1424294c5710a51254e017831a92a3033c058456d87e212cc06383848a5715b4295494f81a2012e00d804a929b11841a0494b88c6251a4a4c341128f118424749458a6215bc29d49098752242247fc4b311fd250e05180ae928310541ac493f811223d249ec3b501ed24ee20a8939865e0d6249ac02b126924de0c581e29263062c0d345ed83f617b2481c02b031624c22a5c56b0a95146e2a6851a866b0cd41998902926b07ec03b45418ad61502499c5710ab924c60fd81a6925f0ea41fb492d876a03d2035c01900d524ae25984af07f524a625984af07e1249e0c58016924b098c245843e924704d40c349218032011a48fc28f01ed240608089170146240229bc56b0a6d247601c832b0645246e0c581a89233090411f8016922f018400f811100d10a0e02c8057050603721fcc029062d0fd61fc833b07e9245619e833f07e5244e0618382922308ec13d824e921f04d41ba490d808a147628e856f0a0d242e12e825902c1242620583da920f1454023850b8ada142a482c3a7029a03aa481c0a301d5240607588d90a2123fe1b08384897312b425c444189621102129c23b04a5057611d8277049d056e0ad826902b923f628985518ae214f2282c5050aa117ae270813507b1110620f84408a9f128c128424d84760932128c23b04a1152625f84ec8a5b117c273c18b03c913962b5852c892b0ebc07a424b8476092a213c4e708f2139217bc4b3017e0d841c142dd895a12542f34285895a0a1212ac2dd05ee09542a4854e861712b42f541b5896206d4213843e81c711e4243837481b7038c12e80da86130c2c12c830891f7135427f83d7050b0a1424b84ba91f30a0c070826d03a923de12c826703a923d60998569805a01c2281c5030ad117be10a85ed805601ca2f4c02d062d13be01680728887110c13484ee89d7081c0394443895e0e0c24384ea83b306cc22141d383a6096c0ec45e7850a12ea25ec5e70bd217b41c485ee850f0a1c25e45eb850e12ea2f3c5e50bd60e2c2f345e5871e0e542f248f38372107c21f48f1892a12da477c277060d23b628b85618ad61582475c01d037e011a474c45f0681239e0c7848e8acb080c23545458aca1512035c06100d52396045857280f7018c03d457383ea01ca2a3c2550a8e15262b9854891c7072402c48e1819a05a246fc51111bb15bc28e48db81aa09c246cc56f0a61235e29985710a3d150e28a856d0a85068e17584c9052d066e0cd81a3002d015614180bf070a190c06f834d00720154191461b850205e40704447888e114430d48d5836610fa321c0bf070512a625484ab0c85) (q (ReplayFast.packedGroup 6 0x58431182a50c3d058614f82af0c3902f605d8160817302f405c80168c6b00cc486807a8c6704d426c83de8ab3236446e83450ab118c601986e28bb7030c00b439b894a09421c9c88503de21a212ac255072617741c785e087270e4c1c8863484ab18c42ed839b0c6506be0d78254897b095c25d439988aa112c31c439780760c8a1c6c03f12310de625e8379072e0e441c6863e872f18f41cb864086f30e641bc83930c7518de4be805a88a3287c22884550c6d287e30a844f0c2128761b78a18933700cc4cd8510943705041f94a19823e13ec47683c4942f00e41904a0181fe2802062c0c50176015a0a4c025029126761d2899c942b117c0f44a1386de241a4f3c0f913c300540f444fb803e047c0304335819a03fc05180b10a4e237446c833489830a3c07c43198982130c1a0428585ba0a1418c449389fa13ec24985e693ab10541ae499985c20a5a457c177059a0c1a126c49f098a0a5c12c82e709520932273c1f103160cfc1d783ad09ce07a410f8296914b081c03b44eb805613aa178c33d122a0fc417884ec90ff04a41d783d890830064408c11900c11cb609989e08d6f266c28346b588e211ac26089d48a9b0f5c22dc45d08b60dcc290c371091d0a56182823683d700644f341db89aa0f5a050c9990a9a21fc3968025114a00e435b85e9062a1284508854d10fe1cb405080fd004a01dc45280390a42210435a86b701fe045440888af075e0dc40ed848f002e118c14a80a7068207ac07b834d05da057a508c423083e005c1928323069a23ca4ccc87f13321cb2507c34d05ed28361a68322940b0ed40af49ff862a0c844fec371070521fe29080410a9a028407e8569013a153405080fd13f91f5626282968aab0ecc502450587660ec4503449d868e01a21cec0d313fd01c60968070848f091c05842f587b60f6424e84c1091d091e002804481d7028c07540a18a9a00b405088a506560c542f484a1007221fc1ba836106ca0c940da80168293020c1078072814b0d841ba40a18faa21fc3968521108222bc06680331416006c4b085090a1a0dbc20285290a82140405880b702d225bc1ce80a5014209cc0a482470aaa141417a4a0b829610044f94a0987720edc503c42d0862123a501c8db13da14942b1487f8a9a00b435a86b710fe22945018039065617a418a832306e60dc420f855d091e2816231834094071534501812d0a9a00b403b85690a4207d404e433580660cd2501c8110e5a148442087d51403006c01989610a12141c29988dd0669261604e85689163050c2b7487f8a9a148442086b7114a0d343ea88b1019e27fc396898510fd27fe01989f4930b00b404184eb00e6083c4c249fd805a07d403b4573805a020c2b9454d8a9a1f52297c52f0ac527ee1b4838491b7100446d49f987520f5a4fbc5090d7617921bec37d06d527ae1bd836a81d705141d380ea93cf04444e0896092a306d4193478f93ae0d022a6c78f003e15324a2c3a5028603ac4a281688a9b279c3c7854d115e1484420811900c2145c2b085410a2a14ac202836f019e0f140b483a1028225424f3c54d115e1484420878f102201961d2814300c9258e01989628a6f0e940a1853701d525463c78521108222bc08c813f01ea027c459c36f12a1153629088410f1e04442a688b30f1e1ad435b801f13d600a41fc8315085a10c41b889d7091e13444fb89e70a56145403781ed08d927de35b86b50a9a22cc4f583f9086200a418a837113ae10b42ae85211082229406789f513ca22c24fac14b080627ce4f689f182d2150429149eb9166148442080cf012e27aa4f7c50711ba27b61a289ec866b050c19a8068922f028c058454d91661e3c00f85211082044448b85150a56279c2a688a493db052c034454d8a42210448b85150a16007c2a683f9019e011439649e78a42210400280330e5a00a44f3454d8a42210448b85150a56142c088801f019e0114396802900720c541b683730162027c00b84230a9a10e24f5c0db0b0527a603488df00c1279e18a836d12a115c60c5857093cb0d341a048b38f1e148442088a5022222ca4cbc27b01c12406069819291670cac4cb852110820cac396801912c624022a9c20300ed14862a985211166278e0168076916722cc1018520842b0854015807693c3021c107807493bf139428b49dd8a5614d2214c18f0851002600480b4937308740f245218a4222cc35b89b91149276e20b83da93b3063400b49d788ba275622d848e886712a40c581e905ce088412d81b10865274e251825293a3028c08384aa8867069c0d48433049d273e26a846c939b07dc23549bf868a26fa4d3c9a700f5272e21a896893930eb41d78296924301ac4b68920938f0864436c45f03ee07922b5c42d08620c342ae83dd08ca0d02290c8a50f1e1cb400c87d50066148443681bf008e141c46e872d006622cc2a9834700f601a443f821908be07dc0f28015001e063c4d2856b115e1cb44e2c0330a25270e1db848e8ad7050435a86b7092a15744088341029a0d3445845218e5a00bc459843500660d1c4d3856b0a42142c49081bd10fe082448d45138032047c068851300c127064b68060937f053403449bd804a02044ddc20300e5154e45288b30aa61adc4dcc05510fd26a60fe89a8933f00a44cf41c589aa11a202ac08d007200a4195899f07f2) (ReplayFast.packedGroup 6 0xc0411844f18992124c2f3847909e12a261828234950f0d1419c491189462442542c039064920560468814945f07245174a83882a0f6a540c11d01410116019804494ff0cec1ad4a7d83e207a253dc96d032529ce17f8a7294f312b425784fc830f248c51280bb830e02ec0c24a77812629d21dcc3b901f529d620c835e94e7081411b4a7183e208c2537c3af025e0f6a4fcc40713f10f1e20083c694db0434080884694d70ebc07d4a65826a0f7a0f2c46303c9250e13b82708217034408580b087eb12cc25783f489eb13d42a4410382060334122894294c7033c531491b805607ec48d42c5858a0f6a4c3c0a7002d03fe07f8986874b0e94532455182d615441e44a69800e02d2533c12d1269299608283c494c7044c0b54531819a03ac07f80a30a610fa60a283a707d1298617f82da94bf0cfc2364843823e047442149cd88be273252ec4b1064d236e08c88da94b711a419f83d69387090411e80f88a97117c23442bd80de152c15e45258a4a02d21dcc3b91385239e0f488e703c909360d6824d08dd266e22f899a94230cfc237427f84fe075213ac4df026a242202bc08d00ad06be13a81ae928b12045084537820a14da078c33f01e10a9e0828944853b0a9c14e41578822055a19ac01b066922be13b88ae851708041454a5986961022319c4170c650936163824c81db042c0764a2188be288252bc02d062910a62308428873709ec1cd48f3896623ca52ac33d08d9294e049835c94a30d2c207835c949f0d24526c32d06b5292e1d7812907b527ce048835a85c70b8c11040d589be035245ec08f1179266e14789e101e511ce239807a91c70bfc0c248bd86920cb44a048bb883e190a45ac4e50a1a017a456c3a908160f62443c52b0a7d13ae04184ea90930cac1fc4795865e0fe2399c41306ad0a5e1d68a0681ab0ebc09783dc80af0a5c02b80d500b10a5e01b803501ae073402e428b88be0a2c0f3413d852e1ccc45a813d0122221a09ec8b50f2a0d2c14b8733065e04f451a8359080e22ec42487dd827e16323cac7dd1176212445e8a13027a1e543ee88bb0ac6146c27d4849827a047c3ca47dd916a0a5c399832f027a1e544cd88bd116a0a5c399832f10921f740a588e2909322f414b8733116a0cbc424808f12820d244564849827a1e5445a82970e660cbc00f8029062a0db44248403019e1f744f981691473001429e85290161266e08888e39092023c20a835e902b009c471413d94720a5c399813d0c4b0214050459986920c8209ec625102a0a5c399813d12f222ec0508977146a22f44cd83ff0b3205bc2d7413d814221243128815052e1ccc4bb87dd028616640ad834b06b2101c09e46258c4a028251cc2970e660cac4564625852e1ccc51c8125115a0214012803906920cb431249a1876a268251fc20300e528e614b8733014225de0428976879b0f341a049ef806627b21e3c3a3078d255e4ab8514922f00cc4f7896081d703fc07548bf81fe245a361c34906520d6a25bc497096d0a5e14b88be8d8310ac189455d811626c214bc2971159138e1d4834b11d10ede51c8514852f028451f83290692157436186c11462117c0f4834103ca0b9c2668297076e281c2718312948f117c0f24a3f86520d242ae8887041e0d6c3ca8093147e1f722aec55d01420d241948357079623a22aec55d121a02822aeca470d861b04218842d13ae15740508a4986920d02523c3ab116a29161a488e8948700a4195831483d700cc0f54a4186520d5a0e5c14b068a10041d181ca947f212445d88410a2a142c424801912010e061b08380947b0cbc1ad49f3829627ca51ac34b1469244e01e891293ef02fc06e47ab820e042c3d543d5894a244216ac3d505a9266e3ee814d117917964cd85e48a87150c0cc4047803200cc4fb804684f309e425181a104a109f624c827d0975152e2a5851689af135c2364a178a16010a292c9df00dd0fde26f846c861704b40ad4073810a01ca124c349142d084624b830a82af13a40ab83f6839714941f441a7804e09240e581a6826f04dc1084077825a01da260c3af098128ee1d4834b1475247e1d7812f123d28ee20383f69473142c02f461f868a187a51bc1ff00e90846015821100ed238608a88e0946b103c1ac424b84f6092a4abc50b12ad1ade0678168808b1adc022496b806625aa519c0d10ba128c600981b5064528be0138570945b0d241968039064528ae20f843c8a4b159c2928068945301244aa80ae944f005407c4073804a01ca491c2ff1245053e053814f01e921a6109845f10d1289613d80de94470a3c0f34a2183fa257a50fc21700e9283604584ea921b0ca4189486983160a3c0f44641880e0d6231fc4210c7b1554247463b885a10c42ae83d68c73031c1c1462786520c52312c057064202fc141462381260d7a1b5c3b506f602ac1b54409881a0d5a0edc3a90812076a303c11d0222211a2fec3a9069a0fc22e5c02d063508ae303822b0bf90c2612285ca845708ac184462180520c6a30fc14d0add187608e861383de01ba2fdc13700ed0ac61c28a0d07050ab64828952854f0ac415a82a70c510a8e156829d0bee0a642fd429d855a0a74151861e87330e6430a84490c2517e601986b7008d0ab62fc861d055a188a152c6590cd6053432a429f826a0b620b0c1610c4e188414c862482c3))) (q (ReplayFast.packedGroup 6 0x27e41a0846509360c642f542f993a2235c30f416991322244060803b069205a43c5808906b505a639580d1003629343e940c192c6226201dc89900761b0c448403b9132258c41e803b01821cac44f87d3012a295c2f484a106ea0d9408a82f906de0cd440680cd003624040b485090a5202da17cc01b0bce157a0b4c39d11420ed420283c9078a0ccc48085070a1a23742a0856f12de0504157862b01e90306014832f0f2a021418a878b0942227c27d85170ac2150428a852b003e0db408a86b10d6622cc067840506ea027c05180b7079205a40b58489101a050415783b9051e04f201dc83d00761e2c00f811101821cac014832f12b2251c3e9852b114214fc0a586b68183228c4b1883d019a01044e580db10d6074c0df85d0807720f401680850fa61cac4b1831506da0cd4406812d128e22441a4803b01820be44ff4963865222424acc32f062a1f4c067836d016200144fa88a1128f101c47dc34b06ad18ae095813c8c53033c45f44bf802a03ea177c2ef097d0aa615b82a90c51026604a8099082a0d5a155c29b05660aac31540e184b609b407048b980720cac014899f00b20bdc45d8a84916f00a456548ab805a080c2a9813389de04cc04e405b80520cac01c805a835700bc0d5422f83e608ba454c093151114c600d8530910b08044cd484781122942409c11115591f6e0c58a7c8187030c4fd4009804600223c9ca7911f51cc600d8a28848f006c12342f5867e0bd2263c4c70681022e04588848d7b033c4fa456392ce1082045c8ab01421b0c0508563108e022c04887930fb61cc400c86bd1172258c42046bd81421af435fc3290692101c1ab46bd8ac6211c05086bf0d7a1084454808b01221e4c3ed8731073a03f44098959128d22a636180a08ac722ac45487930142024c1a4832912820d6451a88b907fa158c21048a993560282441c4a106e920560148039065620545654845811e2af2210c42101411f66002811511651e4626a8a5f13b51cbe244843880e707ec0394521867a11a2210c8831152022c3c88421116e148442280910e5e210428a850b003224043ec48a98d8622a2290c5210f2226ae01688e488f7122423d83748a43148400f8421116e1f6445489ab0e5e0344526ca7b09f526ae0498a4c92830d2419489408a430d2445444cb8652272a210c8a906522b4c063c4130279029e1d78349068200a401c842113fe0c8426580a7018e03ea24ac3af06920d0429080f909961252290c349007600440558383064112561a4803b075e0d0424a82f90646109429083d906c20bd2290c3490826148224ac03b06420be600882f9092914861d788e90a4100ee01d80a70642031c24a4959875e0d241a0832915aa104c06084cb084200340058495064223a4063852193560e0c4ac83dc88430ca418b86270942108429040c1875e03dc07c800d002203044ff4ad7863e0e5c4d54ad586522b4e1a4835685030cbc1af418183020a040c2495f83f2257a568c1230a712b3e006801100b1284e009800f00b11ade20186b69407045450548db89f6047c5094563874628720dcc1b91549146e46d81191406158c000851b10212b360ff89e2959721241958039128a1802564c12d041e278a4edc4d513b52aee22e833d0072290c55d836106412b1e22f83b5158b0d2c1a049e5876a279210bc2170bf52b0e1da8153024a03d400685529583116c1a04abf869a00e419188bb00b12af61978a34807b002c01e89ad062d18161978604946f118421c4641826228da302c34b0c811806424899114850a0614080de8bff006403740a5892e0292151c4350f290a76151829d0c0a17fc14d86008c0b0aac15086049577281c4244ab9886a00bc0d445378066050c29b800300892ac61b480c30159229601588a4847f08fc11e81f103c50856098821494cb137c5324a1f8262287a554c129155106ae1318257156206ac10481d6940b00cc47541ab847e08ec21a81aa80a319540a18a04809b01440268016942b07b450a4ab78402285611f823d14292ad604e84ee94d708f41208a6a8333008c0cc4ab3804a2632502c141047a090432a8659029603ec1da866a93870984132823d048203cc50289c2956308fc11d843503592abe11f823d03ee2852556c0fd023e041c34b8aa90cf5263611f824113192aae0978aa88acf00e42b34aa9875e270a553c53b02d12a96212843e83b3076451581b503512a8e10584ee954309140fb85f6852f0eac14b4a9f89aa11c254ec1f314452a364eb8a8c87d30fa4075406d823e01b4509c8ed1425159e01489188a73008430943e987d214e42b349cf867a273a243c48709c1196e0118113048a02ba0ccc2450331150e08e82450a8601ba138c65b0cb209c2537c54f05ad29b626f8a6e82ff242c0bf4701823a041c380481394da204c08b87fe9537086411a4a99868e011254bc1c7038209c24a3c947022e048c42e4947908e046445c459980720cb42cc460384da096c06e44dd848a180a269c3af026a0a3c14f80f909a6137400a80ab128e07a24bfc97f11cd2a560fb846c95270cfc1ee4a91868a01124b3c40712cd2a3e0498a508517087c1454a8d89be11ba545c219037a08c217cc2e902bd08be10f82f9045d01f60a0821900f9130609784c0944f0a3c51181e3067e289a4a1c23b1285179e28589008603) (q (ReplayFast.packedGroup 6 0x1b0c01f80ff1231042e08580510ca61b2c4e286708217014455486530ce21a1400c80d1020e27040c940ff8916098c222847f04ae12ec01781d50732035c19840518216199402880d70652099419780eb84c60e3206bc32f04c6095c017830f03aa03aa028c10b0cca098c130825704ca195406b89470cd605a404880930c8e19740af89ef00a229ac28f82710a660e9c07f4169821605a433240d78216199411e824101ae0504028865d012628d453f80fb0549035e085866501ae05a6361866081af042c33280d7062a00a432386550066002c334823d0482024c32e8661022a03340b48349141614f41ab83210cd614cc1f583ed133a03ec32c41698066045406688e114160ff447d866a821700b455788e50da1039e353810b0d3a039c0d586ae8217042c2b386a482170644353810b06521a92085c26304ae073c08584850731042e23f84bc81d7122c23f826304ae0ca425d84450559039e2428a2d0d49035e246847f06e9016619485e880a710c40b4404f944a0f0c02980eb059a0b3c13d824b02f205c417d83030a9e09e40d280d700b2013c0e1405987be069413c830d00b1035e029827b0496153c0d2827902f2128c075823b01ce035c1868037806e0162073c0eb00a60f941e1824b02f20c0c13d854f033a069413c82fb02e20b3415f82cf0216070c0738318838708ec02c803712fa0bd41e040e7809e0b2c2cd85b90b6e16a40738017071e209c0e185b485970b2c2e180170b56167c1c580e70b7a070c41342cb87120e542df80171562070e1b4893d0a5905ee30684550be9014e51280eb0596014c1cd84a5038609ec11d817b01ba035e17d80d70313120c1ba417b804e0622029c27b01ba0f5407582cd059e05ec08580eb05fe0f5402981c305960b3403a878480a709ec1f1805287ab05e412540f3803e0f52029c3c301d60b34167810b00a6070c1f080eb059a1634079817103860f84088885c81e70b2c16682bf07ce03dc079833f13c10f9e03387ab10490f9624c80eb04f60f9425c40538786014c0e183e1113a09ec07582ff01b9014e02980eb059a0b3c08541b793b206340db81e287cb0c0c06e41c3878603ac16682cf07be0e6c16682cf057e0f6c19f895e8313070c0c443c187ea12cc1e086d687c705e406e41bb8dc206fc3ba410b821606ea1f0c0eb059e0b2c23843d5823e13ec4ef80b6863316442c783950b25072e18c860c821703f40e5810a87830f041ea85a107c216721eac3e307ca17021e1c27b02f603720c4c18903510f062e385bd07ce167a1dfc1f1126d0ef60da8a8486ef12b425784f8863317d4226860a85eb12bc172894280a7014c30d424b84f60372075c0eb04950ab617a8447063219120e5c3c3078216da0ddc10b0b220ef42c7410b8b2a16ec1df85c481d709ec127847708f211f41ea823b055902c600d836f0215029e0dd80a710660ddc38f80eb0842072c47a8569110203f409288050036028c068836f0162149c46c84ab0f8d072e05080a7106606ec0e58881128221f20e5c77f01d6236c21040eb81420d2c0538833081e06ec2f3835881cb050c2ac8aa6818f2afc45c40a7814221f40728805091210840e5888102c61a8c3508329014e033c06340e58912108407280ea8913072c24d888081cb12243bf810101ca072c44081630a6a14ac09c801f019e028c24a80b1028a0db42b144958a6a14ac244877f020203940e5888102c6007c06780a3027202c41b689670842236429d86b68913072c44081bb0ad200b4050887d06920ca431383d306b1072e24a80a1039610841a581bb06b510061f588e88397072c38f8377814206ec527887c83971f1c0a5840113de148c2a088e0837706ec0e58833011e02820e5c37703961dfa1bbc6250375072e0b187c7037600a4244888100ce026c197831506da146c2108a59027906ee38f87c7006606ec3bf84890a2622020ddc0a10f8e0d1c24a85e914ae21f41a481cb06c206ea0e5c48911020224419871f10fa034c3e38537100a0d2424a85e914ae128435186a103760ddc0e5842113ca17740b48a3683770c7c19081bb1359177624a89cb011512562f380a0891302842ee877f011202143e3871f10661a8c350849b08420e744f7887d01fa147c19484950a6612222eec5dd014200a40478795065e0c5441987c706da0dcc1b8801f0222033c2f784210c2f052c4fa8a390d6d17be35186a107520d2c31f83408bbb21f4050806706520d2404c40c78806036c06385dc8bd704b42a941cb8066072a19cc06311ba0ce403483a11435179e194887c8adf052c54844cd91be27b224dc6bf10f91226075880488cb02242f7444b805e062c4b281f103ca1184212c905055a123c25281ac83cf117c0f34043803a010a1e2c4cd11cd0cce43281bf0e490c76414814b0f690c66225861885eb1154224844f0c2d09264798017063a03241c341698a0a1e3a060c1bf008d00ee0608169113e00ec44c88bd112105a606083bb005222641978795062a12841ba836104922242060c03b02d2227c44c80c1127e1e2a060c169113e0c641b8803b1132030420a87d30e561ac4359833311420be4448880d06920ebc094814f06820bd41c18425063d0cce44c80c102d2251c44f4319807622640608169113e10543e9872b14ae0c4c43f878b101a0be4450834b0752) (ReplayFast.packedGroup 6 0x3da1d6c0dd05962a1201bc441075a00da184c113061108e608e823887b7038c05b43c3819a08244c0843508aa1ad20b4c63b14b5031e42480c71485049e1a388dd08e605a2023c099008d03de09380f68483101412043c183fa0f0203aca1f00e902de25980b686fb0cfc1e142bb8222210a111c3b113d506c611181b0833b06744d440a9876202a2139c02f084901fe139807e834b00ac0d240c7861a031a0bcc179145908fe11f844a856f0cac55d40a981520df20bec5b3089216c20bac17502fa0f6a15ac2b7056a169c15d85a2856f162c2c482b70b290aae4ae80a085432ac400b4213896629720b0c2ab02c2084c31682a10c5d0aae17982ab02c10d160198345132a147403d448989de278c092809c852f07b450a8296890f25b4037447f9002187c3df43a792ae204212ec02106de08e20cbc245023a065a0e8c2f700b6074412e838286cf048c29c88ed120d08e612282ad06ce0e9c28a4197832e02d203ac2030472049403a42bf82960afa1c3c0c9070d11e646e89a680130db400442e9824e0ba2238c9550095098e13185ca88d728241a044698e4606fc431445d81860de222ac371135d0fee1d48ac08347068c1fd426f88ba09ba120c36f0481111e22f820114450dde26a841714be0ddc2a6846c888b289c04c4421852e0f7220dc0a3021202d21fcc245023a000a1fbc1ef01150fd6055897487df006c2b741ff83fe2ad2098c13115990fb625185ca8783062c1e042398406117c007823884df0ecc1a0415984de09ac0ac892a87cf0ebc09782e887cb0cc42c141998a1214a40014007800e0662095c257025626121f1c45f05510f7e122836f07bd0f86122800287bf033c00143d5804618a21e2c45f0ac90816102830084ff08d4119818d04fd09ee13d80dc87870f140f440e993ba03a21e0c45f0471082e10585fa83ab04240ea43ad836611021d3c52b14d10e564c983f8857305341a2810f13d102de250895a816716645168795052222ec17b805a800702dc00180b2856b0ae415a85a4871b13cc2a441cd87520732166c795059a0a4201ec34906520c8401e831e8713259c1a5830e86d30c0c27f430b8616106a0d8c1b105c50d9e011836885e30cfc17842e988be0ba2154c20d09ad084e15982a8833b084c0ce4291865e0a42126c36704990b9617284f4801f003c4dd436983de150a18dcaa909a5040e00e8102857f05340b8427784ee0b8415f8306858f127c26282c709c10b3e16788ee8633006431a4197800e065a0e6c02907620fe4441831481af035c0e6430f87520dcc1b882a685f711f424342f588be0a3c10084bf03d10ba6147820113cd07e61c189e50709069e0c581f9034d0b7e01a8986859b11ec4c842cb84b626b2077c0ef05d203fa161c43508d50ab6010861c854f15544a4429180520c5204cc099020e0a443818291020e0a9c40441838306242c25d42a78522044408381710d0e205c02a8814854b290c1b88373109200e4195802906760eb4130898d128a123a14cc8f1096e0c6a148c11f0522041c04c87050d161a24197879500520c54071847b0942123c1b0859910310a46088810702e2047407e8291053222f440d4299917a0a6426f880e853310540478a83067624e2148c111020e05c420a809901fa192c380864d0e0e137c541833b067e0d5c2b5846884e3117c10083f684c312cc258831e8133098407e811d020e04440b8827100ce0a4414c84150692294c02089410652026214cc681101e1a0c26f820115060a5e14b8a108523041c40d80fd023a041c088817104c209c413cc349082a2902138c0a104e207cc404427190421e44411426581262502131c36d073d0986083811f04c2202a06fc0b901bd0986088810702e2047c40e80930d8620620d2c1fb0316069448d42578256082c4f141d784ce09640eb424d87de18e2125c12711090906067839e847b0db4360423b83ee273c47440c78052031a11cc97f08d9064e0d8819303ad075630f814d074e26220e7c4630522257a0e1c34b07620d020d5c37b08390676434819c834b263c0d6419d88be28840c58435005e09320b8c1710ff1064e12c822082e305c43fe40dd817203720bcc795083e18020b8c7ff02e20d243fd417182e21b0c3fd417182e20d5433e867b08be07dc4e6834108da10b421884c3091e0d8c1b387fb0c4e002c190417186ae0ca43fd416980c62a1a03fc23905be151c03f410b85c213dc161830680ff1244157807e819303242ed404f8172013a080c361056103fe16487d481b3028c15340cd81ce033406bc029131a1b14014805101220cbc1ad831506962464018809106be11fc2468375082a104c33c88130d361af436a40b1814602c2066c0e700a2019c12b8265047a08ec07f80d7012e1a443298671020203f40858169028205c43658aab01b2028406685810afe0a8414c85ff11fa059a0b8c03301ce0144420851111ba12720b4c033047a090453580fb0d960ed442084cd0d9d042e07f80d70ce2194c348805100ce025c131826104ae099434281590286042c0ea869f037e165a085c1ab0da10406338869104c209944e1868502b204040a1858681af121423f82570976098c06b86c306520e64112823f03a9035e23f82570976035c075c26501d5035e1318257005e035c0ea839881ff042c049826304ca)))) (q (q (ReplayFast.packedGroup 6 0xe3e1d2838f06ee1d6a1d2c3b9071e0e944d183b101a60d240b18329007a1b0c1ab80db0826110c0df82ed044a17421dcc38f06ee1baa1d2c3a50dc50e460698390874b034c27183a50eed0e3e3ac838f0dd2034c1d8801d0ade1eba1d8c0d307de1df21d2c01d072315bc3cd438f8d7e1e7215bc19b010e0adc0b181a90f010ade0cd8091010e0adc52783770f3d0e06048820984120a8215bc16303521e72104c32f05220f441af419b810e1e0c0cd87a5086a082454f87a683371e0c3bc819b070108a615b82288337066c1bb87a687031d541a386e5003a034c022856f0f2e050c3d1876313ca117c3d24279818e1e5a0cdc8b70f2d021e043819b04f21db44268697078109e60cd808704f20224361888b0607022449242798f0a1e6404986c28337021c0cd830304f20dce1a4802d007a0ca43138a3106e203244a38382860709e44d58834833f0a441e9819e84f31d9c3a682790dba1da41a48033068e0ca4518805f0a0e237403d821910da1dc213cc769035328b452188491176107c05f805a8337021c49f8087033609e43c041a3811e22f420a819f8522181419783810b5e16b41c8838f0b0608442d9419b810e099404983730f3904261978a770f3d021e08488530f42224c04383b8821306a43b587b9021220da012c039004a21241958251085e067c0cd8643074a2a12084c3470d2a15cc387803301a2042400d805f153200ac09b82070a0e050403b88dd00d201ec42a821910960ea40d141098ae61c3c0688033105a06fc0fa802d041601dc050810902e106a60d4897b112e25e445541a98eaa0d1c3cb878303520234372803301a2006c02f80450a0e237403d82190f4a050443689a3002a1e8c4ba830283531d541a381a90762031c372803300be11e428343b1868e199433383b10dca00cc068801b00be0114283814111ba01ec10c898102da08fc3d189bf07ea1d8a0d4c755068e1de401187a5018e1b944d180d1037e1e8c02283450282053410c81a90ec50f6e42280b28783016401e802d0c4e0ef623d83da8773224c49287a08763260c45b41c5851208640e243ad92ee0a4419783d306bd0dce1b989b111ea20d21b9c3730cc61d4c3b48781082a188c1e1832f0eee0b2c371878d006603440df81090ec221fc18689cc86d30cbc1b4439b91ee13c20aac40706960ea451d83f102aa23fc1c2836b05f627e21b9c84b11ea1e5a08dc11b07bd059e0b38887015d0a7e0e48027145e07c4488893084bf135420b83d684a3290c424805b085e02fa0bfc20d09be0bfc09a82db02fe097c23b825082ff083426f82ff053e04d416d80d506360dcc0bf41d193a6094c1b986208203016c45d8a8503a20402114c849085a031c521808d017e016c114846c817f0cac01483b1075a27dc05f825b087e04020bfc2ff026a2984484839b02fe09421d8ca31141e0ef2041c083154509ee0f881c90052062c13d8930864306d44dc89ac8307060c05b41ff865600e41a6832106f6247416185e914ae107c250863c826304c40ff43a580ee2ac2173ca21095223a417389c8830f04d417f8186859704d410684df14c2248c1cd8a64852f19bc356861f0cfd098e215845304c507ee09b89811236240c11182cb049d063e14b8ac107b904ce49a81fb026503c61a680f1031d0dae09a88ac863f0c9c0534011869a2794016855508c2062c0088273122611f41bd836b154a0694186831e864b026408e8324871b094c1b983ec86fb050c4f888b083470d3411f83bf06f6068a18ec1430639084e12285d48023004400a80ab042609ca1bbc4d505410c9e0df81ef12410c9604582e385fe0b8a18dc20d09be04d421042ed8bc611d42ec42e992520c3a126c0110981088e1d4834d061e0a9c1bd824d044505b620583a9069a0c3c2aa82a7115a0f5c1bd813509c20fcc2fe815702da0e341bc42e383e60c6a161c4b306490a4e00e891681ab0354149837306e2094412f8a07151904260518109048a1cc20d4c86d002a25d2078c02d0aa6080c22f88e9134a03c20c7c203031d064e01784a9086a07f40c5819303510936008832680270a3c22f82e9049607a419d824d00262542152c4cf0543117c54a422184c210c4110418f805a117c4d2834d068215541d8837d0026063c109848e84d707dc22f82c284b3021c320422193ae11aa0f3c3a50a5e22fa0e2c1f703cd063655b820108be111c14781e9002a06340c7822105c609ac12c82ed0772136c537846e82030cac01c8a850202290a0c1c34d0aa905a61b083d68103091408e80ae80eb05a40408075112d05d61908a31054105a60b488970076104422a827503b613541b68a4b0f06007c050845f078211020b4c897137a05a444b87a70f2e031c0ba844882d3225c225803b01ce1aa400f841709aa060c1bb8169149602840f6836d08b6202404c81c5014610d443182450a4905d6152841709aa276c0ba81730f26016a22ac4491111112e44b84491186225c22488db11811126014832b14862124218842506e9074613681d088830714431842b04710c0e0a68762851b1f2c0a68808830718cc14684970606136409a8417149608440c1432589620c92034c2bf00d1062623b818885df13fc17784fc884b00e41b28361077a005a1b4c02914ae11ec1ca428d882e13641b4415188fa1cba07bc151051a) (q (ReplayFast.packedGroup 6 0x20fc1a48329146221b2057c41501262754165833b047604f2056c0ad0e1a0ca41a487330e2902b604989d504ca0cec11d873c811701a40268015019a0eec04380f10042022c01988eb01a2142435d8529055a028409a820d05fe137c16d824305b2035404c8003015e0db405186870635022e1bb874480d3013400a80bb0776021c056808b00420d1c389803311d60344022850710a2050446e86bf123e01a442f408b80421c4c01988eb0a12022c30386bb0c2502b604984150042099439d803311d6034454c86c90a12050419286bb00de07bc056808a817703341dd80870176215a040c021010102ee05d80a10e86231436982e310420be4469834d061e0daa05dc02103de04743a18033090e23aa056c13511c500561dd8087068e0054416870901a20c64415821906520d24518886d106100561a380ad04ca1c6400f803301a22a6402f83190282141c10c88dd10f6268c4368879002a187c4ba8802815b0d1c43780930e2e034418c821910e621b40fb827e809b013405680bb01ef06a441a40bb8136031c42540ad834601d2026c04d015a0f9c06680bb116e00a44258091065e1e541ca842305be093414140bb916e0ebc07b812d0d8e0b8a056c04d020202b41dd808701760e04078c37710b102ee0e8812901e202840f7811d154102b605688b710a102b645b80f1118901361dd8087021a033402684df041a02b405d86950452212a05dca55034d02b6046817e809b22dc428813505fe023445b80290132231420a832f0f2a248c05d8a77072a28ac0a88287015a108c02681ca821b04041dd8087026604e409b8091065e074410481710116043426e4137819a1a54050809903de091442b81d1020617dc4248467045104ce078808d018e2314081c377118d04060808102825b00a419783950902015a081c82d035220aa080c0bf01e310540468280817f0234063886e80ef021c012804e80e703241c1402580ee02fc0b18073020204cc01287de817f2604506807309d61bdc45287df02c6036c09687b301a603341038137005605640d287eb02b603bc1a184030a6205142e7838b07d101ce03980bf06e6283453380f0817f0334039813300e602fc452812d01fa058c0818159869a22940968981026e0694273842f02b2088c32181fa820703941ce8a01103d03963818741019e100c07240bf914a04b41988a5706da1cd419a881680e713ac0b1802500e6222203bc077017e1f2c080c3730f9102fe03b8071817e01c4455837310c200b410b8163014e1c8406980db01e20e34096830880e302fc0388373111d03c63908a01100d01c60168163013a01c40ec40bf820603c401685eb005a058c4448039065621245218425128a05d405f834d020103c645b80f11111040e04283ac81e302140cf897680ef01dc0748149005a1574564820b0dee1f043d980a1037e034c238810281d305240b1820f01b600b42ae80cd1592082c0e7838d0142278c07e80e9073a00740698347008a050c343881701e2207a074c7030286033c0118245014607840b3865b053603a203bc077005a23943f640778ae626ac01681f500ee07620f0c0cf042507663a18a011041073e4018a010e31013e02781d90f42073c0b08798839f013c0e741d9809e1dec0278757010e073c3d481d905261b9a0ecc7a101661e620e7c7a10f320ca452c87ac834f0cbc4f9419b86920c8c56b800b0c4d013e043819b056e069c3a881a70cae0f0c02741b182c21e020d3c1b1009e069c0e7834904e20b9a0e7c6e300360e420d8c4e3009d042e1878626809f042c027816186920ca44b4802f007a189c2178361070609b421f83968217013c1948969005e00f431380cd085e060a027c781034e013c4a381f10316058c4c08969005e0c540668a2b070e036c1b880ef04aa0f2c08583410cc6252a085c35302f903be13e82dd1261013e0668781034e058c077802f03e2062c0ec8387009e08142098355043a071c08581b1039e0684112846303c2058416a82d682c325cc0b0813c844b07c41a083cd09ce0f3c16d41cf831600bc4c08953085206b41278371039e19b4247410b843a071c0c581f1005e0efc4b2823505c209dc183810b035a0b041868a92843b07c40178571126208cc11b830d043e0b3c13b88af15261f6a102c02f040a087414c8227044a0d72113c18b03e200bc2b88931061a0de405c8996843b087c0f88971044a089c498827d099108160c581f113020efc4b281e505d60cfc102821d045a0c341eb83d905921382116c02f12a606b44da82c7058908760f8802f0ae224c418682c707ad08164b88205045a124a102c1f1005e26044988231040a0572027c02f03160e1c19e834f06a21f6c4b282eb009e06c4249879e809f062c0f8802f0ae224c411b830d04fa013c1bc40ef834e058c203834b075224a4017898103e2062c153830f071202a44a989f901de087c10e8a97007e24c400b827d132e1172077c34b0aaa101c1d48929077e03bc164892f12e613a41728a9714e106ce203834b0752062c2aa834105e203241c288ff08fa27e44b384e105a20b4c49841a7804e058c0d383490b3228b41968261036a09241d48485158a2a9412d82670366180c31b41a78f020724048802702c60376197805d142603740d3829e856f066c04382b702c60e3c04a86c30f01) (ReplayFast.packedGroup 6 0x6401985e5028224540618017007e06dc0f683b700dd01ae1d482e880af0d2c2aa8845005e015c4b48315085e02dc01e872080af21141948720809b008400a8009019a07c4026802f151e058402b808b12a603bc053806a8117015c017818b02c207c413583bb01c6062423d827306ca005c01885130e75015e0178056809b062c0f8808b012600bc04680ef151e05841c380a7009a026405c80df144a071c498409984aa10543a480d10b0501360c5802f02c20e1c0f880ef086e09ac049830d01320bfc05581c701be0de420a8a9b009902ae0498a72813307c407780a703160e1c0498099038e07040d080df06f21054213804d043225941df81e5046a0cfc17e817713320ad40a786b8814f106418282ef115102660f8893102ba08da026c347009a1cda046c18b03e2024c017834712d215c44a981ad065226d40468219009a1cdc20a8186811b0bfc0f880930469022e017884500af0cbc3ca8291086e0724049805d159e0a7c17f822f00ae120c0c4890f082a130405e81848043002401080750326225a03cc0750e450086004826b019a00540048079004201e43a188c511a22604369816d11a60064369834701a20be454c83191042050410c8975015608fa03cc08d13062312010c9c50e85005600480210029018e15181928043008402783bb03621e0402ac02f065200f4313896906f610dc1ba402184d62a3c0b0879c802b00243c1801384d61e92004c0130012001400a805500f2018c04c80a70042074c41d870b106a0e8c194808a80430084056c3290336117c4e681f7064100860108347109e1c3401981bf01820ae42fc80fd024605c40a08885107d029e03c8063013200841a386970d32216c38881bf08be17e441c884d057e2734051ca091491026605980991099027e1978091034e0d7c19e82a908390266059829106da0cbc41a8091034e0d7c19e841d0552213c1b3883e80f32174166809880c720bc41580b300c501560098009000a1d943b887670ede015436e801d037e1da41a483291462271c1a2405581661da2009c013000a0d2c004801500aa01e404f8095014620d4194803d08020d62051c6c310a1027e1a58099013e0ca401e840111f5027e066834b0d1a01b44e64099938a1c4a03cc6970d3220e4426885d139a117c2828a4880c72714384405580aa018a036c50511d1018e41a844902f101561a581a680270014004877314b20ca43b44009802a0014009800900aa018c03688db00f1022e01981bf140a15d4093850680f32714393406d811e0cbc53a803a80c7219444d802100c62274199872500660d14445821906920ca45188a4704020c7a031c3db11150156027805503a606ec3c383ff00c6106401d40638c1e0ca43c0405587b61e02004c005108a004c004805500c601b403c8347004206fc06085f901fa048c0878141014e0124442880680f32114024872080db21144e287170652296438e4063938a211439440558f020126194804794b200ea004c1d3000a00540278333113a219439280cd00660d2c03186ab1116281422f88e9065215d4284850713ca1414294880b121a184408380a30011004e0098005002a012402a806d01261b0c023806a80db024c36189c50e7501ae4e2873c80ab033416683db065e1e54148802914ee0db40c48057085621d40108239051604f2024c09300aa1b0c5478871009200cc0108347037e17e44648141029a0c9c40c824b114d012602480930d861cda02ac0930d86232a026c0d1063101261ed832f14ee2332023c093151e1064182839b03ee0a52009c005009e011c026801301261b0c3cf809308320d7419e82a906de18c4371878d003a06fc0688121048a0664024404d800a024c5278108808f001404986c30f39004e04986c30eed00160098837068e0054009882d000a1dac429836f004207cc023870f012e036c01980d109f603cc2be8515032a285a023c013002a215c224884a800b214c1b7876b023e008434786930142022c09f81ef048a1464288851500da151446e852b10aa065c034841b016a032c0b8809f000a0ed407c892d0512050415e81af00f1004e00a801300ea1e0c44989c50e45004e00a801300d6013402389c500aa011a045c2ab0a72028202ac08b0892117c02a80a105521d1202ac11f00a9022e040845f0552231a040c11f0142015612e842b1399011e1a380550e7e00cc06881bf06320c9c10c80a1088e011a02ac6cd00aa2302026c8d1138a2314026874280d721dc4e280bf0e31013604680c680270054027877906de008c026803301a206fc02485090f2e14a405887630f4a01a4106801280d30aac1f080a0809b0134372406188921e5a026c08d04f1001e0f782ad0a3214542a2852b07f208f40038080802b013400a81d30776021c034806100d600cc068805f0a12141c35d88dd011606fc15680a70132036c04a857a8133137c0738415026a09d45368a83052e026419d818f0bfd022e430834909c623a443383af08fd01ae1dd8087009a0054034870b082a2b543904061868e1ca401980d100be0c6428482190d76007c035806103da0e4c07e844480d3007c1a38469112e1c8c4a785f910c6222428489a30d762254156828d031a028200ac069009a00541dd8087068e022c056803311d6034428483190d76086415680af04e2))) (q (q (ReplayFast.packedGroup 6 0xac007801104d61d1c02880650e0d0146006826b00b600ac01780cd00a21cea02ec00d04d6016c015874280b7003c0f5801080a30d24194803d0c4e0984518831701920d84250806e801b003c00881eb001900ae020800d0056001413588c5039209ec02d400d801a0044007800500a20174031834906520d5c01e80cd00ce0184088800b0646009c4868431117626b446a825b097605ec09f813b041a088418081aa80c70144006805d0652251c056405f86520d24130831308b60f2c524405d800a003c006805100ba017c066845f139a194439b801300d5017e03381a701220cbc1a5809f05761f7202ec00d00a20e041bb873c80a30034007801100ce0014028805d08921cfc08880db019e025c46d85770e82268409d405d801e004403380050072036c38c80cf012e04442bb805d025e02840f781f70af9017600780110222268c0724039819a290c195803910920dc41618a0709a208a2028c00f00220d1c081886f00a22304040840506de13ec50c85110742117c02f8a9c80a3003c00888c100ca205a01bc0a11502184a013c31108f602943218450801b0334007801100ce0014013803702f20d24194803d01b628c4067800d00a20174088806100160c8c1ab8079051e018c206874a80f307a40dc81e280c704ec0ad831d0b9101861948627077a0c5a02ec349065205e4399874a80a30ca40bc80db0bae0fdc38d400d81b6019c08881f30652003409f85cc801b07cc0f68349065228c4130803d019a1ccc028800d00160c8c02e83af129a0d0421f81dd04da099c07d894702bd017609c83890b1a08ac2e6815b02ca17ca028c3290692098431380c9061e27f201bc0270e7602440148795065e00dc028828502f901463ca8091065e00a401b829100ba08441cc40278e8622dc4624011801e019c004826b001e019c00480270022001402889c5006a2132028c00f00ce002401380cd000a2144021c02f06920ca40b0862704c20c3a013c0050086215a008c00f00ce00240088051077600d400280270e190146008800500a21c44002864f001e019c0048011005e0334030834902160582030c0050e190146007806700560022008c00500221c3a021c00f00ce0182008c00f00ce00240e4800504a2212a007c01104d60d1c0078079002201442ae820f13c603f41ce845f01d201f4069840500c6022415084cf00850226401887913ca21ba03ec0d310ee233c00e8a991182050c4f2881c80a30044135801100fa013c0078079068e014422f81f7139a0a84267808900871014069803306de04542a883c905e6156c2af88dd0a1601ec54580428113197c00983b080fb00441358779001e00741a3804f00f2034c20280630ec6004422f856f0f2e27943d140798022001403e855d00f209ac416407980fa004410789e301fa1574043800f00660104002834706de01e4050812b02e202c429388dd11b201ec0e280ec80f30344019807880fb0044030c26b00110046030802d11ca003c002885700c2014402081d90256028403e808910f6081c00288570082076409580a102260e7446986d300222312044c00510ae046c272850d12d501f603b88d080f3091445a800280c3013c1dd80610f4a00d43ce406f929607e2031c10506f90186007804f0012034c3d280330f3a0d241948a0306ae1ebc20687b080bf237403e82f4802b0d2c2aa40138696070c029400f801e00541dd8013141a00ac371803580aa0582015c005004f02440e4802701b9004e007801304d61d0a009c4eb00250056043804f141a13ac012873e801f003c015801513561b7c37480050dba04541b784050c92014422f89cd0542133c1e4855f0a560f5437180a30db5005604883bb000a1e54148832f002a031c250836d031211ec1ba800908720d941b181a706960d7c04f8777083a04fc4e98115080a00a40fb82a1099e13dc1e48235046e157c10f80d70a5600d4062801701ea077c14e83d50ebd00ae00780050056036c38c86e50e1e033c016840506de045402f80a1023614ac3a1853f0abe117c10183c9134a094c53182b303c1017e387812b01b21c0a015c3bb00560524030402b916e15cc3cb400f809e01dc4d5800e802b05241b4400f809e15cc39f400582c6017c002800f08ca0052007c00500be058c0048089136d0016037805f000a018c01582150116017a002c07900de058c002805f040601d400781310912028444a81d5101101e603780788117117c0fe843280bf018c045808900be1b0c447405f81160c0c03140578bda0b32007c05700c6026402f834b011202341378a1f08be080c00788e680bf015c0318099014e00cc0b18067010e017c56189b31011017e05380b109ca143402f80a793661c8a04cc063108e022a046c40f0112054c1da8125029e0602045c89700df249c031c1630029015e4228163002a262c03a404d956607fa01fc329033500860b7830a802b002400a8021009a00fc031805680d7236c39c405782c2223a01fc845007e0eec02a89c50e4100fe422803f0326103c1a58357065221140178555111605540d981d709d900fe422834b081e00bc01f8a4101d500fe1a58555081e00bc01f8969062a10bc05b806b007a222a01fc057031621141a5840f005e0d1c194888b13020ea4035892907b20f5c1a082a702ae21fc07e80ff0152) (ReplayFast.packedGroup 6 0x2c02d402d802200b4036803191b60002016c0a3008a0d2c194840900c1004601280111356028200ac0a9033a020c02e8015002e021200ac04f00ba00542068030802b017400a806f005a020408b8043003e2b4428b809b0ac20a941e34043882600c656a808a802b00c4000400b8776001400a800b005100560128001003201ac42085150a1614ac3ec8960800b001400a80490045005654780058066010c0228037002a0ddc0024043951e028400a800509aa076c52c830d0a95006e01280a6802b015c002804b14b1001601c807b0086103c1a583a90036005449484e3071204d435f8047070a001413484ec80970ca4010404785f605a2001c003012d002602080d3001100c601280a8805f135420a8a7506ba0cec290830d04bd00b604d80930d86022a012c0110aba004404c80e7005a008c1a48a450652016401e862706c614145188072803b0eec033801c802300cc006c04500ae0044396800c8023015c0228003115500360128078800302340268001065225a4217803d005e189c023818302c10006046804d065200341a4800100fa00440184001801a01fc03281bf009a0ca41a4835b06ae024c1fe800101a6012c287850d0a06140403e8a59007e10ec05584b5073e08f422b40ab815602b42e8845101c226b2056c8f9089e22ec2ef40ab8c2a23e42f0400d809a05e42248349001a06a2027c003009d0006000874c8153000437e40a780021fc2052c0010ce5028e00087e4814300043e8409f80021ef204ec0010f99026e00086f081330004337408f80021f5a046c0010ea5022e00086f4811300043df408580021bca041c0010ddd020600086ec80ff000436c407d80021d6a03dc0010fe501e600087b880ef00043f1407580021f3a038c0010f7501be00086fa80db00043fa406b80021eda034c0010fcd0196000874e80c700043e1406180021fda02ec0010dfd016e00087c480af00043f44055800219da029c0010ce901460008670809f000437b404d80021d52023c0010ca9011600087ec8087000433c403980021fba01bc0010f95000e00087cb00021fb400180390fbd00ce1dd80298002000a013c35f0122011c059802380021f2200fc0010f9a007c00087e90122031c010c0010fc1007e00086f88037006c1a0401d804a021a00dc2f107e20ecc263401788be080426b400b807a0dec19480cd00c2002c1bf82b10692098402980271219000e3f487cb003a000c041825704b21bdc3d987b906de034400d801680071fb43f480a102420dbc3e5801d041e26cc0a487b90dee036c20280cf0006253c12381bd037e14a43e08557086a2ae41208263036a11342f8401d8fda1f2c00e83e30fdd00763e587ed003e034400e86f6803f1fa43aa836f003e028456889df00d1007e13587c0803b11243ef4017880a079a008c41906ad003e1ed8074801b023c49d400981a21c52001c40506de0454284850d126614a42a083c900060abc4b74005880e0ea42b68a3a80030014006800900021c2c07b8836800300440078017147e00440048001004a007c39b400180220eec00f8001003a0d2c1e2802d01d600cc036400186de04540678a030002010a00fc02d00b20f043138431091a0dd200bc00f0022005c012808500ad005e00680e70022002439083730781003e007801100120034391804d1111003e0088067001e005c010819d0022003403888c106de007a010c02b0891007e460886f0046230a00bc01100120034002809d01b6033c3a085690806052c2c280210af100460088017006e007c1a58029065e07344744011802e00dc002800d003e06a4194834b007a02540088358803f005c01b800d000a007c027804500a20a44151836d0eee1e6c011c1150046010a028c0090dc501160598031812a1b0a00fc037006202cc148836d001a007c088888d0087033c30b4031800a003401b80950d8600a6004800d0e41005e01b8005002e00a4021832f0352251c006888a805300dc02180b3001a223a00bc00d01ce00dc1dd80450696010c3ca829100520cbc1668437085e038c0e6805506ea10f405b834106ca062c22c801700621e040c8836d069610141a38119003e033c27d8a1d01e627a42888517066e051c46e83390a82158403d840d096e05ac1e4821b094e01fa022c03700120034022829101660db43c0851b1119011637088db0e4d010e004800d0e5100de00680050136002439180c7111100ce0048650803b002439c401187d62912004c0330022002400e80870776003400280e7078220d2019c011003a0024020800d000a02543618768803b00cc020800d032600340738011003a002401580370782222a01bc041001a074c07380d3000a101406d83c110c206fc2bd85d306aa174200ec033001201040068037003a064c3ba403781a60d1c004804f0a6e00343ae8033002215bc5638786806700cc00880090056003407383c1111d00ce004800d0f110046004801080570eec03b4011801e01040068005013a26dc3c1400f801a225a004c00f002207ac0338009001a00140738043106900460068005106e003c00c800d068e034c4808319008a142410c814102861aec404891f006e218c2548896801f07ac0338009008200340c98033000a144c42e400d801a0174066800f00b600ac13580430e75003e02e800d00b6)) (q (ReplayFast.packedGroup 4 0xe00080410005000600280090016008401a801f01a2002400d800100420ca40318007011e029c00b807a801700340058009016601da006c009001602cc46d8001004a028a002c02b0012003400880b3001e036c009801501a60ca41a48067003200143998060803302542c140138012003400880b3002a003c06d80d1001202cc1dd808700ce0ca42c18095000a027a008c011001e0024051800500450046004800f00d60cbc148800d00ee100c00e8001022200441e9802680231824004841300d1003e0088023001e0044004800d02c20222007c0110012105400681910026003c1948941007a00540e981bf146605cc29682f707560f62009c023002300440048265014500460048265012600bc034400d8012000c1978946801300dc0198057008a0ddc01c4005800a0ddc0344005800600541a48329019a2b5439980db00be00fc46a803d08860024176400380160014053800d00160014001805500a6117c00989cc801b002c04e8005800a028c2718002800b1afc001c04500160034002800300ae001406d800500f200540698051014a0f941a683fb03b600e2005c00b002200c2005c02d002a006400580768033006403a800b002900661dd80290022000400a804700861b0c049800b003201c40df83a6808f0eec26580288087) (ReplayFast.packedGroup 1 0x3002a00240028001069628f2002c00900060054000832f06960d5c20680910075)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15463 : (runProg 6 (evenMask 217) (s15463,get4 s15463 0) p15463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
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
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  intro h8 h10 h35 h36 h38 h44 h52 h55 h56 h71 h74 h85 h98 h102 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u54 := (R u56 (R u55 (R u52 Z2860 52) 55) 56)
  have u64 := (R u56 (R u55 (R u52 Z2864 52) 55) 56)
  have u40 := (R u56 (R u55 (R u52 Z2865 52) 55) 56)
  have u24 := (R u56 (R u55 (R u52 Z2866 52) 55) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s15463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7308 u24 24),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1130 85),Z2439,Z5116⟩,⟨⟨Z390,(R Z7637 u24 24),Z390,Z390⟩,(R u91 Z1426 91),(R u121 Z2936 121),(R Z6258 u35 35)⟩,⟨Z673,Z1647,Z3317,Z6768⟩,⟨Z825,(R Z2217 u108 108),(R Z4739 u8 8),(R (R Z6973 u24 24) u35 35)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7374 u40 40) u54 54),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1199 u71 71) u119 119),(R u121 Z2519 121),Z5441⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z7681 u24 24) u64 64),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1505,(R u121 Z2980 121),(R Z6450 u24 24)⟩,⟨(R u10 Z690 10),(R Z1813 u97 97),Z3385,(R (R Z6820 u24 24) u35 35)⟩,⟨Z924,Z2276,(R Z4783 u8 8),(R Z7010 u40 40)⟩⟩,⟨⟨⟨Z141,(R Z7436 u40 40),Z141,Z141⟩,(R u121 (R u91 Z1296 91) 121),(R Z2644 u116 116),Z5820⟩,⟨⟨(R u91 Z550 91),(R (R Z7770 u35 35) u40 40),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1529,(R u121 Z3136 121),(R Z6530 u64 64)⟩,⟨Z724,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3472,(R Z6858 u40 40)⟩,⟨Z1016,Z2345,(R Z4882 u8 8),(R (R Z7087 u40 40) u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7503 u24 24) u35 35),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1383 91),(R u101 (R u85 Z2745 85) 101),(R Z6066 u35 35)⟩,⟨(R Z616 u108 108),(R u91 Z1580 91),Z3206,(R Z6719 u24 24)⟩,⟨(R Z776 u71 71),(R u121 Z2093 121),Z3746,(R Z6923 u35 35)⟩,⟨(R u85 Z1083 85),Z2388,(R Z5018 u36 36),(R (R Z7139 u35 35) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7335 u24 24) u40 40),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1134,Z2464,(R Z5150 u36 36)⟩,⟨⟨Z394,(R (R (R Z7652 u24 24) u35 35) u40 40),Z394,Z394⟩,Z1447,(R u121 Z2942 121),Z6270⟩,⟨(R u10 Z677 10),Z1656,Z3352,Z6779⟩,⟨(R u65 Z859 65),(R u44 Z2224 44),(R Z4753 u8 8),(R (R Z6979 u24 24) u54 54)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z7389 u54 54),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1239,(R Z2537 u97 97),Z5587⟩,⟨⟨(R u65 Z447 65),(R Z7700 u35 35),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1509,(R u57 (R u27 Z3014 27) 57),(R (R Z6464 u24 24) u40 40)⟩,⟨Z701,(R u98 Z1845 98),Z3413,(R (R Z6826 u24 24) u54 54)⟩,⟨Z932,(R u101 Z2304 101),(R Z4840 u8 8),Z7022⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z7443 u64 64),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1344,(R u56 (R u52 Z2652 52) 56),Z5956⟩,⟨⟨(R u91 Z558 91),(R Z7782 u35 35),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1536,(R u121 Z3144 121),(R (R Z6592 u35 35) u54 54)⟩,⟨Z732,(R u101 Z1985 101),Z3572,(R Z6873 u64 64)⟩,⟨Z1027,(R Z2355 u38 38),Z4904,(R (R (R Z7109 u24 24) u35 35) u71 71)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7509 u24 24) u54 54),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1388 91),(R (R Z2800 u102 102) u120 120),Z6078⟩,⟨Z639,(R u91 Z1591 91),Z3247,(R Z6728 u54 54)⟩,⟨(R Z799 u8 8),(R u121 Z2106 121),Z3799,(R Z6937 u35 35)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2404,Z5026,(R (R Z7146 u40 40) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7345 u40 40),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1138,Z2471,(R Z5376 u36 36)⟩,⟨⟨Z398,(R (R (R Z7659 u24 24) u35 35) u64 64),Z398,Z398⟩,(R u85 Z1482 85),(R u57 Z2953 57),(R Z6318 u40 40)⟩,⟨(R u10 Z682 10),(R u98 Z1758 98),Z3372,Z6787⟩,⟨Z883,(R u44 Z2230 44),(R Z4761 u8 8),Z6987⟩⟩,⟨⟨⟨Z88,(R Z7408 u54 54),Z88,Z88⟩,(R Z1249 u120 120),(R u98 Z2584 98),(R Z5761 u36 36)⟩,⟨⟨(R u10 Z481 10),(R Z7707 u40 40),(R u10 Z481 10),(R u10 Z481 10)⟩,Z1514,(R u121 (R u91 Z3040 91) 121),(R (R Z6490 u24 24) u64 64)⟩,⟨Z711,(R (R Z1869 u108 108) u116 116),Z3441,(R Z6836 u54 54)⟩,⟨(R u91 Z967 91),(R u101 Z2313 101),(R (R Z4863 u8 8) u36 36),(R (R Z7035 u54 54) u64 64)⟩⟩,⟨⟨⟨Z181,(R (R Z7458 u35 35) u54 54),Z181,Z181⟩,(R Z1357 u74 74),(R u56 (R u52 Z2660 52) 56),(R Z5996 u35 35)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z7805 u40 40) u54 54),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1545,Z3192,(R (R Z6618 u40 40) u54 54)⟩,⟨Z753,Z2044,Z3619,(R (R Z6889 u24 24) u71 71)⟩,⟨(R Z1037 u116 116),Z2367,(R Z4942 u36 36),(R (R (R Z7115 u24 24) u54 54) u71 71)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7533 u35 35),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u91 Z1393 91),(R (R Z2805 u102 102) u120 120),(R (R Z6138 u40 40) u71 71)⟩,⟨Z654,(R u91 Z1598 91),(R Z3263 u119 119),(R (R Z6736 u24 24) u71 71)⟩,⟨Z809,(R u98 Z2148 98),Z3868,(R Z6943 u54 54)⟩,⟨(R u85 Z1122 85),Z2429,Z5042,(R (R Z7160 u54 54) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7364 u35 35),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1148,Z2481,Z5405⟩,⟨⟨(R Z402 u71 71),(R (R (R Z7666 u24 24) u40 40) u64 64),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1501,(R u121 Z2976 121),Z6328⟩,⟨Z686,(R u98 (R Z1762 u97 97) 98),Z3378,(R Z6798 u40 40)⟩,⟨Z908,(R u44 Z2239 44),(R (R Z4774 u8 8) u36 36),(R Z7003 u35 35)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7428 u24 24),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1258 27) 57),(R Z2589 u116 116),(R Z5780 u36 36)⟩,⟨⟨(R u91 Z541 91),(R Z7720 u54 54),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1519,(R Z3100 u116 116),Z6510⟩,⟨(R Z718 u74 74),(R (R u37 Z1888 37) u38 38),Z3449,(R Z6851 u35 35)⟩,⟨(R u91 Z980 91),(R u101 Z2322 101),(R Z4873 u8 8),(R (R Z7074 u40 40) u71 71)⟩⟩,⟨⟨⟨Z190,(R (R Z7467 u40 40) u64 64),Z190,Z190⟩,(R u91 Z1379 91),Z2700,Z6038⟩,⟨(R Z612 u74 74),Z1550,Z3200,(R Z6713 u71 71)⟩,⟨(R Z771 u71 71),(R Z2059 u102 102),Z3729,(R (R Z6898 u54 54) u71 71)⟩,⟨(R Z1041 u116 116),(R Z2377 u102 102),(R Z4969 u36 36),(R Z7123 u71 71)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z7541 u40 40),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1422 91),(R u121 Z2931 121),(R (R Z6166 u64 64) u71 71)⟩,⟨(R Z669 u69 69),Z1634,(R Z3311 u120 120),(R Z6742 u71 71)⟩,⟨Z820,(R Z2196 u35 35),(R Z4734 u8 8),(R Z6951 u40 40)⟩,⟨(R u85 Z1126 85),Z2433,Z5090,(R Z7295 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7312 u40 40),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1131 85),(R u44 Z2442 44),(R Z5117 u36 36)⟩,⟨⟨Z391,(R Z7638 u24 24),Z391,Z391⟩,(R u91 Z1428 91),(R u121 Z2937 121),(R Z6260 u35 35)⟩,⟨Z674,Z1648,Z3326,(R Z6771 u40 40)⟩,⟨Z826,(R Z2219 u108 108),(R (R Z4741 u8 8) u36 36),(R (R Z6974 u24 24) u40 40)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z7376 u40 40) u64 64),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1232,(R u121 Z2523 121),Z5443⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z7686 u24 24) u54 54) u64 64),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1506,(R u121 Z2981 121),(R Z6452 u24 24)⟩,⟨Z691,(R Z1814 u97 97),Z3386,(R (R Z6821 u24 24) u40 40)⟩,⟨Z925,(R u37 Z2278 37),(R Z4800 u8 8),(R Z7011 u40 40)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7438,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1307,(R (R Z2645 u116 116) u119 119),Z5829⟩,⟨⟨(R u91 Z554 91),(R (R Z7771 u35 35) u40 40),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1530,(R u121 Z3137 121),(R Z6532 u64 64)⟩,⟨Z726,(R u55 (R u37 Z1972 37) 55),Z3491,(R (R Z6860 u40 40) u54 54)⟩,⟨Z1018,Z2348,(R Z4886 u8 8),(R Z7089 u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7504 u24 24) u40 40),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1384 91),(R u101 (R u85 Z2746 85) 101),(R Z6068 u35 35)⟩,⟨(R (R Z617 u74 74) u108 108),(R u91 Z1584 91),Z3207,(R Z6722 u35 35)⟩,⟨Z777,(R u121 Z2096 121),Z3749,(R Z6924 u40 40)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2389,(R Z5020 u36 36),(R (R Z7140 u35 35) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7337 u24 24),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1135,Z2465,(R Z5152 u36 36)⟩,⟨⟨Z395,(R (R Z7654 u24 24) u35 35),Z395,Z395⟩,(R u85 Z1475 85),(R u121 Z2943 121),Z6272⟩,⟨(R u10 Z678 10),Z1658,Z3353,(R Z6781 u24 24)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 Z2226 44),(R Z4755 u8 8),(R (R Z6981 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7402 u35 35),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1241,Z2541,Z5596⟩,⟨⟨(R u65 Z450 65),(R (R Z7702 u35 35) u54 54),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1511,(R u57 (R u27 Z3015 27) 57),(R Z6472 u24 24)⟩,⟨Z705,(R u98 Z1848 98),Z3415,(R (R Z6828 u24 24) u64 64)⟩,⟨Z933,(R u101 Z2307 101),(R Z4842 u8 8),(R Z7024 u54 54)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z7453 u35 35) u40 40),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R Z1354 u74 74),(R u56 (R u52 Z2654 52) 56),Z5966⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R Z7784 u35 35) u54 54),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,Z1537,(R u121 Z3149 121),(R Z6606 u40 40)⟩,⟨Z733,(R u101 Z1986 101),Z3602,(R (R Z6882 u54 54) u64 64)⟩,⟨Z1029,Z2356,Z4908,(R (R (R Z7110 u24 24) u40 40) u71 71)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7511 u24 24) u64 64),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1389 91),(R (R Z2802 u102 102) u120 120),Z6082⟩,⟨Z640,(R u91 Z1592 91),(R Z3258 u119 119),(R Z6730 u64 64)⟩,⟨(R Z803 u8 8),(R Z2112 u97 97),Z3823,(R Z6938 u40 40)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2409,Z5029,(R (R Z7147 u40 40) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7350 u54 54),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1139,Z2475,(R Z5377 u36 36)⟩,⟨⟨Z399,(R (R Z7661 u24 24) u40 40),Z399,Z399⟩,Z1483,(R u121 Z2973 121),(R Z6319 u40 40)⟩,⟨(R u10 Z683 10),(R (R u98 (R Z1759 u97 97) 98) u102 102),Z3373,(R Z6790 u54 54)⟩,⟨Z892,(R u44 Z2233 44),(R Z4765 u8 8),(R Z6989 u54 54)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7423 u24 24),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1250 u120 120),Z2585,(R Z5765 u36 36)⟩,⟨⟨(R u10 Z482 10),(R (R Z7709 u40 40) u54 54),(R u10 Z482 10),(R u10 Z482 10)⟩,Z1515,(R u121 (R u91 Z3041 91) 121),(R (R Z6492 u24 24) u64 64)⟩,⟨Z712,(R u37 Z1879 37),Z3443,(R Z6838 u64 64)⟩,⟨(R u91 Z971 91),(R u101 Z2316 101),(R (R Z4865 u8 8) u36 36),(R (R Z7060 u40 40) u71 71)⟩⟩,⟨⟨⟨Z185,(R Z7462 u40 40),Z185,Z185⟩,(R Z1358 u74 74),(R u52 Z2662 52),(R Z5998 u40 40)⟩,⟨⟨(R u44 Z583 44),(R (R Z7809 u40 40) u54 54),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1546,Z3194,(R (R Z6620 u40 40) u54 54)⟩,⟨Z754,Z2046,Z3661,(R (R Z6892 u35 35) u71 71)⟩,⟨(R Z1038 u116 116),Z2368,Z4945,(R (R (R Z7117 u24 24) u64 64) u71 71)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z7536 u35 35) u54 54),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u27 Z1395 27),(R u56 (R u55 Z2810 55) 56),(R (R Z6140 u40 40) u71 71)⟩,⟨(R Z665 u69 69),Z1606,Z3291,(R Z6737 u71 71)⟩,⟨Z814,(R u98 Z2160 98),Z3881,(R Z6945 u64 64)⟩,⟨(R u85 Z1123 85),Z2430,(R Z5063 u36 36),(R (R Z7162 u64 64) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z7367 u35 35) u54 54),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u55 Z1167 55),(R Z2483 u108 108),Z5409⟩,⟨⟨(R Z403 u71 71),(R Z7673 u24 24),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1502,(R u121 Z2977 121),(R Z6346 u64 64)⟩,⟨Z687,(R (R u98 (R Z1763 u97 97) 98) u102 102),Z3380,(R Z6803 u54 54)⟩,⟨Z913,(R u44 Z2242 44),(R Z4775 u8 8),(R Z7004 u35 35)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7429 u24 24),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2594,Z5789⟩,⟨⟨(R u91 Z544 91),(R Z7722 u64 64),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1520,(R (R Z3102 u108 108) u116 116),Z6512⟩,⟨(R Z719 u74 74),(R u101 Z1895 101),Z3469,(R (R Z6853 u35 35) u54 54)⟩,⟨(R u91 Z982 91),Z2329,(R Z4874 u8 8),(R Z7077 u71 71)⟩⟩,⟨⟨⟨Z191,Z7474,Z191,Z191⟩,(R u91 Z1380 91),(R u101 Z2732 101),Z6040⟩,⟨(R (R Z613 u74 74) u108 108),Z1552,Z3202,Z6715⟩,⟨(R Z772 u71 71),(R (R Z2060 u102 102) u120 120),Z3742,(R (R Z6900 u64 64) u71 71)⟩,⟨(R u85 Z1073 85),(R Z2379 u102 102),(R Z5013 u36 36),(R (R Z7125 u54 54) u71 71)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z7543 u40 40) u54 54),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1423 91),(R u121 Z2932 121),Z6234⟩,⟨(R Z670 u69 69),Z1635,(R Z3314 u120 120),(R Z6743 u71 71)⟩,⟨Z822,Z2207,(R Z4735 u8 8),Z6953⟩,⟨(R u85 Z1127 85),Z2434,Z5091,(R Z7298 u35 35)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7332 u24 24),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1132,(R u44 Z2448 44),Z5127⟩,⟨⟨Z392,(R (R Z7640 u24 24) u54 54),Z392,Z392⟩,(R u91 Z1429 91),(R u121 Z2938 121),(R Z6262 u40 40)⟩,⟨Z675,Z1652,Z3339,Z6773⟩,⟨Z827,(R Z2220 u108 108),(R Z4744 u8 8),(R Z6976 u24 24)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7385 u54 54),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1233,(R u121 Z2525 121),Z5452⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z7697 u35 35) u40 40),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,Z1507,(R u121 Z2982 121),(R (R Z6458 u24 24) u35 35)⟩,⟨Z699,(R Z1815 u97 97),Z3390,(R Z6823 u24 24)⟩,⟨Z929,(R u37 Z2285 37),(R Z4811 u8 8),(R (R Z7013 u40 40) u54 54)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z7439,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u10 Z1324 10),(R Z2646 u119 119),Z5854⟩,⟨⟨(R u91 Z555 91),(R (R (R Z7773 u35 35) u40 40) u54 54),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1532,(R u121 Z3138 121),(R (R Z6570 u35 35) u40 40)⟩,⟨Z728,(R u37 Z1973 37),Z3495,(R (R Z6862 u40 40) u64 64)⟩,⟨Z1021,(R Z2351 u38 38),(R Z4887 u8 8),(R Z7090 u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7506 u24 24),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1385 91),Z2784,(R Z6070 u40 40)⟩,⟨Z618,(R u91 Z1586 91),Z3208,(R Z6723 u40 40)⟩,⟨Z783,(R u121 Z2100 121),Z3756,Z6932⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2392,Z5021,(R (R (R Z7142 u35 35) u54 54) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7342 u24 24) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1136,Z2469,(R Z5154 u36 36)⟩,⟨⟨Z396,(R (R Z7655 u24 24) u35 35),Z396,Z396⟩,Z1476,(R u121 Z2944 121),(R Z6316 u35 35)⟩,⟨Z679,(R u98 Z1752 98),Z3355,(R Z6784 u35 35)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z2227 44),(R (R Z4758 u8 8) u36 36),(R Z6983 u35 35)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z7403 u40 40),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1244,(R u98 Z2573 98),Z5606⟩,⟨⟨(R Z455 u74 74),(R (R Z7704 u35 35) u64 64),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1512,(R u121 (R u91 Z3029 91) 121),(R Z6476 u24 24)⟩,⟨Z706,Z1851,Z3417,(R Z6831 u40 40)⟩,⟨Z934,(R u101 Z2310 101),(R (R Z4860 u8 8) u36 36),(R Z7026 u64 64)⟩⟩,⟨⟨⟨Z175,(R Z7455 u35 35),Z175,Z175⟩,Z1355,(R u52 Z2656 52),Z5968⟩,⟨⟨(R u10 Z576 10),(R (R Z7786 u35 35) u64 64),(R u10 Z576 10),(R u10 Z576 10)⟩,Z1538,(R u121 Z3150 121),(R Z6608 u40 40)⟩,⟨Z739,(R u101 Z1995 101),Z3613,(R Z6886 u71 71)⟩,⟨Z1032,Z2358,(R Z4911 u36 36),(R (R Z7112 u24 24) u71 71)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z7514 u40 40),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1390 91),(R (R Z2803 u102 102) u120 120),(R Z6100 u64 64)⟩,⟨Z643,(R u91 Z1596 91),(R Z3259 u119 119),(R Z6733 u71 71)⟩,⟨Z804,Z2117,Z3854,Z6940⟩,⟨Z1095,Z2415,Z5033,(R (R (R Z7149 u40 40) u54 54) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7352 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1140,Z2476,(R Z5379 u36 36)⟩,⟨⟨(R Z400 u71 71),(R (R Z7662 u24 24) u40 40),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u85 Z1493 85),(R u121 Z2974 121),(R Z6320 u40 40)⟩,⟨(R u10 Z684 10),(R (R u98 (R Z1760 u97 97) 98) u102 102),Z3375,(R Z6792 u64 64)⟩,⟨Z894,(R u44 Z2235 44),(R Z4766 u8 8),(R Z6991 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7425 u24 24) u35 35),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1251 u120 120),(R u98 Z2586 98),(R Z5771 u36 36)⟩,⟨⟨(R u10 Z484 10),(R (R Z7711 u40 40) u64 64),(R u10 Z484 10),(R u10 Z484 10)⟩,Z1517,Z3052,(R Z6502 u40 40)⟩,⟨Z713,(R u37 Z1881 37),Z3445,(R (R Z6848 u35 35) u40 40)⟩,⟨(R u91 Z977 91),(R u101 Z2317 101),(R Z4868 u8 8),(R (R Z7065 u54 54) u71 71)⟩⟩,⟨⟨⟨Z187,(R Z7463 u40 40),Z187,Z187⟩,(R u27 Z1377 27),(R u56 (R u52 Z2665 52) 56),(R Z6030 u71 71)⟩,⟨Z596,Z1547,Z3198,(R Z6686 u64 64)⟩,⟨Z757,Z2055,Z3724,(R (R Z6893 u40 40) u71 71)⟩,⟨(R Z1039 u116 116),Z2371,Z4953,(R (R Z7120 u40 40) u71 71)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z7538 u35 35) u64 64),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u27 Z1399 27),(R u56 (R u55 Z2815 55) 56),(R Z6146 u71 71)⟩,⟨(R Z666 u69 69),(R (R Z1628 u24 24) u64 64),Z3294,(R (R Z6739 u35 35) u71 71)⟩,⟨Z817,(R (R Z2166 u74 74) u108 108),(R Z4275 u36 36),(R Z6947 u24 24)⟩,⟨(R u85 Z1124 85),Z2431,(R Z5078 u36 36),(R (R Z7164 u54 54) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7371 u40 40),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1175 85),(R Z2484 u108 108),Z5431⟩,⟨⟨(R Z404 u71 71),(R (R Z7675 u24 24) u54 54),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1503,(R u121 Z2978 121),(R Z6354 u24 24)⟩,⟨(R u10 Z688 10),Z1811,Z3382,(R Z6805 u64 64)⟩,⟨Z918,(R u44 (R Z2245 u36 36) 44),(R Z4776 u8 8),(R (R Z7006 u35 35) u54 54)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7433 u24 24) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 (R u91 Z1293 91) 121),(R (R Z2641 u116 116) u119 119),Z5793⟩,⟨⟨(R u91 Z546 91),(R Z7726 u64 64),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1521,(R (R Z3103 u108 108) u116 116),(R Z6522 u54 54)⟩,⟨(R Z720 u74 74),(R u101 Z1896 101),Z3470,(R (R Z6855 u35 35) u64 64)⟩,⟨Z989,Z2341,(R Z4876 u8 8),(R (R Z7079 u54 54) u71 71)⟩⟩,⟨⟨⟨Z192,(R Z7476 u54 54),Z192,Z192⟩,(R u91 Z1381 91),(R u101 Z2734 101),Z6042⟩,⟨(R (R Z614 u74 74) u108 108),(R u27 Z1558 27),Z3203,Z6716⟩,⟨(R Z774 u71 71),(R (R Z2061 u102 102) u120 120),Z3743,(R Z6920 u24 24)⟩,⟨(R u85 Z1077 85),(R Z2380 u102 102),(R Z5014 u36 36),(R (R Z7127 u64 64) u71 71)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z7634 u24 24) u35 35),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1424 91),(R u121 Z2933 121),Z6236⟩,⟨Z671,Z1640,(R Z3315 u120 120),(R (R Z6745 u54 54) u71 71)⟩,⟨Z823,Z2209,(R Z4736 u8 8),Z6954⟩,⟨(R u85 Z1128 85),Z2435,(R Z5092 u36 36),(R Z7299 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7334 u24 24) u35 35),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1133,Z2463,(R Z5138 u36 36)⟩,⟨⟨Z393,(R (R Z7642 u24 24) u64 64),Z393,Z393⟩,(R u91 Z1430 91),(R u121 Z2940 121),(R Z6264 u40 40)⟩,⟨(R u10 Z676 10),Z1655,Z3351,(R Z6776 u54 54)⟩,⟨Z829,(R Z2221 u108 108),(R Z4751 u8 8),(R Z6977 u24 24)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7387 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1235,(R u121 Z2529 121),Z5462⟩,⟨⟨(R u65 Z443 65),(R Z7699 u35 35),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1508,(R u57 (R u27 Z3003 27) 57),(R (R Z6462 u24 24) u40 40)⟩,⟨Z700,(R Z1817 u97 97),Z3412,(R Z6824 u24 24)⟩,⟨Z930,(R u37 Z2291 37),(R Z4836 u8 8),(R (R Z7015 u40 40) u64 64)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z7441 u54 54),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1329,(R u56 (R u52 Z2648 52) 56),Z5954⟩,⟨⟨(R u91 Z557 91),(R (R (R Z7775 u35 35) u40 40) u64 64),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1533,(R u121 Z3142 121),(R (R Z6572 u35 35) u40 40)⟩,⟨Z729,(R u55 (R u37 Z1974 37) 55),Z3563,(R Z6871 u54 54)⟩,⟨Z1026,(R Z2353 u38 38),(R Z4888 u8 8),(R (R Z7107 u24 24) u71 71)⟩⟩,⟨⟨⟨Z247,(R Z7507 u24 24),Z247,Z247⟩,(R u91 Z1387 91),Z2797,(R Z6072 u40 40)⟩,⟨Z621,(R u91 Z1590 91),Z3210,Z6725⟩,⟨(R Z798 u8 8),(R u121 Z2102 121),Z3757,(R Z6934 u24 24)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2401,Z5022,(R (R (R Z7144 u35 35) u64 64) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7344 u35 35),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1137,Z2470,(R Z5375 u36 36)⟩,⟨⟨Z397,(R (R (R Z7657 u24 24) u35 35) u54 54),Z397,Z397⟩,(R u85 Z1481 85),(R u121 Z2945 121),(R Z6317 u40 40)⟩,⟨Z680,(R u98 Z1754 98),Z3357,(R Z6785 u40 40)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u44 Z2229 44),(R Z4759 u8 8),(R Z6984 u40 40)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7405,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1248,(R u98 Z2577 98),Z5661⟩,⟨⟨(R u10 Z480 10),(R Z7706 u40 40),(R u10 Z480 10),(R u10 Z480 10)⟩,Z1513,(R u121 (R u91 Z3038 91) 121),(R (R Z6482 u24 24) u54 54)⟩,⟨Z707,(R u98 Z1857 98),Z3420,Z6834⟩,⟨(R u27 Z941 27),(R u101 Z2311 101),(R (R Z4861 u8 8) u36 36),(R Z7028 u54 54)⟩⟩,⟨⟨⟨Z176,(R Z7456 u35 35),Z176,Z176⟩,(R Z1356 u74 74),(R u56 (R u52 Z2658 52) 56),Z5972⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z7803 u40 40),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1539,Z3158,(R Z6610 u40 40)⟩,⟨Z751,Z2042,Z3614,(R Z6887 u71 71)⟩,⟨Z1036,Z2359,Z4934,(R (R Z7113 u24 24) u71 71)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z7531 u35 35) u40 40),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1392 91),(R Z2804 u102 102),(R (R Z6124 u24 24) u71 71)⟩,⟨Z647,(R u91 Z1597 91),(R Z3262 u119 119),(R Z6734 u71 71)⟩,⟨Z807,(R u44 (R u10 Z2130 10) 44),Z3866,Z6941⟩,⟨Z1112,Z2421,Z5039,(R (R (R Z7151 u40 40) u64 64) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z7362 u35 35) u40 40),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1141,Z2477,Z5403⟩,⟨⟨(R Z401 u71 71),(R (R (R Z7664 u24 24) u40 40) u54 54),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1496,(R u121 Z2975 121),Z6326⟩,⟨Z685,(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3376,(R Z6797 u35 35)⟩,⟨Z904,(R u44 Z2236 44),(R Z4768 u8 8),(R (R Z7001 u35 35) u40 40)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7426 u24 24) u40 40),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1253 u120 120),(R u98 Z2587 98),(R Z5776 u36 36)⟩,⟨⟨(R u10 Z485 10),Z7718,(R u10 Z485 10),(R u10 Z485 10)⟩,Z1518,(R (R Z3099 u108 108) u116 116),(R Z6504 u40 40)⟩,⟨Z717,(R u37 Z1882 37),Z3446,(R Z6850 u35 35)⟩,⟨(R u91 Z979 91),(R u101 Z2320 101),(R Z4869 u8 8),(R (R Z7073 u35 35) u71 71)⟩⟩,⟨⟨⟨Z189,(R (R Z7465 u40 40) u54 54),Z189,Z189⟩,(R u91 Z1378 91),(R u52 (R Z2671 u36 36) 52),(R Z6032 u71 71)⟩,⟨Z608,Z1548,Z3199,(R Z6688 u64 64)⟩,⟨Z760,(R (R Z2058 u102 102) u120 120),Z3726,(R Z6895 u71 71)⟩,⟨(R Z1040 u116 116),(R Z2376 u102 102),(R Z4956 u36 36),(R Z7122 u71 71)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z7540 u40 40),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1421 91),(R u121 Z2930 121),(R Z6148 u71 71)⟩,⟨(R Z668 u69 69),(R (R Z1631 u24 24) u64 64),Z3306,(R (R Z6740 u40 40) u71 71)⟩,⟨Z819,Z2170,(R Z4733 u8 8),(R Z6950 u35 35)⟩,⟨(R u85 Z1125 85),Z2432,Z5089,(R (R (R Z7171 u54 54) u64 64) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z7372 u40 40),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1176 85),(R u121 Z2516 121),Z5432⟩,⟨⟨Z406,(R (R Z7677 u24 24) u64 64),Z406,Z406⟩,Z1504,(R u121 Z2979 121),(R Z6370 u40 40)⟩,⟨(R u10 Z689 10),(R Z1812 u97 97),Z3384,(R Z6818 u24 24)⟩,⟨Z922,(R u44 (R Z2249 u36 36) 44),(R Z4777 u8 8),(R (R Z7008 u35 35) u64 64)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z7435 u35 35),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u121 (R u91 Z1295 91) 121),(R (R Z2642 u116 116) u119 119),Z5799⟩,⟨⟨(R u91 Z548 91),(R (R Z7731 u54 54) u64 64),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1527,(R u121 Z3132 121),(R Z6524 u54 54)⟩,⟨(R Z723 u74 74),(R u101 Z1901 101),Z3471,(R Z6857 u40 40)⟩,⟨(R u52 Z1005 52),Z2342,(R Z4880 u8 8),(R (R Z7083 u24 24) u71 71)⟩⟩,⟨⟨⟨Z193,(R Z7480 u54 54),Z193,Z193⟩,(R u91 Z1382 91),(R u101 (R u85 Z2736 85) 101),Z6048⟩,⟨(R (R Z615 u74 74) u108 108),(R u27 Z1559 27),Z3204,Z6717⟩,⟨(R Z775 u71 71),(R (R Z2063 u102 102) u120 120),Z3745,Z6921⟩,⟨(R u85 Z1079 85),(R Z2381 u102 102),(R Z5015 u36 36),(R (R (R Z7137 u35 35) u40 40) u71 71)⟩⟩,⟨⟨⟨Z326,(R (R Z7635 u24 24) u40 40),Z326,Z326⟩,(R u91 Z1425 91),(R u121 Z2934 121),(R Z6248 u24 24)⟩,⟨(R u10 Z672 10),Z1646,(R Z3316 u120 120),(R (R Z6747 u64 64) u71 71)⟩,⟨Z824,Z2214,(R Z4738 u8 8),(R Z6971 u24 24)⟩,⟨(R u85 Z1129 85),(R u44 Z2436 44),Z5115,(R Z7304 u54 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15463 ok15463)
