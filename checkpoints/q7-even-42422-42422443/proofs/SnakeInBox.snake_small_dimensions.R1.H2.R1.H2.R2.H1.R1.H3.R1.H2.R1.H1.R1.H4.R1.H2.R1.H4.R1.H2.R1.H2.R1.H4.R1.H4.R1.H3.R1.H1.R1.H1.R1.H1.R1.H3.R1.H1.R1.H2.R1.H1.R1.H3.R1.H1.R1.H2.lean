import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s24504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353804124246) (lf 57349) (lf 57349)) (node (lf 7315234829) (lf 8781388844198808289288) (lf 7315234829) (lf 7315234829)) (node (lf 14967070931) (lf 7674737335355692335136) (lf 14967070931) (lf 14967070931)) (lf 139104127525053)) (node (node (lf 10403111059) (lf 7822257249148155150376) (lf 10403111059) (lf 10403111059)) (node (lf 4362543157) (lf 8191093036038052151308) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313249) (lf 8560289163674697580624) (lf 70925010313249) (lf 70925010313249)) (lf 3211535)) (node (node (lf 990895282853224602) (lf 990866690986631176) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341791) (lf 999889283538255886) (lf 4228341791) (lf 4228341791)) (lf 128108608659625) (lf 3342673)) (node (node (lf 125906229436579) (lf 999913478498795600) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906480269) (lf 120958896275516) (lf 15906480269) (lf 15906480269)) (lf 8389599349) (lf 116558702215196))) (node (node (node (lf 2483101701) (lf 5829873772398985314328) (lf 2483101701) (lf 2483101701)) (node (lf 12752117926) (lf 8707863076682223829000) (lf 12752117926) (lf 12752117926)) (node (lf 12839492374438441811996) (lf 8781650066171335786528) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099734106334)) (node (node (lf 3825410057) (lf 9297996777246626889772) (lf 3825410057) (lf 3825410057)) (node (lf 1531963) (lf 8560226075896518934540) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 9445795937305731367006) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326241)) (node (node (lf 999887088878043286) (lf 1153057303689166860) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8657575997) (lf 990906273405468686) (lf 8657575997) (lf 8657575997)) (lf 16846266603) (lf 3457381)) (node (node (lf 2751782947) (lf 8117197971152999383048) (lf 2751782947) (lf 2751782947)) (node (lf 184724396580942) (lf 129756331606096) (lf 184724396580942) (lf 184724396580942)) (lf 9298276040562678857908) (lf 138549069316126))) (node (node (node (lf 11208302727) (lf 6862900449926877265948) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 1044912086343335948) (lf 417827) (lf 417827)) (node (lf 53332690001951) (lf 8781587017975575740452) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002337)) (node (node (lf 120407060603027) (lf 9298167918430513791028) (lf 120407060603027) (lf 120407060603027)) (node (lf 33539064504365) (lf 9445804899425009385484) (lf 33539064504365) (lf 33539064504365)) (lf 107598678076773038304280612) (lf 3522869)) (node (node (lf 10625756967207516225560) (lf 12013797408) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 21743960068) (lf 1153049056546455566) (lf 21743960068) (lf 21743960068)) (lf 1135037413930598572) (lf 3342703)) (node (node (lf 89464347826474012186542088) (lf 1152996279987585032) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14765695186) (lf 140753461313646) (lf 14765695186) (lf 14765695186)) (lf 8389615675) (lf 138550008840236))) (node (node (node (lf 147336437276676) (lf 125354795368476) (lf 147336437276676) (lf 147336437276676)) (node (lf 1098981675319574692) (lf 7674539165976971395084) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843297) (lf 8707800060372300988486) (lf 1843297) (lf 1843297)) (lf 3227907)) (node (node (lf 51131384602653) (lf 125358553464916) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 999883785980035086) (lf 139100906021037) (lf 139100906021037)) (lf 131407277777123) (lf 3293509)) (node (node (lf 1008911880453062808) (lf 891811143248035872) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127557309087880) (lf 114359947362336) (lf 127557309087880) (lf 127557309087880)) (lf 1144045712696983726) (lf 3359103)) (node (node (lf 1342130966965370914) (lf 8191047997842755108872) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8120885273) (lf 8560226083593100328986) (lf 8120885273) (lf 8120885273)) (lf 70926889492541) (lf 136351925076026)))) (node (node (node (node (lf 286727) (lf 1835104) (lf 286727) (lf 286727)) (node (lf 130303739076749) (lf 8781496930589865377800) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846119067) (lf 8707755003485306273824) (lf 16846119067) (lf 16846119067)) (lf 9335178535360133824700)) (node (node (lf 10268893331) (lf 8412724196293774934056) (lf 10268893331) (lf 10268893331)) (node (lf 94300641436780481642561560) (lf 7305757406889440149516) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123710025212113) (lf 9445804936808404729936) (lf 123710025212113) (lf 123710025212113)) (lf 3326223)) (node (node (lf 18144022454287) (lf 1112516660436992008) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 1153011673150554126) (lf 12953575611) (lf 12953575611)) (lf 136904835899561) (lf 3244381)) (node (node (lf 125906229469349) (lf 1044956071842349148) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465167) (lf 130854501072956) (lf 5436465167) (lf 5436465167)) (lf 8389566517) (lf 136349911810076))) (node (node (node (lf 303109) (lf 7084306412609045069848) (lf 303109) (lf 303109)) (node (lf 130854635823270) (lf 9445777875628221857800) (lf 130854635823270) (lf 130854635823270)) (node (lf 139103053766869) (lf 9445795903220870905888) (lf 139103053766869) (lf 139103053766869)) (lf 9408965512754617893054)) (node (node (lf 101165808427158) (lf 139649520484396) (lf 101165808427158) (lf 101165808427158)) (node (lf 94905178124558541550665754) (lf 8560280119092047478796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6913040483) (lf 3162411)) (node (node (lf 1318945) (lf 98417028366350) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 1071971067906097166) (lf 106115557171361) (lf 106115557171361)) (lf 68726792478821) (lf 3539303)) (node (node (lf 15503532199) (lf 9126920200) (lf 15503532199) (lf 15503532199)) (node (lf 14430150867) (lf 127558113624156) (lf 14430150867) (lf 14430150867)) (lf 2040055) (lf 98967321215016))) (node (node (node (lf 1122313) (lf 8264852999531353325596) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 87970325725196) (lf 1466531) (lf 1466531)) (node (lf 105784551419033653416149022) (lf 9445723847825856102436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358772929)) (node (node (lf 981886983952629915) (lf 9150539925943575281722) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860061) (lf 12616957966) (lf 68723570860061) (lf 68723570860061)) (lf 134706081112293) (lf 3326265)) (node (node (lf 106113677910169) (lf 13960110160) (lf 106113677910169) (lf 106113677910169)) (node (lf 1468220762757849094) (lf 103364428267546) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1135037413527748780) (lf 3473779)) (node (node (lf 128105521160357) (lf 103363220307976) (lf 128105521160357) (lf 128105521160357)) (node (lf 6376054855) (lf 7305649328194964455450) (lf 6376054855) (lf 6376054855)) (lf 16980599019) (lf 116559910174766))) (node (node (node (lf 94568470126724) (lf 7822176178857304195102) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564857) (lf 6051252709085342334988) (lf 1564857) (lf 1564857)) (node (lf 53332690051105) (lf 8707854103567829532742) (lf 53332690051105) (lf 53332690051105)) (lf 3178761)) (node (node (lf 88521223397517) (lf 138553498501216) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472885) (lf 738678302235164686) (lf 139101174472885) (lf 139101174472885)) (lf 128108608413863) (lf 3260743)) (node (node (lf 11208532131) (lf 990890335318802468) (lf 11208532131) (lf 11208532131)) (node (lf 876623) (lf 129753110380576) (lf 876623) (lf 876623)) (lf 2007267) (lf 3309953)) (node (node (lf 368653) (lf 6051252706886319079432) (lf 368653) (lf 368653)) (node (lf 8120967193) (lf 8560280126788628873242) (lf 8120967193) (lf 8120967193)) (lf 114852675792889672658288700) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 1867876) (lf 1204357) (lf 1204357)) (node (lf 129753983254668) (lf 8191291192222633558024) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725987057749) (lf 8707800039481580060704) (lf 68725987057749) (lf 68725987057749)) (lf 115457138711704186634747966)) (node (node (lf 14429642899) (lf 139649252048936) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 7674737324360576057356) (lf 16711622837) (lf 16711622837)) (node (lf 123710025113761) (lf 9445732885811436437596) (lf 123710025113761) (lf 123710025113761)) (lf 3244315)) (node (node (lf 52229017165839) (lf 12013633548) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 1071960072789655566) (lf 12819325103) (lf 12819325103)) (lf 1925227) (lf 3162463)) (node (node (lf 125905692565637) (lf 1153057309192093790) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 122059079008326) (lf 7449862223) (lf 7449862223)) (lf 16712114389) (lf 95668115193886))) (node (node (node (lf 90169349832837) (lf 7896161310237346398232) (lf 90169349832837) (lf 90169349832837)) (node (lf 4362444841) (lf 9395355660) (lf 4362444841) (lf 4362444841)) (node (lf 8265136760400524181660) (lf 7674737337554715590692) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841345)) (node (node (lf 32437673631771) (lf 116559910174766) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 8560289126291302236172) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15772442787) (lf 3326251)) (node (node (lf 35736342749209) (lf 114361222430734) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118368) (lf 1062970465587003406) (lf 869299194305118368) (lf 869299194305118368)) (lf 1639378441399468076) (lf 3244397)) (node (node (lf 15503515783) (lf 846751500762988552) (lf 15503515783) (lf 15503515783)) (node (lf 14430134419) (lf 127558247841886) (lf 14430134419) (lf 14430134419)) (lf 8658034793) (lf 125355600674856))) (node (node (node (lf 1188972293469052934) (lf 6862999529118679597084) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 93091568025198314593337380) (lf 114358605185036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862871) (lf 8117459208518689669180) (lf 140202833862871) (lf 140202833862871)) (lf 141303956119745)) (node (node (lf 18143888236557) (lf 136352327729216) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311901) (lf 14898937870) (lf 68723839311901) (lf 68723839311901)) (lf 1062977070778040484) (lf 3178813)) (node (node (lf 123705863938201) (lf 15570231400) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503777927) (lf 122056126218266) (lf 15503777927) (lf 15503777927)) (lf 13503584176538181550126) (lf 3449251)) (node (node (lf 1044928033423917192) (lf 122054918258696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1108007568553951430) (lf 8707601877799440515098) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114816731) (lf 105565196386356))) (node (node (node (lf 918828892453707908) (lf 7084387480700872769566) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466535) (lf 8117288045344570212364) (lf 1466535) (lf 1466535)) (node (lf 70925010329681) (lf 9445732873716808532038) (lf 70925010329681) (lf 70925010329681)) (lf 3326217)) (node (node (lf 121506572230797) (lf 630578718045208584) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 999887084514967566) (lf 139100905971869) (lf 139100905971869)) (lf 9076843046387410583718) (lf 3260747)) (node (node (lf 1351717) (lf 891816092325429308) (lf 1351717) (lf 1351717)) (node (lf 1925325) (lf 114360215797796) (lf 1925325) (lf 1925325)) (lf 2023635) (lf 116558433779736)) (node (node (lf 7315234853) (lf 8191075019440519381000) (lf 7315234853) (lf 7315234853)) (node (lf 6241869907) (lf 8781650062872800903194) (lf 6241869907) (lf 6241869907)) (lf 141304224719085) (lf 138551351017536)))) (node (node (node (node (lf 1335443) (lf 2080894) (lf 1335443) (lf 1335443)) (node (lf 385039) (lf 8560280116893024223240) (lf 385039) (lf 385039)) (node (lf 12839492374438441861204) (lf 8707854082677108604960) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358887615)) (node (node (lf 7895918115861830975622) (lf 7084360466799689891884) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 8781541968785162420236) (lf 12416524441) (lf 12416524441)) (node (lf 141302345474209) (lf 9445795936206219739228) (lf 141302345474209) (lf 141302345474209)) (lf 3490077)) (node (node (lf 122606352326811) (lf 936847138179645452) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325167) (lf 1044943972181000206) (lf 17114325167) (lf 17114325167)) (lf 8255299691) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 5903588682303826657288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 184724396580942) (lf 140750776959046) (lf 184724396580942) (lf 184724396580942)) (lf 16980549813) (lf 123155906297886))) (node (node (node (lf 1543626759) (lf 8265105198911463276568) (lf 1543626759) (lf 1543626759)) (node (lf 167130062766120) (lf 891789696731037708) (lf 167130062766120) (lf 167130062766120)) (node (lf 9298167940976408625308) (lf 8117504231320823922724) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889590849)) (node (node (lf 10404369013426366930962) (lf 8264979113515059462196) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1548349) (lf 8707908114877520871436) (lf 1548349) (lf 1548349)) (lf 7315726437) (lf 3309873)) (node (node (lf 53330676293657) (lf 129754385448974) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231119008) (lf 1071978764487606286) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 139104127590573) (lf 3211631)) (node (node (lf 2751766537) (lf 999873890375286792) (lf 2751766537) (lf 2751766537)) (node (lf 696403) (lf 130857453863016) (lf 696403) (lf 696403)) (lf 1153058410315284664) (lf 116559775957036))) (node (node (node (lf 10268778629) (lf 9297996768450533867548) (lf 10268778629) (lf 10268778629)) (node (lf 846777897163571364) (lf 129751768203276) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1008928926708973726) (lf 8781641074365243818044) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 1157564758855778496)) (node (node (lf 51129237069837) (lf 9150548947436481200212) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187765) (lf 17180917774) (lf 106115557187765) (lf 106115557187765)) (lf 1892455) (lf 3178821)) (node (node (lf 1008894837821505688) (lf 806234503587856410) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15637995657) (lf 140747824168986) (lf 15637995657) (lf 15637995657)) (lf 139654017663206) (lf 3391869)) (node (node (lf 1342104577880981538) (lf 6051225685288554807304) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8120885333) (lf 7674737332057157451802) (lf 8120885333) (lf 8120885333)) (lf 9372081034554964132026) (lf 105565599039546))) (node (node (node (lf 1216014783430770703) (lf 8412724190796216795166) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023615) (lf 6936714439023520940044) (lf 2023615) (lf 2023615)) (node (lf 8657838173) (lf 8560280156475442823248) (lf 8657838173) (lf 8657838173)) (lf 3260685)) (node (node (lf 121508719763613) (lf 806229004821676040) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401632412) (lf 846766893925957646) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66527500738601) (lf 3211601)) (node (node (lf 95119098552483) (lf 990900777659367494) (lf 95119098552483) (lf 95119098552483)) (node (lf 15906513101) (lf 129753378816036) (lf 15906513101) (lf 15906513101)) (lf 1859795) (lf 92369446043676)) (node (node (lf 3020201997) (lf 7674584199774221926408) (lf 3020201997) (lf 3020201997)) (node (lf 14967087323) (lf 8191093047033168429088) (lf 14967087323) (lf 14967087323)) (lf 141304224522429) (lf 125358553464916))))) (node (node (node (node (node (lf 155653) (lf 139652339056726) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 9445471630853560107016) (lf 33538124849165) (lf 33538124849165)) (node (lf 16846151899) (lf 8117459193125526880288) (lf 16846151899) (lf 16846151899)) (lf 9445872513900345131196)) (node (node (lf 14161207443) (lf 102265856147496) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 8707601870102859120652) (lf 8120639541) (lf 8120639541)) (node (lf 8657838161) (lf 8781650092559614853200) (lf 8657838161) (lf 8657838161)) (lf 3244303)) (node (node (lf 990895282651873420) (lf 990866692798906376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341883) (lf 1044925280483049486) (lf 8523341883) (lf 8523341883)) (lf 16712016103) (lf 3277145)) (node (node (lf 99517413531813) (lf 1062963873282097232) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465223) (lf 122058407919676) (lf 5436465223) (lf 5436465223)) (lf 8121131109) (lf 117658213859356))) (node (node (node (lf 73733) (lf 7084252369413516525592) (lf 73733) (lf 73733)) (node (lf 130854635823270) (lf 8781650052977196253192) (lf 130854635823270) (lf 130854635823270)) (node (lf 123709890978005) (lf 9445732852826087604256) (lf 123709890978005) (lf 123709890978005)) (lf 9445881521099734106302)) (node (node (lf 88520954929289) (lf 9298023798844391161900) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094124059) (lf 8781587004781436207116) (lf 4094124059) (lf 4094124059)) (node (lf 9445746397716005126304) (lf 9445804944504986124382) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227941)) (node (node (lf 999903581619609754) (lf 1466382) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8657575969) (lf 999913472794427406) (lf 8657575969) (lf 8657575969)) (lf 16040943843) (lf 3408231)) (node (node (lf 6912548903) (lf 8190984947447971807240) (lf 6912548903) (lf 6912548903)) (node (lf 22549364817) (lf 130855843250256) (lf 22549364817) (lf 22549364817)) (lf 991351) (lf 139648580960286))) (node (node (node (lf 13355786375) (lf 7084261378811794538524) (lf 13355786375) (lf 13355786375)) (node (lf 417811) (lf 1071933684510212108) (lf 417811) (lf 417811)) (node (lf 69825498701855) (lf 8191345250811324891172) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002305)) (node (node (lf 120407194820755) (lf 7822284280641524072506) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064504349) (lf 10334978062) (lf 33539064504349) (lf 33539064504349)) (lf 130307766132963) (lf 3408183)) (node (node (lf 10625756967207516209176) (lf 12013830180) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 21744091140) (lf 1153051255569743886) (lf 21744091140) (lf 21744091140)) (lf 1067481769849749676) (lf 3482023)) (node (node (lf 92919941079177) (lf 84671522357256) (lf 92919941079177) (lf 92919941079177)) (node (lf 16376307922) (lf 7674566195271317061658) (lf 16376307922) (lf 16376307922)) (lf 8523833435) (lf 98967723868206))) (node (node (node (lf 147337511018500) (lf 136349911810076) (lf 147337511018500) (lf 147337511018500)) (node (lf 417831) (lf 8191048000041778364428) (lf 417831) (lf 417831)) (node (lf 6510338141) (lf 8781587036667273412678) (lf 6510338141) (lf 6510338141)) (lf 3252619)) (node (node (lf 51131384569869) (lf 9150593984532266614870) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 1044919782924828686) (lf 139100906021021) (lf 139100906021021)) (lf 128108608643271) (lf 3342661)) (node (node (lf 1335331) (lf 990890335050367008) (lf 1335331) (lf 1335331)) (node (lf 15570878600) (lf 120957017227296) (lf 15570878600) (lf 15570878600)) (lf 111830139851395718072385586) (lf 3383707)) (node (node (lf 1417261) (lf 8559982879317617229832) (lf 1417261) (lf 1417261)) (node (lf 8120967253) (lf 8707800036183045177370) (lf 8120967253) (lf 8120967253)) (lf 70926889361469) (lf 138550948364346)))) (node (node (node (node (lf 286739) (lf 136354475212896) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 8117459179931387346952) (lf 130304812884109) (lf 130304812884109)) (node (lf 9224371956933029675162) (lf 8117504229121800667168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872510601273245884)) (node (node (lf 10671562903) (lf 123156577386536) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 8117414146134136815628) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 8560289170271767347292) (lf 141302345490653) (lf 141302345490653)) (lf 3391763)) (node (node (lf 52229017165851) (lf 1062947927477813256) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 891816085010481166) (lf 12953575599) (lf 12953575599)) (lf 15638241449) (lf 3277149)) (node (node (lf 125905424130181) (lf 1153042462899437660) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989319) (lf 140750105870396) (lf 6375989319) (lf 6375989319)) (lf 7852564565) (lf 138548935098396))) (node (node (node (lf 9463472261) (lf 8264898033328603856920) (lf 9463472261) (lf 9463472261)) (node (lf 3154485289) (lf 8781713103371979554824) (lf 3154485289) (lf 3154485289)) (node (lf 139103322218701) (lf 7305757420083579682852) (lf 139103322218701) (lf 139103322218701)) (lf 2105473)) (node (node (lf 101165338640520) (lf 7084387489496965791790) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001528627387) (lf 8707854071681992327180) (lf 138001528627387) (lf 138001528627387)) (lf 15504023779) (lf 3195179)) (node (node (lf 18144022470681) (lf 98417296834574) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197728441) (lf 1153035862406725646) (lf 141300197728441) (lf 141300197728441)) (lf 1639378441399517284) (lf 3309929)) (node (node (lf 15503515811) (lf 693629111150690312) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 129757136912476) (lf 14698586323) (lf 14698586323)) (lf 2089207) (lf 102265856147496))) (node (node (node (lf 9740061028098481635332) (lf 9150296715071022415900) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466515) (lf 90169349013516) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424664121374) (lf 8781650068370359042084) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224751841)) (node (node (lf 981886983818403986) (lf 9298167921729048674362) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221977645) (lf 13288128526) (lf 35738221977645) (lf 35738221977645)) (lf 130307766132901) (lf 3359035)) (node (node (lf 123705863954585) (lf 13959618640) (lf 123705863954585) (lf 123705863954585)) (node (lf 1468229558850871302) (lf 108861986488346) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1957999) (lf 3252619)) (node (node (lf 128104447385737) (lf 108860778528776) (lf 128104447385737) (lf 128104447385737)) (node (lf 122609976631495) (lf 7674584209669826576410) (lf 122609976631495) (lf 122609976631495)) (lf 16980599003) (lf 123156980039726))) (node (node (node (lf 112160656171140) (lf 8264898036627138740254) (lf 112160656171140) (lf 112160656171140)) (node (lf 1515687) (lf 6936696424625011425292) (lf 1515687) (lf 1515687)) (node (lf 6510338129) (lf 8781641079862801956934) (lf 6510338129) (lf 6510338129)) (lf 3211529)) (node (node (lf 103914654638235) (lf 139653010145376) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557073053) (lf 846764694902669326) (lf 106115557073053) (lf 106115557073053)) (lf 131407143526599) (lf 3342663)) (node (node (lf 15235063971) (lf 1044933530847346724) (lf 15235063971) (lf 15235063971)) (node (lf 876635) (lf 130852622024736) (lf 876635) (lf 876635)) (lf 2007251) (lf 86871619387416)) (node (node (lf 892973) (lf 6936696422425988169736) (lf 892973) (lf 892973)) (node (lf 1549304248956256280) (lf 8707854079378573721626) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224768237) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 1884262) (lf 1335429) (lf 1335429)) (node (lf 129754989961356) (lf 8560226073697495678984) (lf 129754989961356) (lf 129754989961356)) (node (lf 53332555767837) (lf 9445669802431304302624) (lf 53332555767837) (lf 53332555767837)) (lf 115457138711704186634616894)) (node (node (lf 10671546503) (lf 7822203208151649861676) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 8117459182130410602508) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490593) (lf 8707908158857985982556) (lf 141302345490593) (lf 141302345490593)) (lf 3277083)) (node (node (lf 52228882915343) (lf 806234502648332300) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 936857579513495566) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 3211615)) (node (node (lf 125906229436549) (lf 1153049059969204328) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989263) (lf 127556637229126) (lf 6375989263) (lf 6375989263)) (lf 16712114357) (lf 105563719991326))) (node (node (node (lf 1105927) (lf 8265096191712208519192) (lf 1105927) (lf 1105927)) (node (lf 1369129474180087848) (lf 720652908340822028) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9298167940976811344028) (lf 8117459195324550135844) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023808609)) (node (node (lf 10404224882845128286226) (lf 123156980039726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9224227824150620029082) (lf 8707863078881247084556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1053968771944571042) (lf 3178801)) (node (node (lf 53328528793625) (lf 122057803939854) (lf 53328528793625) (lf 53328528793625)) (node (lf 1153027620231151800) (lf 1071977664975962126) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104127639781) (lf 3309933)) (node (node (lf 8486285992611741450374) (lf 891787497707782152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 129757271130206) (lf 14698569875) (lf 14698569875)) (lf 113643749955258445950943288) (lf 1376296))) (node (node (node (lf 1188972293469052932) (lf 7084360458003596869660) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11363716799950966136882) (lf 120955675049996) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202699612375) (lf 8560181066288524214332) (lf 140202699612375) (lf 140202699612375)) (lf 1157564759124410592)) (node (node (lf 33537319477275) (lf 139650862661696) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570810925) (lf 15570108430) (lf 68723570810925) (lf 68723570810925)) (lf 1099005867797004452) (lf 3195197)) (node (node (lf 123708011454621) (lf 15839158380) (lf 123708011454621) (lf 123708011454621)) (node (lf 126458200121478) (lf 127553684439066) (lf 126458200121478) (lf 126458200121478)) (lf 140203773485287) (lf 3187075)) (node (node (lf 1044936279962468488) (lf 127552476479496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1108007568553951382) (lf 8781388854094412939290) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816699) (lf 123157382692916))) (node (node (node (lf 1215997190170861574) (lf 8412553054010376405022) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466519) (lf 8191075021639542636556) (lf 1466519) (lf 1466519)) (node (lf 53332689952801) (lf 9445795924111591833670) (lf 53332689952801) (lf 53332689952801)) (lf 3178765)) (node (node (lf 121508719730843) (lf 630578722608611336) (lf 121508719730843) (lf 121508719730843)) (node (lf 7084401006900703232156) (lf 1044923081459761166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1908841) (lf 3293515)) (node (node (lf 55528088969251) (lf 936857586157355078) (lf 55528088969251) (lf 55528088969251)) (node (lf 1925339) (lf 120957285662756) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 123155503644696)) (node (node (lf 7315365933) (lf 8560009900915381501960) (lf 7315365933) (lf 7315365933)) (node (lf 8255152219) (lf 6936714450018637217824) (lf 8255152219) (lf 8255152219)) (lf 141304224719069) (lf 139650862661696)))) (node (node (node (node (lf 89070240841860) (lf 138555109113976) (lf 89070240841860) (lf 89070240841860)) (node (lf 909359) (lf 8707854069482969071624) (lf 909359) (lf 909359)) (node (lf 12839366271999406669852) (lf 9445723845626832846880) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824415)) (node (node (lf 1253401) (lf 9297969755648862617644) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9445624755439914237964) (lf 16711622825) (lf 16711622825)) (node (lf 141302345375905) (lf 8707908159957497610334) (lf 141302345375905) (lf 141302345375905)) (lf 3178785)) (node (node (lf 122606352326807) (lf 990890333708189708) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325151) (lf 1062958370958917646) (lf 17114325151) (lf 17114325151)) (lf 909419) (lf 3342687)) (node (node (lf 8412526037914533249156) (lf 6936606350433440595976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184724396580942) (lf 120960238452816) (lf 184724396580942) (lf 184724396580942)) (lf 16443547861) (lf 125354929586206))) (node (node (node (lf 2617368583) (lf 9150548914451132366872) (lf 2617368583) (lf 2617368583)) (node (lf 167130062749736) (lf 936825693675831308) (lf 167130062749736) (lf 167130062749736)) (node (lf 1826911) (lf 8191291207615796346916) (lf 1826911) (lf 1826911)) (lf 14167680482238421270592)) (node (node (lf 10404369013426501148690) (lf 9297996781644673400884) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026805) (lf 8781695091172493295628) (lf 35738222026805) (lf 35738222026805)) (lf 7047258149) (lf 3326257)) (node (node (lf 10625612834976808796184) (lf 130853897093134) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1153027620096901280) (lf 1153043558988234766) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 130307497500845) (lf 3244399)) (node (node (lf 7046766629) (lf 1044909887320080392) (lf 7046766629) (lf 7046766629)) (node (lf 761941) (lf 140753058660456) (lf 761941) (lf 761941)) (lf 1121531563521933496) (lf 123156845821996))) (node (node (node (lf 11342651529) (lf 8265006121918684200988) (lf 11342651529) (lf 11342651529)) (node (lf 9002857885867424759972) (lf 130851279847436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1144037465621479582) (lf 8781695117560772362300) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 1157563659344150720)) (node (node (lf 51131384569883) (lf 123159530176596) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187757) (lf 738675003700232206) (lf 106115557187757) (lf 106115557187757)) (lf 61029942616135) (lf 3195205)) (node (node (lf 8265006124671624773784) (lf 891811142845382682) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15638077577) (lf 90170691190816) (lf 15638077577) (lf 15638077577)) (lf 131407344877742) (lf 3416479)) (node (node (lf 1342130966160048162) (lf 6936669400828223897608) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839167513) (lf 8560181047596826542106) (lf 5839167513) (lf 5839167513)) (lf 2072701) (lf 116560715481146))) (node (node (node (lf 9961593105864873598982) (lf 94569274638376) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1368215) (lf 7305649320498383061004) (lf 1368215) (lf 1368215)) (node (lf 6510321697) (lf 8707854109065387671632) (lf 6510321697) (lf 6510321697)) (lf 3293453)) (node (node (lf 121508719730829) (lf 806232303356608520) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298010295745849426076) (lf 891802890870751246) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1621361843598295080) (lf 3244369)) (node (node (lf 125905424130211) (lf 1062958375723958342) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027432077) (lf 130852890460196) (lf 14027432077) (lf 14027432077)) (lf 1859763) (lf 98966515908636)) (node (node (lf 7315234853) (lf 8117306057544056471560) (lf 7315234853) (lf 7315234853)) (node (lf 14832853203) (lf 8707601881097975398432) (lf 14832853203) (lf 14832853203)) (lf 139104664527069) (lf 1736788))))) (node (node (node (node (node (lf 286725) (lf 125359358771296) (lf 286725) (lf 286725)) (node (lf 103915460010125) (lf 8117414143935113560072) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070875) (lf 8191246169420499304480) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345000124)) (node (node (lf 14161240211) (lf 105564391079976) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 8781388846397831544844) (lf 4362543145) (lf 4362543145)) (node (lf 6510223393) (lf 9445732879214366670928) (lf 6510223393) (lf 6510223393)) (lf 3260687)) (node (node (lf 990895282853224588) (lf 1112511162878771208) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341871) (lf 1062939679260966926) (lf 8523341871) (lf 8523341871)) (lf 15638257833) (lf 3178845)) (node (node (lf 95119098552453) (lf 1071971072536854608) (lf 95119098552453) (lf 95119098552453)) (node (lf 6376005711) (lf 127555966140476) (lf 6376005711) (lf 6376005711)) (lf 8121131061) (lf 123155772080156))) (node (node (node (lf 2483134469) (lf 8264843990133075312664) (lf 2483134469) (lf 2483134469)) (node (lf 15973343398) (lf 9445732839631948070920) (lf 15973343398) (lf 15973343398)) (node (lf 139103322218715) (lf 8707908125872637149216) (lf 139103322218715) (lf 139103322218715)) (lf 9445881521099733975230)) (node (node (lf 101715631349897) (lf 8265096202707324796972) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228341787) (lf 9445669791436188024844) (lf 4228341787) (lf 4228341787)) (node (lf 1153045214564843680) (lf 9445795942803289505896) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3309861)) (node (node (lf 999903581619609750) (lf 2023438) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115691421857) (lf 1044949469739221006) (lf 106115691421857) (lf 106115691421857)) (lf 16846282987) (lf 3424615)) (node (node (lf 6912598055) (lf 8707493781512778776584) (lf 6912598055) (lf 6912598055)) (node (lf 15034097868) (lf 140751448047696) (lf 15034097868) (lf 15034097868)) (lf 1040503) (lf 94569274638376))) (node (node (node (lf 13355901063) (lf 7822131141761518780444) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 1152998479010840588) (lf 1482931) (lf 1482931)) (node (lf 69825364451359) (lf 8707854084876131860516) (lf 69825364451359) (lf 69825364451359)) (lf 141304358969569)) (node (node (lf 837756402579759250) (lf 8265006138411358617658) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 10737680398) (lf 68723570860085) (lf 68723570860085)) (lf 128108474425509) (lf 3473719)) (node (node (lf 88521357631641) (lf 12617932860) (lf 88521357631641) (lf 88521357631641)) (node (lf 178127595274244) (lf 87971265249306) (lf 178127595274244) (lf 178127595274244)) (lf 1135037413930401964) (lf 3391859)) (node (node (lf 128104447402149) (lf 87970057289736) (lf 128104447402149) (lf 128104447402149)) (node (lf 16376365269) (lf 8560009910810986151962) (lf 16376365269) (lf 16376365269)) (lf 8523833403) (lf 102266258800686))) (node (node (node (lf 147337511141389) (lf 139648446742556) (lf 147337511141389) (lf 147337511141389)) (node (lf 93696104730989123072213014) (lf 8559982881516640485388) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690051153) (lf 9445669823322025230406) (lf 53332690051153) (lf 53332690051153)) (lf 3318163)) (node (node (lf 10478164998020239958042) (lf 125359358771296) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557138605) (lf 1062934181702746126) (lf 106115557138605) (lf 106115557138605)) (lf 131407277777095) (lf 3162439)) (node (node (lf 303139) (lf 1062947929088426016) (lf 303139) (lf 303139)) (node (lf 15570960520) (lf 122056528871456) (lf 15570960520) (lf 15570960520)) (lf 2023669) (lf 3441023)) (node (node (lf 368677) (lf 8707556831907562078216) (lf 368677) (lf 368677)) (node (lf 6510256153) (lf 8781587012478017601562) (lf 6510256153) (lf 6510256153)) (lf 68726792364093) (lf 116561118134336)))) (node (node (node (node (lf 1161947396767268868) (lf 138553498501216) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 103365704188044) (lf 8707754990291166740488) (lf 103365704188044) (lf 103365704188044)) (node (lf 1810525) (lf 8191291205416773091360) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 14429659287) (lf 9150593959243499175976) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 8560136003903971360780) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 8707863122861712195676) (lf 123710025212065) (lf 123710025212065)) (lf 3162395)) (node (node (lf 18144022421519) (lf 1153019920025387016) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 990895278289027086) (lf 12953575583) (lf 12953575583)) (lf 16712016041) (lf 3293533)) (node (node (lf 99517413499013) (lf 1153057309057876060) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731143) (lf 114362497499206) (lf 7449731143) (lf 7449731143)) (lf 16980582645) (lf 92369580261406))) (node (node (node (lf 11074084997) (lf 7084333434206809341976) (lf 11074084997) (lf 11074084997)) (node (lf 4362461229) (lf 9445795890026731372552) (lf 4362461229) (lf 4362461229)) (node (lf 139103322218653) (lf 8117414159328276348964) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841401)) (node (node (lf 101165808427144) (lf 7822257252446690033710) (lf 101165808427144) (lf 101165808427144)) (node (lf 138001528610971) (lf 8781641047976964751372) (lf 138001528610971) (lf 138001528610971)) (lf 15772475619) (lf 3244331)) (node (node (lf 35736342749213) (lf 103366105989134) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197728417) (lf 999920069864292366) (lf 141300197728417) (lf 141300197728417)) (lf 1639370194860933164) (lf 3178861)) (node (node (lf 11745419399) (lf 720650709317566472) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 130856648556636) (lf 14295916691) (lf 14295916691)) (lf 2023655) (lf 105564391079976))) (node (node (node (lf 1188963496369373188) (lf 7084306414808068325404) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1482805) (lf 103363488743436) (lf 1482805) (lf 1482805)) (node (lf 123710025195735) (lf 9445732855025110859812) (lf 123710025195735) (lf 123710025195735)) (lf 141304224751809)) (node (node (lf 981886983952621714) (lf 123158187999296) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723839311925) (lf 13959299086) (lf 68723839311925) (lf 68723839311925)) (lf 134706081079461) (lf 3440955)) (node (node (lf 123708011454623) (lf 14765416540) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736550504854511622) (lf 114359544709146) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 13503516619794991923246) (lf 3408249)) (node (node (lf 828755251310133384) (lf 114358336749576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118211661586583) (lf 8117306067439661121562) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971) (lf 1425454))) (node (node (node (lf 112161729912964) (lf 92369580261406) (lf 112161729912964) (lf 112161729912964)) (node (lf 1515671) (lf 7305631306099873546252) (lf 1515671) (lf 1515671)) (node (lf 8657838175) (lf 9445723866517553774662) (lf 8657838175) (lf 8657838175)) (lf 3227913)) (node (node (lf 121506840682651) (lf 138555109113976) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472877) (lf 936836688792256526) (lf 139101174472877) (lf 139101174472877)) (lf 131407143297191) (lf 3162443)) (node (node (lf 15235080355) (lf 1062947929356861476) (lf 15235080355) (lf 15235080355)) (node (lf 181426532859982) (lf 103365099356196) (lf 181426532859982) (lf 181426532859982)) (lf 2007219) (lf 92369177608216)) (node (node (lf 4094009381) (lf 7305631303900850290696) (lf 4094009381) (lf 4094009381)) (node (lf 1794139) (lf 9445723842328297963546) (lf 1794139) (lf 1794139)) (lf 139105067180253) (lf 1572928)))) (node (node (node (node (lf 1204359) (lf 2031736) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 8781587002582412951560) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 68725987057693) (lf 8191345248612301635616) (lf 68725987057693) (lf 68725987057693)) (lf 141304358985967)) (node (node (lf 14429708439) (lf 95669054717996) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 8191246158425383026700) (lf 12953526425) (lf 12953526425)) (node (lf 141302345474257) (lf 9445777921807710224476) (lf 141302345474257) (lf 141302345474257)) (lf 3293467)) (node (node (lf 88521357615255) (lf 846775145632071692) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325179) (lf 990900775847247886) (lf 17114325179) (lf 17114325179)) (lf 893035) (lf 3244383)) (node (node (lf 6641602578041397330052) (lf 630578715562180616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731087) (lf 129755660517446) (lf 7449731087) (lf 7449731087)) (lf 16980549861) (lf 116558836432926))) (node (node (node (lf 1006706695) (lf 8412670144302153367576) (lf 1006706695) (lf 1006706695)) (node (lf 167128854790184) (lf 738667307118739468) (lf 167128854790184) (lf 167128854790184)) (node (lf 9298167940976811278492) (lf 8191246171619522560036) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023808577)) (node (node (lf 10404368998033204142098) (lf 139649654702126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126003273486450842) (lf 8781650055176219508748) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1876069) (lf 3211569)) (node (node (lf 53330676293663) (lf 135804584968206) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545760) (lf 1044957166320730126) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127639725) (lf 3342701)) (node (node (lf 1384489) (lf 936823494652575752) (lf 1384489) (lf 1384489)) (node (lf 981902380739747986) (lf 130856782774366) (lf 981902380739747986) (lf 981902380739747986)) (lf 1153058410315284712) (lf 98967589650476))) (node (node (node (lf 10268778631) (lf 9297969746852769595420) (lf 10268778631) (lf 10268778631)) (node (lf 103916265447589) (lf 122055186694156) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699579551) (lf 8781541995173441486908) (lf 140202699579551) (lf 140202699579551)) (lf 1157564759124410560)) (node (node (lf 51129505521691) (lf 9298276011418640646208) (lf 51129505521691) (lf 51129505521691)) (node (lf 95507501207548606221221916) (lf 15838576654) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1099008066820260004) (lf 3350935)) (node (node (lf 123708011454617) (lf 15972810803) (lf 123708011454617) (lf 123708011454617)) (node (lf 15638077639) (lf 129752707727386) (lf 15638077639) (lf 15638077639)) (lf 140203773485231) (lf 3219847)) (node (node (lf 1044936279962452104) (lf 129751499767816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1108003719927611542) (lf 8117414153830718210074) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846250171) (lf 1474612))) (node (node (node (lf 1216014782356905990) (lf 8265006123018195828766) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564839) (lf 8560009903114404757516) (lf 1564839) (lf 1564839)) (node (lf 70925010329633) (lf 9445804931310846591046) (lf 70925010329633) (lf 70925010329633)) (lf 3195149)) (node (node (lf 103914654638221) (lf 98415417606152) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697964) (lf 1062937480237678606) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66527500755045) (lf 3342667)) (node (node (lf 55528894308389) (lf 990900775847247923) (lf 55528894308389) (lf 55528894308389)) (node (lf 15705260236) (lf 122056797306916) (lf 15705260236) (lf 15705260236)) (lf 2056403) (lf 1245208)) (node (node (lf 7315234829) (lf 8707583853505326350344) (lf 7315234829) (lf 7315234829)) (node (lf 6241869851) (lf 7305649331493499338784) (lf 6241869851) (lf 6241869851)) (lf 141304224653533) (lf 117661971955796)))) (node (node (node (node (lf 1089541) (lf 139654620758136) (lf 1089541) (lf 1089541)) (node (lf 7449468943) (lf 9445723832432693313544) (lf 7449468943) (lf 7449468943)) (node (lf 12839492374438441861148) (lf 8560289137286418513952) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140204578824383)) (node (node (lf 1677910025) (lf 7084387488397454164012) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 8117504218126684389388) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564942032) (lf 9445777922907221852254) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211553)) (node (node (lf 122608365609119) (lf 999897532962947084) (lf 122608365609119) (lf 122608365609119)) (node (lf 1581121) (lf 1071965570347876366) (lf 1581121) (lf 1581121)) (lf 16040960235) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 7305541231908302716936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 22549241934) (lf 122059750096976) (lf 22549241934) (lf 22549241934)) (lf 16443547829) (lf 1294366))) (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (node (lf 434227) (lf 990868890009583628) (lf 434227) (lf 434227)) (node (lf 69825498701915) (lf 8560226089090658467876) (lf 69825498701915) (lf 69825498701915)) (lf 14167680482238152835136)) (node (node (lf 102815008792731) (lf 8265006135112823734324) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 9445777877827245113356) (lf 35738222026797) (lf 35738222026797)) (lf 7852630117) (lf 3375413)) (node (node (lf 10625756950164884652056) (lf 140754065293326) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 6778691589) (lf 1062977062656868366) (lf 6778691589) (lf 6778691589)) (lf 139104127393965) (lf 3285391)) (node (node (lf 57727112224777) (lf 1062924286097997832) (lf 57727112224777) (lf 57727112224777)) (node (lf 958549) (lf 130857722298476) (lf 958549) (lf 958549)) (lf 1153058410315186360) (lf 1409068))) (node (node (node (lf 756688309476966532) (lf 9298023790048298139676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1098981675520925874) (lf 140746884644876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1144037465621446814) (lf 8117504250012521594950) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162371)) (node (node (lf 33537319477261) (lf 9150593983432754987092) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472891) (lf 846761396367736846) (lf 139101174472891) (lf 139101174472891)) (lf 108203214782563847118798886) (lf 3227973)) (node (node (lf 1008911880453079196) (lf 1112511164086730778) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15570960582) (lf 103364830920736) (lf 15570960582) (lf 15570960582)) (lf 139654017663150) (lf 3441021)) (node (node (lf 1342130966965370924) (lf 7674539163777948139528) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8120967255) (lf 8117504225823265783834) (lf 8120967255) (lf 8120967255)) (lf 70926889607277) (lf 123157785346106))) (node (node (node (lf 1204243) (lf 95668786282536) (lf 1204243) (lf 1204243)) (node (lf 2023591) (lf 7674584201973245181964) (lf 2023591) (lf 2023591)) (node (lf 70925010313297) (lf 8781641085360360095824) (lf 70925010313297) (lf 70925010313297)) (lf 3326221)) (node (node (lf 846764701413228684) (lf 806234502379896840) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808193998979228) (lf 936838887815544846) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136904835916005) (lf 3260753)) (node (node (lf 99517413499043) (lf 1153030368271532102) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906611405) (lf 108864268189756) (lf 15906611405) (lf 15906611405)) (lf 9224480056518695862450) (lf 102265050841116)) (node (node (lf 4094009357) (lf 8191093033839028895752) (lf 4094009357) (lf 4094009357)) (node (lf 16846135515) (lf 7305757417884556427296) (lf 16846135515) (lf 16846135515)) (lf 139104664527037) (lf 138552693194836))))) (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (node (lf 130304812884133) (lf 8560136001704948105224) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569883) (lf 8560181050895361425440) (lf 14698569883) (lf 14698569883)) (lf 9445872513899808129212)) (node (node (lf 945853788618670227) (lf 8265096200508301541416) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639529) (lf 9445471633052583362572) (lf 8120639529) (lf 8120639529)) (node (lf 70925010214945) (lf 8781695128555888640080) (lf 70925010214945) (lf 70925010214945)) (lf 3293455)) (node (node (lf 1302559) (lf 1044933528968298504) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 1071946878649925646) (lf 8523341855) (lf 8523341855)) (lf 16712016101) (lf 3195229)) (node (node (lf 125905692598437) (lf 1153057308252569680) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449747535) (lf 129754989428796) (lf 7449747535) (lf 7449747535)) (lf 8389566549) (lf 1277980))) (node (node (node (lf 106501) (lf 8264852997332330070040) (lf 106501) (lf 106501)) (node (lf 15973466287) (lf 8707908112678497615880) (lf 15973466287) (lf 15973466287)) (node (lf 123709890977949) (lf 8781695102167609573408) (lf 123709890977949) (lf 123709890977949)) (lf 9445881518900173848766)) (node (node (lf 87971199107208) (lf 123156845821996) (lf 87971199107208) (lf 87971199107208)) (node (lf 8254873627) (lf 8191345237617185357836) (lf 8254873627) (lf 8254873627)) (node (lf 1153045214430625952) (lf 9445804952201567518828) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3375401)) (node (node (lf 999903581552459926) (lf 98416625664014) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744801) (lf 1062963868517138446) (lf 141300197744801) (lf 141300197744801)) (lf 1941613) (lf 3457383)) (node (node (lf 11745435815) (lf 8781280757807751200776) (lf 11745435815) (lf 11745435815)) (node (lf 6107603027) (lf 122060555403356) (lf 6107603027) (lf 6107603027)) (lf 974951) (lf 95668786282536))) (node (node (node (lf 13356032135) (lf 7895918118056491204636) (lf 13356032135) (lf 13356032135)) (node (lf 1532083) (lf 84671790792716) (lf 1532083) (lf 1532083)) (node (lf 69825364418591) (lf 8781641061171104284708) (lf 69825364418591) (lf 69825364418591)) (lf 141304358969537)) (node (node (lf 981871590655615122) (lf 9298023806540972556346) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860077) (lf 11006148622) (lf 68723570860077) (lf 68723570860077)) (lf 130307497681061) (lf 3522871)) (node (node (lf 123705863954589) (lf 13289021510) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 90170288537626) (lf 1630279) (lf 1630279)) (lf 9298226494919463764140) (lf 3424627)) (node (node (lf 101716168319113) (lf 90169080578056) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761367) (lf 6936714446720102334490) (lf 1761367) (lf 1761367)) (lf 17114833147) (lf 105564793733166))) (node (node (node (lf 1206988891270258692) (lf 6862945487022662680606) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515699) (lf 9445426597056309575692) (lf 1515699) (lf 1515699)) (node (lf 70925010329693) (lf 8191345269503022563398) (lf 70925010329693) (lf 70925010329693)) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 136354475212896) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557138589) (lf 1153006175592333326) (lf 106115557138589) (lf 106115557138589)) (lf 131407277777063) (lf 3227975)) (node (node (lf 319523) (lf 891811143516471332) (lf 319523) (lf 319523)) (node (lf 745551) (lf 127554087092256) (lf 745551) (lf 745551)) (lf 2056437) (lf 3211649)) (node (node (lf 499757) (lf 8781343808202534502408) (lf 499757) (lf 499757)) (node (lf 8120868889) (lf 8191345245313766752282) (lf 8120868889) (lf 8120868889)) (lf 114852675792889672658419772) (lf 117660629778496)))) (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (node (lf 129754989961380) (lf 8117504215927661133832) (lf 129754989961380) (lf 129754989961380)) (node (lf 68725718605909) (lf 8560226086891635212320) (lf 68725718605909) (lf 68725718605909)) (lf 70927023726687)) (node (node (lf 10671546515) (lf 136350717116456) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 8781496932788888633356) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 8781650099156684619868) (lf 141302345490641) (lf 141302345490641)) (lf 3195163)) (node (node (lf 34636831121423) (lf 98415686041612) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114341567) (lf 1044938474622779406) (lf 17114341567) (lf 17114341567)) (lf 1117020816129425576) (lf 3342685)) (node (node (lf 125906229502117) (lf 1112518865231642718) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302181903) (lf 120959567364166) (lf 5302181903) (lf 5302181903)) (lf 16712114405) (lf 94568603549726))) (node (node (node (lf 11074117765) (lf 8265006119719660945432) (lf 11074117765) (lf 11074117765)) (node (lf 4362461225) (lf 9445804897225986129928) (lf 4362461225) (lf 4362461225)) (node (lf 9298167940976811344076) (lf 8781496945983028166692) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841377)) (node (node (lf 1269787) (lf 105564793733166) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 9445723834631716569100) (lf 855787295844221082) (lf 855787295844221082)) (lf 15504007331) (lf 3309867)) (node (node (lf 53328528793629) (lf 108863664209934) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695649) (lf 1044956066809085966) (lf 141300197695649) (lf 141300197695649)) (lf 1639378441399517228) (lf 3195245)) (node (node (lf 15503581351) (lf 738665108095483912) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 140752253354076) (lf 14698602707) (lf 14698602707)) (lf 2023639) (lf 123156577386536))) (node (node (node (lf 1188972292462395396) (lf 92369446043676) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 33538930286629) (lf 108861046964236) (lf 33538930286629) (lf 33538930286629)) (node (lf 140202833862875) (lf 9445804912619148918820) (lf 140202833862875) (lf 140202833862875)) (lf 141304224555201)) (node (node (lf 1286173) (lf 9298167925027583557696) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 14764703758) (lf 68723839311917) (lf 68723839311917)) (lf 1099008067021611234) (lf 3522875)) (node (node (lf 106113677893785) (lf 14899634270) (lf 106113677893785) (lf 106113677893785)) (node (lf 15503909063) (lf 120956614574106) (lf 15503909063) (lf 15503909063)) (lf 13503584176538449985582) (lf 3424633)) (node (node (lf 1044936279962468516) (lf 120955406614536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976533143) (lf 8191093043734633545754) (lf 122609976533143) (lf 122609976533143)) (lf 17114816747) (lf 102266661453876))) (node (node (node (lf 112161730035853) (lf 6862963501421172195358) (lf 112161730035853) (lf 112161730035853)) (node (lf 1564851) (lf 7674566187574735667212) (lf 1564851) (lf 1564851)) (node (lf 6510338081) (lf 8707863110767084290118) (lf 6510338081) (lf 6510338081)) (lf 3293449)) (node (node (lf 103914386186381) (lf 139654620758136) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 990879885126008846) (lf 139101174472861) (lf 139101174472861)) (lf 9076870068535266394278) (lf 3195211)) (node (node (lf 1017911383462019235) (lf 1153019921904435236) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794253) (lf 108862657576996) (lf 1794253) (lf 1794253)) (lf 2056439) (lf 105563317338136)) (node (node (lf 3020201997) (lf 8117288043145546956808) (lf 3020201997) (lf 3020201997)) (node (lf 6376104027) (lf 8560289133987883630618) (lf 6376104027) (lf 6376104027)) (lf 139105067180221) (lf 136352327729216)))) (node (node (node (node (lf 1335431) (lf 2064508) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 8191345235418162102280) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 8560280130087163756576) (lf 68725718556701) (lf 68725718556701)) (lf 141304358887647)) (node (node (lf 14429642887) (lf 6862999537914772619308) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 8707754992490189996044) (lf 16711688377) (lf 16711688377)) (node (lf 123709890896033) (lf 8781713149551467921500) (lf 123709890896033) (lf 123709890896033)) (lf 3391773)) (node (node (lf 105014166282395) (lf 891811141905858572) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819226783) (lf 999907975236206606) (lf 12819226783) (lf 12819226783)) (lf 7449960547) (lf 3277151)) (node (node (lf 8412526040113757855906) (lf 76974940848136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712209) (lf 130855172161606) (lf 1712209) (lf 1712209)) (lf 16980549845) (lf 117658348077086))) (node (node (node (lf 4764803079) (lf 9150539907251877609496) (lf 4764803079) (lf 4764803079)) (node (lf 167130062766124) (lf 846753699786244108) (lf 167130062766124) (lf 167130062766124)) (node (lf 9298154428528259072156) (lf 8707755005684329529380) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889590881)) (node (node (lf 10404369013426501156891) (lf 7084387492795500675124) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 9445732841830971326476) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315693667) (lf 3244337)) (node (node (lf 35736342732825) (lf 127555362160654) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151776) (lf 1062971565098647566) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 139104127590605) (lf 3162479)) (node (node (lf 2751782921) (lf 990866690986328072) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 129757942218856) (lf 1744981) (lf 1744981)) (lf 9445854497302812360888) (lf 105564659515436))) (node (node (node (lf 11342520455) (lf 7084387479601361141788) (lf 11342520455) (lf 11342520455)) (node (lf 134702859460773) (lf 127552744914956) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144037465621479638) (lf 8560280145480326545468) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1157564759124213952)) (node (node (lf 33537051025421) (lf 8265105231896812109908) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899919622172) (lf 15972810766) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1099008067021611172) (lf 3547567)) (node (node (lf 864779649745649816) (lf 17181335680) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 14027382921) (lf 130852219371546) (lf 14027382921) (lf 14027382921)) (lf 140203773452463) (lf 3375485)) (node (node (lf 3959808045) (lf 130851011411976) (lf 3959808045) (lf 3959808045)) (node (lf 6510272597) (lf 8560136011600552755226) (lf 6510272597) (lf 6510272597)) (lf 16846119099) (lf 138550545711156))) (node (node (node (lf 1216014783430647814) (lf 9150539910550412492830) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564823) (lf 8707583855704349605900) (lf 1564823) (lf 1564823)) (node (lf 6510321745) (lf 8191345275000580702288) (lf 6510321745) (lf 6510321745)) (lf 3244301)) (node (node (lf 121506840682637) (lf 12013600776) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401697948) (lf 1153009474127265806) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 57731273498665) (lf 3178833)) (node (node (lf 88255274378863047984037892) (lf 990900781685899334) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832771277) (lf 127554355527716) (lf 14832771277) (lf 14832771277)) (lf 2056371) (lf 86871887822876)) (node (node (lf 4094009381) (lf 6936714436824497684488) (lf 4094009381) (lf 4094009381)) (node (lf 6376087579) (lf 8117306070738196004896) (lf 6376087579) (lf 6376087579)) (lf 141304224653501) (lf 123159530176596)))) (node (node (node (node (lf 872488965) (lf 139654889193596) (lf 872488965) (lf 872488965)) (node (lf 7449468943) (lf 8560289124092278980616) (lf 7449468943) (lf 7449468943)) (node (lf 12839492372788973043740) (lf 8707863089876363362336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140203773386943)) (node (node (lf 2214797321) (lf 8264979109117012951084) (lf 2214797321) (lf 2214797321)) (node (lf 9150449853405299277976) (lf 8191291194421656813580) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1013431976714698912) (lf 8781713150650979549278) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277089)) (node (node (lf 855771900802187414) (lf 1153019920293822476) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362575905) (lf 1153030364848504846) (lf 4362575905) (lf 4362575905)) (lf 15906726115) (lf 3391845)) (node (node (lf 8412526040113757855876) (lf 7674476113383164837896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 184724396580942) (lf 127557308317776) (lf 184724396580942) (lf 184724396580942)) (lf 16443416757) (lf 136350046027806))) (node (node (node (lf 10134560903) (lf 9150593950447406153752) (lf 10134560903) (lf 10134560903)) (node (lf 483379) (lf 999876089398542348) (lf 483379) (lf 483379)) (node (lf 69825498701911) (lf 8707800041680603316260) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002361)) (node (node (lf 102814874558611) (lf 9298023803242437673012) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723839311931) (lf 9445795892225754628108) (lf 68723839311931) (lf 68723839311931)) (lf 7315693605) (lf 3506485)) (node (node (lf 10625756967207516225564) (lf 12013748250) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 21744091220) (lf 1071984262045827086) (lf 21744091220) (lf 21744091220)) (lf 1135037413930598604) (lf 3309935)) (node (node (lf 7046766601) (lf 1071931485486956552) (lf 7046766601) (lf 7046766601)) (node (lf 134155184283858) (lf 140753327095916) (lf 134155184283858) (lf 134155184283858)) (lf 8523849851) (lf 136350985551916))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 6051225687487578062860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1144036915530088606) (lf 8191291226307494019142) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3195139)) (node (node (lf 51129505521677) (lf 9298167936022699835476) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399599773) (lf 936833390257324046) (lf 103916399599773) (lf 103916399599773)) (lf 108203214755541699262988326) (lf 3260741)) (node (node (lf 1008911880453079192) (lf 806234503990509600) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13960265864) (lf 108862389141536) (lf 13960265864) (lf 13960265864)) (lf 139654017630382) (lf 3539325)) (node (node (lf 1342130966965354530) (lf 8117261021547782684680) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6510272537) (lf 8191291202118238208026) (lf 6510272537) (lf 6510272537)) (lf 70926889492573) (lf 1523770))) (node (node (node (lf 10109185075051814371347) (lf 98967321215016) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 9076653869361316282518) (lf 8117306059743079727116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555735073) (lf 9445723872015111913552) (lf 53332555735073) (lf 53332555735073)) (lf 3162383)) (node (node (lf 990879889489084556) (lf 846775145363636232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341807) (lf 990882084149297166) (lf 4228341807) (lf 4228341807)) (lf 15638257893) (lf 3293521)) (node (node (lf 125905692565667) (lf 990906279244038224) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738445) (lf 114361826410556) (lf 14832738445) (lf 14832738445)) (lf 2007157) (lf 105563585773596)) (node (node (lf 7315365933) (lf 8707601867903835865096) (lf 7315365933) (lf 7315365933)) (node (lf 14832853147) (lf 8560136014899087638560) (lf 14832853147) (lf 14832853147)) (lf 139104664395965) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p24504 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65e0e4827e8027067c00981969c230fec2be4c0b804e33ba34ac6af0d291b1e13286d70d8d1a3e3aa868e9787302c06d80e11785302e60580d317b9346e14983308e0f346c3834e0f837e0142706c66b0ceb1d5433a4e0b830e07426fbc37b1bed38261918b8a8e171c2c39e86de9c0f0fe42184e059c0a2a9c06d8a629c0b035c0718be69c0717443124e018bca14ba67accf5046d37fe19b87ec9bf30c346fc81249bfb19d43aa866b1bf7027c026448189021072159c247056537e613683309bef12241d24df58d3e04ea6f9c37b074937c618f82368e4b1d4439246bb8daa1aea6f7c4930c2e195a6f6c3a90af937ae14a805c9bd306fc66847458e8a158a6f3c017032937960698b4c9bc7009c25c8cee9bc311ec20d4ddf883637766d686f88e5f1cbc3aa86f88cdb009c6ce806280a71d2c336805180a600040284ddb877634fa6ecc2770661375e336874b0d6d351667684b91a8934f62d78d3c9b6f12246db42b1848e0ac2346c68d0ea61a6a6b8c3f91ae11a8636a86a09bab178c634413f863e04fa6e9cdb118be0e4c5894dd186f6373e24883a49b13124c6c44dcd8c3e116a304c5690ae618226e5c6170ab937262e682b09b8f00ac0354dc5843208da369c7550da5370e14a83309b83119c20e4da786d2369a6dfccf30e5936f624d83a49b770ddc6dcc497074936de1bb83a49b6b123c1d2467d8daa19f26d9c389159536c61c28b908d3f1cf434f4daf8d6a08da354c6a90ea61aca6d6c7550e0d1d9639287510ec90f562d783d49b5712141d14da986d2085c6d3c2a303b936961fc86170916116a6d1c4870745180e2cb86029b43007c6c84d9f89060e8a6cec67d0daa1c041d14d9b81ee01aa6ccc01f00c5365e1d18d958476364e35c86fe9b230da465a4d8f8b5e16ac22b4d8d89ca156a126c24d0335362e00f804e8d271cf43494d898c2e116a6c3c37109ca156265accb500c53616193832f04fd360e1258249003532d665a852e9b03176c29746b98e321ae2642c6170ca531de380870f07360d9c20d447988f231dc2358477192131de23c8c7f08c6321223cc46d090611e463b4d7f802235f61c080709af711fc1d147338e321cca6bcc37308b135de04883d29a2716ac18a8d128c4b16ac3124d7585c217343014d73848a0a3c12e467f8cfe1d4c3344d71891a10d26b7c0351adb018c33a87550cd6013237ac6f506d935ae1cd8d698682359e36d86f89acb009c6b1c0631ac30e6c6afc67d0daa1c026aec30f066516e62d485b89ab71d2c33645bd8b5216f26acc221035e15626abc3b7085d35563408d538eaa1cba666c5a91999354604580a8855308fc05882a88ec708fc154411f84da09a408f47618ec61d826a7c5a9053616da6a6c3f7022602d26a5c277067135260a983369a8f0eec1a046db8eaa1b6a6a2c7310685350e18c82209a8332e43394d3f804e34e40304d3d812a0ea41ea4d3b80c634e61a0867d0daa1b8a69bc6e70e961a0a365c7630d9534d618b82209a570c2c6954d3381a22d5a698c4c30af934462d4829b1a2134be2d485090b6d34b62d48d109a57069c1104d298aea1812693c3190ab51b060718b848ccf199c3604253847a094a692c5ab0b8e1882691c10b1585348612282e90516166412e4d1f82262d123a7c7510e9d34762ca860484c309141304123848a0a2c12e4121824209dc0914d1b8eaa1a7268ccb4901b22e02393c7430e4d345e2d48593052216da68ac4ab09e1344e2e986249a2316342db4d0f81be2d122bbc57704fd34362ce825e9a17342452480d514a5342606c80d116c5341e12385ab0ba615f212dc24504b5097e122825e844f171c3114225844a09d41134089811202aa046c08d015506ce0b481b29a0b0ea41e148ef87fe031a305c117022a032c12382b10ade09fa12cc24504b1181e30585670c0d23b612385cd056923462d7808d07520f4a41cc5a90b1e20da157c247055d135e2d4883889a316b40d584af09dd0cee268856909ad02b61dd8ace814f02b413680a6866f0cec13483368c632344476863111dd0a6614c81d28e5700bc65946658cca1caa681c209070200bc0364d0199da33c4398c7310dbb1d2c36e4cff8526074c67ec275066520fe14b85bc878b16a414d85bc87830f042b583c49077159c2ba83be83ab092c04781a883a3074413581d4906f0a6c2dd4831906220dc41d83d7107d33ee14e85bc90730a742dd483187ba20e41ec883287bb0f741f1883099f3163c2da4455812a115418d83d30aea189267bc23519eb19d43aa86b499e71d4c3544cf18972008c1a14cef80c6198e33b86630dba0d0a676c4b90a5933ae39e870a99d312fc01483428d5f19943574ce786f2339628e837499c71b84352c7190d493386200857c99bf17ec2be4cdd8a3a150a355c7550d55336e01e8cd9843a01da66bc077196f32dc3554cd5880a0dd2658c0251962018a669c0290372334601b804e999f146c10d81da999b16342dc4ccb805206ec25d817699931d6c3a246e58ea61b92663c5150a59331601e8076998701dc660c36903b532fe3398cbd8ea619fa65dc0a304fd32e63a9868c996f1d543404cb58e661c6433d4cb386f601b2658c1770cee1a8e3a586a2835316b40d4827e995f05ec0c5801a995b06a42774cab811a0f4a654c4a909b906160bc81850035) (q (ReplayFast.packedGroup 6 0x32f43b44f29821201d2793c47f07353c9637b83989e4719c43804cd199a20d2a658c1bd03de32c2790c5f5085d05de0b281769e3f1b9c37d4d5f9abe018278ec7330dfe0e7278dc6131e33357c0314f1787ea1b12668c4f719a13c5609682369e2708d403c8f11997a1aca787c48b08693c3610c8cbd19e63364785c0091dc53c2614780a89e0f32f47794f05880a0492781c0231a8d335e0f5838f19ad3c0628e855c9dd3167477446a58686173637086e30d4a19c40bb8009009d0ace2e682b29dff00a477d4ce399c605da768c1eb1da13bf60118efb877612bc38583409df319c40274ef78a2a07ac29687330d153bd601484bf06893bce01e838f00e93bc667584ae9ddf1a04776cdad095d1c6e2378111072600f41e484490e363bae3448eae9dd3063c12d4de1813e3782773c6170ab13b9610e80789dc714540f581da9dc314540ed4eab81963aac0634cd9872a336276fc37f01e201aa76ec4350862165c2e4857c9db7395c75786890e1d3b661eb83489daf0e3c75cc1090ed1378601a8eb8895f0eec6f041ab835612bc0b74ed5897e3b4e289852c9da314546764ecf8722197a38ac0d107ee042c22487130e2a1a3c37380b5000e0d22766c66300cd3b2e06f8dda9d930f6c09e4ec787620f5272bc4691cad3b161fc842e9d87060400d4ec182160fdc05a4ebf8a36076a6d0c38d1b4137f601a8dfc802f005c0cd4ebd996e01e275dc3cd07693ae6088846f1d5e3ade09e8eb58d3e1a12759c669197a3aba758c04704fd3abe1c9811100e93ab603a8cbf00c1335628e8cd49d570c4c36a4ea983ea378a753c09f1aed3a9601384b9054f198c03042a584320594661419f854a0a9c0cf4ea38702082401780709d4319fc0274e9f83f2018a74ec21d1d2d0a462c982909d373a3c6624e4d805a393274cc59304b93a5e1c9811300f13a5624c84349d27009c748c1f9097633ba747c6810cea018a746c5211d17147c2be42618b3a0982744c1950332133412e4e878bea1512742c34b042e13642ad4e838dce1c22740c3c9069138a628d81651c5139fe33e81e91b31337e1be8375086a148466f4e7d9c2215f429083749cdb14742658e6c9cf714746c64e798cfe012a734c3931cd1138e0b584e309650a4614885b89cef00640cc4e7585220972739c34b1a6e3312736c7591cd939c60fc81b91b3238367068d8a9cdf007c0de8e511c3e362a381c4070af913063918703098139b61be853f1cd717ec70883749cd3044c03a4e67997a330239dc54d0e721cec35586e7199e00241a54e658be215f2731c37d1cc317d429f471d8cf619cc3578cbd0e3918a62e38628862b0c542e986289a631324698471f895613ba364c4c10e3e1b22660c21919891c9e660875484cb1c9c1324e5f8d4619dc0334e5d872a38b272dc1bf009e387c1a04e598b3e35ca72bc3ef083532ee0528cba81330f3c04c4e3b87de38ea72ac67d00c1394e37286d89ca312ec1a14e4f88921ba638b86e89b0f185c6c34e4d83960172725c21900e5392636e83409c8f1abc0ed4e458c2e115a721c27f0127023c049801a9c8332f403a4e3f822e032c15886d50aea159c1e184369c7b05940ed4e3b88c6106a71cc043003538de2ef852e9c6b0864719868100ed38ce28a86c49c63387c1a14cd78432335c3a84e2f83b61ac437a4e2d806a3362715c3730ab11d660b587588e331c643914e29843e076a1a6c56108ba13641e3834c9c4f009c6a34e2582d2006a711c52f06d610726e4c4051b11368626d834a9aef00d40264d4d803e0182697c027068132a61e4873c8ed300d403a475b840236623acc4c509c212ca3aac03500ed1d4e031800100ed1d4628a821903b91d2e2e9831505611d2610e8cc48e8f044c6a68745800e01d23a1c513043a153a39ec03d06911cde01a86730e4332f403b471d80ee00240ed46d78e461c442f4461387060e721f4c2011b410f761f483dc8b67169c65444df8b4e137a26ec5a709b9168e2d185b28c23169430942518b4a184211ec23d04a11b561238dc88d9f1b5c36745638ea2158a144c6d505111ac636a86b08d131b5434446c58eaa1b12006c75500191a6638e86988e3f1d0c39047198eb61d1203fc75b00fd1c463ad87588e071d6c38f46978eb61a5a379c7190ed11bc639e87028cc31d2c33046e78e961b9a32fc7530cbd19763a9865c8ddf1d4c39b46ed8ea61c422b1c7470ac51b263a4856286db1bc41b646c58dde0db2345c6f306d9197e376836c85131b2414442658d8a099203fc68b00fd003632f800c8cc31984006465d8cba0032662c38f198934561d88d76844f16ac113429b853634ba67dc5ad1a2911562d5845499f316a467d4cad8b5233e241fc5a9107d20de2d488368c4316ac31042b7848e0ada15ac247056918a62d586288c4716ac31145bb8b5216ea2dbc5a90b6d16d62d485b48c4f16ac31340878496021a12ec24504b913c62d684f0995716b465644ef8b5a13ba0b7c24902dd20e62d78caa87a316bc1e843d38b5e0f4a284c509107138861db84308e2f1cf438b44fb8b6213ea70fc6db0cd538461fe8e109c3b16c440a473f8e321cfa70dc60f0a9d366e1bf8d9a9c330d0c398852c9c2f0dfc07b8dc69c2b0f6c02646718daa19c2709c377092a0e92664c5e508391b0e01b8dfa833f09942b18cc90d85) (ReplayFast.packedGroup 6 0x401434a8f62a0630bac19b502f80f23c4411b502d8642178c31d502b81be0192814c02b1ff90a1611a8285046d409e0fb8df0a04b03ec809502381e201c274fc165199d362e0128e9e89d30e2401a81bf1b1506ce0e284e90365408603186750df23d4a80fc40108ad40760fb8fe8a033397410e90189f4f3f3c65e8fa69f770e4c7dd501b9f9e40667888234a02700bc8095017843208d280ac02f040a01b2809c20500e10b5e19082d69ec7146c7b14259851e0962806d00d00ed37766ee841ca0230dfc0088070a01f033c0324e418072043403a4d738b2635ca026ce4100994036343873f0a9d402e2a690098d621d02803c389006a0e74791804e9b170e747918d8a996700ac65942d78bc60b5a802c2a301b602e2801c37f01e2371a800c081022a031a7ffc28d04b13ff607a80689ff7038409f4ff9838605a40ca40b581b202d27fbc4cd098e15f27c8c4651f213d361b78f4c9feb0a3c0554ff383463fc625484de99a3008c37c86f70df61b6c3728d5b19a20d0a7f7c387073d1cf61c7873c9e7b121404f8f3c9fdb145468045198a2614643644fa58a3a0df47aa8e0306e93a167c68fa48d27132c1c0820919b91a2e01e8cbd0dca3a1403b436d8a2a07cc151836d0d161a4c35780b900163d927f5c381041601ba7f4c31f04753bae654803d1dd61baa7edc3f501aa02d2664c0e108d20fbc6644f8583d614541cf872f0a5939be01183408e7b1b9465e803d0e7a01d41e38f849b7300d47374bb9806e0d2a1f5cfdb17460fac1bb8db917713f9e0dc804e9c4308040314d91819e38825dccfdb17460fac5dc8b97071636dc5da4bb996d636444eb8023013e3f9c52d8fe9177206fc028866b0db633c47288bbd1a062dea7f4cfdb06aa2e8a7f3cb6b1b22275c7ed8ba306aa027c5dc8023037e01443358e558cea373e0f480629b233f6c1ab8ba2906b08046c843eb87d62e5c1c78ad68e170d04385841887d70fac5da839315ad20ce265854087d72eb41f58bbd078220cc52d86f187761bc2419c8331b9e3f6c5d1849106ae2dac4eb8fdb17460dec1b3806b019e3bf2419cbbd1fb62e8c41984610922123c5b58bc10bbe395452d802b005e275c0538b7b013e0eec25f883506aa0cea72ac01d06ce037c20e8e550e1d20ce1dd8bbd1066373e7ed8df3174520ce52d86f183ea23721f5cfdb17460de45d683c107760d5c1aa89d71772008c1a086df0de2373c4eb8b6b014e11ec04f883307d6123c2d88bc09fcb10141e5808507693f8e06c8dda9fc31c2436e833e9fbf35040304fdd8bee1502790c3f909163c827edc38915ad3f661c38bb49faf0dec6e34eb1808a3ac27a4c0f11e913f563a38672913b0a8c44e4fd3811611621d0c48307413f4606b87469d4f008c75346fd8d3e1bf41cd4fcf843201da7e6c0d105c10cd614a83348f071e243c083d90f053cf601a83891e7a013200bc00f002d35b601a801f1ad93f2e3c483e30f093f261c1848507353f1e00c819a9f8b11cc1cd4fc3802e01727e0c38f0e793efe1c4839a9f7b014c33b4fbb82261da27dcc5fb0be62efa581cfb9160612e45824fb9897612fc59e4fb786fe03ec0384fb587a60f72020c169005a010400d4fb38faa1fb415d87de914700d4720804e914311ac1cd489b89ca2266110855a912f225c451889b0576228244bc897113a0b1444c4897857e0b3444b4fb1804601327d7c02700c53eb61c480769f5724ac01a88fc9f5303e42fc84329f4f1bdc1ce4747997232f41c987469f4b12e41a146918d461a427d1c1bb0372274a7d0c4c31c210a9e01382a69f3f00f47ad4f9d8122006a7cdc4eb06a53e662cf825e9f2f17cc2cd84329f2b0e2403c407b807a0e3c03d4f9388d63e461c283a09f1f0e241ce4f8d9ace0e7272dc1bf037627fa69dc37306de14fa333c6670ebd238e365875691bb009c69d48d98b5a16ac2ac48d7804220c601a804e87bf008c72d43dd90620f7446b83df07b6237246bc8d907ca238a1eec3e707ba0f8446b4f8b89fe33ea7c4c67300c53e1e28983870cbd3cb6796839e9f0b041c22c4ef19de219e27c1c74501693e0637c839c9eff0eec20c4f7d87de0e143624f7b8cee19d436e86f906820e6c1db8461086510e601e834a886710cc1b784389ef30dec0354f7788ee0e6a7bac0d1040201927b3c675197a3d9c0304f73804e3cfa7b8c3910a36386a20fc70b083d3dbe15186f50d62077238ac38b07921c527b6c3bb1ed70d04385841a9c7f38fc0634f698cf61a1c0318f67800201d27b2c51503bd35ae01b8348906f11dc1dd8d6a85c3009c0304015801e00541ff80f1019623bc038843506260b8436a45498a1a20da2a0c54106e215222e4c40501910c162e485cb06e9094618282509ec7086c0ee4f6186fe03dc2184f5f8b8a1d8a7aec3690df60e727adc389073a3cbc03b4f598a3a15127abc5c70c4937061f78dc09eab0fe41ba4f53870e0e727a8c47d07313d3e28885db0a8935e66bc84570636188a7a6c3730a853d2e0768f4987fe10c27a3c37308613d162458e449e87121479e8dfa9e83007c79fc0df00c11b0e3618f3d9e460e6a79dc2a11e730ffc0654e419c8219a279bc36d19d6106279ac5a90a1d3a2e2a485430b923a2a799c5f5093210d4798c3730a7d3cae1c48f2b07353cbe34487009e5b197c37b4f2b8dee))) (q (ReplayFast.packedGroup 6 0x38ba85cc4bb03ca42e289fc6c50e7144f62ef9124a22f0eec23b8f930df2445c7be45999cb209742cc8432a27711ac4045139903a0d4a89bc02d014a397a855c30b066509360b1824c98270c84609468d81a642ac34690f8a26b1a3c7605133999e1aa426e45cd804633a425f81fb03721732898c6b909b944be18786269b030dfc07883ff00e2360421b45d58baa0ad2361c48500460e0c36144ed89da0d4a896c0d321570a8c855512b877611dc84f4d6b8c261be436d8e6f0df6356c37b86e5070635ac1ed8fb0a2531b6c781512780460e0c41b4d8183c636027f4c1ff1fd1449628a81eb0a5d448e18f84dca243079c667511f8436436288ec1b50335446e0db84c09e1f0fe478751198a2614ba711c1ff0bca0384711511786d61b6c6d68529867e14a420c51159f322722889c61b0bb1137610d81e7046d130625484c109b943ae8758ce886db0fdc1b650eba1d61b82888c60d0ac1443e0b4819aa21b0fbc77b510b800632e47ed5109815201727c3c3f51f0d14c637087330a61441e396800519e63b8a671c4bf19c50bae18682eb06610206040801aa20b0914124819aa20700a441b510181f6083a87fc6131acf359c04c50fd838e070c13f50fb99d21b7437d8fc8a1bb0f2486e4df183fe37c26d0c6e51b413c7678e8ed0a1f3042c8764e198a2a07c471e4dbf897214540f58dbf000a386287bc4b91b561be46a98cc69ebb33a401484bf03f61b747ae8e18a1eb33a452550f387ea036c1b64dbf9da236fc77150f189723e1286cc1e721b1433628d90cca1df00640ca50ed81a604fa875c4bf0e66331a700c1ff1c01331e0f58cc6a1d30fd406a841aa0470dfc81150df83f6145486f50e79f0e1bda0cbc1c5032d439604080cca1bf437c86850e381e20ffc21b50e18436434e0f590d2a1bf36fc71e50dd82160fdc22450db9aa61ad286cc31f01a60a8c11b80b90d6522ae18f82a31155435e07890d587fe0322869cebf1b7e3b52868c4bf03f614b2867cedd06e9433610d854c99930c34198470781c211a46648707027d432e1bf907a9a1f38442f984329a1334246878b4e9d87064c7614e77802239da864c24504920672863c36f06e61512862cb6301c62d7269cc3870741019e69c8066a1870e1c1c28c8ea18318042a050bf804e3c6678c839ca17b119423e8c22a17712ec85cc16519c542de2d683529d7f059475f4e7d86fa39f272bc0df1cad42d601b8cd0a16714746e550b1a0f23f12857c3850cbf0fdc32f4ecf87de146c76750ad87ea0fbc5ef50ab87ee042c05b50a98496091c06550a7870e0faa648c473090e3242852c3bb11b9397e0e3805c9997009c0fc8e5f1995428e1bc85428e07102438150a1804e373a84fc341213b359c1d1509b870a20da84cc1e90cd9425e1b98546a12b1be47c850938b320972358c6b10e0142466b08060a11f0954009425b8b3a096a846c5670ae6134a845c35306c502f617a80bd05f942262fb8f569e6b16b479a506d897641b2843c37d0c0203e46b84e1b8722386a842c02720f2184a841c0e31bb5420624e815ca0ff0d0c6b38f9099c700a467142a583ca0a923a9c3890ea53af610f8ebc8d2b079c34a40b581b202d2775c38f1dd500561bf8014a0c30e0c7934f3386fa3cca66bc03d19ad3d461c38f50a04b008c6fd500586f636f27f6c3f5200932a61c78ca8848707ac7f6409980523942022c045013101fe121807e8ea307ac3a84ff98702418219ac30d0669161614185849fe700b47fc4439871e10e27d4c4f71fe53d7e24c8fa886070c0c7af4dc9823237227ccc37f204934561478f988eb3148c3ac481d8b5e345214dc58f0535090611f82410a36077a3f9c81d0fe6207e31c881ea0fb41e41ce503786fa40da83dc3ff06e941e66b38342a0ef124482e507587fe03b421a5073864608da114c30b045141c62428fbea0df009c7a98e559caa1be2836c34320d7359c7a9452b881e14aa834c3ef0891419e06f8ef19de23dca330c6610d05389e36c8e269a4f349c2ac450189561404655443187f212342185065804e418e1c488369b2334bc6c882e09f6300dc7d84bb987062ee276ac1fb1da94186105806ca06711bc1e4838b0891336e01e838f2066336a82fc20d19b93c2e1c48f769c2b009c41b46ad8dee32f437c86ab04323c2c7e746a38d461ab21a4ce15069141761bc83a4a0b70eec71d5059884a0dd27e2c3851f89415e01a8eae9963059425d8cb09d6700d47598dfa9df306fc77c8cf0a0ab0d9c1cd43e18ee60f843ff50538b2216d235bc6a30d6d414601b8e809e930dfc7a44ce399c60d0a027c1b903ca00d401082a5009d413e0dc9006a09b0e24793504b872601d2152c669197a19ac35582a4998708646614ef99df21b8a824c3ef1d9d0cd60a483349c4b011c7124e8187163a022aac55506e917a62e085e88b47160c27c8287850e168a093c095024d411e18882208b0b161411e464d8c9a0a5c66650458b1a16d2821c5c10ec5410618c86268c2316fc308503f86220ada806c3110ab902e66798cb903ba07641b5800b01713af61ca8ebd1c5135061ca900c816b0fd405a8d4100c940f621b84b5076e0d1281dc4b5054d1c9e3398cbd0cf61abc393468b871e1a2a81cc1ef1ac540de30085449abb0a5c3238d5ca06b164426b50339a6e368234ac3f50546) (q (ReplayFast.packedGroup 6 0x23f601382a700c6033c7bd48fb80ae245c4b3802722c923d62bd856d132626242fb837d206e14fc10384d291570eec874485b84e209bc44d47eb813e1dca3ecc21912751f0e4a08945063e09bc13383310fd91eb601a8fce8f5307a40f38914849307a40cac057122104be1b38f6a80af04bc8f2805712c23e7c494405780ae06546818942832b04bc02b91e5005609bc13387a9032a0cc4124827104de0884123897b125e25c41c482190d5a22ac793895b23c225da124c249048a0e0c26a8939125a0e7437c86ff1aa61ae46638fe9096a44723d4c96712da216c4954195805615ec2b68249048a08140ce81950396133a02bc12f0052479402b89611252142e1c1803d19821a043418cbd0db61b9c37b834102eb3b641cd405784e209bc110812f0a16479413387a90662015c10c87c7063e25c48548cc480af09bc133850b025e1ea4198838100560924122824b125a0c7c3d587d9003614e402b81750fd51eae015806c8f5304bc3d2c02b1ff1142e09791e51eba25944bd893909ab42a4660412f8a1613543d2820b025e23f448588f50f4f086486f412f8a1604bc28584d50f4a082c0f1826704e207340b281b904e209bc67182210f4e24e23d2c8f704ce09c428581cd0f4a250a097c92b1f5604ba3d2c1b903ca1e9226ac9450a1613541338271039a091c12287ad063e257c0dc87a905761eaa3d6c50b09aa09bc133833104e207343e187ac89ab09bc133833104e207342bd856d048a23ec47e88ff03ee0c7c3db81750fb21fac29c84d48f8b09bc1338247048a0bcc17d85f706711f0e0dc89428a1709c41378221005e360c019850b04de099c19887c3043224a4496831f0fd91f0e12382450f861f143e382bb1eb624b242dc3890d5a184a285c02f048a09241028195033a09c4133850b03a520be0778f04826732dc70c412f84323d6a095c12f026604ac42d412f905e04bc41147d9848e09143e8c7d10fb20b143f84f119e2237c23d3c2190f4d05d63d681750fa13e7e10c8f9e9ecf1be47b386f68e8b1d1437b904ca3cb00ac71c50a9997a1bdc8384745997a32e43a24f0584de09cc123824b018a3c148544f079e0e19ca8f1c37d19c938e6124824b1c714786078915690bb1bdc7df485790ba0b1442b51db890a1fa28c7c77d0ef60aec3bf4d7d841635f28abc3ff21513a2e65c8fec8bf70df474585fb0a8139f62648e7c89df03848ed44ad895a13ba7bbc7330dfe3dda6d0d18f22ae00046d0872c9f4313247d050959ab640927becf7d2129166614785989dc31abc77051df8bb610828b3c37d22cd47762fa8540a3b71794210500b80023a0275fc51b20163afa8c9c1f3232541b6014906ca0d741ac67451d983da2a228ebc3bb14a547561c383851569474e54680d314e902f617e80bd01fd34a62b58d28a2ef01648bb4d199a32035c0718b4ea3a3009c36d91c2a3970fe41be848b2395473e06f8ba6a39b033406380eb0561459e3009166a39717d40334c918bf2459a2bbc47f192115be2b78576877f123c82e41df92be037c4b440b78b360efc2bc84d2816702cc05b800b06d6077a7edc3bb175536461bb917d091219cc36c8d90809b0e3c026474582121d147ed51c991ba471e1dd8ba8a38b17d478751c3868612d42a051c187060e6a8dfc359162d46f604283c2a377037c5c051b987762e6a81dc37d0a82431c81d8434a36f07bc56351b5813e2da28bec48922f9182e30580c6a367042c56f51b1891241728d7c53f235b0dcc21b471d8a361c728d5cdfd00c146a61c9804ca077033c81d4e078912381a8d3c40108bd427684e8342a34b1b8c3388dfa8ae315c41df51a381ba2e228d0c30f0ab9077665b81dc8e3b009c38e519f848a09240ca519d86861b7437d9070a3370d6457d5199819602142be51979ab63a9a145c245051546561c48e84a3270a8c7b2800b016546462428d648d471a8c0bb4bdd81c6035c5ee518f8a2635128c6c40b06e924262f091188a33146439f86ff1ea514c62988342920f2424483827ea3173ac41e783528d831b045d45189897e12e45bb404d806a01328c3c5ab0abd439e8738f52a30b091412382f2a3070e247c78f2f00f146060718baea2ff0eec5c7517d87f21cf28bdc4830cd933be25a8ceea2f30d3c1ee51779b0632ea8bac3891e311ed616687b48e3b0e5410f871d00c545ce38180cca2db018c33d86730d5e32f48b647198b861c628b8c3b71ad335a41ce516f8d061b9c654516da2a201da8b5c6750db636428b4c0cf02b9120606f85df0901019e013842f086a0edc0678066a2cf0ffc0798434869300dc1a44ec586ee12247624fbd83723ef46c551658cc6362a61ecc3d06b230c28b1c46f21b93b261eb8ec881730a8c05c5161890642628afc38508d645760f48d64a2b7361c2175159870a11ac6b251578a2633b286ac0ed21a93f7e18482dd0da93b060688fdf1d81455623a83230281218627c88609d8303447604cf799ee388228cc3872291145e28b85189cab3954309428b851609fa8a9c1bf176d3ff60178ffca1d743ac61c515180123b8232fc3910cbd453e24683f91b993d8e1518f62a29b17345b8514b8aae143a8a4c5130a993e1e37b8f909e4b11dc7c383871e49351e0148d46a28f0cec4084ffd840a3ff28a2c5af0b5611728a1c4b91ded450610d851b02ca) (ReplayFast.packedGroup 6 0x418c7bac0011db937062ef8dc09edb04448d44e8f804e3a3c7574d9187f23642331c0230cc63662711c03d071e388a7adc5b5195a163429f4f4787121ab41cf46218956134a2e7c5cf0c4104be1dd812f106d34fe1be83f90bea24bc21a83b71a7d3b6624c85f50865394e1b88f46809700840254ce999d23b644fd4ce9837606e450c48cf9952394c674407b80f6230665b81d88e2700a47b646e988de0fdc085838b21ba1ba43898007226915e646082bb119d12c62bc8573081510861dd8fe1084105be0b785790ae612c48c64f41822204245f74df3891e37ca79fc27504d2073277cc0231df134de69b8cc08e8b0e243a241bd837a42ea795c00120c53c867798f2f238134fe0678d3e9e3715742ac81af09e13c3e2358f2a8e8f03443a386731f993c1634186e720a13b9618683328e7b1cf41b9868a91c7165c68248bb875a0eac06548b791c61d8a314c3190c510b4e27f871e858f0b4c16388b6859718d444742bd857a0b3c16588ba9dbb3abc7978fc49d8f3b1c76dc1b91db306fc5bb4ec7940e06ec4fb495f86fa257a74fc47f21791d0e1ca87429c6f123471b4e9583ca3a7a0b5c4c702d525061c08940930704748a7409181223b1a11fc0571305067e11f819e9cfb0dcc76e4e738b9e0dd272ac0e91ef1393e084847b07760fd42578f6b22161c126fecdfd1e81228637b88a09c6f0fe47b04e2d807a185c711c55d0ab2085c26c8e72998700040028cc29acf359c1ce4e19805212ec84e4df580423f9a496c4c31cf905ae0b584eb1259235e0dc88d69aef08747ad4d6f873a3c8c6bb4d3d8412150a671cd27044133462728ce5132715646938e0293173974894868093130e54772497d9bea1a124bdc01f03ea35ba49cc159127205724bbc3891d0a00047ad49718bbe17945c5496f84ee08824b6c1fd171525ae69b8fc092d30eec4b3c1e911b9207e1ea857909e11fce0fc820118891fc6185831702bd18c63f986310fe218d440f4965870209424b0d0950d051c3e72b80df1db61c3c000867d1e7d1ba674086e92065257e2fa8e9492b7431c21a4959840208648b641e1996e07824a9c20b1f6d253e65e8cd8929b1ae411b49478a2638024a2cf03004600d48d2494388fe3c9c37c8dad1aa6388a4a0c20b127f17dc7ac4481840240ac33d86790e6633ac71b836b090124ee0f582191c6e436c8394939852a02aa49bc0ef202524be1be8f208d7f0424779469983ca4502129c3930792393c7e040e584a6039434c86be90cb2194431863310bd1fc631687f0925b147c259492b806e0e0c668839c92530fe47228d3d1b49249e2278374923b0df42fa8f5892370ec40488086922f00d482545918b2216e248ac005199d243e014909a8d5306ec85c405780ae243c3544913837e401a487c27104ce13cc0e988f7037e1eca47dcf2f0e911aa6354805711f5242e07a8fea91f723dc47d87d91275241e7978fce91f70e1c7a986f7197a38b449148f587da3d8242dcf531e5e39723e2c1e90e391aa602b89530d521f1428e827104de08846c689370fb30e243e9c0351f4d1f1628e827104de099c139889b120d1aa64a380571ad623da02bc9530d520074491838900ae07a403186750df220dc1d09159129a255c8e5894e80af015c48847c38a3a0df47aa46a98d52248a3b0c0270ea707a48ba46a992a6015c71c86a9004e39544a346a99f3e245a02bc05700560e048f28d031ff201ac03680e903c6251c49186a90d023302354c6ab1286251449f821902ca0a8c0ec457b8fba1f4c162880c84a303a46e3424983de45d20efcccf04360656354823480af015c0ef81950432243a0cac195049224a449c820104a21be433a80651eea033c782892684a309246d58928849308640ef42238df21bdc33a8cbd0ea5077e138826f04421f320cac223032a1f3410d87d8832b149c3e182b90446077c31585f705d6152c0ca82491282091c12287bd0fbe1f543e68817040e17042c4892b0bce362c3ab86750ec21be41288fc51032185c49942eb84321f320efc1df04de099c19c8247048a1f0c30082f7019e255c124819500ca19d437c8da31281077e4a081df0cea1be41758d7b13150bae33a86f91b45077e0ca87c30492077a111c05712222504124821705d641cc35a86750f86088c30081df80ca362c06781df040e1f12175c7c3044618042fb85db0492250402b891f131611fc06f902b0cf219d467586f9083a0d9c7934223842e1f0c124894104de099c1238245032a088c315907306721ad417b8675201d088e3e182491282091c122822300ca362c06780d105f6081c0ef915712b1088e17582710f8609bc111851d042e09244a0857b0ada091c122867b0cea1ae435786f9046e08d418e82f5040e134c29f837d10b606ec6bd896890b725ac47a8e3d06d23c9a175c27104de088c28e890b11f6244c42d82ea922709c43e1826f0446147448588fb06fa14fc25a9037040e085c124894104ce091c122833905ee033c48980650cf61ae4839823512de06e4842890d06b225f2489c2170492250402b891f090e41cc6c983a2921725041248057122211fc33648fb84e209bc111851d0492015c48d802710b63c6c4bb42eb8f8617dc28e82491282015c133837d206e14fc10384b511f60e0c47e8913005242c448e86171b4a122c78782eb0cad)))) (q (q (ReplayFast.packedGroup 6 0x3d3e0708a4c9e6714742ac4f098136455277cc32103ce44ca65bc5eb0a7d07c6014851503e235124acc2010432256428a80050002076c65b8fce8d4700a43518e949d7f0eec3854e9983f2429273ac2070a8114c625c85309cb3009c7104e3d8712358a71dc8e711d218e44664d739ae6257a6b0cd611b15381623883a29b9f11ac6e74e0184023c626e7cd611c4136fe1968dee9ae73e847994d6f9c22433a69fc1f91e31346637c8d1583c64742686c26d04d20492684c5330a6e0dd2677c02320f91a9601186a48faf06e401087d68c070c143014cbf84ea09a40e94bff86fe01c25dcc0270c0240dc29f81e319dd2aae28a81eb1a890c36186812492bb0c840fb823692b70adc17b46df8a3a0de47ad44198dbe1b7467586fb20aa106220ecdad0d8a3d3c20e493b880a031a39ac2011da61cb439a8cbd0cfa33640008e208b473974343873f0a36087c1ca85a30a9924563588f5291c30e247c648c9875e114c20548b787960d4a440c40106e921e61bc84c90f12151243bc3af1fed21ae2458d3e8fbb009c3ee4869837e406241cc37919b9203e01a8ef8901b08646df48019bbe0e623f9c4db04363afa168c3ef1c760b4420c47e39ea613045dc47dd8d163e223edc4b51cc506560ca8e948faf00d4418867f19b11efe28a8e008f7711f41d147b983d224546e747a1804e03641fa8f6a8f1317bc2be47638a3a127c6e584a68ca300bc035442b8856416231fc63f1ead16de14b85b68b230a5c32885908b270c5c721423d8b120b3411e42e38b2639d204bc0971f390ace17182b28ebf173c69285448ebb082c07d860112b51d5e07d8fea8e9f0dac2318f7e8e9b0e241c38a428deb144c1ca86f48e6f17942104711997e245a2d1c0231cba1a0434186db1ab6168c1a146cf8e6e36622f4c46920d1168e27b88308b3f0dec80a4599843a0e5480d4587805a44121f1c52707af015c4a442e98d5638f2173c02f22090b661c486ad07390a1e3eb82bb0fc504ce10c813319810966405880d029318b440740599fea346402c825905ce0ba41478d0d02920154219859d07860eb476141498782096402c82871a323c241478d0d0302064c0a482e705b201543fd880907ae0f8c400801b12360ec42e488388ae309d40e7441583d21052223c30f0c4910466628a6c85cb34242088a52848b174467040599fea096417280591a2a167c223828f048a159405483250ae232ea2b2c02d0ac901a60178068887f145449d441194920354523428b83ca30fa143c59304b20a3c143405984b20a3c02c8593050f168c2dc4199871235ba02cc28f015609647848325029205542f482e505ce0b64174805b00b20a1c73b8199018a42e421f828a850f09641728f0920520554223828705ce0ba42c384110fe616622f4c259051e168e19680a88b332aac0fd8a7e8b0f1eec3df83e30f7116060fc91588aff00ac7db44479a323fd412c82e705d210cc68a82e5005a111c2b2c1c30331111e12c82e705d20b6412290b91e1205241928cbb065a435421fd1450b5216bc21f895d132215942234413870a359a208c413082115962b2857f01621e1431b878a8aff1f8c31b87dc8acb1e6431b87a0888f1e243f080b10f3d105e013912a882b079453f43018882425c22d428784b20ba4172854084b30a3c2b2828704b2070c05542879a420a3c74c8287060240ac3f0828f0aca09d4198815520560f8c3ee4301850e0a3c2b28275066205542cc83330c56052420a84170b0e0b242e085e90eba1d5c3a786cb04ba1674154830107c621ac2d1887886030a3c2b28275066205243cf42a986020aa220ac28f0aca09d41988155101a111c143ce590ffa0a3c2b282750662055472c87f70b320a3c2b28275066618ac19881492056396420a828710ee232418080b1059217043b186cf0ebe09742bf85e8850f166420a828f0aca09d4199862b066205248158e590b0221a414384f904ba167447042878c5610542c082870e9a1c443ed85e9859217a2434c86911020c0405882c90b8222dc2f445999ae6159414782750662053c0aa8e590f0a2ffc3c045658b3239642b2833702aa053c3c082911f952ffe1f187888acb0a3c122856504f2361405447a3870214fa2ccc28f17fe033c2b2830d217240ac72c828f04ba34842cc856b08261e8c2e48839087e2e9a3d1c0cf0b32096484a8bd71d463f84017806b00d205f400d80330f45104e067904d08251e8e2208b4f17362e9c5678bab07ee0e2471a479796fe036c5a6444787c6206a220c36f08b510fe22384410f4610fc3cb48039c0a2e0a221cb8b170611c45bf44418882110c4014565851e15941455095851e425268cc28f17fd13b602384ec97ff0554054419982d206625ebcd19213a29323ffc3712359111e40787ff088e1e625e2cbc523a629925e2cbff17ae03745e24bff81ae03445ff50bd8b5216ac32950bba1762ffc5eb80d518ad42ee85d8bc501b6305a85dc0e101a62fa285cc5ab061e0a2a2b2c56504b9427668c8a4701b6294a84ac25d0ad6021a842d18114b9413620b84150fed412e18482b0a0570a3c184825d0ace0ac2208c4130f0a10443c044138f161ff4209880ca01f0d3c1ea4fe783fa07fc5594e83a0b63a0c7404fe1805e3de26fec01f1bf93eae088846907de094a097c029025d3e9e01490629ef7) (q (ReplayFast.packedGroup 6 0x32f437286a1068233147e083b9034a0f6c1ec85b302861c8c394869700fe1b1c073865d049e05cc14450979e4204245ab5095872e0d7a358c3830d61422e014907ca0b34164563468d88e61a3282ac6ab20a941fe01490791f91416682c8f28a0d3129470491daa0b32b5c7168fc8a0ab3a5459f47eb890a1faa7ffc6010416254c00e91c29ec7121c2398c4c9d0300fc13f433d867a3d8c7948fff1d024136794902b88fe3d1a740cac7097e3a02174c1e504320ba43404f639ffe3d8c814cfa716f13d8e7ff8f6316093ffe7ff82d917553ffe7948aff21f62cc2788c749043a3c42771c21b1dc53fb688189c69d034184014907891f723ec7e446c3860a338219ec3830d863fb48268397067a1e941af433d87023ca483086f70dca1be436d8dad08fe14741c1883707760004014833f21d23a0419e80e1170633545e34fed9e523ffc7e446c387061b0c7f690290f4a4132814c7a520513fb68158feca09b440c525502b8706440c5bd8311158d3fb67f68f28a05329fc48a8aac9fdb3f2437c86ff0d561ae47f68e9517593fb67f68c468d873ca41c1902922061b0c4e35029a0523f2437d8d5b19a6273a704c31f1c1140a636189fa99c323646708374a03738b41cf50198d1628d27ffc3830dee32f4567803d1f9d0cf625a833d23be1e8a7fac0e101aa276a7f6d12318593fae23990f917990d36083821706991876182840a8bb318742ec4c1b9d3e306a7c0c20710653de60418ff69eef1be43dcc6750d561ee239dc1e70436146c39d4e2987760cfa0f6c1ed1c513d8e1c19102883f107c19f4f299e522d7a7a7c21901753d1611287cc9e533e7c562450b8052142a791d16f198139fe238895d1b260e7a05dc2a307ee044c74b86810d1e1aac73f80ba9e3f399c37b4ccf8df21bdc3558cbd199e002466c4ef58df21bdc3558cbd19b200248904ecd998232f437b8f0a9bbf11dc6ef8f0a9d7f147444e4ddd8bc611f46ee8fbe9d3732f437b86128d2b1a541fa800b1c5d3a3e10c8cc10d021a3c3558fed1cff002c0ec47bf9eee1efa73ece331f0139ce2eb82b49c9f0eec23b8f6a9c6b1ce486646b19d2a1ac41ce4e2d8df2386e3558e94922b245474a4d9587663fda2d6c5ad230d23f634586d88a5b14b45754825861e190c7ab452d8a2a07cc29647e387f23d123edc1b70fc51eee7918f908c5315ac20545578f760c846ca4195843606e40f28194826b155c31441318a36086c89f8e1a825b17d41be903b03c6019c47e83730fb504ae0958135026204b44124ded8b3637b262fcc5d08c6317a0fac1f514a1357e6af8da285870b14161878a851b1f7c3c382c30fa9096e146818904b5381e14082289c07380c739862489f3204427c88149bb30cb432d4d7982223e526a5c3bb16e534ae1c191c11e3e0d2a0ccc0230331342e76e8f29179d069e0d3855a99fb09b46ec4cf7804e292a65bc03d0b31199e5bf8d651499179e0698b568b132db418f8b5a847b162411e86670bcd2f0e5e18b7e975f03bc6be45718526346c0c38570951708740138e9a92c300f41008e8e925334ac2ae47319dea1cc4868491183c6009c766489186e635e2139c273112124362908cb691ff079c7b142cf84164302122c5ab04890b1e16782c687170e2c8b144e3804e0d0a262c4c509c523e61bb8e068367011c0d9489d871e38b202ac05522ed2246136918a911b0dc473e488581aa393a441c48b12510b7e16f874a90ff0c2c8d0487d8616088243dc597078521de89886fe844f0c6c113428184d633f211ec281047921b60f4802704323a6a42cc38f12b1215e34786ab232514ce07085328f5300d44b08cc08f430f941f3888c8d7b03d47bc44cf8b2a133a0c6c3bb0f4105f60be818d0035188e1368d4a8b97215c15d82cd10b117161ff91e28b0b0f041da4533871600f408880751d6a04fa1efc3791b790e96011907e86231d247978f528497092c0428ff6860709ac12e8ff283170454872400f899600b41b2800f031617dc0178537074a126c177c081020a1e1a16ec03507bd062e01784cb0316295c16e818b005a132c4e942dd803a12d41a18e7f0dc5062e29b818b074a0b720c5c5950a6e14cc007846106ea0c141f68605001e00b400e85db1d7e2ebc0c589ce85bb00b4265836481032a2c04080dd01c2294a165cf7f19f61562123c4031fed003e25a85950a7214dc29984cb005e00b4123800f098e0dd42e58e110b5a422a123c5f50c02091c133826f20f621dc3d4833311fe243447c8321113908b613a84f11a4d062e2f785330a7240dc0c581bf10f6064c01784c7099605c429b8595096a21dc16e82ef110a08b4165887d0632171216ec2b910fe213c188888505ba16dc441888f0b0a1af4365830311220c3c2e2c6231ead0c0e2e283030c660aa4685888b029a21b2311c5ab048a0dd2188c87b063a08b4179887d06220b2c31185551eae100468342cb912216d416548779a0624440f486628b9716bc2e588768e4b134438f819a8363010c0d884f08b330e4c1f78e348ac708042cc821d000233da131c4a90e4a158c13185b2951743145244a6b85b22bca0fac1f51741020604091bb1e9e2a2a040d0c514d500fe01f80809f970f9446e4f9d83063ffa7c6c29306653e261fc843481cb3ac41a940b181620392664c11f19913dfe2ac81af0ab9) (ReplayFast.packedGroup 6 0x9c69f46b1a0923e1a29ace1b0d0114ae0128477207114a60fc802508fa38f21a6c03d197a1b9403b834d1de510761ff8e3e87e703c41ff837f22ce10d429a8d7f1d55039e1b08b86806f00dc0738f9f1ad626a2073d00301cd0c46343821912990b562888d8080ff46f4755403780fe00dc391831080ff255401bc07f06220e0c1a38037015e0b54794847f1e4e1be437f86f70d7232f46608ad504123a8c1c080cf0a56335456883ef08390b5601b852900fe25947668ad480ff017c1a383f305aa01fa32ec6f90db613621f9c3111ffa0e0c16c83f28a531ac432e83111a0614a2358c311006e03a4751865d224e275232ec2d90cb9142e04280cc89c308640b282a311810fce3df8ac886230c447cf8ace86230e0c8818f9f158d0bfe5bd8b7919aa2dd216ac6130df21b6c1c184e0849b041c8c940e787060c441ce86f7197a1bfc35c86f90da61aac6a982ff006e039c12683f3062109367cc802f068e3ca435f8ac9063e3fa406981b503fe331c15184b51eca093416a40e785fe0d1c02f80e709e60e0c188839d0dee32f4794892b0d7e05d2188c50b0622340c5aa450b86220bfc02f8383068e039c2858d6717a1142e17f834700be039c79480370706142c35846cd9ace2f1a358cd6715b5142e1c1803d19b63b7428587c31ace2f4a285cd67179d0d8626d873a86230c4417f83471e5200dc1b08f9915aa2b2434690d915a2086c3e18ad686c3017c1a380e721fe2b1a188c34705fe3ca474d86be8167079c05942ff9ad60c4417f80371c2e0b644d543119ad60e0c17f803701ee385c1bf839d0df2354c37b8515224a42bc2ed8d7113a10bfe17f80371c2e13cc1cb834706c10bfe01b80f71c2e0bfc0b88ea30622275217fc057006e03dc70b838305fe24942858ad515a635cc6ad8ad90df60e8217fc0371c2e22ac17f86b10d9a271a358c04f0d62275a455c9d5009e2de217fc0371c2e1f0c66086831ab61b9c65482fe8e53020c87e46c781ea35f2285cac719a626a217fc9d119a62dd201bc2ff068e00dc7948383169e0e7437b8cbd0d7e2b3a270c4b909c20cfa17fc347006e3ca41c18f2711f61be46d6847f11562b0a01bc2ff12aa00da17fc03705fe0fce16c8ac285ff00dc1fa83830c261be46d686db05fe3c5a0bacf5d158d00de0ba8723006d0c463668ad482eb00dc6818b551ffa2e1c7ed83f2806f142c1888037070605d45b9450ba24e0c421f9c3f501b6377c56a43118d8e142c5a783f306222b0a1f9cb4f07e62d42285c7290a162b3a394c3830e52440c5634729a05200ac1c0890b00da078c3948fa716d924ae5a38d6716a51f6e6b38ba88d8f1b1c4e7431196aa0c441c0890b1b8e033c5a38b5716920ba475f836b1bba2d62285c50b16e51ca61518e8e8cc333040b2866087170a8c1c586808167042415180d301651b36495802311c2330473783430d0632f42c58d5b0dce1bdc3ed883082eb334c33586691ab61b6c37286fb02ea39ba363c3831fd916ce0fd81f7170d157e35c901c8a571b1c56b44e19aa61382294c38300be0d1c03f8f290a523c9c85a89d48a5324ac4db82d91435138628a852b1c65136625c8e2888731aa44d7440f8d5227ea1f9cf910dee1b941c185b2867b1494361860509c23b9a17fc477077614a2131c40306e901fe79482ff00fe0cf41318a311e1628c41cb86f7197a331410b86e508fe10e426c83f3094e20221f9c3970abe185c24f880887e3129c1a5c3371c121fa217fc07f067a294c131ca831e521ca42a583831e4e1be471983f107e6145478b86f70dca1aac6a9847f1286331c89281eb097a103c84f800500023d940ed834b05fe410c2d382630d992a0e394895585b22b3a3d5c023200d1ca679487ab11f61ca46498381007a3b746458cd51d7e2fa464a8109090e3c82292c4030a4a0dd23d5cad30d262b52394c69317550cf619e8f290e521eac47dcf1f20c11eae394831117591ca65678ad708fe3fbc37c86ab1aa60e0c7718e33224a00142078d688cbb449c4d44069959203bc1028068867b01fc32e83831e521ca479386f7197a0cf45184729955a23ec51e47239a062eaa32ec65d1e52340c5de90610dee32f43a48ad48d8f0e045619123126e2b2234bd12315b919767948d03192e23ec59845b3a01620da26ac2071fb90f668918b8282e71ae4891407f9e52039c0b98fc90df21b6c87a8fc90dee152c1ec8a311f921be436d802906820ee483f86f70dca32f41c1803d0d7e33147208439034a16cc391807f02ca00321ecca830a3a40620b9c17301ce3ca483886f7197a0cf63a48a5a82e728c4073c33d02e6039a174c2e9198105ce79484d502e50e2e34786ab01650a260848b5482e705cc79490fb158d05ce7948ac702e600a41bf8397051203c41ff8ad11f8a1be436d8341076e3d2421b84a50bea2b52144c029072e048456884731f8a42c437c86f7096a1b6c37682890a3a3ffc73184a51c120cdc691887485130e2c572424f8a3a39820b9c7c315a9039e0738f2902e60c448358ac682e743ec5bd410d8f5644046e340e79e52416407388fb1779039e82c83111e520cf45bd80e7090a17d401491c10df241fc36d84b50682398c1db87ff01e2425a073c02912aa3ca401e840d212a00ac4a98e09090a3c848e08d2b0212043c08686f90dee1c042d3907f0db6))) (q (q (ReplayFast.packedGroup 6 0x46720adc38903ca3ca47d38a10825f003404c84fb041a056c0978a39214a2c520adcf290a3a0df474387c3066e41a2097c00d09f63ca41c4815b1422038423f812e9423464454948ab94f62bec2428223874607a4111480180562eba3edc1e503ce30aa27dc4fb1a5629ea2f4cec90bd113ee0f791d882b74644544409981320e046e380cf1c2e14740ad835906ea0fb427d8b710d522e7a27dc4fb16e611dc1dd880107122b1a27dc4fb0fb61aa459747db87121f6a27dc0291c9d05be0b7840b075e13b20adc00d171a026470b800d15962dbc7d38b8e824f0df45dc4099813228441ac812716e20d647498b9e824f29f43548aa0813328441ac8043082a056c04c82b9210e049c27d8e3516ee160445544fb948228d451f8a45005212ec83c8e048133056c508841506b2026467191b709f645ec5a044fba36e3a4c8bd8b088133056c20a8a1106b2290451a84bb01321b843328ce3148a0e860dd84fa82b7284420a83590742056c1be851d1771056e84385c514be29945588f930dee32f40ad4a5fa10e0e241ce86f90dee1b6c65e809914be2a040adc2191d2d049e30080f9210e17141278499065a3e5c32b865b09a6135c30c8f9b024e056a1d0ca11082a338c1c4835914f238a45bb81ef1f5e19d437c91590f860e8464e4e29955230cc0fe8b6c94f30e2453c8e2916ee2af41d086ff0d7208644ae4e2987120e7437c86db0132292a645c2191e252a362c785ba882b2844546841506b238a41ac8c8b1c6b3a4c5634d9d9b3a362a20aca8d20ca0e2420a90be9c6313b413f4e2995fe3a4c5974c8b9d322dda619c389004e12ec83e4aa9871242fa546ca1106b2292c54686a914812a361c48fa71ace2aa253cca8d1ace29e2508c79314220034619837d0a3a2ee40068c8b1b7f07bc695c1fd1855322e1be8faf0cee1b7410684e319b930ce51c8a7b00520e241be851d1866180429f84b520f930ce61987c3152930ce53d802906fa11ac7df86f90db62d661a184b520bd1b4e1c486d2942300345088c31001a2a440fc90a518b928460068b59004e28445efc00d16b2009c0068e9904922c525acca3915263e9c53d4a1195f6418c61949118712359a3f8c1f91c7909b613683d28f2700345c647179986018a368c21905af0a8c16b468584961a120d7c493035d106e127891d096a24420d7c51d1b96185c79981af0fe208821c5c3f5077611dc727838b08350b5e0f380db05ae02e4368468586fa1076076841c88db0cb424e44498bee36fa1e4c207211d01f65ce912d169900360068d0300f90e2e38280031d150dae19b8792868f036c53041d98c2a194a03ecc8b16b10036006834680f714946988cdc801b00dc566837d191600dc03d8cd5001a3c8c508400d86fa335401b8b9d006e01f40ec8b710056408c0f180f10019076601b8eeb14dd01f61ff838f06fa00dc12880ed12be29f455283c908da05940f28cc105d20864340868506d61aac38b844903b2041c15090d480f70df464580370a3a01ec03e8f55173a00dc3ab838b16fd2846508804f18750e2e01b838b0d7f079c714438b871619860f28f4e871700dc35f407d806e29f4027899e80f7322c01b8b591c2e00ac4a98b7f00f6347c77986850e2e079c71482e904320dac05d9033168901ee01b8c8b16b200ac4a98b7f0a3a0df47aa8e1718762f7c60681f71a560424069838a801b00a401e86611de61a040b28219001a01ec03e8f3a8cc300f408388ef00fa1982714cf4f179537a610590369a3f044468f4c8b90da322a6e6c0d7169934fe01e8d3e9ad712d41274ce3841a2472670c3b71e952d2608e8dcc8a67140c1ee4347806e2e6c4b48037068e2e6a270c52519c10d1e645834709c214cc5ac46bf809e2772299c693006e338c5b844e199162d6401583470d2600f41c7803716e214cc5a686bf16c21b1c5bf8b4909c11afe1fa80d51dde1afa299c02b0702259466a8baf16c22e742998b7e9a7f45bc7344d2b807a00dc75786bf17bd348e3a58f0085a3118c16844e189c23f3a671c04f1399334e0888ffa868f00dc5cf834719a621b45ac4cd39a0600dc3548b7086230c447e74347806e2e6c2938969068d325e7498afc95bb423456e453388d214ca0b7c40b02de0ecc00d4c95924e128a56ec4b1081615ac26947f58b8e190430247798c823d5a314c1050ef23e743bd443999c6156a1a3cad514620e0428e8c8b06ea0d1c21c890b1ba24014681836317d225943d183050c52181221ccad31462322c3fa8c95158e12ec56e8438992b082439547f5870214741ba8cb31fae0824105905d08c2033c1f683470202335420383d1192a0f0459680ad0fe9325664a8ac68feb0f243fa4c95805202b47b54c8b806e2b32609cb7f1c12304a5f4c2cb211a2b943124bd39db6284c35489f896b300dc52841d384ce09c40e9919e969307945b84ae584ea33ec6934add804638c46f44245848a1172541c7b91c690d361b9834c92d7009c700461381be2eb2111c219044500de30986f90cea428401b49558c5612924a6ca470226295201bcf9f006d093e1be824e92870fdc73e492b80123b8a492c0111f8d098e290826291f716f470e48c1875e0f421e3cda50fc6041c1e3896b1de50bfe17f8b4689c712d427148ab961e421c59a47bf893244ea01bc03714611c8e41b8aac8da7) (ReplayFast.packedGroup 6 0x1f0c1b4447f870a07bc6b2846108e204b455489c086d33a4c50f416f86d200340b78a4e86d304bc29380570a3a0da4225c4e51e66104e69382b486d30da41c2816f1ace295a1b4c16f025e1f0c0278a3e82df05bc09742b58a3a23641be83751f4a3e84127416f80420df428e8bb903de366433b86dd16b104be005812f138e04bc5b9812f149604bc00f9063158d04be0058bdf025e05bc15a8e9306d2160450b4369943213947998617143a120c6ce42b5825e36740fc8fcb1f7905be09784fb02de002c4d4416f82de32c4097416f88ee2f7c097816f15a608ce01287f082df39ec10b802502ca07bc6cc8d6302de19ea0bbccbd114104be0978a5282df0da4723412f825e0084895412f80163e9c4ca40df8016265a04cc7bb11ad002e0b780df0b8a002c01589530f862dfc04c8afd0d7e30ea04cc16f0016037c209812f0b8a0d6411980990f8600ac4a98b7f164a19846404099825e0d640b780df0b8a104c00587c3046600a4015895316fe12ec04c8b2303ee06ec0bb86912259026604c812f06b205bc06f85c50826002c3e182330242478c1fe802b12a6042425d8b7f056a07dc18f81bb054621c443388730ae221ba119c0290056254c5bf8adf17c207dc18f84bb037608640bb86b70465002e209812f01be17140b78099001611fc3e185c50242112a23fcbcb01a229f2225c5c506b2112c0688e9317c1112e2e28359154228ec5308a9f097604240dd879b0f1a478c284879f08de1e64211805b0f2a0f9c3b5400b81be1f0c20980df0b8a05bc0058bcb14fa2bf43a38c3a8017104c09780df0b8a05bc1ac8029089628ec5928adf16463b040058cca889704bc06f85c5082605bc1ac844b09760a9c528444b95422f843a38c80827f04240888b5081bf037c0b78b9a81bf037c015841302de026409f847f08962f2c4428afc88ff033c6be8bc2889700a428e80df07020dd41f68efb082504fe06f8381082605bc4008cd516fe03842258afd18760444234813f0d3a36b482d444b882605bc06f880116fe03841c0851d06ea0fb477f40df82de04bc1ac80df18722a747498c7881bf104c0b7812f06b2037c7658aa081bf104c0b780df0896376c53e40df82de037a225c4bb054e05bc52840df81be294220ac67919d61a7c33986ed01be04441c985e91cad104e0b7809916c105be097835901321054015816f089617144a987c3082611fc5718b0f0d1a2cd223fc47f16022b6c3468af888ff00a425d8e51037642c4370855f1705104e5748af308262bc2225c16f025e147420a838106ea0fb41ac8099089611fc5bb8b2f005214ac57180d51c9d14ae1ac8b77005214741c0837507da200458780e11c9d11fe04c841502de112c28e838106ea0fb423f84851c320e8c57f8adb0df20354776447f870233542958b01165a11fc70c452b870a359c563444b95d22bbc014912a82df04bc20a802b06b202641c4816f0b8a254c3e181210896151c5bb8f410a56183234dc69d0d361a3c65e8f828c1b1f0c2e2835917de00ac4a98b83090a1bf4876452b80521f0c23990b1096a093c70483370a55151e225809902de171420a87c3024200ac4a983891ace0e7437b8cbd1a16000483e84b5049e382419b8f630a5604240888bce8a57129443a444b813204bc0b785c50f860d642258c1d08d60d642e287c3183a347c295885c88970e246b3839d17f21bdc68f852a82df04bc1ac816f16ee00a48318ba882df151c1c4812f082a00ac1ac80430a96112c0b7843b1ace2dcc1c48d670702149c3a282fe82df0e241c08d67073a1c04350860d041605ba306c60d18863fac616460d871211fc3a286cd19a62f3a225c5470712147420a838106ea33546b3839d0dee32f4376860d188611cc225460d871210541c0839d0dee359c05785270a960bfc2a3847f0dda32f420a83810a3a112c1ba4547871204bc1ac80990a8e2ddc8818c168a8f0e2404c8d6716b514ae65e82191f2905be28e837515ba151c182816e88970e241f681111f2a106e22582170c1a3c0220ac12f06b2026420a85c50a561e4c4558ad308363a4c56d441b81a23f34153841b0cea12ec37c8da3161122ae0138ae91d222bca3c9ca310a5710543e1852b025e10542e280990a3a1e4c455812706b217147a08389178a3d9c7c748ab86fa14745dc8389186622ac08480d11ece106c7b18fbe91570e245e38bcf01ba04447b38fc48f2714ac09784150b8a0d6404c8b450f26457c60e479386fa14745dc8c3317f22fcc06b86c39faa0b82295c4150f8604bc20a85c506b20264090852b0d862ddc5588f41005211cc3cc84a51ad642c2361c099025e0d6420a85c5024214ac4888a8102221e72295c38914d2359c53a4007800e3ab227dc3890a5504be3c9800d025e2b2a1f8cf75216104be04c8f29025e0e0400683f1043241c437b8cbd1f2a04240888bc919aa30d21f8c0991e5204bc01583810a4e015c1ae800d0a3a0fc41058fb719ba3d6426484c30d8600a445543f1813204bc1ae83f10f863ca400690a909f50fc679483810a4e015c006851d005222ac29288d906ea100469887a3067a17c424283f09157418c8388f2f02b6319a27dcb9102b708646bc412f81323ca400688ab001a026409781e502b628e48ac8b17214a1f0c58a415b801a3ca428e815b06fa180429f84b50052)) (q (ReplayFast.packedGroup 6 0xcbc0b08d350c823c020d3cf7f0aad056628e800b1a7615040f18365005a010c02e81c7038638e40c28179030608f421c81d5035e057c0ac8327034e00fc08141af8a3a002c0e381c3087207540d784610a92055c08180bf050e172a2a4c649125107560d481d4847b002c0c18179005a38e40e181c70a3a020408285930cc215242b3852b047a346c323830b0ab908f6315800b02e2149c11e46618cb6194c30c8d1a8b27147446c8763093e164c30b82b48aaf15740d482208a7b147429e85570309142e0b5851d0b0e1c0c2be852b0a15193e3608a568c1b147446c85f10bd61c0c29591988aaf03041ba40cb9c4a03343a5852b0aba0ab411040c780860b34016851d2002031c49290fd0352155c06440c7818e032c7128d351a4517a63a5900d055d172e5bf8b830b830e14333458f888623a22c0c44310bd15e62e5885110aa0afc42945778fc2206c15f87ee8ae305647728160858b11e4162440383ce2e2a161c40322250b065c582c105850b362d790b6858b0b142bc88ca858b15c416682c5118915c645c82bf1179157e0d488d922e6155e156852a82fb05f42a044f989f21eca2a3cf7f044215721a3c34716fd0a1e3e88287057e0b343e74347868e2e0a259c65b0c2a3992197c15902ae193c3fa832e863b0c745bf42c38ef60b0c3be445f864e42ac1878f00865f42ac2ae423d8ef61df43c5877f0b96170411e431b8352187c15a41a986360c5c2ae41a791b23e341978d850352069a160c45f05822aba22fc0e301ae2fb21a3c65b171611c471d431d97ba0d1c54e42c78e06031a160c0db14cd0af6427886110c50ad62ac834f08bd0a9e410884507ce212a0d6c1ad112e0b1c45f82c1118d018637c86f70cea32f47d68001006a01844cd4271854e2aba0d6c31d057a225a03dc0cf070a041c1cd86f90dee19d465e8d4d122e28da012c5771835002e03d800d171a1474012800b09ca3ccc69382710569002e03d800b139a01ec00580250f8606b45e98afd187611fe011824984320cf20d6c04f1599009601281ad0491103e1dd841e835b06b428e84e51a4e0e046728405081e09c6138889a867b00d41c98831040719fc03b407b804a003428e807b0f860cf46f48203186a2bec615847f17921f6c7a7420380160cf400689cb0a3a01ec0128de9067a00343ed851d1bd21f0c10181b9009e12cc6b586a488ff01ec23f802489672c2c04c8b1e88ff0e0428e907a867b009403d87c30a4e015c1c0851d19ca0fec124833d11b224b4127436983ce3d3a089c6a913a502660fb836880f7003404c8b6f004a11fc4a0820b0a4e015c1c08ce5022601ec19e41138132002c08989c688ff02640068b6f004a0e042598cd5035a0094259852700ae0264005854713f627dc4d7838119aa276423f86d11405151e04c8b7301322ddc01284b31db6149c02b847f0a8e079c2a3855709f62c222a3caf909f7008c48944b38966002c04c89c68967009429380570226103e27d81ac874b008c895411381322ddc0118913158d026629380570132044c012820b049201ee1c0851d06ea100446c807a8227002c00683a50226272a1d2c00d02262e3c08980250132082c1c0800d19ba12d41d28202822700940898098867b1474272899282270e0467289410416147466e8f59132617f427284eb09a502660898099001a002c4e540998226003420780250a4e015c04c83810a3a0dd420085250226003425988d90fb634c43d1833d0be2151c0278b1f0372155a2a3c04f161512ce0068113004212cc0278b19097606e40fb86a489672c2c4898c528133044c006840f001a2b2c04c8202881f013c58a4203809e2c5a089c00b004a0e040898cd5035a080c259838119aa33941f6852700ae103c23f86a91376278c51480db1bb9044e00580250abe06b40e88203022607dc2a381bb0f65044e4d88b8313b63b1c1c4811303ca322a0d6c38119ca14740d6455f804a149c02b824909f70e0467284070812147427288d9132634c427d87a28a8f26ec50f8f4f13c514ae3a5900d056113ee2f8816d0e05103e2078a18896726c44888a0688ff147446c838119ca100429290b30c2e15647bf84eb044215f418585f10caa163c3d14203840600941c08ce50a3a06b4124c00b06c906b673d84e5049206b421c424989ca3ccc1a985d11191080e012852700ae147446c838119ca101c2048249096a34c423f85950a8a078c101447f804a0e04672851d11b2149c02b82490e0612ac1c08ce5080a1474203844b8872104e13d83d309d90926012852700ae147446c838119ca10143d18f4d03c605b438185f119a2008410184bb037209248038b2e84932b4c04c8bb084073b6c352416d89d612cc0b6843883df34546cc40df86363d5a012c0df004a2dc20b7d08316fd037e012800d171a009400580df133e013c51d412f9e06387c6fa40df8a3a037c093802503de04ba06fc0df0a3a13946938f3302de083448e8fa4837b1c0c672416f804a2dfc101812fa14a2e6a06fc0250016037c55081e5037a267a06fc00b01be32c40128b9e81bf00947498a12804b00340128b6f0a4e015c09780df09ca3ccc28e841281bf009400589c70016074476d87b2804b002c006816f01be2674012824913650da619084711b2d037e0b780df025e149c02b851d089604bc0b7800b08fe) (ReplayFast.packedGroup 6 0x2c01682cd0aca432465d805c812f0d9404b80bd001613340b5851d028e138205ec0bf00160d9404b803f040e24fc28e80bd0246071c0a2c87f0671048e005803f040e025c49f80bf099a02f42db851d02d209dc134830f061615841e0834f02890096091802482f7347c8d98aec82d3002c01f820706ca00b48cf8097127e133405e85b7017e128c02182cd0c460ce414a8ce502d23fdc1d783ab07b905a62ba883b1f69051e0168e38828b128c05483dc817f0d9404b803f017e002c0168043059a081c0a2817b0a3a15142f7823c828b081c28e919f048e0dd205fc03f012e02f40058325040e14740a28544817b002c01f8207012e24fc24e800b007e081c04b83650a3a15142f780bd02f608f205ec03f012e002c103893f04b9025e0058365008600b401f851d06de14dc6c18097017a02fc3b184a70c2e3dfc69a82b4817f133402182cd005a081c0b5851d017e21fc051814d00ba0ad465790fd0c363de205fc043059a02fc0c48caf05ea0bf40a382b506361ca468340bf80860b34016805d0636052c65d82b508a213b2052c1c704aa0ca4052829e817b0d9404b85370016133401f851d017e05a42dd80bd10fe321419c41af879e020c2c240bd801614dc1c0836f099a081c0b581af031202f20d7c043005a01740548193879e3f4a0b4c00b007e0d9404b80bf005a010c29b8381099a081c0b581c704aa37ac05ec2fd05ea0f0405e80ff08823f9468340bf805a010c6c1836f059a11245a481af195a186c7fb83cb09da116465d8193023643f413f8329053d025e01f80bf012e11b424f40978016133414783650b76147405f887f005a010c6c1853706de0b3415d83390ca6025c30a81688577002c266828f007e0d942dd851d017e21fc01680431b060b34103832d08f207560ea80a3814601647f98cba851f02fc01f829706560ca414a8479094607561e080cb91ce236c1f3883c817f002c1b2802d0086360c29b836f099a0b3406585bb017e127432a80970c2a18640b4c3c1003205a47fb8ebb04fd02fe005803f06ca010c29b8381040e07541478189195e0bd417e80bf01fd0a3e00584cd019600fc2dd85370cb6097623c823083ab002c26680cb007e0d942dd85370cb611e4021851d046232bc40e835300b607540af4231840e08c2065c3650086002c0659137093d032e00583650a6e00b4266825d0196196a118c8cd114e08c4445425d801600fc103853704aa0bd4134851d1a26151a125c51d11b215042fe8788848f100412341d985260f220decd17078a004a0c9c2550302064c72141af8a3a3dfc2ab8440833b008c013899682b30b943c24145a112151a091c14502462e720a2c4871d3e11c460a412388ce2e6a063c4791011025e30a86191fee3ac400d8083076238c2049c7b30f7a08ac3e64055869e0ed201fc00b1a0600fa012c025174900fe063800b099a0d9401680cb00861474049812310fe06f489b8333007e055401684cd0196010c166805503b23fca01fc00b008600b4166805d02f60f8c87e803f02062f5c1e080970f05024e063836501260bba065c4d70086142402e40938086002c01684cd02d6147489b825d012605640818145033a0dbc29d805b01950566049805b0126002c2668043226e0974166816b0a3a092c7f983e302b232ec2af81ae849700b4266816b0a7606740d740938016010c89b802d059a13340b5851d00ba070c0bd83e30126040c0ce803f0e0632bc29b827f049602fc2ec4093805a055c0d4809321f907660bf853b0a72076411ec043059a00b471c801b1b2a3392065c159019506f601683311b86397a0d3c2c5068d067602182cd1c7206f20c5c7ed0fbe0afc40b4159802243ba0a8c32f05361fb43de82310f6505265c584430b1e052447340c9819a062c08b90fc818f0d94021800b005a031c28e80c905c60674849825d0a82159c0c181590a56017427c810502a2053c5dd8e3b065e15dc31b8816833b00b40e3828f00b905661718183034d03261b2800b005a031c28e80c90a823d340ce8019047a04140818159019508f62a08f4d1d5606ba064c00b06ca00b402180c70a3a0b7c0e3817905760324081853d007e16f4197823d050d0aee19b845f1f1903260d7800b02f2071c0da802d00860b340b5851d007e38e487e823d035203242e4836f0e0614fc2c6855d0a9242040408c950c521dfc3be82bb0b0115765c59085231d0b7e0f1800b06ca00b402182cd018e01740cd816919f20bbc02a84f9014a193c5dd845f0f0e152416f861f08f23ecc2e545498fda205431a88188a17100c3db87b50f810cbe5c58327902e205431c87ec855b42145c5423d8a56174c1568f7f0add069e27c864f0f0d056628e81a902323d5c0d340c782b20d9402d8365001600b40ac851d11b2161c17780a3018e361402c910e818f0564005836505de147446c80c7020605440a2823d0be217ac28540c780160d940ac82ef0b0e05ac063860d035d031e02185870a3a236469d8def018e0b8c0be8655103a18642768cba818f161c06381ae847b34ec32d865705c6186430a8925239906be5eb878682b3147400581590be217ac1b2802d008601740e381c307820bbc21c834f047a0cbc0d78d350c863c0211ec1c72126010c016851d11b205ac081853d1c723d340ce857d00320ed20d7c5f10a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc1ac808901c60edc06688dd158102261b980470392060c14385d5056203b408b860b0112055a08ec00b0032132c063837d0a7e173c1b9811d01c6205c40c862d0c5e20542c88808823b0894193850d008d033610d87cc811b052454d8b1f0e3a31d2041c08d18c5011e3d987ed045e1f3200cc019008e03dc7514047808e0d7202cc37d06e6020a023c169008e002c00c80cd06ca0a041be8043005a44dc1998277023a01740a7815500b210cc39288d106a504760c381790a7e006c2569138819b0a04005822906fa15048638545098e1c7c29080e3019a0d4c0218cff0125038e2178153086d011e08e804702d204745c5801900160d9407181e300b7016c0af8ac102a229120afd15915522cea0a8cef51ea5038e021837d0a82151426680e3035a3b0c40e835306060b4a0a4c037154a21b4595411d864e0d74005816f06c9038e29082b10baa032613c86848147379c89b408d954621b4594408b893a056200cc01906b9016e6448b2b0e3a2a9200ccd0302d2002c02d912f107e0d940218019226e11e424e8333029209dc184808b030615ea045c02d00ba01642bd401986ca010c005816900b620fc2a090c7059a44dc24e80190a02047419983530612207406481028033150426684c7005a002c89781690116017400c8181029e0cd405182c706120b04432831d100611c412c405b82d2016c2d485ab0c6224f4490898d130e26445c5838901c61194046405b82d2002c0a88365005a05bc0be81790306071c0e1849d034e05c4189805b02bd05f6005822508f212743e587e9045e1eba0b8ce81055d05be65683c51a2e00b4021819b09a216d42de83530ad609b20b5c21d0f9905462a084cd02d205440b58d4f04b60c9c285416b80160894049416982d20d72023c047006e2e920b4c169059a010c1b24169840e150426690c7001605a41be903701f21ffc7468521086a0eb4112816b06520c940a691cd1d620adc76182fa82d70bf40c4809282d3081c2a084cd02d216dc1928479093a07541b24169840e1504263800b08f212741b28043046232ac89c8cae82b3202440a86331031051e2ea85e8828b07ac6d0412383ca1fca066c5af1bd9029636f80a4812f0e0c6d84025898621e2006c27d0289002e00680250016029409180970996072c79a8527019a39b204bc0a5001600340128693012d051613c82210b59048e012835e80270a4466681c90025047619b829300b615c208dc5690ae6181204bca4f012e45fc46e40c7893a031a00bc02d1a2e34b400b829d00b903961c08d3c819b015c4b940cb802e44da05fc1030af102f628e838109c102a67948c00814b00941ae409783d2293a046c0272121011e54d81e9008d01ee19087d080c30ecc2be404798ca2a6c8ac8c70804b002c2938025008e0f5c2728f330b8e147469388d9099605ac03082730c2e065c28782910b1a005c45b857c80c314742728d271e6623642658e7b02d63d5c3bc863f0c86452c25981c9032e0f340724047804a147400584cb0d26149c7c0853f06fa011c02b891902de25fa023c0250a3a002c265853f06fa0dbc2728f331f021d2c69388d90d26011c1398617032e143c1488925002e0d4c22a80cd17ae040c3c34047804a147400584cb0a7e0df441981e31cf613947998f810e96085c3498359012e10e413581c5008e13b4287881d1aba1914712817d003a0a1c0468b7f17060e142358d6305de2e0c1c2839b02be0584067807b00c2265204bc4e51a4e18942ba844a804b002c1b2802d1c720092045d137005a3a22012c00b06ca010c166802506fa14740b58e6b06ea020e1fe83fb1fee14fa02acb7f1706110c2e04045888e00fe43f8546804b002c28e803f06ca025c26a8045004a01540ec814480ab002c26a84a7005a081c8648043059a05ac02a861f017e020c2be83cb203d020e10382570bfa0bd4189830080ab002c26a84a700aa071c01682072192159402182cd02d609fc2a085fd0bde15f420081ae80ab002c01682072192010c0b583c90026095c02e80a91aa20f3c1228192804b002c01f809709aa011401284a306ca015404182770116202c02d83e107a60ea4065408b810609a413b804506ca010c005802d2211020e02a800b007e025c26a8045004a128c1b2802d040e43242b28043059a05ac293854b011643f405285410bfa17bc2be80831e9a1612052c171069e0884403880b100a1f2c0d284f50b061302045c00b007e025c26a8045004a128c1b2802d040e43242b28043059a05ac1e480131cee09fc12b87a500ba022c2a082f1058e056202ac00b007e081c04b84d5037901160058365005a00fc10380972192159426a8043059a05ac02a83c1037a029405e811d197609fc08d80450106092a08ec61f023a02fc2be83cb234d02fe28e85ef05560b0a02ac05500160d9404b803f040e0c9426a883f00860b340058565005a432465d83c108f212740654055801600fc04b84d5093a015205ec2570bfa168202ac00b007e025c26a820706ca02f402a85650a3a0f0402d815f1a6a0f741a784550ac102f60058055007e025c26a83c480ab002c04b803f040e14742a1836f00160d9404b803f005a0f04103801304ae39dc02182cd219205ac28e80bd017e17bc2be80551a4d02fe00580971cea00fa05ec365001600fc10380970086) (q (ReplayFast.packedGroup 6 0x2e740aa816905b22cb20b4c3a502bf0b644dc4159800235da0aac35901c700dc071413197662e74098814985b22bc2098c13106b2029c3ba809f13a104c65ce803718de038e16c8b1681a3127c0f588a6812f00dc58b809712b22a5201cc2010a2608741ca87350ac633643a1874913120a142a681a31f5200e4183826481971a2437a4089840214548928219220e32d203dc07b173a032c315805b01120344243814881a3032c02d862b0946121c404408980f6016c00580891906303454f8323018f086c0f487b91b5d022606880e30112016c31583231bfe016c06340d180f6038c00580d102622e0c6d181730dfd04c603d80e3011218046d186f90cea1b6c0aa8a5481a3121c55a8bf1004e034484883891671038e02d807b001629cc8378c20819701ec02d8b64811301ec52a807b0112009c8e78d5e8113016c03d800b14e630846068c15004e0e1c41b407b80b618ac098815901960224071833700f50546078837d00dd01ee3158e0916fe0df400581511746183c03d415186fa18ac005875f1746183c46940e38c560542044c0cb06fa0564098805b0c56002c00c860f0112031c5bf83371c12038c03dc62b11a6189c18a85cf00f5038e1be862b00161d7c46940c792aa459a044c13100b60564065801902be02243158e090c1e002c07140898722183c1be82070112031c53e415f8032183c1be862b00161d7c0af83371c12234a0afc37d01122942065c13102b2016c31584a30016006430784750646032a0acc05b02622d820a4c4a502920d2a0aac37d004e3ebc17081e3019e1504863903c8263016c0984151894a0522098c62b094a04c20a6c00b14b505261be875c826311c4404411d83fa42fa03dcd2504d201ec774853e81c7086c07190410239045e25a866281130e44307862b0016086c0f48117002e02241fb8207179504764698281043608a445a4117872204c2045cecf1c4d02263af88a880b7016c044808b0c5626040098c3b1706002c64181651df1022e02d80890116242c54f408b80b602240058c830f8a2c8a044c05b01160224307821b0c56002c4858b7f0642038c8208e0711a5038e45a912f115d022e02d80890c1e0e4404580c78436005e28d80171d2902c60fe80b0811718ac045893100262bf2045c08b0f8a29f2045c0130f8a2462044c01900b718ac005852700ae004c02d80890116385c4858b83018e0c840718b01137207dc0dc823b1b263d4a071c21d10b627f44ae8e1b0d69031e6258b39144600a4827408b811218ac29380570026002c04580e3165a031c58040e3801618ac2938057002602240458099843a3d12045cc4b191e3e9c59c408980b618ac2938057002611c41c2808b0132385c485808901c60c8443b839e81c72be40ca89b08133022c02d862b0a4e015c009809912160e14238839f0df21bfc35586b901c60c8426e40e39d2a2be204cc60f070a11c410e890b073e1bfc37b86f3197a397466c8e970002026473f909b140a25945ea4099870202648168bcd04a227ea04cc9f712ca2f1a045c38500b618ac29380570026002c0458e1701c62c1c4df8029037241f425a82cf01322c42071c00b1c2e0e142388117073e1be437d86db1ab63ffc46b80e31411045e1c28471140200d448383a28117016c315852700ae004c005808b1666002c1c29103160d022e1c28b7b1216038c0148385106e316202dc62b0a4e015c009800b00b6022c08b8a3f150207946678d38822f18ac29380570026016c005808b0f8a2c046c5867b0d5e3a52058ccf51f5d022e6258ab51672120c119405b80b618ac29380570026002c23883850116406c05840cb91d644bc46640b1801618ac29380570026016c0458a4b070a11c47bb839e81170e1423880b101160e1423882330052032c54780e3843239fa065c37d0c0203e484f907d076e12d48d740b1950a088c583408d83d238f202dc62b0a4e015c009800b00b602341c380b1019628fc596847d1ac1032e3e28aa7018f38b47a840b195021f14580408d98962ad464785291671016e046862b0a4e015c009805b070a11c480d408d8c56149c02b801300b6023457f80a38a361ac2046c62b0a4e015c009805b01130e14238821d073e1bfc39f8f7080b70e14238800b00b60224045cd6114850226014800b0112418c5564089805211c43f8405b950a105c62340558e22366200cc00b1745005e804854e8027340c0098019018e18042018b8b0016016a009c08b0032022400980170016349402a8d211fbe10340948159085a05343c388150faa1f7c408828d0f3a160c14180b081170064044800b044a14e4046808a8113006400980170016022202ac00b003234940098549002f015400b81cb199a0a4406540179a22005a02ac02d099614e414d8d2d1a2e028a009c019018e180400582250026100c06480cd1582456465140138032031c300800b1a4a004c0f180e31a423f7c3268159085a0a3402a40e386ca006400582251a4a152402381c91999004e1b284cb0032031c300800b1a4a038c6908fdf00260564216828d170620643078b8881c7004c2a440c9954a32243e28b2a811b18042f688ed01921b52045c7cd0f7a075c3ef40899a4a022a00cc019106608240f1800b023a023400c811d1f022e2c26580c706fa14fc29083731066002c112820903c6) (ReplayFast.packedGroup 6 0x2f42047c49913fe16cc047415b812e02a403580cb024a047427980370f7e28b46398abf10b600d46538e7109ca238401183431cde162c42d87ab2236204a08ec385023a056c51684fb1949056e07b837f0932056c7cc802f170e2ffc0f1838502c20e7437c86f70d5632f427d8219198602ec6b48ce113c905863e98a2682b70e140d9847f144e359c4ff411d837a05845c3811d01c613ec4d2411d823a2ae2092c0cb15aa025c054806b019604942358385073e1bdc65e815b16d104961c28e1708d60e6437c867521422962071d0bf004e07f40718d68819701ac0548097024a069c065817502de01f4090879d035e029c3ba809f158906be4d6810b135505be017838502de270401185151cfa0e746b483f70df20edc5738d531b0105be1c28499035e008c0b741af870a3e6403f89431355023e107808e834f032c03581250152025c0d38037035e0d6456541af9f8a1be46a98ed115a5069e70b8ac4831312e47cc839d0df2354c2964175819605d4035416d88e63d1a0a4c0371eba06ba03acd1f00e904960358097038e28c4065c2d900d5023e23588a680d72e840358acc80fb3b7c017812480d7032c03580a9012e023c0ea8f99005e2dfc76f81ff16c2076482b86810d1e01f2047c08f02da04961bf8edf01e200440378f3911de3434092827b039a083c16d9047008d023e0b68149031204440eb81fb1a1a049413d808f039a084404980f3208e3ce2092c125061a3cfc0d341fb84221e3a0ebcb7f042a0c7c3db8df90f1d06261c9895914dd01ae06580a900d6025a0bdc39307ee034c0eb406b83120dfc015817b00d5075e34d90ec8397144c39841a7862e011a0bdc0f102db05ec0d340cb974a2b340548499039605b404b81d506fe03dc0eb802f1f3201c45bf81e300fe076401a81fb044a032c7a78be483f700d401180f7072612643ac800d043201dc19e8681036a1b6c1a08343076e12d47b084330be60b9c70841d99e9e277203fc0f706fe12641ff8f4920ea17cc03f41d7a29a1e9c4fc40cb8a26032c10e8d41087a22ca0eac09702aa29420e5c36502db02a404b816d02bf385c52840a98152057c5d54197806e31a46b383591925057e0548ad5032e025c0af80a91ef62da20e4c0371f4e30da0d6c6f7197a418c0008fce832f025c0af80a9032e06b456a8ffd170e11941c283ef073a3cb437c8dad0776377c3a782d10ff60b243f6883b20961f7a0d6c09702be02a44878b78832f025c0af80a9070a385452c415f974202a60af80a9012e0e140cb81d7136e008c0d1c0ad1ad1065e01b819706b2075c58a4197870a075c597846b21e1060616c8b1482bf072c054cb9b0152025c0af81811369057e04b839307de14540f582191c5e00242cc40cb81963972068c225116102a65cd80a902be025c0cb81ad03922dfc0d18aed08d2081406841a383460d641c983ef03b2303a0e4cacd07de0e4c0c383592286303a0d6c359032e0cec8c4849f08c623920cbc19706b23ff45bf85e503922c941c98ffd16fe17941f783bb08c607520cbc35902d102a65cd815f012e0fbc0cb8dd3162606b405481d9822238cc10c868100f106b61f781ad1ffa2dfc2f28c5f0776075628a8f36839312e440888170c12133a0d6c3ef02f230c20cbc097196e2b320bcc4bf1ded057e0af809702f2071c01b8a9308ca06b20afc179012e065c1008179012e3ebc33986e50de2057a0bcc1c902f2025c0ea8a3d03af11ac7a341d582f2072e88b8096839305e404b81c7870a009c6e7417982f20d6404b816d154228ec54e81a389720e4c8864193a3121ec20bcc09702f2064c4cf4179804e388433b86dd03463c0c0bc41c5806e2e520e1c1e90e2d06f66528abf145a13a45a141b39db6396c51341af9e8e2bea0d6c0370a2a3d1c7be8b14834f04843ce4199806e293a0b0c49901f20cb40cc8f5f206a05820d2c1e9202d06065cd81811599064e51d80350325068e590839302e1066624c85f91bb1065e51d8a91007a064e54e8599147505c60b88a9c831305b4528418782221c1a0c1c09f1ad9060601a859882f305544da417192b22c820b6c1551599057e62e8ca9164105561c98958829307ec1008a7c812f025c5ce814902aa326c0c08a2082ab052404b8b9d02f2090c0af4149973a052404b81551c2e05b46468b3720c63c2c1c48001120d05b60bc81691ffa2e0c70b82d9165a11dc1dd84d90bca10620aacb9d02aa05c45594155973a025c0b68ea902a905260a48bb28303008c4898b3682fb04248764149973a05245ce90f7173a025c0bcc2d9166905c60138753166d05b65588027040245d459a4169a312451a0aac2d9147d04c61c48958812f05540988b9d006e025c650823f131e31bc24c8b3702d203dc70b837f1442008c470885b1cde0d0c64f83b7096a3d842198e5307f617cc0b68d6e82d30e2455980271e3235a47f380e3876e3d7c5c34097973a0554098809701c605a416c8e17167626e459c849900460e1c0b7cd691cfa0edc47a416985b23d741bf8e1701ee2cec49a893313722c0424c8f990eb22e0c0ff8169076e343c7b041698a2a008c7378d690dc21ccc357852f0bb610d483a837315c236a46c64097973a0554098809702d22adc51f89a309320e240cc802310120f946b441698402009c8ba8ad0812f0d6404b41559766))) (q (ReplayFast.packedGroup 6 0x2a8c74c8c7c81b328ec57e8e991641035e004800b005625943638b7f03ce089406b8b2916422b7c08e812c81af05ac5d140bb98ba30e405d8c7c812f33e414883c5195a3f0a044c03714f5004e1c48385147d00260098009000e022404b8ffd170e0c8470b862b1ffa181c5c388170fda035c2f18359192620fc70e40d78c56181c5c380371baa205a04bc0130012001c0448e17012e2c145988029077620dc1a083830dc22c6c3328359167a2c0c1d040978c560e2404b835901ae418c1dd80290ff62ddc8298e1c81af065c6224097806e072463440138112001c06b80091c2e18ac7fe8607102e025c00985e100860d6462b913711f5035e004800702d20d642418148812f00dc31586070026205c2f08c50811302240048a59000e2b54046c02709060232044c08914620b6400440898012001c100917a8013002470b83c123721fea004cba1159a294404b8007011217742ef8201057218ac0248faf0cf619cc39986b90d5e32f45cd80f90432145442c90df198e3b440d2875103b608dc14284b5187a06d40d081c10012058c31c802d03361a9c03982910d960aa4431409794a2001c5bf85e10111016610e8b96800f001c56c8059000e056416c8bbe802725c440b4007800e385c02c80130926036468183c102b6035c1ac8097165e1aa457f415d806e2b2a0adc0d902b3002c071c22505d5036606c80071c2e004c24980590782025c56740d980b2001c70b83c10ff60b647ed40d780b2001c70b83c1006e02468bf87fa800f0164003809114ba002c8378bc08123004c02c8007001602443a68a5b01ae35a40ac8a3081af0edc49791d68123004c00380590016009c43580d701220e1c0d140d7804e124c1c480d7043a3d4c810907d23061be40f184b5020e19d47a6854105c2116c321916881af0e24013917520fa078c0fe84b50a8217dc5c44091804e21ac8958b32807325e401c400780b2001c0488a5915aa2efc1c480e31755024602c8091016b0b64518409180b23aa4048813106b22b4a048c0371b6625aa003c059002602445df840d1fb60f042498006812302443788a5c812f02b400340918026124c20683c100b211dc1dd88da800f11dc46d400381b202d40018006807300e4635405980b2024401586c712ca002c70b8b9b16fe079c5a68acd17460e540964091974a004c24980591c2e02447fe832d012e035c8758c7a81af385c1e080d717420d645c68b4d159a2dc41c783f502f1035e1dd833b0ff246245d040918026016470b8b9b0122056c1ac879716fe2e845a68b9f0bca0fd406b415b892603a412881190b921d2c220409196fe2e34249809117422d34566838f21e5024607484050232024449d405994a201640928acc823b0e541c68b128107002c041405980b2294206bc3bb0972107a02ccba500b204745664097823203ac0ae40918122116202ccba102c2004c100805906b2025c1968def0bb617e40ad8c78812f0584009805916fe0d6410080131b92025c06b8de317c1025e1008faf0ce632e433d86af06b2004c6e48ea518f205bc5f04059812e0cb46f785f900b1025e0b88acd16fe080404b806482e32dfc6e48dcc812f19cc65c867b0d5e08046e4809718ba2f640b7c24d1b4905860098dc90de23f8c5f1415b804e14c2065c2191b4d025e30b8493071e025c03281070ce60d346c4405998f63174590838f02e1004e035800b00260e044b28d031b8e00ac70b80f500da078c02c808b2186032c5d6408b819e429c045815b025a440c5b6415ba2062d1a096c51b04361a52045c08b1711032e5d38b73169e028e1fb869881170e2c5ab405980d6004c1c08dc7019e385c6818965173642b45ce84630e262dc2009c013011601641ac819880b3004c045806b0016475429380570196028c1be84990bea42f40968ab5156228fc6bb891100022a046b480591aad04b62fa837d093241d4235839b0dee32f452d8a311d3a291a051c013011601ac00591d501462ad455380c9147d028e03580130116002c05140cb81962af2051ca5b0146294a064c159106d022e52880138192022c035852700ae002c013815b1fb204b40098ca3189a07e4810412d893204b20adc06b070a11ac8ac839b03c61be48e886010bea25b2064c08b00d6002c064802720de323c8318b388193457c045c06b001603240ad808b159a12642fa90bd0f8a12641be85f520ea002c641898517ca35cc06786c282b7002c045849906fa17d485e815b0f8a24c45928c9700b207a4033415b86fa321c4c28e93207631040f1805900cd022e0058ba3024a2c840458b22824b002c08ec7c51745032e48f8aa5148a004c4888a86817707e454540a985ee0be4103825e812f3c1c032408f80463aca03fc0011d0501f635c873f197a00e2035c0cb15aa032c092806b0152025c03f808f00fa347c78789d4811f049403f806b0196025c04789f5134a11cc1c2915c811f00d476e8b6880ff01ac0658125012e0e1403f8a2d02ee1eb203fc0a902b6025c03580cb024a126407b811d047e0e14047816100fe008c3d58cef1ad206d425a83b71e6a3d84729843307fa0fec2628fb90af901fe07b802f17fe078c7cc8b87043201fc05d89e482c300dc3e98a0c811f12641c2816113fe023c01491711ebd05861c280230f560e746b481b90dee0edc65e8f491f76) (q (ReplayFast.packedGroup 6 0x13945688385073a1be437f8d530d721bcc2358ac715b200bc7cc8bff1592078c2f083210a5e08dc31d8511017502c6518839700461d6c7008675070a1be40318d9f16750236045806d006e02c40468aca816312341fc837f01ee38dc21a83b70bb639bc37080a38e664492046c39706ca28c402b806d01162b5c24683f900463804100883511ba176c1db842f1b0e45ec56c408b874a2b3a036c01715a9015e0368057135101b616c806c80e307ac449406f870e35dc0008d6880db015c034c01713a9015e02b8387002e008c7a986f91ad2354c1db8071011a01a41bf806d01e2438c03785db03c64462036c057002e01c4046806906fe144c01183871ad20edc7a986ff0d721be43558d530dee216c045802f1f32194403681e30a5e176c05886970cbe028c1ec40b195d623fc5a240a386fe0fe42178375091635242ea87ed031638245ae408b802e216c0a740699eba3d4c37c8d5310b6022c567894700d22b1a045cf53070e008c37c86ab10b6022c577892b1e85022e42d808a811b216c56a407180460e1c6b483b71ea61be46a9885b15aa3d74046807107da439a038c37f01ee10dc2ed911903c601c40178ac6811b008c1c38d6910b602b2045cf251585015e02b801720de269447988f1132a08744bb8037070e3d4c6bb90e70a321bfc000803b0e7e41f46b48743097a12dc7f883a70e31016e18f80b080af0e1c00b885b1462008c7008ad4802f016c01b89cb072e002c02d89d7011a03243ab8017019202341c0805b00ae0ffc078815106ea3a8c0f183f308c20e8c37f86b90436245411b89f7063e27a202bc05b0436015c04590d91391022e02d89c280af052400bc08d019203dc75183870702016c02b808b07fe10744af8d7f03c604b400b80a3136104b60b78e051405028e10d83871cfe005c4e0408b811627dc05189da8117086c0b481e71356276400bc21b0d32005c2228ebc80af023406480f71d460e5c005852700ae04b402d8b83120a26e44fe821d20da287c6b98a2512ba1ad4355808a82df27dc77a89ae8193016c4e78387019226a20a4c05b138902360a4805b011905a60f3851b02d105ae0138f531a3240820a4d06f132e016e02d909481af002c5cb405b829205c43ab816b00b60e5c00580d680b70e5c005817500b605c40b58149004603dc751839d1ad21bfc37b86fb076e1ae465e8d5b1db205dc0bc88d702dd05de3d68b0682eb05c40b581490a4e015c1cb800b025a035e06b8ad6825b0df41fc83750a3e098c07b848d12be22446c7812c829b0e5c0a641258d4204920b8c397001605ac0b88a5a82df06e411d8ac906422b620b5c38719de12d40a4816b0a4e05bc0f190c082d705ac681817503ce07945b6416f870e33bc7a986ff0e7e1ae437c802302de35a20b5c17102ea079c526414982e205ac0bb819502923fe40178397001607945bd414980460e5c0058148832b216c0bb81971ff200bc0ca8ac6832f216c0b88a3082ef05ac0bb83970016079c5c44179837207dc3d58b1082ef216c0f38ac882d705ac0bac0230a4e0e1c7a98cef1ad21be437f86b90e7e05be3558e950b16146c0b783a70d8905be355821b0482433411a84f702dd05c60f4802322ea41bc1cb800b15ad05ae0b5839700162eb20b5c023072e002c0b5416f82de145c362854f0a9a170c25486c882df16942d38550818f031c50289ef01a6277a063c0c71fea27aa0b5d0a7106d035e01180d682870dfc07b8d711c6e12341fc8d8f0c06050c441416987ee3dba0b1c39706c905861518bea82b72cd40f88b0082b32b441c28ad31d0a2b520a7cac720d62b520a4c74d0e45050e1bf8f550a4603dc71b848d1ae2223430183cb0fc504b61e5888c824b033c07d8e09028503e607c8430823b042475e40e38aa60d4a06dc1091d6e3ae206cc02116f5035e79e8b6a818f038406d8b448177085c888408d872e002c4eb408b83da2e0a041cb5721e62e2203dc39700f62e2a03eced51aaa2622031c62b00d501765948afd097606ec351403980722c5202dc3851fb1016610d8b3e80871454868403998d238843398cbd0cf61cfc35c8975007231a2004c2010012018a00cc4ed103a3892004c67b00fa19ca003c0090016001c02d80190086385c112848d00b20174241821b116501768b08a4280b3123424182191165010e00c80090016010c015838112ca340c7fc8dc700da078c071808b159d010e00380190012002c021805d00b228c202ec01922c2001a02cca531ea21bdc65e8f2b19b1010e021808d14b5010e52184171665006602c80430012001c02d82cd001618ac00c80831c2e0df4843848d07f22dfc112821b064222bc13183750a3e22441e580bb005a38e466f8ff701da053c2fd891b030a017205dcb7f041a079c44a408380320024005822504360f048dc88b08033006400440598012002c003805b0176020c70b9087006e016451c8b1d16160c8406340599c2e01643e2819880b300dc70b90871532315419080590161020e003800900b602ec8438b7f0642385c00580831476031c5944083800e002402d80bb210e2dfc1908e170106087406b874922621a1a06bc0b1152102ee004800b017600dc11287cd00b2086c58e40bb959a002405d8d03024a294205dc0d714a2002400580d701b2047410e83c101760eec068411d9882) (ReplayFast.packedGroup 6 0x5e60098aa282ef004c4a4417580262e7a0b9c013187d05c60098c6082db004c608416b80262e820b4c01318f5058e0098c7e82bf004c606415d8026252a0adc013173905460098ba2829b004c5d2413180262852096c01318f904960098b4c8233004c5f1410d8026303a076c0131719035e0098a0e819b004c61d40c9802630e205dc01316e102d60098acc8153004c57e409980262c9a03bc513072a087c0f982a303ba01da045c48d07f203b48008119127102261ad801302bd01d60448b63011201d40458a5317522b3c4e788690fae078c3958b72811702245d4807501163f5c07a835701122e3c044838d09b6336c39d8b0c8117294c044c07501122d9c0458ac50b462712045cb6714923f5c1ab80fb0116340c04c838d19b6136c39d8aea813302345fa408b86ae32cc0f18b5f19b6368457a40899b7601d203dc669043e1c8203ac043006e004c00b8b9f002603dc03a802f17fe2b340f188690026385c4e64075802601d40468afc80eb004c03a87d716e101d60098e17011a27e2037c0131399016611384568087004c5cd403780262d82019cdbb002f2944009c397002601bc8378033008600dc00b802b00b100ce00b8013008600dc0158953006636ac37f8173159101be005803315ad01ae615911f179101661c38033090a0e7c37f86b90df236b400980ad159e43a48918ac3175e2b22021c397002e001c0198ac4806f28c4019c761002600cc6818013029a0e5c009800b013100ce01b8029071200cc0358013072e002c41b8bac806f01ac0374033806e01ac0218032806f01ac01b806f122201d4019838900d612141cf86ff0d72004c00b802b12a624441cb800b06b2316c02c902680870e24369804280eb0e5c009800b002e0d6455d406f80260e5c0058b7a806f00dc1cb80d7002501ae054806b1a9601ba035c06b0da600cc035838900ea009c0098f531e321be40f1867523a20b842fa860101ba01ea03ac389006601ac044801706b201d2044c037002646440b586011b7d01d6013801316ee3d4c78c886b0df2078c8e88601208a3874201406b815200cc7a986ff0d72005c0098129149600ac4a9858909ba2db2021c027072e004c0058485232241f484881e3096a03748608c2e8067005c0198359019a004c1cb800b16b6010c4888c26808702345b34033819a3ca2009c01300d6121484c401380262b540358043006601d47cc838900262eac0d6907080eb004c5c380750712004c7ed8bab090a418c0708c7700021a247e7407580262e1c18f8017005a004c24290710dfe1c0435c86a102fa2d5481181e31b89010e009806b00862c1400b8013006e2c6c2428e1906b22cf2021c01700ea0d64009804312222eda03ac013038901ae00b839700260322021c01316f100ce52c8013806602ec00940338026033400b80331e523aa40a840338262004e009803306b2005a019c15d002e004c1cb8007016a00cc044816d002e0d6401b904d18cd00ce02180b50066004c03a816d00ea3e640354075872e05a2035cb8303fe049202bc37f00d5010e05a8397002e001c009805700ea022c01b810d1f8a1be46a980432335043605a8013002e015c01b91be81172bbc88b8af080eb00cc1bf810d002d015e02b838900ea1ab47e24075802e0e5c0038163002501ae1ff812c80af004c00b8359016a00dc3d38c348067004c00b803700660d6451c4033872e005c00380b5002601d402b83591e523f1476e81110e0200cc3508e4d1e1201aa02bc0b500260e5c00b800700ea015c044c163002d01d601b801706b22a5202bc057097e0fc202bc01706b20222009c0b502e2004c02b8ad3002602d40b6817080af3f1437c8d531da1004e05a801302e2056c02b8017072e001c5354057872e005c003805701160e140c44057811612e41cb8017000e0e140158e85073a000437c86f71aa61b6c65e833f00ea0edc02b417185b22b420adc17116ee056c8c48385211505c60ad8385231205c42398f8482e30e141cb8017000e3a140b7c02916b5056e0ad8b770f4e2cd20adc15b232a00a45ba415986da2d3a009c017072e02d4009800714aa3c74520816d14e902d60ac801702de02d41ac902b02b902d605a8159002e0d6401b818082df0e5c0ac8169802e001c0b1c3591e51056605a808b02b2058c16c8ad282c719746bd4159816a022c87b82d9165d022e0ac8397002e001c0458a6a82b30e5c00b800705b22bba05ac0cd016a005c16c8ac502ba0d640f58ad306fe3d542888ced0e5e36aa092c2191be20494359415186b22bca0a7cc530293448c78686b2825b03c421a4125997a33cc8a88fac819b005c1cb8006817302e436c40c9800e2da2001c109000502c611280cc811b06ec04640a983ca333c7a9408d82ca07940ef406d84d602a202cc21900b101a604f8b6a802f01b400b806880db0b64036408b88ee19741d1406d9352005e3ec801680af0b548654017872e005c02b8063072e023402b84a5014e1fac5624057a12a058c0458057011a01b456b8f5d014e02c41bf8ac5090a027c6d58773158e1c0424581250ca102c60648485016228c2064c023146638041fc8a3303d20fa4336917b11ba176c2308af7076e456a05dc48501630804336408d806e2b2c00b808d0046056402b8017072e01b47ae808b011a2b5c05880f700c6)))) (q (q (ReplayFast.packedGroup 6 0x8040c14189811e3bac0378355139505960b2808f1766203c5d84165932e275475489d2829305241ac816514aa21b45c841718db21b8c65e867d1cb2330454a41498292059452a8bb31d522ec20b2c3931dd6053e5ca8959149d05261ab814f06b205220a7c01702d6056c4b080ec8293005c071c16b1d5205d2026c0230212013200ac37f1eaa03c41fc837f06ca122447c8075002a165c682845701c60d8a087c00113ad03460be8189024a01bc0848035204a215c335409586b62ea40f88b7280e3185c2478db508820dbc1b88f7f1c8a0d5c2ac8095103d01a6493855880cb000452d405f9bfa278202dc01f235500ee6fe89d0806700045d6401380d2275a004c151000300040b8814e800300240b8805b00be00ec000805b02e2002401980648003152c112805b00be08740b8800902ca010c0008013099608247cc91dd032a0cdc3e34065939e146c1ab8d03171e0ba45b9405b82e21f140cc403b9a06004a004c00900760194000805b06b605aa032c00901a22eaa02dc0090066275201dc0090f8a296201cc48f066d0026004805f00721034000801309e63e6401d805b06b605f202dc0090072103400084f3007600cc02f9115002500ee289821d072a0c7c0ff8f111be240bc35a86b30222043c6a98cbd0dde14bc4848ed319b245243a184b7007618443b284de80730024068803900b632cc1ab8b8f035e3c441028b8080b7034401989ce80730f0410e854b032e072c064814902fa081411280708013144c10e8395001210340cc80271cb21cd4100856300b632d454580650cf612f48a487430d723ea42df90730dad0026019854b03760664021802704022a2c01c800883770f040d9c3bb0ff500e61ab8038835f2e3c5d5813316e501ee49b817c80d7056c7d5804280cb1ce43a0873f0cea1aec7b48f1500c900ce03d8395043a262c0358032835b101c2048ff71e9906067ed8770800b13bc0c08709000a39220c0c4ef03e63b843864173910a270a0b2c16502e31034068c3c10776152c10f80d082cb04a40a7c7c50065051682d87050dca32a45ca40638016018a04bd1b513a900b60168096823b0dcc4c94021804224fa08cc0211eb1041e41c800a81cf008466a40b7a0ba002a059cce7001502a633a81ee804b00948514099807a00d44e5408d800e01ba042c889016e221a03bcd31214501ae0f486ce8013286c4818901001100861bc800a802700cc0cc801301320234010806b011a03c41bf8077020e044447789d1010a122447c887b1f1101de0788ebd00ee078c150902300223ce204cc013011a00844e181090a6a2622046c07b138d01de1ca851b043e05940f0807880d70e540d6806e80a7027c4e3401380020d6c000802b0026014c811806b02fa254c0b9851b05d20d640b8406b83c603c41bf82b9041e02ec0b28ebd1df204440a691c502b5014e029817d12a605cc0c0811d0231014e18f82b90436152c11281290f8e33240d787908027086c86980ba8003004c0008ad3000202d40298d031f3201ac5c389bd063e086c0df809f1c1e375c11c406b8a2601ac68089a880d707fc56440539f32340c1ab805316360e340734053828a2b2a000c05300023e6403580f11d4601ec5038149144d01ae7cc807b140e278c08489890d021a3c35580b28003014c017806b01e2408c75181e300f600044ea406b9f32087403d89c921b2270a029cf9900d632cc681835703c601dc5db8053029d01de66d8001172901ae0ba8f9902fa08740358ea301e24364092406b9f3205f40d9816a80a72edc7888b848027152c029801300ee2ddc4dd81b9013e01ac02840778026074403b81bb0252029c3b6807d813e26a203bc013135e027c76d80510cd619bc36d86b919e22c14891875715f1004e569802b00263f5c1ab80fb00fa01dc565407d95f62be41c683608027152c05490e10132254c0be81f7002501ae82a866a80a701ac1b2805316ee008403e837f03ca3af40888109143e06d44f1407d8fae289c03e81cb022204241db8a1f13c612247a44053811a014c4e341b589120fcc7aa4053813e3b6c0298e5c836707fc000406b805606cc4a981b520060d5c0358b771c361a043a4898902122f6a035c08d19b601aa0dac175011a02ea0d9c1b31fae440465941b382ea0cec0d984bb102106ce0b9800103c607fc2bf817c835f042409241ad843e069e01a82032049066652980330332005a0d1c46f0345066651881991b6e265c01a81a7197a415c52a41a78cd240944cb419986b606620d2c4951921066651883570331048e088812283470c8c2d8860f0c7906665278cdb14ad00062898d4519da00044a7872c82470424531407b806a0e5403d902480ef0e34091407589123e22010c0351cba027c01081b91cf1014e0298682806700cc5b18075006606640218acf034600bc2cf8d031caa0d6c4e78b8117562d3c01a807683470d6c5b987d7139d068650b89fb1416233c50d41998066294a02ed1d7068900ce03a8033033201720cdc48911f2180c7c4419986aa00da02ec05d1589022647c8f890b2e0166682805880bb00dc6db8b5f00ba2d92019c075011200cc6dd80b500de03dc1bf86510fae02ea02cc05908b101768b787488027004c02e4197802646e20cac0131825062e00981f48313004c6f2418180260a2a0bec01316fd) (q (ReplayFast.packedGroup 6 0xec02c804b128a2742025c0e108f61474005837906ea0fb4025405980760384001800b06f2149c0008cb30412016403acefb00520bfa01dc03b174e023c4e7403b8006002c1ab8ba70e362e3a01cc02100061474005837906ea0fb4073803b01c2016403a8ef1007101d600180e70a3a002c1bc837507da008401d80e11de2000c02c80e1095e1c14005851d06ae1a2c54a404b8222012a02cc0e1022211ec025c4af00961c1201dc00301ce1474005837906ea0fb41ff803b0041012e1c98cbd0dda106c03c403b8572020401d8ba71bc2273a01dcba705720204082800300160f041ab871b22fe1e0201cc9451345008601d80210072000c28e800b06f20dd4203840911b2251447b89c9041624dc03b8113138d00ee010803900061474005837906ea0ffc073804b00762952025c165082a3dca010c03900061474005837906ea0ffc073802100b2285c5c1809f126e012c6214059804200e405380030a3a002c1bc837507fe101c20488d901ce11bc03a820b105e24dc4a08059020e01dc0e88ce90942029425a87a1010901d60478a0480b31474005837906ea0ffc203840911b2039c105882f126e250403b81d119d2128441540218006039c28e800b06f20dd41ff8039016e128452989cf170200842fb81e3022e34ea01cc0030a3a002c1bc837507fe0fb4073803906ae20045c1871b16f900e6001800b007201648338a5480b33eac1ab8a4f22fe1c3a01ccba70006002c7758357171d003625080b6800b2eb44a289d68007024418f800d00f6000c002800100b20f045d6847b07761fdc01c87e480b300140008bbd001a00140008bad030e2ed2006c0050006003407680010bce001402c800d000603b418f8001002601d45ab83eb021225f475c4075800228ac4f3810901a604ec42b869c801b016403d809706f6000c002800107fe03c4071848900ea066c053800d0256275c1f58769232e1a0a006c4890c86003422b40e380b200140008091063e2ed407189d68123000400280031711016603d8db7000a01ec001809720060004090809901220162076c0011711038e04f846f0222415c75a814081af11ec5d6409188de2ed202cc799092a38241b5400380b201ec00280010122000c5d683eb177a2d5c23d810907ea035434d813d002632cc1ab8205172e04cc5bd4003800a00045d683eb177a296c5ab82010005024603d80050002025c1bd80ef126e3f5c0098b7b0096275a02cc07b012e03ec1bb800501220fe4244807511f217e42ff80588123024403d809701f63f5c0538001000a004c064c12101321daa048c07b000a032403d8091012e03ec06b8623061a435c47782db00223eda06bc001000a025c7cc807b01f63f5c009809101c60c8c05380d681c7313c0258a2e81af089410c882c8137026c09c801c81a300041f58a5b12b22ef2064c09101e60ffc1bb80898912022204cc10902222fc2048c377034901ee000800502a101ce19b8cfd1992185c247845d08b60ebc8078e2a80df268442c8a0a809700d40dc82a5009501ae0b480d70b9a032202bc76f0fce0f6c3f2404d9efe34d200ec82710ea04dc424401597220e4c0a7400d86ee23e44718074800b025c035806f001a00145d5894513a9001600a8005009a25147538b4f0cd232f476b801c809b05cc4e74005802a0dec00289451d4e19a465e8cc1003b0d545c74005939e11ec1dd8219000a437c4e48937138d005600a8945101e2ea200ac3c103110036037809700d600344ea8035011e3a9c5d98669197a45f45ca8355043200541448072801b01bc04b806b00f6003400e8355013201347538669197a45f45a581091c9501364e189cb0266335c4e382a3222900761aa809113a22e445a8809f00990036037807b012e0dec03580f107fe47841ba8523001a034424488f906aa22341db88831176015c150801d06821b84357875081a30d5404889d10f522e42048c08f1dd6272a03dc06b00f620344e98b53043200d475381090cfe01ca03dc09700d6005440689d3011e2ec2037c06b012e01bc0b589450b9a010c05d802f1f323b7c068406b81c60f040358fdb0ff501ae04b806b06ae0d6c6598fd706f6038c1e0807b0202405419d91890ff20eec5b986a9175101ee067837b078203bc03d8db5206238243f283bb101a2ea203dc07b17522e4c7d58bb080f712e403d8ba7170611ec39b407b87823bac048406b812e038c021816b032e11ec4428125101a03b4035807b06e2227421f814c80f70864099800500f602ea076c0ed06b205d2071c09701c63f5c801835b06ae03ec0bd8db702922eca0bdc46f02223bac5a5817b16f905264068bb081c705ac406817506b203b41c7803d1dd6056c1e3814d064607ac188405781e2408c02b8f490b2e35d445d83c2812f05241e080e3014e06740b281af012e06020d7c3c11c4219dc6ad8ea7031306cc4e74165932e251452940e382ca038c1ac8189033308048528859171d06566548ba681c70f0407181890402378c5d4847b077612043878bbb1762123c46d41899d962eaa0c1c2011d5247220b2c3c123ae1fea0a4c14902ca36dc0378017030605aa0b2c14902ca0d641ad80ed002e21640b5416582ca038c0c48bb710b20d5c5c9418981c6364475483571729059652b880d14b105260a48165031229545d989d10307) (ReplayFast.packedGroup 6 0x1d1c5da4005801a000401280091fae0014000800d0006009401080091fae004c053801d01910096006800300020024012801d01ae000c00680210012009400e800100ca2eb40c68b56803b0de41fc801d01110096010800d0242000404c80651a661dda00ec3790bea125421a805b1e610036001851d00160de4006837511b2008401c83f911020f0400e8101041625040838cb302321654053803b004a099c2dc803109fe156201dc119001632cc083851d06f20dd446c80a50062156402c802f03a6091a00ec0030a3a002c1bc800d06ea00e41fc83c11102149446c80211fae029c00e803b00a6015c666858d04ce1814105807680af002c28e8379110214941ba83f900623c047bf855901521394083820b007e0884704827707aa015a029c00b00763f5c053851d06f22204292837511b204643d1820b099234c403982670b72255c01886308077002c28e8941091e185c77380730a06196200ec00b1fae029c751851d06f20dd41fc83c103a2007405280530062156402c8107041600fc01d40598b2a1882018c44f0061014e0058fd71d460744053851d06f20dd41fc8119041601cc01dce0900a6031c85d809f037e20a200ec00b1fae14744a0848f0c2e01cc1b18559003a196427585f10b76099c05e4039800614740058379001a0dd4010803900760104080820b1282041c27f811c80831474005837900be0dd201dc00d0006002c01c835b014e14741bc837500b20f0401d84a1023a0d5428188c107b900ee001800d0072002c1ad80a700b20f0401081210a3a0de41ba894100760104486840b075e01e4410884707b6211203cc021027d0106001800d0072002c1ad80a700b2250401d851d06f20dd41f680408077000c005803906b614741bc837507da008401d40598a3a002c1bc837507f601ec08e835507a2016421584290a65016628e84ff0f4500e6001851d00160de40068375004201641e080390202082c4a081071966046425080a5023a012c0539178807301641e080210242000c28e800b06f200341ba83ed1d463f5c56e80a703a2041c3d1820b060a102c69480390077031c4a2803a807300e4325864d01350166001851d00160de41ba805f0006003403480a700f6029402c807906c5016628e8de900f6002c704837906ea0ff40228ea3023a1e8c25584d300b2166c042405383a2029c411884d1f46014a034c51d00160de41ba8fd700bf109c05b403188a60f72006c02100620b9407f800300160de428e800d010e025c02f80a701220364666864d023e026c2818068813704ac410809b1085036600583790a3a141c29f4091800600c401080ff05ca024400640af8af22e2a054c51d11b2347429c8d31007e461204bc0030042003404380a500620b9407f809180160de428e80b706ea0f042268782810f0efc005401d801614742ac83790a7e195c32984ff052e2a32006c0310006007400640758c3a0dd201cc2a7057a3d0200ec039014e0074010812100620f0417280ff000602dc325809680bf0d6c005401d803a000c00583790a3a14fc01c80a70042048401883c105ca03fc001800b06f2147428384ff00820a9c2ad83670212044410b81a713c1010600184cb004204841e085270002141c1538109022201d45f340398006002c1ad801d804200c41e0800300160de428e8039003a0dd4005851d09620d5c78d8641016d0076010812105ca03fc0538041054e2084422864b0c9a0f9400e404182120444091805f17cd00e601080310006002c1bc851d023214fc0488191098e05fc1ba804106c6006421c835100360ecc20580870ba200e2020c37506ae0b2c572861508160ecc00d80410362226204bc13f054d024601080310006023e00583790a3a2b741ba404b85962b947ab40318006002c6db804b0006002c1bc851d004200c407e807b011e0d5405b83750856047429f84e71f15023e0018021009600c407e807b014e002c1bc851d066e382405b836306ea04742118085869e015a03cc00b06f214741ba842b023a10a48bc403180160de428e8601206e14fc10380b71c2600c403c808189fe15642ad811d0aa901e6709836300f2109c1ba4079a11a0dd41fd811d09d60d440d584d30036167404382770c46256a025c0030f86000c28e800b06f2008403c80fd009601ec1ba835b07fa002c1bc851d00b214fc21280b680b30164165407b80160de412785f5092a016a03cc0030016012c1ad851d206e081c00583790c0214fc84682cb15ca384c312405b886a10cc7cb83ab07850166312811d04ea33ea025c357001500e64b78f0080430084000804b000a00840018039070200240da80010042012c01c8003002603c4751800113ae036401a80011eda37ec1528c4a8097000c01c8021100201640048357009637cc19b8e090fd9012e11283c100960eec10c87c880b3400c01cc0210072016402d80010c2601e202dc001155a25144d340598002008401c800300b2016c244916700ca468c03cc00105c219dc6ad8ea713ad016e00089d70002023c5da4059800600040bc8131128a3a9c02d812d0cd60374054860102f9012e0008c8f1dd631aa01cc021007200045d68ecb14b500e60108001001200e41ab8b971b22296a01cc001176a00041ab8eeb172d008601c802100061474005837906ea0ffc1f680e7015e))) (q (q (ReplayFast.packedGroup 6 0x2dca011cce903a2064a010c017000900760558156802b0034002837b0006167c0178d9b1b7a181c7f080cf078200546e8801d0bca0eec3fe401d97062e2c6e085df01461c3200ac003001a00142cf802f1caa366c7f080cf1ba22e9c5c0839302b1004e2ea8e7306e9001600e80050006003400a81770042010c011817d1e061b843578003002637243a882a30249008e001800d002a001407a901306e20dbc7cc80430046004e78180130dc1008e30b8d89009a372a010cf9902850056002800d00c6008423c849d002a008c0be8607006200da010c00d00420014012817d024a0da40ad40259f320052010c063004205f401280310c0e11e424e80378782065c46f40318bc217940b1402580420034001802506fe03a4107901108390096006837f000603a43284021801a00140108063093a11e401180250b9a0332012c035009216640354023840a0f040cb81eb114900860068f99003b001400ac5cd0175004e399913d029900360068013002a00740108023004a36445ca4023801a004c00a801d0042000c01182011c4223746b6867b0ce60edc1ed86af0dca3f040cc849106ee3d2c07c8b4b029e032c5be402180060084012849100460ddc1fc835522d619ac8a988308043000c011880f0402388446e86631ada19dc1db83b9077a12dc050809d07ca356c41881b706aa471c2488377130610c47628f4b01f20acc4a88b530426067c44f401d80260054006802100622e545d98f05003900c60118e21040223746b683db0ce61b947e08cbd076e0664001849706ee3d2c5c88fbb16950086009801500420032016cbab025e2de2012cfdb12cd00860108023006a0d545db801d037e3a8200ec01d17650086011880f0402388446e8673076e32f41aa91c70006125c1bb8f4b17623eec5a940158026003400a8021004a000c2488a4f0e7a1b647818a52804b008c527838f22fa19a436c83411a6e0d22010c013002a008454b8ab320a21bac344801c80430054009802514a600847814025801a0ddc0018497002600540118a4f071e00841a083b71e96399c33483490dd61a244a68ef280431b640b88cbd0039005600a8a58803b0e4c3d64015801a0d54009880f14ad004e00e89d5003a004c00680150402008401290a500dd00966c889ca804308046f1835513a5005600a82011bc60d540aa8a1e803b004c006801d002e3f6c69786e10db21b8c3578cbd0cfa070a00ec00d06b600340c180179b76000a009ca59132e00341ad880d14ad0036002801702d6012400f8003031605747108c0b043225644bd88dd0cf612f425b87270726028404e819707721abc0b3815b0ea2022c0cf8124800b0234001c01d007600340098003138a3c0c36c8cbd043233140028003004a0d545af4013806e0012006c005001a0dec0098003004200b428e88d906ea0fb401883bb05ba00e435489e8807314741048ea301ca046406784b50bb6103a018c96313de0864011804f037e2fdc19e80e5048e3052016c021000601541dd880d05ba27d2010c005001a0dec00980031fae033c010851d1a0602dc1ba846107da00b41dd816f1ed500b63548bf68043003402a8013000a0d5c7eb80cf196613cc1bd80030d5220345fd8c09202a00f47418b87183e01c4614802d0c0e40c42d883210bc62352006c0050026000c010800d00be001428e8013000629c453a803113320d5478188fd14d900c61ad8004801b004c001800d006225a44f790a1006a00e2018c969000a004c001835700ad0086002801300060084018805b00bf25a460b835500ad016e0028013000629c44cc8a751e06086436c8cbd06aa1042018c00300aa0eec02d82dd0061016e4068a7680af21b460140558026000c4068c1880a706b4684403b8026000c5b14039837e3832009c00300022dac0098db70009004e0028013004a000c1aa8b651e462d7a01bc00306b62d9a009c03700260dfc00180390a3a010483d8ea3168a008c0df88310cd232f47dd804f17f100e60018037004606fc4078249183d00de00189c5002601a4001880d16d10076001800116d5004e000800316d6000c00e8012804b000c5b3401d9b6e00da009c00d003a000c0098025168a00e40f490a111ba35b433983db197a1b947dd8fc1180900e600189ed1a7e27c2012c013004a0ddc006907b0a3a0052009c01306aa00960068003001605b40aa815e8027000c00e800d002600944f98c1d1a3e07a402a4025803a003400180250026048401c8e13014a00ec70e8c228077347c3ce4039800600c401c880f183d00e600f83931a3e06fc45140319d5227d2009c5c500250096005810d1d5205b200ec021003a001401291b10a3a000c5a2835703d2428409387dd0ce630147e88bfc804b008400291b10006008400e8005168a29cc68f83f700060d5c05b8a6d08c2094a010c00506b60034009c00303d2004c5b3401d800a0d6c00e4015a14219cc65e8cc100290076001800507fe0ddc1ba851d14920d5c00e8c2510b2301a00ec00303d2004e6f18b68801b000c5244005806e000e0108001001a00140678003002600945d68b5707d6275c23d80da80070074002800d0042000c00080250202082c6598150804b003400482251b6e008400680010242026410c8790803b000c010800501fe003400491b1001a0084000806516ae) (ReplayFast.packedGroup 6 0x760008ac8803700045654019800226ba00bc001158d004e0008ad28023000456b400f800226a2006c00115a900262a580b0800f000405a400580022b3a001c00b06f21474007900506ea007408e8503014900060018007003e003478186e30ce220c436c8cbd214a001400083eb04561d52003c013001a000c01a8005000204bc5bd4003800a0004006801113ae0eec0018027000a00041a086e30cfa362c5bd40038006002400380050002296c5bd83bb12ca1e947eb8cb300522d5c5c480cf03c60d0410c80b88023001400089d7000e0024681835700220014000886d172d004e0038d03002100360028001175a005c0044007800a00045de80190026001c004800d000a0004010801b13ad00860018005000200bc2cf8e550041001e00180070056395435e800500022eb4010c3eb01050066009800500022ef40018e1701ee00247f080050002006400dc5cd16f50066002810e802700140684011800a0192004c005001100360198005800a002c1bc851d000600341ba80b7001e14fc00d801c801f002c4858dbb200a37441bc851d060a34a429580751caa03a44b280110026031400c81a9001d007600583790a3a0dd46e89005023a242c6dd80b71a06236408c853f04c212ac27f84d3211a2fa456e856b0ada01142958357082639540748e0b002203140d4814b022a0a7c13f401b80160de428e849109363d6c27e811c8027209401f400f9ab23c02006c0050016000c83b8005001a003c00583790a3a140c2838f331a4e18fc29f400f8036003c0018005001a004c05b8153000a006c006800f00160de428e80810a7e3d5c69383190a0a011a009c00b0a3a0de40098d1300160de41ad851d0032046429f84cb099213fc2ad8d27041a01b411040199eae037c00c400f800a147401f800500161474006801b06aa15247118b98801b001400583790a3a0034206801b001e007429f80211eae09a413a81071a4e13c408d8207039e0c64412804680430014006801b001e002c1bc851d081a007429f85db020e3c6c08d8207016e11841ba83ed07761c2c0148cf6803b002c1bc851d0041003e002801b00160de428e8357001e007429f8f57104a32fc011401d801e000c002800b06ae006c052800d081a0f0428e88d9096a007408c85db0b8e3d5c06f88250b2a09dc13782691a4e02ac275857d02ae033c012401d801e0014005837906ae006c705801d1c06008e18c8046803b002c1bc851d002721fc701400f800a147401f801b000a002c28e800f1efe3c041ab80a5044232fc27c85491775003e00980050a3a002c2ac8f7f1e02000c1ab800d081a236429c8059001e074c0298023020600fc00e40238026001400d851d000617bc0168045004500b6002851d00162364009855900b214e41ab800f03a617bc7fb84b50bb63dfc780801b014a003420683c1019e088413b82690156009605983af07ba118421040238a3a002c1ab8f7f1e02007669a8221003309dc134801c8027001428e855909d6006c052800d081a0464009820d000a002c1bc851d0a7e1564275800d081a006c052801309a616747bf8f010006411c01f82f701d6023a009c00b06f2147429f81191efe3c0446c84cd031e081c823803f04420dd4318826f0e060ab405f8b8a801b0014005851d001a006c00c8355005a004c0838b8f1c463d5c27f8d26802700b4006801b000a002c28e801906aa0d6c00981e3004a388c7ab882504d2349c79f8ccd004500b600680050016147400c835506f2004c08c853f03c612d4012868b0ce61b647d7802c8033006c009800d000a029400c81d1175233a401885b1111d00c65578c491b72287200cc01b00260014005851d06ae2fa4083820d000a002c1bc851d0026006c1ab8be90a7e041c17680191eae0c6413a8269039e011a00cc0050a3a004c005801b06f20d5c5f481070a7e0bb4052800d0031006e001801b000900b653f802900b9004e00680050016004c1aa84cb020e078c0128cc10d061b9c0ca4025a2fe23745494023803204d402340199c4615246364013801a000c002801b0046004c0528ba9003234a41e0800b06f214741b18413004a041c21c834f06a200b408183750182061427c402d805a2f5c3c1402d86ea0c1402284f9053206140618156804b002c1bc83051a390066002800d0006006c01180a5002617bc28e8207020e012c00788d90bfa131c0e9857d00a600141038107096a002c1bc851d06ea006408e83b306a232bc7618045004a0bcc06782710126350c2a440259a2640fc78040138a3a002c1bc81190a7e081c26584cd098e06440c7817f195a0d8c1ba80130812175c2e8810317ae00fc31880ae80470014005851d06b60d5c011804b020e081c08d8f1b045a3d5a011c005001614741bc835706b614fc010c2cb15ca380a00dc3df0015004e46c8375003210e41a8801b1b060182006c003000a36ec0054005801a00840018dd10026008400680050046103401289d5006a00b2012cfd7019e0d5c0a28bb28047008400180051b762eaa009c005001a000c010837b1b7a167c0178e551b36004c0118b8716aa086416b8bbe80470f045c38c9902c208641908fdb115a230c140887c804305ac002c005002b10340dd4005802a001400680030042008c1ad83550049008e19d8095004500966e881a1009e)) (q (ReplayFast.packedGroup 4 0x8406786e90035002e0948001814e00043ba40038006007c005802b1bee001a005c00b001e009c003801700220d6c0098aab0f86003200bc0170036002c1c6801d0026136c541401d801e00661ad8006802f002c0078357000d002e003848907f20ddc8b5866b013e3ec4028801b06aa06fc009400986f212542fa80088007005c005800312d200aa00bc00d002e002c0038f030dc619f43ad8dd10055005e003800b001e005c1ad8012802f136437087331da1002e0028dbb000d002681d81e31f5e019c33b83730dba138c29f4003801200b41c0851d00063d5400240038006008a004c003004600240058dd1003e00b4073801d070214741ba83ed0012002c00b869306b6006200ec0d50041006677e84af003200c438440179a06004c3548016800710ec0168003004a00b428e843b070204a4002804120f637a40108121003a051c069810b05462102016c00900210096004801108760094001c003003d009621d8009001611a40128033081a003c1ab801b005a00ba012c0e101aa007428e838106ea236410589410232041c0128021023a165425587028017002c0a8403387de3bf2018c6dd1a8d00be1f7807f1ed50006000807c805b0004056402b800228c2014c00115b10096000892280470004568402180022b0a00fc0011589) (ReplayFast.packedGroup 2 0x2a001400080071b76007a000c1290002002c0158003004611bc003800900421c541ab801a8013001c1ad83ff001e0034005802b0006008c003801323c6004400487b900521d9c0d1400f801600ac00c8ea90025002e0018023000e002c8018fd706ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24504 : (runProg 6 (evenMask 217) (s24504,get4 s24504 0) p24504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h56 h71 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have good : Claims4 f s24504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4880 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1111 24),Z6804,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z2313 101),Z7453,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3204⟩,⟨⟨(R u65 Z443 65),Z5354,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1395 27),Z6954,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2451,Z7808,Z2451,Z2451⟩,Z3384⟩,⟨⟨(R Z720 u74 74),Z6005,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1565 27),(R Z7090 u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2677,Z3696⟩,⟨⟨Z918,Z6610,Z918,Z918⟩,⟨(R u101 Z1941 101),(R (R Z7242 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2947 57),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4904,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z6875,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R Z2355 u38 38),Z7481,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3258⟩,⟨⟨(R u44 Z585 44),Z5452,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1447,Z7012,Z1447,Z1447⟩,⟨(R Z2484 u108 108),Z7847,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3475⟩,⟨⟨(R Z772 u71 71),Z6100,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u24 Z1621 24),(R Z7146 u71 71),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u101 Z2734 101),Z3780⟩,⟨⟨(R u27 Z938 27),Z6725,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7269 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2998,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5061,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6897 u71 71),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2389,Z7544,Z2389,Z2389⟩,Z3293⟩,⟨⟨Z651,Z5636,Z651,Z651⟩,⟨Z1505,Z7036,Z1505,Z1505⟩,Z2563,Z3570⟩,⟨⟨(R Z802 u8 8),(R (R Z6174 u10 10) u74 74),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z7169 u71 71),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,(R Z2801 u120 120),Z3825⟩,⟨⟨Z1013,(R Z6747 u71 71),Z1013,Z1013⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7292 u10 10) u74 74),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 Z3112 57),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z5179 u56 56) u120 120),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1358 u74 74),Z6924,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2435,Z7773,Z2435,Z2435⟩,Z3321⟩,⟨⟨Z687,(R (R Z5803 u56 56) u120 120),Z687,Z687⟩,⟨Z1535,(R Z7063 u71 71),Z1535,Z1535⟩,Z2621,Z3639⟩,⟨⟨(R Z829 u72 72),Z6314,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R (R Z7194 u10 10) u74 74),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,(R Z2858 u103 103),Z3880⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6774,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2233 44),Z7373,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3173,(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1140,Z6837,Z1140,Z1140⟩,⟨(R u101 Z2322 101),Z7458,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3209⟩,⟨⟨(R u91 Z541 91),Z5397,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1420,Z6983,Z1420,Z1420⟩,⟨Z2463,Z7817,Z2463,Z2463⟩,Z3390⟩,⟨⟨Z726,Z6016,Z726,Z726⟩,⟨(R u91 Z1580 91),(R Z7094 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2688,Z3745⟩,⟨⟨Z924,Z6658,Z924,Z924⟩,⟨(R u37 Z1962 37),(R (R Z7246 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2953 57),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4941,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1199 u71 71) u88 88),Z6880,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2361,Z7487,Z2361,Z2361⟩,Z3263⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z5505 u56 56) u120 120),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1470,Z7023,Z1470,Z1470⟩,(R u57 Z2490 57),Z3517⟩,⟨⟨Z777,(R Z6110 u71 71),Z777,Z777⟩,⟨Z1644,(R Z7150 u71 71),Z1644,Z1644⟩,Z2758,Z3792⟩,⟨⟨(R u91 Z971 91),(R (R (R Z6731 u10 10) u71 71) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2093 121),(R (R Z7279 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5066,Z141,Z141⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6902 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2404,Z7556,Z2404,Z2404⟩,Z3300⟩,⟨⟨(R Z668 u69 69),Z5677,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1510,(R (R (R Z7042 u10 10) u71 71) u74 74),Z1510,Z1510⟩,Z2578,Z3587⟩,⟨⟨Z809,(R (R Z6202 u10 10) u74 74),Z809,Z809⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7177 u10 10) u74 74),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R Z2805 u120 120),Z3839⟩,⟨⟨Z1030,(R (R Z6753 u10 10) u74 74),Z1030,Z1030⟩,⟨(R u44 Z2175 44),Z7311,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3136 121),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5199,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1379 91),Z6932,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2439,Z7784,Z2439,Z2439⟩,Z3351⟩,⟨⟨Z699,(R (R Z5848 u56 56) u120 120),Z699,Z699⟩,⟨Z1539,(R Z7068 u71 71),Z1539,Z1539⟩,Z2630,Z3647⟩,⟨⟨(R u65 Z859 65),Z6378,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1880 37),(R (R Z7199 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2932 121),Z3891⟩,⟨⟨(R u24 (R u21 Z1098 21) 24),Z6779,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u44 Z2242 44),Z7384,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3181,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z6858,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2341,Z7465,Z2341,Z2341⟩,Z3233⟩,⟨⟨(R u91 Z554 91),(R (R Z5414 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z7001,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2470,Z7836,Z2470,Z2470⟩,Z3445⟩,⟨⟨Z733,(R (R Z6034 u10 10) u74 74),Z733,Z733⟩,⟨(R u91 Z1590 91),(R Z7126 u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2700,Z3750⟩,⟨⟨Z928,Z6688,Z928,Z928⟩,⟨(R u37 Z1972 37),(R (R Z7260 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2975 121),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5021,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u24 Z1212 24),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2377,Z7531,Z2377,Z2377⟩,Z3268⟩,⟨⟨Z621,(R (R Z5555 u56 56) u120 120),Z621,Z621⟩,⟨(R Z1495 u85 85),Z7027,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2532 121),Z3525⟩,⟨⟨Z783,(R Z6138 u71 71),Z783,Z783⟩,⟨(R Z1653 u88 88),(R Z7160 u71 71),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R (R Z2779 u38 38) u56 56),Z3813⟩,⟨⟨(R u91 Z982 91),(R Z6737 u71 71),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2106 121),(R (R Z7283 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u44 Z3069 44),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5115,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1329,(R (R Z6909 u10 10) u74 74),Z1329,Z1329⟩,⟨Z2414,Z7699,Z2414,Z2414⟩,Z3309⟩,⟨⟨Z673,(R (R Z5747 u56 56) u120 120),Z673,Z673⟩,⟨Z1516,(R (R (R Z7048 u10 10) u71 71) u74 74),Z1516,Z1516⟩,(R Z2590 u98 98),Z3598⟩,⟨⟨Z816,(R (R Z6219 u10 10) u74 74),Z816,Z816⟩,⟨(R u100 Z1801 100),(R (R Z7183 u10 10) u74 74),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R Z2831 u56 56),Z3861⟩,⟨⟨(R Z1038 u88 88),(R (R Z6759 u10 10) u74 74),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2217 u108 108),Z7317,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3143 121),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5247,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1384 91),Z6940,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2443,Z7790,Z2443,Z2443⟩,Z3359⟩,⟨⟨Z706,Z5953,Z706,Z706⟩,⟨Z1545,(R Z7077 u71 71),Z1545,Z1545⟩,Z2644,Z3666⟩,⟨⟨Z883,Z6498,Z883,Z883⟩,⟨(R u101 Z1892 101),(R (R Z7207 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2937 121),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u21 Z1102 21),Z6788,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z2281 37),Z7390,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3195,(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z6870,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2350 u38 38),Z7476,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3246⟩,⟨⟨Z560,Z5432,Z560,Z560⟩,⟨(R u91 Z1428 91),Z7007,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2477,Z7841,Z2477,Z2477⟩,Z3456⟩,⟨⟨Z754,Z6070,Z754,Z754⟩,⟨(R u91 Z1597 91),(R Z7141 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2714 37),Z3756⟩,⟨⟨Z932,Z6716,Z932,Z932⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7264 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2979 121),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5029,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z6892 u71 71),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2381,Z7540,Z2381,Z2381⟩,Z3277⟩,⟨⟨(R Z643 u5 5),Z5591,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1500,Z7031,Z1500,Z1500⟩,(R u34 Z2553 34),Z3550⟩,⟨⟨Z796,(R Z6158 u71 71),Z796,Z796⟩,⟨(R Z1657 u88 88),(R Z7165 u71 71),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2797,Z3820⟩,⟨⟨(R u24 Z1001 24),(R Z6743 u71 71),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z7288 u10 10) u74 74),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,(R Z3101 u108 108),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5136,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1354 u74 74),(R (R Z6914 u10 10) u74 74),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2430 u103 103),Z7721,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R Z3315 u120 120)⟩,⟨⟨Z680,Z5793,Z680,Z680⟩,⟨Z1527,(R (R (R Z7052 u10 10) u71 71) u74 74),Z1527,Z1527⟩,Z2594,Z3632⟩,⟨⟨(R Z825 u72 72),Z6238,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u100 Z1854 100),(R (R Z7187 u10 10) u74 74),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R Z2853 u103 103) u120 120),Z3874⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6765,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2226 44),Z7362,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3155,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5292,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1389 91),Z6948,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2447 44),Z7804,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3376⟩,⟨⟨Z713,Z5966,Z713,Z713⟩,⟨Z1550,(R Z7084 u71 71),Z1550,Z1550⟩,Z2662,Z3690⟩,⟨⟨Z910,Z6579,Z910,Z910⟩,⟨(R u101 Z1934 101),(R (R Z7212 u10 10) u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2942 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u24 Z1107 24),Z6798,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z2304 101),Z7406,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3200,(R (R Z4870 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4882 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,Z6805,Z1112,Z1112⟩,⟨(R u101 Z2316 101),Z7455,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3206⟩,⟨⟨(R u65 Z447 65),(R (R Z5359 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1398 27),Z6956,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2452 44),Z7810,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3385⟩,⟨⟨(R Z722 u74 74),Z6007,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1566 27),(R Z7091 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u100 Z2681 100),Z3729⟩,⟨⟨Z920,Z6618,Z920,Z920⟩,⟨(R u37 Z1959 37),(R (R Z7243 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2948 57),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4910,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1196 u85 85) u88 88),Z6876,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2356,Z7482,Z2356,Z2356⟩,Z3259⟩,⟨⟨Z596,Z5462,Z596,Z596⟩,⟨(R u21 Z1455 21),Z7014,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2485,Z7848,Z2485,Z2485⟩,Z3491⟩,⟨⟨(R Z774 u71 71),(R (R (R Z6102 u10 10) u71 71) u74 74),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u24 Z1626 24),(R Z7147 u71 71),(R u24 Z1626 24),(R u24 Z1626 24)⟩,(R u101 Z2738 101),Z3786⟩,⟨⟨(R u27 Z945 27),Z6726,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7270 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5062,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6899 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2392,Z7552,Z2392,Z2392⟩,Z3294⟩,⟨⟨Z657,Z5654,Z657,Z657⟩,⟨Z1506,(R (R (R Z7037 u10 10) u71 71) u74 74),Z1506,Z1506⟩,Z2568,Z3574⟩,⟨⟨(R Z803 u8 8),(R (R Z6178 u10 10) u74 74),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z7171 u71 71),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R Z2802 u120 120),Z3830⟩,⟨⟨Z1018,(R (R Z6748 u10 10) u74 74),Z1018,Z1018⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7299,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z3117 57),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z5187 u56 56) u120 120),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1368 27),Z6927,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2436 44),Z7774,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3322⟩,⟨⟨Z691,Z5820,Z691,Z691⟩,⟨Z1536,(R Z7064 u71 71),Z1536,Z1536⟩,Z2623,Z3641⟩,⟨⟨Z830,Z6326,Z830,Z830⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R Z7196 u10 10) u74 74),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,(R u57 Z2929 57),Z3881⟩,⟨⟨Z1095,Z6775,Z1095,Z1095⟩,⟨(R u44 Z2235 44),Z7374,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3174,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4886 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1141,Z6850,Z1141,Z1141⟩,⟨Z2325,Z7462,Z2325,Z2325⟩,Z3210⟩,⟨⟨(R u91 Z544 91),(R (R Z5399 u56 56) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z6986,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,Z7833,Z2464,Z2464⟩,Z3403⟩,⟨⟨Z728,Z6018,Z728,Z728⟩,⟨(R u91 Z1584 91),(R Z7119 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u100 Z2689 100),Z3746⟩,⟨⟨Z925,Z6670,Z925,Z925⟩,⟨(R u37 Z1969 37),(R (R Z7247 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2954 57),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4945,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1202 24),Z6881,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2369,Z7513,Z2369,Z2369⟩,Z3264⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5521,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1477,Z7024,Z1477,Z1477⟩,(R u121 Z2516 121),Z3519⟩,⟨⟨Z778,(R Z6114 u71 71),Z778,Z778⟩,⟨Z1645,(R Z7151 u71 71),Z1645,Z1645⟩,(R (R Z2774 u38 38) u56 56),Z3799⟩,⟨⟨(R u91 Z977 91),(R Z6732 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2096 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5070,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6903 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2406,Z7559,Z2406,Z2406⟩,Z3302⟩,⟨⟨(R Z669 u69 69),Z5691,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1511,(R (R (R Z7044 u10 10) u71 71) u74 74),Z1511,Z1511⟩,Z2580,Z3589⟩,⟨⟨Z810,(R (R Z6203 u10 10) u74 74),Z810,Z810⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7179 u10 10) u74 74),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2806,Z3854⟩,⟨⟨Z1031,(R (R Z6755 u10 10) u74 74),Z1031,Z1031⟩,⟨Z2207,Z7312,Z2207,Z2207⟩,(R u121 Z3137 121),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5201,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u91 Z1380 91),Z6935,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2440 44),Z7785,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3352⟩,⟨⟨Z700,(R (R Z5849 u56 56) u120 120),Z700,Z700⟩,⟨Z1540,(R Z7071 u71 71),Z1540,Z1540⟩,Z2632,Z3651⟩,⟨⟨(R u65 Z866 65),Z6386,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1885 37),(R (R Z7200 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2933 121),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u24 (R u21 Z1099 21) 24),Z6782,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7385,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3186,(R (R Z4853 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z6859,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2342,Z7467,Z2342,Z2342⟩,Z3234⟩,⟨⟨(R u91 Z555 91),Z5422,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z7003,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2471,Z7837,Z2471,Z2471⟩,Z3446⟩,⟨⟨Z739,Z6046,Z739,Z739⟩,⟨(R u91 Z1591 91),(R Z7137 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2703 37),Z3752⟩,⟨⟨Z929,Z6698,Z929,Z929⟩,⟨(R u37 Z1973 37),(R (R Z7261 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2976 121),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5022,Z88,Z88⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z6886 u71 71),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2378,Z7533,Z2378,Z2378⟩,Z3270⟩,⟨⟨(R Z639 u5 5),(R (R Z5568 u56 56) u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1496,Z7028,Z1496,Z1496⟩,(R Z2537 u97 97),Z3545⟩,⟨⟨Z784,(R Z6150 u71 71),Z784,Z784⟩,⟨(R Z1654 u88 88),(R Z7161 u71 71),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2784,Z3816⟩,⟨⟨Z985,(R Z6739 u71 71),Z985,Z985⟩,⟨(R u121 Z2109 121),(R (R Z7284 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3074,(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5116,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),(R (R Z6911 u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2420,Z7701,Z2420,Z2420⟩,(R Z3311 u120 120)⟩,⟨⟨Z674,(R (R Z5749 u56 56) u120 120),Z674,Z674⟩,⟨Z1518,(R (R (R Z7049 u10 10) u71 71) u74 74),Z1518,Z1518⟩,(R Z2591 u98 98),Z3599⟩,⟨⟨Z819,(R (R Z6222 u10 10) u74 74),Z819,Z819⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7184 u10 10) u74 74),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2843,Z3866⟩,⟨⟨(R Z1040 u88 88),(R (R Z6760 u10 10) u74 74),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2219 u108 108),Z7318,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3144 121),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5252,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),Z6941,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2444,Z7795,Z2444,Z2444⟩,Z3372⟩,⟨⟨Z707,Z5955,Z707,Z707⟩,⟨Z1547,(R Z7078 u71 71),Z1547,Z1547⟩,Z2647,Z3668⟩,⟨⟨Z887,Z6570,Z887,Z887⟩,⟨(R u101 Z1901 101),(R (R Z7209 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u21 Z1104 21),Z6789,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z2284 37),Z7400,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3196,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4901 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z6871,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2351 u38 38),Z7478,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3251⟩,⟨⟨Z565,Z5441,Z565,Z565⟩,⟨(R u91 Z1429 91),Z7008,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2481,Z7843,Z2481,Z2481⟩,Z3469⟩,⟨⟨Z757,Z6078,Z757,Z757⟩,⟨(R u91 Z1598 91),(R Z7142 u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3757⟩,⟨⟨Z933,Z6720,Z933,Z933⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7266 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2980 121),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5033,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z6893 u71 71),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2382,Z7541,Z2382,Z2382⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z644 u5 5),Z5596,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1501,Z7032,Z1501,Z1501⟩,(R u34 Z2557 34),Z3551⟩,⟨⟨(R Z798 u8 8),(R Z6162 u71 71),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1658 u88 88),(R Z7166 u71 71),(R Z1658 u88 88),(R Z1658 u88 88)⟩,Z2798,Z3821⟩,⟨⟨(R u24 Z1002 24),(R Z6744 u71 71),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z7289 u10 10) u74 74),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R Z3102 u108 108),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5141,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1355,(R (R Z6915 u10 10) u74 74),Z1355,Z1355⟩,⟨(R Z2432 u103 103),Z7728,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R Z3316 u120 120)⟩,⟨⟨Z681,(R (R Z5798 u56 56) u120 120),Z681,Z681⟩,⟨Z1528,(R Z7054 u71 71),Z1528,Z1528⟩,Z2600,Z3633⟩,⟨⟨Z826,Z6258,Z826,Z826⟩,⟨(R u100 Z1863 100),(R (R Z7188 u10 10) u74 74),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R Z2855 u103 103) u120 120),Z3875⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6768,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2227 44),Z7366,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3158,(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z5323 u56 56) u120 120),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1390 91),Z6950,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2448 44),Z7805,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3378⟩,⟨⟨Z717,Z5970,Z717,Z717⟩,⟨Z1551,(R Z7086 u71 71),Z1551,Z1551⟩,(R (R Z2673 u36 36) u56 56),Z3691⟩,⟨⟨Z913,Z6590,Z913,Z913⟩,⟨(R u101 Z1935 101),(R (R Z7213 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2943 121),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u24 Z1108 24),Z6800,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z2307 101),Z7408,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3201,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4883 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1138,Z6833,Z1138,Z1138⟩,⟨(R u101 Z2317 101),Z7456,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3207⟩,⟨⟨(R u65 Z450 65),(R (R Z5369 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1399 27),Z6957,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2453 44),Z7811,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3386⟩,⟨⟨(R Z723 u74 74),Z6012,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1571 27),(R Z7092 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u100 Z2683 100),Z3742⟩,⟨⟨Z921,Z6622,Z921,Z921⟩,⟨(R u37 Z1960 37),(R (R Z7244 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2950 57),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4914,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z6877,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2358,Z7483,Z2358,Z2358⟩,Z3260⟩,⟨⟨Z608,Z5474,Z608,Z608⟩,⟨(R u21 Z1461 21),Z7015,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2486 u108 108),Z7850,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3495⟩,⟨⟨(R Z775 u71 71),(R (R (R Z6104 u10 10) u71 71) u74 74),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1635,(R Z7148 u71 71),Z1635,Z1635⟩,(R u101 Z2740 101),Z3787⟩,⟨⟨(R u27 Z954 27),Z6728,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R Z7271 u10 10) u74 74),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5064,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6900 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2398,Z7554,Z2398,Z2398⟩,Z3296⟩,⟨⟨(R Z665 u69 69),Z5656,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,(R (R (R Z7038 u10 10) u71 71) u74 74),Z1507,Z1507⟩,Z2571,Z3577⟩,⟨⟨Z804,(R (R Z6190 u10 10) u74 74),Z804,Z804⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z7173 u10 10) u74 74),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R Z2803 u120 120),Z3835⟩,⟨⟨Z1019,(R (R Z6749 u10 10) u74 74),Z1019,Z1019⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7303,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 Z3118 57),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z5189 u56 56) u120 120),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z6928,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2437,Z7775,Z2437,Z2437⟩,Z3326⟩,⟨⟨(R Z694 u10 10),(R (R Z5839 u56 56) u120 120),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1537,(R Z7065 u71 71),Z1537,Z1537⟩,Z2626,Z3642⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6338,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R Z7197 u10 10) u74 74),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,(R u121 Z2930 121),Z3883⟩,⟨⟨(R u24 (R u21 Z1096 21) 24),Z6776,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u44 Z2236 44),Z7375,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3178,(R (R Z4850 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4887 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R (R Z1142 u85 85) u88 88),Z6853,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2329,Z7463,Z2329,Z2329⟩,Z3211⟩,⟨⟨(R u91 Z548 91),Z5400,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z6988,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2465,Z7834,Z2465,Z2465⟩,Z3441⟩,⟨⟨Z729,Z6026,Z729,Z729⟩,⟨(R u91 Z1585 91),(R Z7122 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u100 Z2693 100),Z3747⟩,⟨⟨Z926,Z6672,Z926,Z926⟩,⟨(R u37 Z1970 37),(R (R Z7257 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2973 121),(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4968,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1203 24),Z6882,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2371,Z7516,Z2371,Z2371⟩,Z3265⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5523,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1489,Z7025,Z1489,Z1489⟩,(R u121 Z2525 121),Z3521⟩,⟨⟨Z780,(R Z6126 u71 71),Z780,Z780⟩,⟨Z1648,(R Z7158 u71 71),Z1648,Z1648⟩,(R (R Z2776 u38 38) u56 56),Z3810⟩,⟨⟨(R u91 Z979 91),(R Z6733 u71 71),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2100 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5077,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1307,(R (R Z6906 u10 10) u74 74),Z1307,Z1307⟩,⟨Z2409,Z7560,Z2409,Z2409⟩,Z3303⟩,⟨⟨(R Z670 u69 69),(R (R Z5734 u56 56) u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1513,(R (R (R Z7045 u10 10) u71 71) u74 74),Z1513,Z1513⟩,Z2585,Z3593⟩,⟨⟨Z813,(R (R Z6210 u10 10) u74 74),Z813,Z813⟩,⟨(R Z1791 u33 33),(R (R Z7180 u10 10) u74 74),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R Z2829 u56 56),Z3859⟩,⟨⟨(R Z1036 u88 88),(R (R Z6756 u10 10) u74 74),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2211,Z7314,Z2211,Z2211⟩,(R u121 Z3138 121),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5204 u56 56) u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u91 Z1381 91),Z6937,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2441 44),Z7786,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3353⟩,⟨⟨Z701,(R (R Z5869 u56 56) u120 120),Z701,Z701⟩,⟨Z1541,(R Z7074 u71 71),Z1541,Z1541⟩,Z2639,Z3661⟩,⟨⟨(R u65 Z872 65),Z6390,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7204 u10 10) u74 74),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2934 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u21 Z1100 21),Z6784,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2276,Z7387,Z2276,Z2276⟩,Z3192,(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),Z6861,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2345,Z7474,Z2345,Z2345⟩,Z3239⟩,⟨⟨(R u91 Z557 91),(R (R Z5427 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z7004,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2475,Z7839,Z2475,Z2475⟩,Z3447⟩,⟨⟨Z751,Z6058,Z751,Z751⟩,⟨(R u91 Z1592 91),(R Z7139 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3753⟩,⟨⟨Z930,(R Z6713 u71 71),Z930,Z930⟩,⟨(R u37 Z1974 37),(R (R Z7262 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2977 121),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5023,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z6887 u71 71),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2379,Z7534,Z2379,Z2379⟩,Z3271⟩,⟨⟨(R Z640 u5 5),(R (R Z5583 u56 56) u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1498 u85 85),Z7029,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2541,Z3546⟩,⟨⟨Z787,(R Z6152 u71 71),Z787,Z787⟩,⟨Z1655,(R Z7163 u71 71),Z1655,Z1655⟩,Z2788,Z3817⟩,⟨⟨Z989,(R Z6740 u71 71),Z989,Z989⟩,⟨(R Z2112 u97 97),(R (R Z7285 u10 10) u74 74),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R Z3099 u108 108),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5125,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1344,(R (R Z6912 u10 10) u74 74),Z1344,Z1344⟩,⟨Z2427,Z7703,Z2427,Z2427⟩,(R Z3312 u120 120)⟩,⟨⟨Z675,Z5750,Z675,Z675⟩,⟨Z1521,(R (R (R Z7050 u10 10) u71 71) u74 74),Z1521,Z1521⟩,(R Z2592 u98 98),Z3613⟩,⟨⟨Z822,(R (R Z6225 u10 10) u74 74),Z822,Z822⟩,⟨(R u100 Z1850 100),(R (R Z7185 u10 10) u74 74),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2847,Z3868⟩,⟨⟨(R Z1041 u88 88),(R (R Z6761 u10 10) u74 74),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2220 u108 108),Z7347,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3149 121),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z5261,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),Z6942,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2445,Z7796,Z2445,Z2445⟩,Z3373⟩,⟨⟨Z711,(R Z5958 u71 71),Z711,Z711⟩,⟨Z1548,(R Z7079 u71 71),Z1548,Z1548⟩,Z2649,Z3670⟩,⟨⟨Z898,Z6577,Z898,Z898⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z7210 u10 10) u74 74),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,(R u121 Z2940 121),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u21 Z1105 21),Z6790,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z2285 37),Z7402,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3198,(R (R Z4868 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4902 u8 8) u72 72),Z35,Z35⟩,⟨(R u24 Z1158 24),Z6873,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2353 u38 38),Z7479,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3252⟩,⟨⟨(R u44 Z574 44),Z5443,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1430 91),Z7010,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2482 u108 108),Z7845,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3470⟩,⟨⟨Z760,Z6082,Z760,Z760⟩,⟨Z1606,(R Z7143 u71 71),Z1606,Z1606⟩,(R u101 Z2729 101),Z3763⟩,⟨⟨Z934,Z6722,Z934,Z934⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7267 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2981 121),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5038 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6895 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2385,Z7542,Z2385,Z2385⟩,(R Z3289 u56 56)⟩,⟨⟨Z647,Z5601,Z647,Z647⟩,⟨Z1502,Z7033,Z1502,Z1502⟩,(R u34 Z2558 34),Z3563⟩,⟨⟨(R Z799 u8 8),(R Z6168 u71 71),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u34 Z1732 34),(R Z7167 u71 71),(R u34 Z1732 34),(R u34 Z1732 34)⟩,Z2799,Z3823⟩,⟨⟨Z1005,(R Z6745 u71 71),Z1005,Z1005⟩,⟨(R u44 (R u34 Z2131 34) 44),(R (R Z7290 u10 10) u74 74),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,(R Z3103 u108 108),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5146,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1356 u74 74),(R (R Z6916 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2433 u103 103),Z7770,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3317⟩,⟨⟨Z685,Z5799,Z685,Z685⟩,⟨Z1530,(R Z7057 u71 71),Z1530,Z1530⟩,Z2616,Z3635⟩,⟨⟨(R Z827 u72 72),Z6276,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R Z7191 u10 10) u74 74),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,(R (R Z2856 u103 103) u120 120),Z3876⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6771,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2229 44),Z7371,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3160,(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨Z406,(R (R Z5336 u56 56) u120 120),Z406,Z406⟩,⟨(R u91 Z1391 91),Z6951,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2449,Z7806,Z2449,Z2449⟩,Z3380⟩,⟨⟨(R Z718 u74 74),Z5974,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1552,(R Z7087 u71 71),Z1552,Z1552⟩,Z2675,Z3692⟩,⟨⟨Z914,Z6598,Z914,Z914⟩,⟨(R u101 Z1939 101),(R (R Z7239 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2945 121),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u24 Z1109 24),Z6801,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z2310 101),Z7435,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3202,(R (R Z4874 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4884 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1139,Z6835,Z1139,Z1139⟩,⟨(R u101 Z2320 101),Z7457,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3208⟩,⟨⟨(R Z455 u74 74),Z5383,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1403 27),Z6958,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2455,Z7813,Z2455,Z2455⟩,Z3388⟩,⟨⟨Z724,Z6014,Z724,Z724⟩,⟨(R u27 Z1572 27),(R Z7093 u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u100 Z2687 100),Z3743⟩,⟨⟨Z922,Z6628,Z922,Z922⟩,⟨(R u37 Z1961 37),(R (R Z7245 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2952 57),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4930,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z6878,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2359,Z7484,Z2359,Z2359⟩,Z3262⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5490 u56 56) u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u21 Z1467 21),Z7022,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2487 u108 108),Z7852,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3508⟩,⟨⟨(R Z776 u71 71),(R Z6106 u71 71),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1642,(R Z7149 u71 71),Z1642,Z1642⟩,Z2753,Z3789⟩,⟨⟨(R u91 Z967 91),Z6729,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2070 57),(R (R Z7278 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5065,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6901 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2401,Z7555,Z2401,Z2401⟩,Z3297⟩,⟨⟨(R Z666 u69 69),Z5661,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1509,(R (R (R Z7039 u10 10) u71 71) u74 74),Z1509,Z1509⟩,Z2574,Z3579⟩,⟨⟨Z807,(R (R Z6198 u10 10) u74 74),Z807,Z807⟩,⟨Z1765,(R (R Z7174 u10 10) u74 74),Z1765,Z1765⟩,Z2804,Z3837⟩,⟨⟨Z1029,(R (R Z6750 u10 10) u74 74),Z1029,Z1029⟩,⟨Z2170,Z7309,Z2170,Z2170⟩,(R u121 Z3132 121),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5196,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1378 91),Z6931,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2438,Z7782,Z2438,Z2438⟩,Z3339⟩,⟨⟨(R Z696 u10 10),(R (R Z5847 u56 56) u120 120),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1538,(R Z7067 u71 71),Z1538,Z1538⟩,Z2627,Z3645⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6366,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1879 37),(R (R Z7198 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2931 121),Z3888⟩,⟨⟨(R u24 (R u21 Z1097 21) 24),Z6777,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u44 Z2239 44),Z7383,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3180,(R (R Z4851 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4888 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z6857,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2335,Z7464,Z2335,Z2335⟩,Z3219⟩,⟨⟨(R u91 Z550 91),(R (R Z5412 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z6990,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2469,Z7835,Z2469,Z2469⟩,Z3443⟩,⟨⟨Z732,(R Z6030 u71 71),Z732,Z732⟩,⟨(R u91 Z1586 91),(R Z7124 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2695 u120 120),Z3749⟩,⟨⟨Z927,Z6680,Z927,Z927⟩,⟨(R u37 Z1971 37),(R (R Z7259 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2974 121),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5005,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1206 24),Z6883,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2376,Z7520,Z2376,Z2376⟩,Z3267⟩,⟨⟨Z618,(R (R Z5538 u56 56) u120 120),Z618,Z618⟩,⟨(R Z1494 u85 85),Z7026,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2529 121),Z3524⟩,⟨⟨Z781,(R Z6134 u71 71),Z781,Z781⟩,⟨Z1651,(R Z7159 u71 71),Z1651,Z1651⟩,(R (R Z2777 u38 38) u56 56),Z3811⟩,⟨⟨(R u91 Z980 91),(R Z6734 u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2102 121),(R (R Z7282 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5084 u56 56) u120 120),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1318,(R (R Z6908 u10 10) u74 74),Z1318,Z1318⟩,⟨Z2411,Z7566,Z2411,Z2411⟩,Z3306⟩,⟨⟨Z671,Z5736,Z671,Z671⟩,⟨Z1515,(R (R (R Z7047 u10 10) u71 71) u74 74),Z1515,Z1515⟩,(R Z2588 u98 98),Z3596⟩,⟨⟨Z815,(R (R Z6214 u10 10) u74 74),Z815,Z815⟩,⟨(R u100 Z1799 100),(R (R Z7182 u10 10) u74 74),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2830 u56 56),Z3860⟩,⟨⟨(R Z1037 u88 88),(R (R Z6758 u10 10) u74 74),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2214,Z7315,Z2214,Z2214⟩,(R u121 Z3142 121),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5210,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u91 Z1383 91),Z6938,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2442 44),Z7788,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3357⟩,⟨⟨Z705,(R (R Z5870 u56 56) u120 120),Z705,Z705⟩,⟨Z1542,(R Z7076 u71 71),Z1542,Z1542⟩,Z2642,Z3663⟩,⟨⟨(R Z878 u85 85),Z6398,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1891 101),(R (R Z7206 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2935 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u21 Z1101 21),Z6787,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z2278 37),Z7388,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3193,(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z6869,Z1148,Z1148⟩,⟨Z2348,Z7475,Z2348,Z2348⟩,Z3245⟩,⟨⟨(R u91 Z558 91),Z5431,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z7006,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2476,Z7840,Z2476,Z2476⟩,Z3452⟩,⟨⟨Z753,Z6066,Z753,Z753⟩,⟨(R u91 Z1596 91),(R Z7140 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 Z2712 37),Z3754⟩,⟨⟨Z931,(R (R Z6714 u10 10) u74 74),Z931,Z931⟩,⟨Z2011,(R (R Z7263 u10 10) u74 74),Z2011,Z2011⟩,(R u121 Z2978 121),(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5026,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z6890 u71 71),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2380,Z7536,Z2380,Z2380⟩,Z3276⟩,⟨⟨(R Z642 u5 5),Z5587,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1499 u85 85),Z7030,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u34 Z2547 34),Z3547⟩,⟨⟨Z789,(R Z6154 u71 71),Z789,Z789⟩,⟨(R Z1656 u88 88),(R Z7164 u71 71),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2796,Z3818⟩,⟨⟨(R u24 Z995 24),(R Z6742 u71 71),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2117,(R (R Z7287 u10 10) u74 74),Z2117,Z2117⟩,Z3100,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5127,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1351,(R (R Z6913 u10 10) u74 74),Z1351,Z1351⟩,⟨(R Z2429 u103 103),Z7719,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R Z3314 u120 120)⟩,⟨⟨Z679,Z5789,Z679,Z679⟩,⟨Z1524,(R (R (R Z7051 u10 10) u71 71) u74 74),Z1524,Z1524⟩,(R Z2593 u98 98),Z3620⟩,⟨⟨(R Z824 u72 72),(R (R Z6230 u10 10) u74 74),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u100 Z1851 100),(R (R Z7186 u10 10) u74 74),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2850,Z3873⟩,⟨⟨(R u21 Z1044 21),(R (R Z6762 u10 10) u74 74),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2224 44),Z7349,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3150 121),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z5282,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),Z6943,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2446 44),Z7803,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3375⟩,⟨⟨Z712,(R (R Z5962 u10 10) u74 74),Z712,Z712⟩,⟨Z1549,(R Z7081 u71 71),Z1549,Z1549⟩,Z2651,Z3689⟩,⟨⟨Z906,Z6578,Z906,Z906⟩,⟨(R u101 Z1933 101),(R (R Z7211 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2941 121),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u24 Z1106 24),Z6795,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z2291 37),Z7405,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3199,(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4903 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1164 21),Z6874,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2354 u38 38),Z7480,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3257⟩,⟨⟨(R u44 Z583 44),Z5447,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1446,Z7011,Z1446,Z1446⟩,⟨(R Z2483 u108 108),Z7846,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3472⟩,⟨⟨(R Z771 u71 71),Z6098,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u24 Z1620 24),(R Z7144 u71 71),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u101 Z2732 101),Z3776⟩,⟨⟨Z935,Z6723,Z935,Z935⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7268 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2982 121),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5039,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6896 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2388,Z7543,Z2388,Z2388⟩,Z3291⟩,⟨⟨Z650,Z5606,Z650,Z650⟩,⟨Z1504,Z7035,Z1504,Z1504⟩,(R u34 Z2560 34),Z3569⟩,⟨⟨(R Z801 u8 8),(R (R Z6170 u10 10) u74 74),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z7168 u71 71),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R Z2800 u120 120),Z3824⟩,⟨⟨(R u24 Z1008 24),(R Z6746 u71 71),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7291 u10 10) u74 74),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z3106 57),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z5174 u56 56) u120 120),Z247,Z247⟩,⟨(R Z1357 u74 74),Z6918,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2434 u103 103),Z7771,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3319⟩,⟨⟨Z686,Z5800,Z686,Z686⟩,⟨Z1534,(R Z7060 u71 71),Z1534,Z1534⟩,Z2618,Z3637⟩,⟨⟨(R Z828 u72 72),Z6294,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R Z7193 u10 10) u74 74),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,(R (R Z2857 u103 103) u120 120),Z3879⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6773,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2230 44),Z7372,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3172,(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z429 u10 10),(R (R Z5348 u56 56) u120 120),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1393 91),Z6953,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2450,Z7807,Z2450,Z2450⟩,Z3382⟩,⟨⟨(R Z719 u74 74),Z5986,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1564 27),(R Z7089 u71 71),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u100 Z2676 100),Z3694⟩,⟨⟨Z916,Z6606,Z916,Z916⟩,⟨(R u101 Z1940 101),(R (R Z7240 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2946,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u24 Z1110 24),Z6803,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z2311 101),Z7440,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3203,(R (R Z4876 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24504 ok24504)
