import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s41580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 7305757414586021543962) (lf 57349)) (node (lf 15503515811) (lf 136354475212896) (lf 15503515811) (lf 15503515811)) (node (lf 15302459524) (lf 9150539918246993887276) (lf 15302459524) (lf 15302459524)) (node (lf 132507192090855) (lf 1071965574978715718) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1206988891270258698) (lf 3449251) (lf 6936768495413189017636) (lf 1206988891270258698)) (node (lf 8781505959783715618958) (lf 8855247886883911794712) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134155184283858) (lf 1080987069293920352) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056371) (lf 1153009474127265800) (lf 2056371) (lf 2056371))) (node (node (lf 120407194820755) (lf 1117024657037197379) (lf 8707800060372300988486) (lf 120407194820755)) (node (lf 2023575) (lf 7084333436405832597532) (lf 2023575) (lf 2023575)) (node (lf 8523571231) (lf 135802974158856) (lf 8523571231) (lf 8523571231)) (node (lf 141304224719037) (lf 6936696424625011425292) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 8855274917277769089064) (lf 103915996946589) (lf 103915996946589)) (node (lf 1108016365720846502) (lf 16577200160) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141303956250817) (lf 8781370833098833657870) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1204357) (lf 3293511) (lf 90170691190816) (lf 1204357)) (node (lf 828759099802173604) (lf 6346382606463792283672) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13960290502) (lf 9372062976718496792620) (lf 13960290502) (lf 13960290502)) (node (lf 70926084202605) (lf 1153051258992459884) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 783713206178758790) (lf 10470121500) (lf 8781641061171104284708) (lf 783713206178758790)) (node (lf 97318524526761) (lf 1117002668952191000) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967253) (lf 9150593983432754987092) (lf 8120967253) (lf 8120967253)) (node (lf 16443416757) (lf 15972810760) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237069837) (lf 13423018008) (lf 9445795936206219739228) (lf 51129237069837)) (node (lf 16711622825) (lf 1117002669220626460) (lf 16711622825) (lf 16711622825)) (node (lf 6510223393) (lf 1112477078286237708) (lf 6510223393) (lf 6510223393)) (node (lf 8658083951) (lf 96766418878476) (lf 8658083951) (lf 8658083951))) (node (node (lf 123705863954585) (lf 105564793733166) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 8265096200508301541416) (lf 12953575599) (lf 12953575599)) (node (lf 1621361843396968488) (lf 16577232932) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3260681) (lf 129751902421006) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3178845) (lf 140748226822176) (lf 11074117765)) (node (lf 59927477723149) (lf 900806797093486616) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731143) (lf 8486511179185817124916) (lf 7449731143) (lf 7449731143)) (node (lf 8657969201) (lf 693632409685573640) (lf 8657969201) (lf 8657969201))) (node (node (lf 10268893331) (lf 864774700667502616) (lf 140750105870396) (lf 10268893331)) (node (lf 1466419) (lf 8855446045267516456984) (lf 1466419) (lf 1466419)) (node (lf 14698569883) (lf 9298240000213807661152) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 1062963868517138440) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 105563585773596) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 9372062967922403770396) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589652176) (lf 1153019920293822476) (lf 140752589652176) (lf 140752589652176)) (node (lf 70927023808609) (lf 8781496932788888633356) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1017911383462019235) (lf 125356808634426) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268288241712) (lf 9150611973642008690728) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429788193594314408036) (lf 16577511494) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227925) (lf 9445669792535699652622) (lf 3227925) (lf 3227925)))) (node (node (node (lf 891803995751956615) (lf 3309929) (lf 8781587015776552484896) (lf 891803995751956615)) (node (lf 8707709976289488437388) (lf 900814493674995736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16107962577) (lf 8855446067257749012544) (lf 16107962577) (lf 16107962577)) (node (lf 9445818464107209818288) (lf 846761396367736840) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101165808427158) (lf 1008911878976176192) (lf 8117414165925346115632) (lf 101165808427158)) (node (lf 1098979476296319140) (lf 6641539521041959993372) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766813) (lf 135799081369608) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492573) (lf 8707502790911056789516) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214846479) (lf 131951999451166) (lf 2214846479) (lf 2214846479)) (node (lf 95509714830349899516968988) (lf 8412490009113151242280) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15906676963) (lf 1062947927880466446) (lf 15906676963) (lf 15906676963)) (node (lf 116061638510497148122693696) (lf 6051225688587089690638) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 125905692598437) (lf 16107765872) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695649) (lf 8855247897879028072492) (lf 141300197695649) (lf 141300197695649)) (node (lf 1080994218402152620) (lf 936845484885434416) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3260709) (lf 8707601877799440515098) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548869) (lf 3391803) (lf 8707755000186771390490) (lf 548869)) (node (lf 8486285992611741450374) (lf 136354743648356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664488512300269574) (lf 8486511174787770613804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507192058031) (lf 1062963873282097232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 94567463469188) (lf 3391869) (lf 8707655926492527198244) (lf 94567463469188)) (node (lf 35737416622125) (lf 8264979098121896673304) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839052823) (lf 1117018065336205412) (lf 5839052823) (lf 5839052823)) (node (lf 9224480056518695862450) (lf 891802890870751240) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539944263818) (lf 1144050654123114616) (lf 8781641079862801956934) (lf 8043618172539944263818)) (node (lf 4362543145) (lf 8855247889082935050268) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932333449246) (lf 129754385448968) (lf 12913288357932333449246) (lf 12913288357932333449246)) (node (lf 139104664527069) (lf 8707583855704349605900) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53328528793625) (lf 102266124582956) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084401006900703232156) (lf 9150449844055423057960) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7584145509) (lf 891811143248035872) (lf 7584145509) (lf 7584145509)) (node (lf 9482770506747171700928) (lf 6936714440123032567822) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1335431) (lf 3244363) (lf 7674584212968361459744) (lf 1335431)) (node (lf 101166882300070) (lf 7822122132363240767512) (lf 101166882300070) (lf 101166882300070)) (node (lf 876611) (lf 8486529190285791756334) (lf 876611) (lf 876611)) (node (lf 7584211025) (lf 693631310173929480) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161240211) (lf 11678081070) (lf 103365904662576) (lf 14161240211)) (node (lf 132503030849705) (lf 8486457120597125791768) (lf 132503030849705) (lf 132503030849705)) (node (lf 1549304248956272724) (lf 9150593984532266614870) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 974951) (lf 990888681219162120) (lf 974951) (lf 974951))) (node (node (lf 6241394717) (lf 125354526933016) (lf 6241394717) (lf 6241394717)) (node (lf 94905178124558541550665754) (lf 8855446047466539712540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321697) (lf 846775145632071692) (lf 6510321697) (lf 6510321697)) (node (lf 141304358887615) (lf 120955675049996) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454621) (lf 136351119769646) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 8265105207707556298792) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 891811143516471332) (lf 7449976939) (lf 7449976939)) (node (lf 3195149) (lf 7305703364793423233038) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3293533) (lf 8707655924293503942688) (lf 1006706695)) (node (lf 103915728511117) (lf 9150296712871999160344) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731087) (lf 9150666023434607001652) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107217) (lf 792711602964119560) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 774704907143184412) (lf 130855172161606) (lf 10671546515)) (node (lf 417811) (lf 8486529178191163850776) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 9372081019704308629600) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 1071977664975962120) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 125354795368476) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064438813) (lf 8264916051025648255006) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589553824) (lf 806232303759261710) (lf 140752589553824) (lf 140752589553824)) (node (lf 70927023611969) (lf 8781541968785162420236) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88253503491431971867082756) (lf 13423345728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744829) (lf 9298194933431208296488) (lf 141300197744829) (lf 141300197744829)) (node (lf 13429788193594314358828) (lf 16577593424) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195163) (lf 8781713106670514438158) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972292462395396) (lf 3244397) (lf 9445723845626832846880) (lf 1188972292462395396)) (node (lf 61026184060943) (lf 8412490000317058220056) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698586323) (lf 9150620994035402981440) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 1062934181702746120) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165808427158) (lf 1144019867797536832) (lf 8707755012281399296048) (lf 101165808427158)) (node (lf 1564857) (lf 7084306414808068325404) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 135800021008392) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419804) (lf 84671790792716) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521357615247) (lf 95668786282536) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 9297933724652820332584) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081079461) (lf 1153057303823384590) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002337) (lf 7305604285601620901902) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229502117) (lf 117661971955796) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545760) (lf 8855274919476792344620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 1062946276330856496) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 108861986488346) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 8707800036183045177370) (lf 548871)) (node (lf 26940786647049) (lf 136355548954736) (lf 26940786647049) (lf 26940786647049)) (node (lf 127007083520135) (lf 9371954890327439704108) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203773452463) (lf 1153035865829670992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593097067773902854) (lf 3359103) (lf 8707709969688055742500) (lf 9961593097067773902854)) (node (lf 62126769446959) (lf 8855301930079440338968) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 1135043458961997944) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 1071946878649925640) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214830107) (lf 85772107743256) (lf 9445804931310846591046) (lf 2214830107)) (node (lf 12953526453) (lf 9297996768450533867548) (lf 12953526453) (lf 12953526453)) (node (lf 794717) (lf 135805658841096) (lf 794717) (lf 794717)) (node (lf 9445872513900345131228) (lf 6493992581253686394892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10625756950164884652056) (lf 123156845821996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298010295745849426076) (lf 1008916278968844328) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7584145449) (lf 1112510064977739808) (lf 7584145449) (lf 7584145449)) (node (lf 9482761497348356702400) (lf 8707601871202370748430) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 729663413244969092) (lf 3211601) (lf 9445471644047699640352) (lf 729663413244969092)) (node (lf 26941055082509) (lf 8486204919017992585240) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794187) (lf 8855274923874838855732) (lf 1794187) (lf 1794187)) (node (lf 62129856716849) (lf 792710503452475400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836931263069306884) (lf 15033524320) (lf 129754184122416) (lf 10182836931263069306884)) (node (lf 132504104607917) (lf 9371900836136794882072) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549304248956256280) (lf 9150621006130030886998) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2023655) (lf 990895278289027080) (lf 2023655) (lf 2023655))) (node (node (lf 4093878285) (lf 138548666662936) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065261234) (lf 8855464061865049227292) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838161) (lf 936847138179645452) (lf 8657838161) (lf 8657838161)) (node (lf 1153061708850118846) (lf 7305703363693911605260) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8265006124671624773784) (lf 105565196386356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 8412724196293774934056) (lf 17114325151) (lf 17114325151)) (node (lf 15906726115) (lf 1062947929356861476) (lf 15906726115) (lf 15906726115)) (node (lf 3326221) (lf 7305757407988951777294) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543626759) (lf 3244383) (lf 8707709967489032486944) (lf 1543626759)) (node (lf 130304812884133) (lf 7822176175558769311768) (lf 130304812884133) (lf 130304812884133)) (node (lf 184725470322766) (lf 8265006138411358617658) (lf 184725470322766) (lf 184725470322766)) (node (lf 132507191877809) (lf 990869989521211400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429642887) (lf 1116978478823964700) (lf 130855843250256) (lf 14429642887)) (node (lf 1466515) (lf 8855473066865280729112) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 9298240002412830916708) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598971) (lf 1153052355081388040) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224602) (lf 139648446742556) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977629) (lf 9371909846634584522782) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789603) (lf 12013649934) (lf 15369789603) (lf 15369789603)) (node (lf 70926889525345) (lf 8781587004781436207116) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88255274414894044227608580) (lf 125357211287616) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557171377) (lf 9372026945722454507560) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104127639781) (lf 15972810803) (lf 139104127639781) (lf 139104127639781)) (node (lf 3326235) (lf 6936696432321592819738) (lf 3326235) (lf 3326235)))) (node (node (node (lf 122891) (lf 3162479) (lf 96768029491236) (lf 122891)) (node (lf 131404458762415) (lf 9371720692151699734552) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 9298276011418640646208) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 10737680392) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 1008923973604081750) (lf 8781587024572645507120) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 8855193845887406506012) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703452) (lf 417800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792886373586534460) (lf 7674539165976971395084) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87421577519247) (lf 13423149096) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 8412499016312405999656) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 846775146571595802) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 6051252710184853962766) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8412526037914533249156) (lf 123159664394326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 9298023798844391161900) (lf 581699) (lf 581699)) (node (lf 69826572574767) (lf 891816092325429308) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260721) (lf 130852219371546) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 8781641055673546145818) (lf 548899)) (node (lf 3288670217) (lf 139654620758136) (lf 3288670217) (lf 3288670217)) (node (lf 126457260597382) (lf 9150620983040286703660) (lf 126457260597382) (lf 126457260597382)) (node (lf 1144046262788341934) (lf 1071977665580089436) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96217938911367) (lf 3211649) (lf 9445624768634053771300) (lf 96217938911367)) (node (lf 62126769446953) (lf 1008916277895102488) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167513) (lf 8486466160781729382484) (lf 5839167513) (lf 5839167513)) (node (lf 16980549845) (lf 13288128520) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946378253) (lf 95667712540696) (lf 8781713142954398154832) (lf 1946378253)) (node (lf 12953526441) (lf 9298023790048298139676) (lf 12953526441) (lf 12953526441)) (node (lf 794705) (lf 1112467182681440268) (lf 794705) (lf 794705)) (node (lf 9335178535360133824700) (lf 8117306059743079727116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357631641) (lf 136350985551916) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 1117002670025932840) (lf 4362592287) (lf 4362592287)) (node (lf 8120999977) (lf 1112519960582537248) (lf 8120999977) (lf 8120999977)) (node (lf 3383707) (lf 103363622961166) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 114359947362336) (lf 2483101701)) (node (lf 59926672416781) (lf 9371648634557661675544) (lf 59926672416781) (lf 59926672416781)) (node (lf 663631) (lf 8855301945472603127860) (lf 663631) (lf 663631)) (node (lf 70926084186193) (lf 990868890009567240) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10182981059645553131524) (lf 16644137080) (lf 114361826410556) (lf 10182981059645553131524)) (node (lf 1080961229026328744) (lf 9150548914451132366872) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 745499) (lf 9372062999808240975958) (lf 745499) (lf 745499)) (node (lf 991289) (lf 1062958370958917640) (lf 991289) (lf 991289))) (node (node (lf 88521223397517) (lf 94568469331996) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 9150666010240467468316) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 1062947927746248716) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841393) (lf 8781442889593360089100) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6644080675) (lf 136351522422836) (lf 6644080675) (lf 6644080675)) (node (lf 35738221944865) (lf 9298167911833444024360) (lf 35738221944865) (lf 35738221944865)) (node (lf 1126030764565946594) (lf 12013928496) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260687) (lf 8707754993589701623822) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208351879) (lf 3408231) (lf 8781541979780278698016) (lf 11208351879)) (node (lf 1062952877965025444) (lf 8486258962213521129496) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 132506252353737) (lf 9298239979323086733370) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 720660604922314760) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797321) (lf 1008893187278503966) (lf 140752253354076) (lf 2214797321)) (node (lf 103916265447589) (lf 9372026936926361485336) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218715) (lf 9298276037806919712880) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 78074720927756) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022454287) (lf 98966650126366) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 7084324435803647606824) (lf 33538661785629) (lf 33538661785629)) (node (lf 1053968771944571042) (lf 891811142040076302) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70926621089857) (lf 9445723834631716569100) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 99517413499043) (lf 139650862661696) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197728433) (lf 900815594528817196) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507057823917) (lf 846775148047990832) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277089) (lf 6493992588950267789338) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1269899) (lf 3482023) (lf 120957285662756) (lf 1269899)) (node (lf 855780697969049742) (lf 900818891721572376) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7852499029) (lf 1035945575461994582) (lf 7852499029) (lf 7852499029)) (node (lf 2023635) (lf 936836688792256520) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 1144037459110920203) (lf 8117459208518689669180) (lf 120407194837147)) (node (lf 1564823) (lf 7084324429206577840156) (lf 1564823) (lf 1564823)) (node (lf 6510272543) (lf 98418102239240) (lf 6510272543) (lf 6510272543)) (node (lf 139105067180221) (lf 9445426597056309575692) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 855771900802187414) (lf 125355600674856) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472885) (lf 7084360464600666636328) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563297027211302) (lf 990890334647713818) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224686305) (lf 7305631307199385174030) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745435815) (lf 139652339056726) (lf 11745435815) (lf 11745435815)) (node (lf 15369576581) (lf 1080973873275338796) (lf 15369576581) (lf 15369576581)) (node (lf 110620845065368920025317422) (lf 1112503470458011718) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424565) (lf 7674638252865355120666) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 8117414153830718210074) (lf 90117)) (node (lf 11745419399) (lf 138553498501216) (lf 11745419399) (lf 11745419399)) (node (lf 15302557828) (lf 8265105209906579554348) (lf 15302557828) (lf 15302557828)) (node (lf 140203907735787) (lf 1153030368271532102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 7305703376888051138596) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 9297969744653746339864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1117015866312949856) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 11006148616) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 1135039056821846128) (lf 8781587036667273412678) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 8855220867485170778140) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8523538463) (lf 114361222430728) (lf 8523538463) (lf 8523538463)) (node (lf 141304224653533) (lf 7305631306099873546252) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18144022470681) (lf 139649252048936) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 9297996775047603634216) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108012517094375590) (lf 1112485875721568288) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141303956119745) (lf 9445453619753585475598) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335429) (lf 3342663) (lf 6493992592248802672672) (lf 1335429)) (node (lf 828759099802173604) (lf 6641530511643681980440) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 745551) (lf 1026930677881012270) (lf 745551) (lf 745551)) (node (lf 62129856946257) (lf 1153057310131617900) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 10604339230) (lf 9445723847825856102436) (lf 1204243)) (node (lf 106114751783085) (lf 1144024266716463128) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510256153) (lf 9150611997831264501844) (lf 6510256153) (lf 6510256153)) (node (lf 9298276040562678857908) (lf 17180917768) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569883) (lf 116558433779736) (lf 9445804943405474496604) (lf 51131384569883)) (node (lf 16711622809) (lf 8265105201110486532124) (lf 16711622809) (lf 16711622809)) (node (lf 8657838113) (lf 806234502648332300) (lf 8657838113) (lf 8657838113)) (node (lf 8658083903) (lf 103363488743436) (lf 8658083903) (lf 8658083903))) (node (node (lf 123708011454623) (lf 123156980039726) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 8486457129393218813992) (lf 12953575583) (lf 12953575583)) (node (lf 1621361844068073512) (lf 806241101328810020) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3293449) (lf 130851414065166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3195229) (lf 7305703374689027883040) (lf 1155205)) (node (lf 103915728511141) (lf 7822131139562495524888) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302181903) (lf 9298167918430513791028) (lf 5302181903) (lf 5302181903)) (node (lf 7583965233) (lf 720654007852449800) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671562903) (lf 1008889888743620632) (lf 114362497499206) (lf 10671562903)) (node (lf 434227) (lf 9150593950447406153752) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 9372026976508780085344) (lf 16846119067) (lf 16846119067)) (node (lf 136905708437688) (lf 1071971067906097160) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121508719730843) (lf 116558702215196) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 9372080982320913285148) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709823778976) (lf 1153057303689166860) (lf 123709823778976) (lf 123709823778976)) (node (lf 70927023808577) (lf 7674737324360576057356) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 9371972902526925963304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429734148749317144620) (lf 13959299123) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277077) (lf 8707854072781503954958) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666164743) (lf 3342697) (lf 9445669802431304302624) (lf 22541666164743)) (node (lf 1433647) (lf 7822194189957278826520) (lf 1433647) (lf 1433647)) (node (lf 131956429430984) (lf 9150593972437638709312) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153054011731607728) (lf 891797393312530440) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10738671766) (lf 1080969473014235200) (lf 8707709976285125509168) (lf 10738671766)) (node (lf 1098981675319574692) (lf 8855148809891132719132) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218709) (lf 98415820259336) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 8781289767206029213708) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080595983) (lf 138549069316126) (lf 2080595983) (lf 2080595983)) (node (lf 106115557187765) (lf 8486276985408123666472) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 1112518859862933518) (lf 130307497681061) (lf 130307497681061)) (node (lf 116061638510494949099438144) (lf 84671925010446) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 125906229469349) (lf 16644636792) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197630113) (lf 9297969755648862617644) (lf 141300197630113) (lf 141300197630113)) (node (lf 1135039063399415980) (lf 936847140595564592) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3309861) (lf 9445471640749164757018) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3326269) (lf 8781541976481743814682) (lf 90119)) (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (node (lf 12027736546106338197510) (lf 8855446056262632734764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735727) (lf 1112518864292118608) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 94568470126730) (lf 3416479) (lf 8781442902787499622436) (lf 94568470126730)) (node (lf 62125695688749) (lf 8855274908481676066840) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 1080990367828803686) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 936838887815544840) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618171440365453450) (lf 1144050653250650179) (lf 9445723866517553774662) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 9297969746852769595420) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357932333383710) (lf 130849266098184) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 139104664527037) (lf 8781370831999322030092) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53330676293663) (lf 105564659515436) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 9298023796645367906344) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121016421) (lf 1112497970349654048) (lf 8121016421) (lf 8121016421)) (node (lf 9482770506747171569856) (lf 7305649321597894688782) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1204363) (lf 3260747) (lf 8117306070738196004896) (lf 1204363)) (node (lf 101166882300068) (lf 7895909108658213191704) (lf 101166882300068) (lf 101166882300068)) (node (lf 876635) (lf 9150611976940543574062) (lf 876635) (lf 876635)) (node (lf 7584210993) (lf 720652908340805640) (lf 7584210993) (lf 7584210993))) (node (node (lf 945853788618670227) (lf 12080734260) (lf 108863462883376) (lf 945853788618670227)) (node (lf 132504104607919) (lf 8855392002071987912728) (lf 132504104607919) (lf 132504104607919)) (node (lf 1549291054145634328) (lf 9371954913417183887446) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 974935) (lf 1062946276330831880) (lf 974935) (lf 974935))) (node (node (lf 33537319477261) (lf 126454038577176) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559963) (lf 9150593952646429409308) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010313297) (lf 1112492471449255948) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153061709118619886) (lf 129751768203276) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 123708011454617) (lf 138550143057966) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 8486466136592473571368) (lf 17114325179) (lf 17114325179)) (node (lf 7315742819) (lf 1112497970618089508) (lf 7315742819) (lf 7315742819)) (node (lf 3244301) (lf 7674638246268285353998) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3342685) (lf 8781442900588476366880) (lf 1543577607)) (node (lf 130304812916909) (lf 6346436649659320827928) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 9298239976024551850036) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 846754799297871880) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 109961632899100) (lf 140750776959046) (lf 14429642899)) (node (lf 1482931) (lf 8855464059666025971736) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861204) (lf 8855473108646722584676) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833147) (lf 1153042459476590600) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730829) (lf 131951865233436) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860077) (lf 9371720695450234617886) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214430625952) (lf 1112477078420455438) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926889590897) (lf 9445624755439914237964) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88255274414894044227608610) (lf 116561118134336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691323553) (lf 9371981909726180720680) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057873125) (lf 14765416540) (lf 132507057873125) (lf 132507057873125)) (node (lf 3244315) (lf 9445795893325266255886) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740061028098481635332) (lf 3260781) (lf 8781713116566119088160) (lf 9740061028098481635332)) (node (lf 11142328850567662002214) (lf 8855211858086892765208) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14295916691) (lf 9150666030031676768320) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 1071941381091704840) (lf 2023669) (lf 2023669))) (node (node (lf 12349341849) (lf 123158725222496) (lf 8781541988576371720240) (lf 12349341849)) (node (lf 1515687) (lf 900812294920142876) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 98417028366344) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419772) (lf 6493947545257412608012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105014166282395) (lf 98967321215016) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 9371720700947792756776) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906676901) (lf 806234503587856410) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002305) (lf 7674539167076483022862) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6641602578041397330052) (lf 123159530176596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595480224) (lf 9297996777246626889772) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826572574827) (lf 1062947930162167856) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178801) (lf 114359544709146) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 8781587012478017601562) (lf 155659)) (node (lf 3288670245) (lf 138554572243056) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044231) (lf 8486529189186280128556) (lf 127008023044231) (lf 127008023044231)) (node (lf 1144046262788374758) (lf 1062970470351863900) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9961593105863866925062) (lf 3383707) (lf 7674737337554715590692) (lf 9961593105863866925062)) (node (lf 35737416605737) (lf 9150449835259330035736) (lf 35737416605737) (lf 35737416605737)) (node (lf 135254360244374) (lf 1144050658216755320) (lf 135254360244374) (lf 135254360244374)) (node (lf 16712114389) (lf 1153011673150554120) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143888236557) (lf 86871619387416) (lf 8707854109065387671632) (lf 18143888236557)) (node (lf 12416622761) (lf 8265006121918684200988) (lf 12416622761) (lf 12416622761)) (node (lf 6510321745) (lf 140749501890568) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345131196) (lf 6936714439023520940044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756967207516225564) (lf 125355869110316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808193998979228) (lf 1026930677478359080) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121016361) (lf 1062947929088426016) (lf 8121016361) (lf 8121016361)) (node (lf 3162371) (lf 8781388847497343172622) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3244369) (lf 96767761055776) (lf 1089541)) (node (lf 59926672416805) (lf 8855139800492854706200) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925259) (lf 9297996781644673400884) (lf 1925259) (lf 1925259)) (node (lf 8657969261) (lf 846753699786227720) (lf 8657969261) (lf 8657969261))) (node (node (lf 10182981046451145162756) (lf 15301959780) (lf 130853695766576) (lf 10182981046451145162756)) (node (lf 132504104607913) (lf 8265105198911463276568) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794139) (lf 9371981935014948159574) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 1071960072789655560) (lf 2023639) (lf 2023639))) (node (node (lf 6241361933) (lf 139648178307096) (lf 6241361933) (lf 6241361933)) (node (lf 9224227824150620029082) (lf 9150611967044938924060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510223393) (lf 1112503466565697548) (lf 6510223393) (lf 6510223393)) (node (lf 1148555360443678910) (lf 7674638245168773726220) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1008911880453079196) (lf 123157382692916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 8486511172588747358248) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 1071955128611618852) (lf 16846266603) (lf 16846266603)) (node (lf 3162383) (lf 8117414147233648443406) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3277151) (lf 7674737335355692335136) (lf 2617368583)) (node (lf 130303739076749) (lf 7895963151853741735960) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756686) (lf 8855301948771138011194) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419347153) (lf 1062927584632881160) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7895918115861830975622) (lf 864777999202385950) (lf 140751448047696) (lf 7895918115861830975622)) (node (lf 1482805) (lf 9150620972045170425880) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 9372026978707803340900) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816747) (lf 5682236762817187397644) (lf 17114816747) (lf 17114816747))) (node (node (lf 990895282651873420) (lf 92369580261406) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 8855446048566051340318) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 16577052686) (lf 15772475619) (lf 15772475619)) (node (lf 70926889525313) (lf 9445669791436188024844) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 95119098552483) (lf 131954281152576) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557171361) (lf 9298275998224501112872) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307900350637) (lf 15973376110) (lf 130307900350637) (lf 130307900350637)) (node (lf 3178785) (lf 8117288053041151606810) (lf 3178785) (lf 3178785)))) (node (node (node (lf 221195) (lf 3260783) (lf 103365099356196) (lf 221195)) (node (lf 131403519221903) (lf 900815593186639896) (lf 131403519221903) (lf 131403519221903)) (node (lf 981902380739747986) (lf 9372062987713613070400) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007219) (lf 792721498568917000) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957988797898440714) (lf 1080981567642140758) (lf 8707854091473201627184) (lf 85232590957988797898440714)) (node (lf 1466535) (lf 9150341751067296202780) (lf 1466535) (lf 1466535)) (node (lf 1135030266232471708) (lf 1466376) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224768237) (lf 8117261023746805940236) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014032031887) (lf 116559507521576) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 9150368779262130241576) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913024071) (lf 891811142845382682) (lf 6913024071) (lf 6913024071)) (node (lf 141304224751857) (lf 87970459942926) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 954873083708735532) (lf 680003) (lf 680003)) (node (lf 69826438324271) (lf 1112497972228702268) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309873) (lf 140747824168986) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 9445723842328297963546) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 139654889193596) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575462789254) (lf 9371981911925203976236) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1144045712696983726) (lf 1153042462899437660) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86871016292486) (lf 3277185) (lf 8117504231320823922724) (lf 86871016292486)) (node (lf 11216124826914795126824) (lf 1026930676404617240) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967255) (lf 8855401042256591503444) (lf 8120967255) (lf 8120967255)) (node (lf 16980549813) (lf 13959299080) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878299) (lf 98966247473176) (lf 9445795929609149972560) (lf 4093878299)) (node (lf 12953526425) (lf 9371810766343270563868) (lf 12953526425) (lf 12953526425)) (node (lf 1056865) (lf 806229005090111500) (lf 1056865) (lf 1056865)) (node (lf 9445872510601273245884) (lf 8707601870102859120652) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 106113677910173) (lf 138550008840236) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 1135017068535447592) (lf 4228243487) (lf 4228243487)) (node (lf 8121098281) (lf 1153019921635999776) (lf 8121098281) (lf 8121098281)) (node (lf 3178761) (lf 108861181181966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3277139) (lf 120957017227296) (lf 106501)) (node (lf 33538124849165) (lf 6346391613663047041048) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 9298023803242437673012) (lf 7449747535) (lf 7449747535)) (node (lf 70926084186161) (lf 1062926485121237000) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10182981059645553180676) (lf 16912572540) (lf 120958896275516) (lf 10182981059645553180676)) (node (lf 1080969475564880044) (lf 9298122867041077215256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832853203) (lf 9150612004428334268512) (lf 14832853203) (lf 14832853203)) (node (lf 141303956283577) (lf 1071965570347876360) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638235) (lf 95667980976156) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 9298239962830412316700) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890896033) (lf 1112518859728715788) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841377) (lf 9445525676248111906828) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11208532131) (lf 138550545711156) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567473) (lf 9371954888128416448552) (lf 70922862567473) (lf 70922862567473)) (node (lf 1941613) (lf 16577331248) (lf 1941613) (lf 1941613)) (node (lf 3326223) (lf 9445624756539425865742) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355835527) (lf 3539303) (lf 9445624766435030515744) (lf 13355835527)) (node (lf 1062946280693858444) (lf 8855193843688383250456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131956429430984) (lf 1035937878343729216) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153054011731837136) (lf 738675003700232200) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 270361) (lf 1144001176099864606) (lf 130857722298476) (lf 270361)) (node (lf 846777897163571364) (lf 9298275989428408090648) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709890977949) (lf 9372063014101892137072) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 6936615359831718608908) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214846491) (lf 102265185058846) (lf 2214846491) (lf 2214846491)) (node (lf 68723570810925) (lf 900814494748737576) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1112497969141694478) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 8781713105571002810380) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125905692565667) (lf 14362935382) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197728417) (lf 6862999537914772619308) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104396091565) (lf 891811144321777712) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326241) (lf 7305649328194964455450) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155085) (lf 3359091) (lf 129753378816036) (lf 1155085)) (node (lf 1071961176731410598) (lf 7896017195049270280216) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 761941) (lf 1080981571735781462) (lf 761941) (lf 761941)) (node (lf 2023603) (lf 990879885126008840) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 1144037459983581280) (lf 8781541995173441486908) (lf 120407060603027)) (node (lf 2023615) (lf 900814493943431196) (lf 2023615) (lf 2023615)) (node (lf 8523620383) (lf 135801497583624) (lf 8523620383) (lf 8523620383)) (node (lf 139105067049149) (lf 6051252709085342334988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 855771900802187406) (lf 126455112319016) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115557073053) (lf 8855247895680004816936) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143526599) (lf 1071955127940530202) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224686273) (lf 7674566188674247294990) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11342766215) (lf 125359358771296) (lf 11342766215) (lf 11342766215)) (node (lf 15369674885) (lf 1117002670294368300) (lf 15369674885) (lf 15369674885)) (node (lf 110621361578709332567638062) (lf 990900781685899334) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3522869) (lf 8117360110635189665818) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 7674737332057157451802) (lf 155653)) (node (lf 15503581351) (lf 139653010145376) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 9150548925446248644652) (lf 1630279) (lf 1630279)) (node (lf 132507192090799) (lf 1153057307581481030) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907278172292) (lf 3219847) (lf 7674638258362913259556) (lf 774704907278172292)) (node (lf 1450033) (lf 9371756720948718764056) (lf 1450033) (lf 1450033)) (node (lf 712787) (lf 1035953272043389028) (lf 712787) (lf 712787)) (node (lf 1859763) (lf 792723697592205320) (lf 1859763) (lf 1859763))) (node (node (lf 6862900449933387776138) (lf 1144046255204073539) (lf 9445669823322025230406) (lf 6862900449933387776138)) (node (lf 1515577) (lf 6862999529118679597084) (lf 1515577) (lf 1515577)) (node (lf 12913288357932333449294) (lf 135803645329416) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 141304224653501) (lf 7674566187574735667212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 35736342749213) (lf 95669054717996) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 8265006128515753967656) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108016365720617126) (lf 846775146974248992) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141303419248833) (lf 90169483231246) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1138823) (lf 3162443) (lf 6936714450018637217824) (lf 1138823)) (node (lf 96768366002340) (lf 6862891440528599253016) (lf 96768366002340) (lf 96768366002340)) (node (lf 876623) (lf 1035937877135769646) (lf 876623) (lf 876623)) (node (lf 62129856946225) (lf 1153052358504087662) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 221203) (lf 11275427880) (lf 9445795905419894161444) (lf 221203)) (node (lf 132503030849709) (lf 7896161310237346398232) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120868889) (lf 8486511197877514797142) (lf 8120868889) (lf 8120868889)) (node (lf 991351) (lf 891809487940616200) (lf 991351) (lf 991351))) (node (node (lf 2214830093) (lf 117657945423896) (lf 9445804952201567518828) (lf 2214830093)) (node (lf 9150449853405299277976) (lf 8486466129995403804700) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510321745) (lf 12013633548) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711704186634747966) (lf 108861046964236) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 106113677893785) (lf 125356003328046) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 8855392010868080934952) (lf 17114341567) (lf 17114341567)) (node (lf 1621361844068057128) (lf 1112485875990003748) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3326217) (lf 140747018862606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3244381) (lf 7674638256163890004000) (lf 1351813)) (node (lf 97318390243469) (lf 7895918115857467949080) (lf 97318390243469) (lf 97318390243469)) (node (lf 909391) (lf 8855473082258443518004) (lf 909391) (lf 909391)) (node (lf 70926083956785) (lf 738668406630367240) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10268893319) (lf 1008889885857701912) (lf 120959567364166) (lf 10268893319)) (node (lf 483379) (lf 9298167903037351002136) (lf 483379) (lf 483379)) (node (lf 1126020867820241050) (lf 9298276029010826690656) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140754200477880) (lf 1153035862406725640) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 103914654638221) (lf 117658213859356) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 900812295054360606) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589652128) (lf 806229005224329230) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023743073) (lf 8117459182130410602508) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268019740704) (lf 8855473075661373751336) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429788193594314407980) (lf 13960110160) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326229) (lf 8781641049076476379150) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098481635332) (lf 3178861) (lf 8707854082677108604960) (lf 9740061028098481635332)) (node (lf 26941189316623) (lf 7895981166252251250712) (lf 26941189316623) (lf 26941189316623)) (node (lf 102157552558725185994768402) (lf 9298167925027583557696) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011597390000) (lf 936833390257324040) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 101165808427158) (lf 1116998270033264704) (lf 7674737344151785357360) (lf 101165808427158)) (node (lf 93696104730989123072213014) (lf 6346436651858344083484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 135799215603720) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889361469) (lf 9445372553860781031436) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2080563215) (lf 139648580960286) (lf 2080563215) (lf 2080563215)) (node (lf 106115557187757) (lf 8855211866882985787432) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789605) (lf 1071955127135223822) (lf 15369789605) (lf 15369789605)) (node (lf 116061638501487749844697152) (lf 6493947546356924235790) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 125905424130181) (lf 16913072252) (lf 125905424130181) (lf 125905424130181)) (node (lf 7121298999747529801888) (lf 7084387488397454164012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1135037413930598572) (lf 936845487502917680) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3326245) (lf 96767358402586) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 9445624763136495632410) (lf 155655)) (node (lf 22542605918217) (lf 131956831289446) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 9150593961442522431532) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407411994799) (lf 1071971072536854608) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774704907278172292) (lf 3441021) (lf 7305757420083579682852) (lf 774704907278172292)) (node (lf 35737416622121) (lf 9371783742546483036184) (lf 35737416622121) (lf 35737416622121)) (node (lf 135254360342726) (lf 1117019164847833190) (lf 135254360342726) (lf 135254360342726)) (node (lf 8389566517) (lf 990882084149297160) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 1144052853146370172) (lf 8781713137456840015942) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 7084387479601361141788) (lf 3825541145) (lf 3825541145)) (node (lf 12913288357932064948254) (lf 130853897093128) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 139104664395965) (lf 9445453618654073847820) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 53330676293657) (lf 13423181868) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 9371810772940340330536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040425) (lf 936847139521822752) (lf 6913040425) (lf 6913040425)) (node (lf 9482770506746634698944) (lf 7674584203072756809742) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1335435) (lf 3293515) (lf 8707601881097975398432) (lf 1335435)) (node (lf 1417261) (lf 8264843990133075312664) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 7084387492795500675124) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 70926084202577) (lf 738667307118723080) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 5704687641) (lf 12483387450) (lf 114361021104176) (lf 5704687641)) (node (lf 106114751766697) (lf 9150539907251877609496) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549304248285167640) (lf 9150611998930776129622) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2040055) (lf 1071953475719790600) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521677) (lf 131951596797976) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001394393243) (lf 9371954881531346681884) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555735073) (lf 891811141905858572) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099734106302) (lf 130851279847436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 864779649745649816) (lf 139649654702126) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 8855401018067335692328) (lf 12819226783) (lf 12819226783)) (node (lf 8255283307) (lf 936847139790258212) (lf 8255283307) (lf 8255283307)) (node (lf 3260685) (lf 8117360104038119899150) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3162463) (lf 7305757417884556427296) (lf 2617319431)) (node (lf 130304007577741) (lf 6641584554839210524696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271053890756686) (lf 9372026952319524274228) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419363537) (lf 891790796242665480) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546503) (lf 954848892238331932) (lf 120960238452816) (lf 10671546503)) (node (lf 1532083) (lf 9150611964845915668504) (lf 1532083) (lf 1532083)) (node (lf 12839366271999406669852) (lf 9150621013826612281444) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 1071986461069115400) (lf 16980599019) (lf 16980599019))) (node (node (lf 846764701413228684) (lf 136349911810076) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860061) (lf 8486466131094915432478) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 806234502782550030) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 8117504218126684389388) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88255274378863047984037892) (lf 117660629778496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 9150666016837537234984) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091627) (lf 16577691740) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277083) (lf 9445804900524521013262) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188972293469052932) (lf 3309933) (lf 9445795903220870905888) (lf 1188972293469052932)) (node (lf 97318524477583) (lf 9150359763266782461976) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 9298239982621621616704) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 1153006175592333320) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 136352864755832) (lf 8117504237917893689392) (lf 1269787)) (node (lf 1515671) (lf 8412471988117571960860) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329564) (lf 135800423710728) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658288700) (lf 6936669403027247153164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357582479) (lf 102265856147496) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 900815594260381736) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547813) (lf 12013748250) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969569) (lf 8707556835206096961550) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8412526040113757855906) (lf 131955623329876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933327044768) (lf 8265006130714777223212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826572574823) (lf 1112518862144634928) (lf 69826572574823) (lf 69826572574823)) (node (lf 3211569) (lf 120956614574106) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 9445669799132769419290) (lf 286739)) (node (lf 31338833158153) (lf 139654083887216) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200129735) (lf 9150611975841031946284) (lf 126458200129735) (lf 126458200129735)) (node (lf 1080995317913796782) (lf 1112518865097424988) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961593105864873598986) (lf 3408255) (lf 8117459195324550135844) (lf 9961593105864873598986)) (node (lf 62125695672361) (lf 9371810764144247308312) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510272597) (lf 8265105231896812109908) (lf 6510272597) (lf 6510272597)) (node (lf 16712114357) (lf 11811553288) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477275) (lf 92369177608216) (lf 8781641085360360095824) (lf 33537319477275)) (node (lf 12416622745) (lf 8855301932278463594524) (lf 12416622745) (lf 12416622745)) (node (lf 8657838173) (lf 140754065293320) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345000124) (lf 7305649320498383061004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10625756967207516225560) (lf 126455380754476) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592315) (lf 1035937876733116456) (lf 4362592315) (lf 4362592315)) (node (lf 8121098341) (lf 1112518861070893088) (lf 8121098341) (lf 8121098341)) (node (lf 3318163) (lf 9445471634152094990350) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3260753) (lf 103364830920736) (lf 872488965)) (node (lf 33538393350157) (lf 9150287705672744402968) (lf 33538393350157) (lf 33538393350157)) (node (lf 15705260170) (lf 8265006135112823734324) (lf 15705260170) (lf 15705260170)) (node (lf 7584194641) (lf 891789696731021320) (lf 7584194641) (lf 7584194641))) (node (node (lf 10182981059645553180690) (lf 15436177510) (lf 140749300564016) (lf 10182981059645553180690)) (node (lf 864788446912544936) (lf 8486466127796380549144) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 761947) (lf 9150666042126304673878) (lf 761947) (lf 761947)) (node (lf 2039929) (lf 936857579513495560) (lf 2039929) (lf 2039929))) (node (node (lf 6241624093) (lf 86871887822876) (lf 6241624093) (lf 6241624093)) (node (lf 1126003273486450842) (lf 8855473069064303984668) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838113) (lf 990890333708189708) (lf 8657838113) (lf 8657838113)) (node (lf 2105473) (lf 8117360102938608271372) (lf 2105473) (lf 2105473))) (node (node (lf 1008911880453079192) (lf 125356405981236) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356162593) (lf 8855446054063609479208) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040943843) (lf 1153019921904435236) (lf 16040943843) (lf 16040943843)) (node (lf 3211535) (lf 8781496933888400261134) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 8117459193125526880288) (lf 4764852231)) (node (lf 130304812884109) (lf 8264898033328603856920) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756686) (lf 9298023806540972556346) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419347121) (lf 1071934784021839880) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 109961767116830) (lf 129757136912476) (lf 1253401)) (node (lf 4094074917) (lf 9150666008041444212760) (lf 4094074917) (lf 4094074917)) (node (lf 12839492374438441811996) (lf 9150666050922397696102) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816731) (lf 5903597691702104670220) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282853224588) (lf 94568603549726) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221912093) (lf 9150666011339979096094) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 1112485874513608718) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 8707854071681992327180) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 99517145063587) (lf 136352327729216) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197728441) (lf 9372062974519473537064) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127639725) (lf 17181335680) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211553) (lf 8707583863400931000346) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155211) (lf 3285391) (lf 108862657576996) (lf 1155211)) (node (lf 131403384938639) (lf 6862999526919656341528) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1080980472224153684) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 846764694902669320) (lf 2056439) (lf 2056439))) (node (node (lf 87421711769747) (lf 1144031962425442390) (lf 8781641067768174051376) (lf 87421711769747)) (node (lf 1466519) (lf 6641602571436743295004) (lf 1466519) (lf 1466519)) (node (lf 8523620443) (lf 974856) (lf 8523620443) (lf 8523620443)) (node (lf 141304224768189) (lf 8707556834106585333772) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 7010483411371519295630) (lf 117659019165736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557138605) (lf 9371729708147047514152) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449927751) (lf 936847139119169562) (lf 7449927751) (lf 7449927751)) (node (lf 141304224751841) (lf 6493974567954688507918) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113757855876) (lf 131955757547606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369674953) (lf 963880282963492908) (lf 15369674953) (lf 15369674953)) (node (lf 69826438291503) (lf 1112510066856788028) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375413) (lf 6936768489915630878746) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 8781713113267584204826) (lf 1106053)) (node (lf 97318121824421) (lf 5829873772398985314328) (lf 97318121824421) (lf 97318121824421)) (node (lf 126458200121478) (lf 9298239971626505338924) (lf 126458200121478) (lf 126458200121478)) (node (lf 1974385) (lf 1071986465699643500) (lf 1974385) (lf 1974385))) (node (node (lf 95667109314694) (lf 3309953) (lf 8707800041680603316260) (lf 95667109314694)) (node (lf 11216124835161333678124) (lf 1035937875659374616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272537) (lf 9150548947436481200212) (lf 6510272537) (lf 6510272537)) (node (lf 16443547861) (lf 14764703752) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361947) (lf 102264782405656) (lf 9445804936808404729936) (lf 6241361947)) (node (lf 16711688377) (lf 1035937875927810076) (lf 16711688377) (lf 16711688377)) (node (lf 794657) (lf 1112473779751305228) (lf 794657) (lf 794657)) (node (lf 2089087) (lf 8781388846397831544844) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954589) (lf 139649520484396) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 1144024267790204968) (lf 8523341871) (lf 8523341871)) (node (lf 1621361844068073572) (lf 1153057305031344160) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3211529) (lf 114358739402766) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3227993) (lf 129753110380576) (lf 2483134469)) (node (lf 59927477723173) (lf 6641539518842936737816) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465167) (lf 8855392017465150701620) (lf 5436465167) (lf 5436465167)) (node (lf 62129722499121) (lf 1071933684510195720) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080579607) (lf 17046790270) (lf 129754989428796) (lf 2080579607)) (node (lf 1080969475564880040) (lf 9371909843336049639448) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846135515) (lf 9150621011627589025888) (lf 16846135515) (lf 16846135515)) (node (lf 140754200477940) (lf 1153030364848504840) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121506840682651) (lf 98966515908636) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 9372026939125384740892) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474209) (lf 1071955127001006092) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841345) (lf 7305757406889440149516) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567457) (lf 8486529186987256873000) (lf 70922862567457) (lf 70922862567457)) (node (lf 68727060930661) (lf 12617932860) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178773) (lf 8707800029585975410702) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 8117504229121800667168) (lf 13355901063)) (node (lf 1062952877965025420) (lf 9150341748868272947224) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15034097864) (lf 8265105220901695832128) (lf 15034097864) (lf 15034097864)) (node (lf 1153054011731837104) (lf 10334978056) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 204809) (lf 1008898684836642856) (lf 140753327095916) (lf 204809)) (node (lf 9002857885867424759972) (lf 9372062965723380514840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766869) (lf 9372081028500401651824) (lf 139103053766869) (lf 139103053766869)) (node (lf 9372081034554964132026) (lf 7305550241306580729868) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022421519) (lf 117658348077086) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 7822194198753371848744) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 936847138313863182) (lf 7852630117) (lf 7852630117)) (node (lf 70926084087873) (lf 9445795892225754628108) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 99517413531813) (lf 15302459492) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288670369) (lf 7084360466799689891884) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127590573) (lf 891809491229130800) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195173) (lf 7674584209669826576410) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1206980094170578948) (lf 3391859) (lf 130852890460196) (lf 1206980094170578948)) (node (lf 1071953480082833550) (lf 8412526029114077249560) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832804051) (lf 1117010368754810966) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 1062937480237678600) (lf 2056419) (lf 2056419))) (node (node (lf 120409073885339) (lf 1144037459110920259) (lf 8781641074365243818044) (lf 120409073885339)) (node (lf 1368215) (lf 8855211860285916020764) (lf 1368215) (lf 1368215)) (node (lf 8523571287) (lf 103366105989128) (lf 8523571287) (lf 8523571287)) (node (lf 141304224719085) (lf 87970325725196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 855771900802154638) (lf 131952670539816) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139101174472877) (lf 9297969753449839362088) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143297191) (lf 806234503990509600) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224555201) (lf 8117288046444081840142) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15503532199) (lf 126458870415456) (lf 15503532199) (lf 15503532199)) (node (lf 15302557896) (lf 7896161321232462676012) (lf 15302557896) (lf 15302557896)) (node (lf 110621361578709332299202606) (lf 1062958375723958342) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3359031) (lf 8707655920994969059354) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8117459189826991996954) (lf 286725)) (node (lf 15503515783) (lf 131956697071716) (lf 15503515783) (lf 15503515783)) (node (lf 12027736550504854511682) (lf 9371909854331165917228) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140203907735783) (lf 990906279244038224) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85771370446980) (lf 3375485) (lf 8117360116132747804708) (lf 85771370446980)) (node (lf 26941189365801) (lf 7896044216647034552344) (lf 26941189365801) (lf 26941189365801)) (node (lf 712775) (lf 1080989268317175908) (lf 712775) (lf 712775)) (node (lf 1728691) (lf 846766893925957640) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 1135043454868357240) (lf 8707854103567829532742) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 7084360458003596869660) (lf 4362543157) (lf 4362543157)) (node (lf 12913153246644708950046) (lf 120958292295688) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 141304224522429) (lf 8117288045344570212364) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 35736342749209) (lf 98967589650476) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905906333) (lf 8855301938875533361192) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870067985174806694) (lf 1112492472791433248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171700960) (lf 6493992582353198022670) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1204359) (lf 3195211) (lf 7305649331493499338784) (lf 1204359)) (node (lf 101166412513444) (lf 7084252369413516525592) (lf 101166412513444) (lf 101166412513444)) (node (lf 647179) (lf 1117002670428586030) (lf 647179) (lf 647179)) (node (lf 8657969263) (lf 639588113840177160) (lf 8657969263) (lf 8657969263))) (node (node (lf 10403111059) (lf 11543863340) (lf 9445804912619148918820) (lf 10403111059)) (node (lf 106114751783081) (lf 8265096191712208519192) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967193) (lf 8855446079352376918102) (lf 8120967193) (lf 8120967193)) (node (lf 1040503) (lf 936845484885409800) (lf 1040503) (lf 1040503))) (node (node (lf 4093911069) (lf 123155503644696) (lf 4093911069) (lf 4093911069)) (node (lf 11585104751533025091634) (lf 9298122869240100470812) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8657838173) (lf 16577036300) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 114358605185036) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863938201) (lf 131953073193006) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 9150539916047970631720) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 846775147242684452) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 6936768483318561112078) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3277149) (lf 8117360113933724549152) (lf 1105927)) (node (lf 130304007577765) (lf 8264852997332330070040) (lf 130304007577765) (lf 130304007577765)) (node (lf 647183) (lf 9298194940028278063156) (lf 647183) (lf 647183)) (node (lf 141303419363565) (lf 9529573384) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429659287) (lf 1080947482781679640) (lf 129755660517446) (lf 14429659287)) (node (lf 417827) (lf 9371954879332323426328) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 9372063005305799114848) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1062970465587003400) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 7895981169550786134046) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214430625952) (lf 1112473779885522958) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023743041) (lf 8707754992490189996044) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528894308389) (lf 138550948364346) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421857) (lf 9150620980841263448104) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788191944845590572) (lf 13959618640) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162395) (lf 9445723835731228196878) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188963496369373188) (lf 3195245) (lf 8781641058972081029152) (lf 1188963496369373188)) (node (lf 34637904994319) (lf 8264916047727113371672) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 9371954901322555981888) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 990876586591076360) (lf 1007733) (lf 1007733))) (node (node (lf 12349284502) (lf 1135012668542779456) (lf 8117459201921619902512) (lf 12349284502)) (node (lf 1515699) (lf 6420223628153316507676) (lf 1515699) (lf 1515699)) (node (lf 139103322218653) (lf 98416625664008) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 5903651734897633214476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357615255) (lf 94569274638376) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187741) (lf 9150359772062875484200) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443613413) (lf 1153019920428040206) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002361) (lf 6936669404126758780942) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517413499013) (lf 17047289982) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 8264979109117012951084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1135039063399366828) (lf 1112503468981616688) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3440943) (lf 103364428267546) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286727) (lf 3375425) (lf 8117504225823265783834) (lf 286727)) (node (lf 2751782921) (lf 136354877866086) (lf 2751782921) (lf 2751782921)) (node (lf 118210990497927) (lf 9298167914032467279916) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773485231) (lf 1112519963803762768) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 3539325) (lf 8117414159328276348964) (lf 1171471)) (node (lf 62125695688745) (lf 7896071238244798824472) (lf 62125695688745) (lf 62125695688745)) (node (lf 135254360342678) (lf 1117024662405972080) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980582645) (lf 1062939679260966920) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 1144052852273938499) (lf 9445795924111591833670) (lf 1286173)) (node (lf 8120639513) (lf 8855274910680699322396) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 130849870561288) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 90169349013516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625612834976808796184) (lf 117659287601196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401632412) (lf 963880282695057448) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121098343) (lf 990890335050367008) (lf 8121098343) (lf 8121098343)) (node (lf 9482770504547611443392) (lf 8117306060842591354894) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1335443) (lf 3178833) (lf 8781388857392947822624) (lf 1335443)) (node (lf 33538393350181) (lf 8412417942723020161048) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925339) (lf 8264979113515059462196) (lf 1925339) (lf 1925339)) (node (lf 70926084202545) (lf 9395339272) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5704687645) (lf 12886040640) (lf 120958090969136) (lf 5704687645)) (node (lf 132503030833321) (lf 9298113859841822457880) (lf 132503030833321) (lf 132503030833321)) (node (lf 1549304248956272664) (lf 8855473100950141190230) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2089207) (lf 891816085010481160) (lf 2089207) (lf 2089207))) (node (node (lf 51131384602653) (lf 136349643374616) (lf 51131384602653) (lf 51131384602653)) (node (lf 855787295844221082) (lf 8486529180390187106332) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313249) (lf 1112497969007476748) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153061709118619838) (lf 140746884644876) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1008894837821505688) (lf 102266661453876) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 9150548923247225389096) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 990890335318802468) (lf 16040960235) (lf 16040960235)) (node (lf 3293453) (lf 8707655914397899292686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3211615) (lf 8117414157129253093408) (lf 4764803079)) (node (lf 103915460010125) (lf 900812294651707416) (lf 103915460010125) (lf 103915460010125)) (node (lf 184724396580942) (lf 9298276004821570879540) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363505) (lf 936826793187459080) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429708439) (lf 963856091493089308) (lf 129756331606096) (lf 14429708439)) (node (lf 1466531) (lf 9298185917435860516888) (lf 1466531) (lf 1466531)) (node (lf 105181121531399715726983196) (lf 9150666049822886068324) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599003) (lf 1153051255569743880) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 138548935098396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977645) (lf 8855401012569777553438) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772459235) (lf 1112479277443743758) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590849) (lf 8707800028486463782924) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274414894044026257412) (lf 123158187999296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744801) (lf 9298239969427482083368) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507057873069) (lf 15839158380) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293467) (lf 87971265249306) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106507) (lf 3342701) (lf 9445804910420125663264) (lf 106507)) (node (lf 105015240155279) (lf 9297933715856727310360) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 9372026958916594040896) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 738678302235164680) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 139651399532611) (lf 8707800048277673082928) (lf 32437673631771)) (node (lf 2023609) (lf 8486258964412544385052) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520860) (lf 98417296834568) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 7305604284502109274124) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014166282383) (lf 105564391079976) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399599773) (lf 8264925063722461151272) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008066820260004) (lf 1112485875318915098) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358904001) (lf 8781343811501069385742) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8412490009117514285188) (lf 136353669906516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602263833815416992) (lf 8855301941074556616748) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856897071) (lf 1112519961656279088) (lf 62129856897071) (lf 62129856897071)) (node (lf 3244337) (lf 129752707727386) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8707854079378573721626) (lf 548883)) (node (lf 2751766537) (lf 138555109113976) (lf 2751766537) (lf 2751766537)) (node (lf 117661167575174) (lf 9371972904725949218860) (lf 117661167575174) (lf 117661167575174)) (node (lf 1144046262788374702) (lf 1071977669606621276) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 81605370723245044522893318) (lf 3441023) (lf 8781541981979301953572) (lf 81605370723245044522893318)) (node (lf 62126769446957) (lf 963880281621315608) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885333) (lf 8412679184486756958292) (lf 8120885333) (lf 8120885333)) (node (lf 16980549861) (lf 12616957960) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521691) (lf 94568200896536) (lf 9445723872015111913552) (lf 51129505521691)) (node (lf 16711622837) (lf 9150449837458353291292) (lf 16711622837) (lf 16711622837)) (node (lf 6510321697) (lf 806222408020246540) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513899808129212) (lf 7674584201973245181964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10625756967207516209176) (lf 131952938975276) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592303) (lf 1080973873006903336) (lf 4362592303) (lf 4362592303)) (node (lf 7584129065) (lf 1071955128343183392) (lf 7584129065) (lf 7584129065)) (node (lf 3547567) (lf 96766553096206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73733) (lf 3293521) (lf 108862389141536) (lf 73733)) (node (lf 59927477755949) (lf 9297861658262689251352) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465223) (lf 8486367063997741006900) (lf 5436465223) (lf 5436465223)) (node (lf 7584194609) (lf 936825693675814920) (lf 7584194609) (lf 7584194609))) (node (node (lf 10182981059645284696068) (lf 16107266160) (lf 108864268189756) (lf 10182981059645284696068)) (node (lf 8855301943827497320616) (lf 8855401009271242670104) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869851) (lf 9372026971011221946454) (lf 6241869851) (lf 6241869851)) (node (lf 1056889) (lf 990900775847247880) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569869) (lf 92369446043676) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078618) (lf 9150620974244193681436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010214945) (lf 1112510063635562508) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841401) (lf 8707655913298387664908) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1008911880453062808) (lf 131953475846196) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738222010401) (lf 9150593959243499175976) (lf 35738222010401) (lf 35738222010401)) (node (lf 16846282987) (lf 11811577904) (lf 16846282987) (lf 16846282987)) (node (lf 3244303) (lf 8117459183229922230286) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3342687) (lf 8707755003485306273824) (lf 10134610055)) (node (lf 846773498580074636) (lf 8412471985918548705304) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184725470445649) (lf 9298167921729048674362) (lf 184725470445649) (lf 184725470445649)) (node (lf 132507057660081) (lf 1152999578522468360) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910025) (lf 963857191004717086) (lf 130856648556636) (lf 1677910025)) (node (lf 93091568025198314593337380) (lf 9298239960631389061144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890978005) (lf 9372026979807314968678) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 6051171644292049518604) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 6420241649148895789096) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772442787) (lf 846775145766289422) (lf 15772442787) (lf 15772442787)) (node (lf 70926621089889) (lf 8781641047976964751372) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 125905424130211) (lf 138551351017536) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557105825) (lf 9372080988917983051816) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091621) (lf 17181892736) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244321) (lf 90170288537626) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171595) (lf 3309935) (lf 114360215797796) (lf 1171595)) (node (lf 131404458745999) (lf 7084360455804573614104) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820755) (lf 1008923977697722454) (lf 6241820755) (lf 6241820755)) (node (lf 2023651) (lf 891800691847462920) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 1117015862219309152) (lf 8781713125362212110384) (lf 102815008792731)) (node (lf 1564839) (lf 6862963500321660567580) (lf 1564839) (lf 1564839)) (node (lf 8523620439) (lf 2023432) (lf 8523620439) (lf 8523620439)) (node (lf 139105067180253) (lf 8781343810401557757964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 720663361889681550) (lf 123156577386536) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106115557138589) (lf 6862999535715749363752) (lf 106115557138589) (lf 106115557138589)) (node (lf 6912794663) (lf 1112503467505221658) (lf 6912794663) (lf 6912794663)) (node (lf 141304224751809) (lf 6936696425724523053070) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3154452519) (lf 136353804124246) (lf 3154452519) (lf 3154452519)) (node (lf 14295834757) (lf 1035937877001551916) (lf 14295834757) (lf 14295834757)) (node (lf 110621361578709332567834702) (lf 936857586157355078) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3391797) (lf 7305703371390492999706) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 9445795899922336022554) (lf 1138821)) (node (lf 101716705222821) (lf 6198808653873847435288) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399367) (lf 9372026947921477763116) (lf 14027399367) (lf 14027399367)) (node (lf 7584211053) (lf 1112519965682810988) (lf 7584211053) (lf 7584211053))) (node (node (lf 95668115988618) (lf 10201686040) (lf 8781587017975575740452) (lf 95668115988618)) (node (lf 11216124835161333661736) (lf 1080973871933161496) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120885273) (lf 8855446078252865290324) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 15838576648) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537051025421) (lf 105563317338136) (lf 8781713149551467921500) (lf 33537051025421)) (node (lf 12416524441) (lf 1080973872201596956) (lf 12416524441) (lf 12416524441)) (node (lf 8657838161) (lf 806232303625043980) (lf 8657838161) (lf 8657838161)) (node (lf 8658083963) (lf 9445471633052583362572) (lf 8658083963) (lf 8658083963))) (node (node (lf 106113677910169) (lf 98967723868206) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 7896161319033439420456) (lf 12953575611) (lf 12953575611)) (node (lf 1621357445350457384) (lf 12013830180) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3227913) (lf 120955809267726) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3277145) (lf 130852622024736) (lf 303109)) (node (lf 59926403915789) (lf 7084261376612771282968) (lf 59926403915789) (lf 59926403915789)) (node (lf 647239) (lf 9298122882434240004148) (lf 647239) (lf 647239)) (node (lf 8657969233) (lf 1152998479010824200) (lf 8657969233) (lf 8657969233))) (node (node (lf 5838725143) (lf 711652313336627224) (lf 130854501072956) (lf 5838725143)) (node (lf 1080969475564863656) (lf 8412724187497681911832) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832853147) (lf 9150666047623862812768) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 990906273405468680) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 102265050841116) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 9298275991627431346204) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345375905) (lf 1112519959240359948) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808625) (lf 8117414146134136815628) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15235080355) (lf 123157785346106) (lf 15235080355) (lf 15235080355)) (node (lf 70922862469153) (lf 8855464068462118993960) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129722662957) (lf 13289021510) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195157) (lf 8781587005880947834894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 8707800039481580060704) (lf 13356032135)) (node (lf 1062952877763625100) (lf 6641602569237720039448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16107839688) (lf 9150548936441364922432) (lf 16107839688) (lf 16107839688)) (node (lf 1085498367919390896) (lf 792718200033984520) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797321) (lf 1080956278874701864) (lf 140753461313646) (lf 2214797321)) (node (lf 1098981675520925874) (lf 9372080980121890029592) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510733455517) (lf 98415686025224) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 8117206980551277395980) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121423) (lf 123155906297886) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570745373) (lf 8264916056523206393896) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 990890333842407438) (lf 7315693605) (lf 7315693605)) (node (lf 116061638510497148659695712) (lf 9445804899425009385484) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 95119098552453) (lf 15436677222) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695665) (lf 8264952087519248678956) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135039063399416036) (lf 1112497971423395888) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227941) (lf 8117306067439661121562) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1206988890263601156) (lf 3252619) (lf 140748495257636) (lf 1206988890263601156)) (node (lf 1071961176731410574) (lf 8486313005409049673752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443482325) (lf 1144031966519083094) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 1071944679626637320) (lf 2056403) (lf 2056403))) (node (node (lf 102815008776339) (lf 1117024658312331376) (lf 8117504250012521594950) (lf 102815008776339)) (node (lf 2023591) (lf 9297933718055750565916) (lf 2023591) (lf 2023591)) (node (lf 6107619359) (lf 108863664209928) (lf 6107619359) (lf 6107619359)) (node (lf 141304224719069) (lf 6493974566855176880140) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 855771350710796430) (lf 136350717116456) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472861) (lf 7084387486198430908456) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108016365720846534) (lf 12013797408) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141303956250849) (lf 8707583856803861233678) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11745419427) (lf 131956428636256) (lf 11745419427) (lf 11745419427)) (node (lf 14228717700) (lf 8265096202707324796972) (lf 14228717700) (lf 14228717700)) (node (lf 110621361574202983892762670) (lf 1112518863621029958) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3408183) (lf 8781442897289941483546) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p41580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17128bbc035043245da90dc6df0b891fce42a87f2a43320e4425844f0846133290bc5190a36144488b408d80560084046521580de00ec092807ca42705b40b78302a3ff00ec041913b0b85473642a886ca38f0c7c07451978196123a870c6af0756471a397c6af0e5d2436190822892131b1c35387390be21c92483c2cb062a0b7a0c6c2cd031923a6326846091cf052424048e592122394473873711d123963a1874f1219238e47188e5120e1d4c47f4ff580ce1ece3d988830f35230e17682e902fd22f602488b180fe1fee3d488850f3a019a360c07f0993113c197c7b1101a20e20c6c3a9065d03be0c68079099242d445d88b10352068c46188a111460f4c1e380ef115a0b343fd8337117a19d433687370d8222e2077c07901de3f927d3c7ab00d2238643f879e916322ec26490b511a622e43a688b091a71ab48cb48b38d6e22e2362c6ad0d8913260c683db239a10cc03a88bb115a230c264819b114623841a3834b1156229c12b825d03d2177c3c088b911a622ca470c8a307b601e403b8ff502c63e9a264c8b1117610c427788a109920d3487048d387b6230c45891cd115a03bc45081a523fd22ce45d807900ea3fd41a3834b1156229c12b81dd03d222942cc88b29187473445680790352068c45088a3069a03bc7fa48c184f20814309418da42240ca0c5c88510cd061e0c588e1030e230a0c5c18d031623020c6c18d11a51dbe1d2876f07d90ca6162832891270ba4072489191262242908d211114601e403b815b02c23d92908c18123d11afe35683210d7d483e25c816301e1483617c83eca41706a41f552098f4e220c3e39207814a03c2902c81910c9480e0789201a27e1e9a8ffc4a7113d47f62338490a3f7207443f87b6917f2134441882e902b205440b888e8ff322043fc48079126201a0c5c18b117d061e0c3818d11b147e61d68278830b22840c288a29dcf01e403b80751dce058c76a4e59824239628fbc8af11721d0c45e51f583fa160a8f9c6ad0d7d47c6322863b0c5e44628aac6ad22a9477e33f8714a3b70ebc30a417b8d2e05ea8ebc07523ad463e8c791db23bd479e09a8ef28ff70eac8f347978f2e1fea8f7c6af0d961caa0c2c185115d47b603c807702ee01d47738ed302c2228a481c2cb06f20c4434d82de91c7240c3a7874b11c5240e481875911cd47ae3a588baa3d301e403b8176a3cf01e416686d7066d479677e8f29022e3ba28f1c0750562097403a802d003e0ac42ec81f104ad47862ed8716a3bf23a43ad88faa3bb1a5c38a48d38312234a171c2cb05c5476e3a0874311c1473603c82cd23994766165831105bd475e2ed825c82f7175c389417782ee0be40bd51d58322474e3d491d1910a1f528e7c69b0e2947361cf832e90f71ab434a83170d7d1e663cc887b0cd1472e218814909d947262a685828fef204444587f6a38f1b5c39747fd8f321ff417251c5840a18242c251c38d020c0a8e0c6cb0d1146fe34f82e085bb0b2c16e42e185960b828ded0b1047e3c82484c90712121cf44724327848242a213fc6c9058a0c9a13ec27d05ee09fa8ddc0c101cd46e653684a114c508260dd82088f8721d43e1471b897e041a16dc2cb05b51c5e38d866d0e2d46de5748b79068a2dfa8dac2cd0da20cd28d9c6b3018e119c24751b18d5a1a448c451af8d2e1c648d6c67d0add46ae166832ea34f1ab48d3514f8d321c621e2c397078a0b948a7880ea30b1ab48c24b8d8d6208042aa858087df19b4075c67f0901038e07582ed01c50fae1f782e907d52e265c68b850e822e228d4c7030f2213ac8d3c3210d261b0a8d2cc6719861d6466351a385d20bdc11351a198d6336439e8cdaa33f051c0218086a33b0c7c1144861808245c21efc31b033e03a21e6c3df079a0c0a3cac79510c1022603a8253008202228cdc3190452466617b83e6a32f0c743625195808610028c8c6ad2321464e03a80430111464619086c4a31f242447b874911c9462e8c582f90e61463618c831f036921762d28867110a2172301c6b30c0610d423686d5091e0be43974879848a02223f4c8790fd1462e357848f0cfe1caa115c1fd0b09089611282eb0455462619086c2a30310c40184aada3022ab455c84951585461e19186c4a30b0c8c3615183a3062ebc5db8495174d460e8c18ba9092e2e828c1c49b09422e7a8c0cadd1566125c5534add893612845524ab195ba2af424b8ab0a2ff01dc04e517d840a15342c0517b8d221af28bcc03d046245de03f9175853645ce3d488850fd945c603a8088a2df0c441f4516d8f5a45ae43a8846a2d311a434451678d2e1a228b2c039042e01a28b1c5af0869458632b84608fc721543f1515f8c9216bc2f0515d80aa456e1348092a27300f489c807f80de01fa8acc21122af013c03451558d1e1b02049c071012520664418818a2a71f74442879ca2a318942e147f585ca1fd48a7c8930ff9453606c8190a297015404951498c92117a8a3c57517ed45161d891358d9644d28a1c7a72283220c3d9513f91061f1a89ec7c9110a1ed289dc86d10aa1eba89cc1cd0f561f7e43f87dea26f157c2e151358d5e1da439751338d6207f4181513187561b5c19941e583ae0794018512fa25e33542cb8bc6a25f16242c68bcca25b07f42c0512b818e123a894c6a90d5632c2893c05d0839077e0e981df0061) (q (ReplayFast.packedGroup 6 0x3c29a2c14701154d0e370863b0b914d062af859ea67f1444266533d8d3a15ba94ec03f03a24a7405c533b8f36206420453398086021a99bc04922b520463998788901320244085335837600c2999c3e30c9e0af2998c5650ada1a22997c1330101225e3ff8896a65b0294079532b8aea102a994c5f9264f21dc41053258092019a991c03500f94c86139917ea63f121c445531d8972220298dc04901214c6611c9236a62f08e48ff531584e649c2978c0490125483e02d80a0a41301249785203a5b247fe01d807ea31701fc000809295bb1b5c1d58330913b058c43a889b801a02422fdc5a904d217ea445c0550811222602d809a910b01cc904488380de47fa440c03b240521fe21b92f290f310dc228487580e6483a438c6af2315217e03a8878901b129c56e45798d5215e2392c6a70e4903ce03980f2880f0fc4203440b87e2102a078c07301e10256038809485af0b0c16b409780e2025a048c071012110261f8840880fb01bc03e408180de0202041c06f01051b4616686d08fff22043ff480b901a202a3f2c80d0fc91f4640687d08f8b20343e247bb901a1eea412c88510491f7644287dc8cd3222c334485591162222404c88b1011213642a889c88cb21d4232483f90ea226a41ec875107d20ee43f885e905b21fc41e481d90fe2072400c8831001006e441801a9057220c438482991062132232c83b08c910b6415842c904f20a42164825904e10b2401c82d08592006412842c85cb200c17247ff90020b923c9c7ff05c9006e3c9801aa62704e4043514b888601c48a552318f02234a484c39d121147d635891f4a32f11bc8cb51c58d6247128e4c6b123911c6e03c871aa30f1ab48c3517b8d5a45ea8c4c6ad231145f6358917c84571ac4115410980f20422082c0790209042e03c810a821b01e408640a180ee0282395c6af0e550cde1668336866b0b3419a47338d5e1cca396c6af0e59041e03c8106811701d4045408580ea0212361c6ad0d851af635686bc8e631abc39840ab85a202aa16fc2cb05bd160e35885828b0f1ac42c3457f8d6215fa896c6b12259160635885808b0b1ac42c241c1859e070204dc0770135021e03a8086a2571acc895448d8d661232247c6b3091d124e35984928cf719ec91851298d4a44a2988c5fb0a1621ce439885390ea214a901c06f023202949018082a61f011423f930d8ada100a985c72119b5498625e9260a6131adc5085307890e10b42048827110a206a982c26d060521de42a8876a607108420053018e4217ea97fc2730c294bf61e5827105794bce03792f2a47301d491c52fb8b5217ea97cc5750b394bde01b92f0a5e700d497952f581ba20e403387a5901a1e92979c07d0f631ec4406883908a11ea63d488850f3a4bc606e8066a5df08fc83952ed8d2e1c4a975c53908c14ba637384d0a5cf013c91652e581be14a40cb41f5809e49120f6c1f5004607b204ec07700b209d404e52e388d21312958c1710605498625d8688902f48842e3480585ca205c40251d18f1a49843c747c9910a1f223ecd2b10fb1210e8e88842908f4ac442352e184ba07d296fc2391e454b7610c927ca5b71e7496cc8850f514b5e0f08224a5ab0efc86052d381c624b2968c03722ad4b3e01b9244a59b08e485e52cb808a100243ec03510f944c61669130a5931b5439752c78dce17125ebc035043201fc8b9829e97a72f4c5dc874117ad4b1639482770c2d4b0e44c8764813f01dc04f52c187464b040be4333859a0ea4199524581be019a211c42508461b9c922526593b2273c3a089d4813f499404f52c185da0f923e3c7c70166220c3de52bf87720a7295ec131026a3d3295dc1b3035e0c6c1f352b988ce1a22922d2450b8921f610c91568cd321f433452b7805207ba95ac0df123d4ace2ad85c2a56321d43d052af88f61332956c9d308b22722955c2192553037c93e52a782b64a9628e914ca547036c0cb52a1899a4a7e9258830a53b156c23a840290cf219c4428830a5370f9494cc2f901cd4a5e3ce87bf910a1efa3cfc87f0f3e49f294ac2f907c94a4e06e821900db00dc036829f25231e7c43f87eea51f0114201528d89d611fc945c47d24e94a2606d80b2a50f1e343c3831d07c94a1601d80371c691f0643f87c0a50707e413d5281843249fe06e927d806e01b2198c2cd06610f7e51983df162949ee0c792798f8e220c3e9527790721f6e40687daa4eb49cc21a51fd8d6647f2939c5b70b6a1a22938c077013d49be1dc8192a4db0074014825d03dd49ae05280b0a4d314ec22e519f80ea467a933c3a50e5d49963028434a4c7138421a52618d1e1c62368c6d10661497e28e80df032d497606c8064a4b72e0c19d8b7ca4b3145426852578a7e23a292ac53f08c1494e23d84d2a4a309744cb524f901a1ec2903c43d1f35109e2138423240d493643a87d8a497221442144918d661242924c53308ad491e8ec81eaa48b21ac8b584d08a6f14dc22b52438d321c4a920c12f09a148fe4238875106a115a91ec7b1101a20e422b523b80ee48e60a38086a46f00d403f523588ae0a7c919c7f3106d48c617986850b0148be0a481b6a45b00d403452098226482490a47cd90ea1f32915c2790c3548a61099178a44f487403f522584860ad2911c5c524434734424521f85a20b3c018521da2761712436c85510da) (ReplayFast.packedGroup 6 0x1f2a8dc7310e560ba433691f2aa331824a8bc2050b015456018921f03fe0c0a367c6cd0d9e10d2392c39d0e49544e00e802903e5544613b950f82de49c2a86c78f0f1a1a3c8c45499807a157ca4c550b8a761182a84c05b22fd541e3638724990b32145cc8b950b162e4a642d5070b32164c6425507991a163464448bf8872113445f8504aa0b18f443c5503887a1144a568092aa0316bc2f154ff8d961cba92cc4b524b1525e0229496a9fb192c30a54fb887618a422854a787e2529aa7cc57529e553de02794f5a65618a4a7854f38b3e1e5441054f1a94a21e2a77c3b10e6553b636f84eaa7f34fe408354eb885e1782a74c13d29cf12fc27654e5885e13b2a71c057079953869f68830a9bf14cca6a9244a9bb493c90c54db806a5366096807ca9af14cc0fa94d5a93e113aa69c14727c9534625f810aa99f238497b54cda6921e6aa65c121096e1332216c42d299345ac26553cb8bce178436693caa98f240c0f654c585d21b42a61c03b0232029403e87a70f5620643e08409289e12740595451a67e12d4a2854c18d0616e2a5fc26324e152f638185e6a9634b64a588831089d52ee27594b98b6616c4a5bc47f296b11f434454b1809e1e9c3d5881911c252c297ac03725e952ce06e80b2a963019c24e8408a95f0f8c15f54ad8f7620e2a55c159012152a6296844e8fcb1f9443754a18c6a5282a53d32b0b52209aa50c03927e621e4a4fc7a5107121fe21b94a110fd4e4601a9390a83715aca0d54978ad64c0a9e7c437006a525c9e7949ea94b2074419549f809e1e7440d949ea9474c8402c9490a943013c03e87a70f562064470949f88161644973549d8316170aa4dc0352933170c89d807ea92f00d443c9495865e01faa49c4b71049524698a827324260f7410f82b4a7d700dc9f5548f88a2480e90188308fd745043f5548d8a9a1062a45c5af0c2d52260078068a90f10848ca5153a2a60732a42c4870a0d520e10582b8a9031e940344803a39a200aa3fc55103fe0702a3ec05508860242413c81d104d51ee28e8161088e0154243850710ae51e63dd93fca893037ca2454778a0e120c20b547584d202529fbc10b27ee041a8adc44922b551ce370852f09a951c617e827aa85b50b438d546ba8d602caa37c721147151b627784ed0d321b34344546b801a019aa34c0a52845519e0a08086a8cb09348b854638b3212c2a30c83d103d517e2ab81c0a8bb119c240545b8fb20642a2cc3ef0b71503e0b08517281d515e26184c128ab15842b38688a8a7013c01b932b26ae4912a28d16b0859500601b8049248a1e743cd87c9228250029c5c7c92715513e24a8408a89b056498d544b81b200dc7fa544980925042a23c1412671511640e87ca90bf010c42f5443840215540e054418d2215baa1fc0cf092545462d491508d2f1a5c2b7543d888a2002982c09b260a45faa1dc7c5109550e624c8190a60b0eb4982543782ae026a9b2c51726c950d6131917ea867055c444543183ea50be027933b887e121c99d542d82e650ae21a810b0db20cc2a14c79d25b24c8aa13c15701414fbe01a93ef03e922160ad84b9110950961748178a847056ca10c4b901e14e4609293912489507e02b80590605507602284c309824cc4201532b88824caa958c1732561506e12381eca83312dc0ac80f1282f49e40c854158a96280aa09c02903e14a2623d9288a823058428e940fa7fa50360c8940ba49a1ee2a04c79b280f45049fe540580be0c0a9fec44727f9500e0718910a80305642138090a7ff029405953fd82c202429fdc0e31241450e048914300f94fe6278810b27ef0ea436853f58ad64da29f9c21722ad4fc606f9324a7df1e749f6d2d924294fae4709244a7d3145426553e784a6010404253e5849a022a9f1c7c10f954f86118807ea7bf058c44053dd890e4f429edc48727b315d463c53d7888e058c04a53d5890e4cfc9e093d0a7a714f427753d1888215d420353cfa5b201fa9e6c5b3279716c4344530b8d6e4c2a9e4c69f05c54f1e052811910e94f1616980b6a787102c13185710c294f0640e8844a77f121c20453bda4c21a242d98434a77717842f287030cc54ee6341848ea76f189c9dac6b70ebd4ece1058068a71b111c9c653b1805e07ba9d7c56b25954eb61188211271e4b9a9d5c31705bd4ea620591fb22954e9e91b92db24591ea63d49236a74b003c89c53a382d202829d0c5610ace0fd493084f10ba3174421a539f89821a229ced2db00fd4e6e2ef93998e12498421a5397874e1b429cad38f10f94e4e0ab934782324d1a3fdc035026603743fd807ca7234b6c03e53698b5e091c9b4538fa5b648da9c6c16301214e2e4278506a7131bf434453878e06177a9c2c21101ba01aa9c1c31327031a8416f537f849a464a9bec0450ad6100a9bdc7910f1e1b5e365873287570eac36b8732a6f315342c05377844a259a9bac09b00ae0c0a9b9c08326e31eac9b7c8e124fd4db6233848ea6d716bc9b4c64b0bc14cde2249336a6cf1f3421649078d42241a9b2c4b509994cfe25a933ea6c7493c03e53618f4e01f29afc50726bb214c40f535b8ace179434c8402838b168c0e2859ca6b31a6438a535790321e6a9aac5e509d2100a9a9c041048a02129a8c46b01554d3e052811d01e14d3636d8332a69703240668030a69345040485347814a))) (q (ReplayFast.packedGroup 6 0x1b0a16ec3170d2a0b729e1c443278559a63978612accf1944a8556658ffe1f9c13556638d424762b30c6550e0a178ab2fc3a723554a6e38785e291af13dc27d88d6881f034420791fca2e70c6c0d2929a853b0a748b98082acbb1a4c8c24873a3f64caa2fec5fd10e61412b2dc7bb10ad59661bd83ea8ec30eec3728760a90b12d4a425657825a0202b2ac14b2c7d594e0a08084aca308d409b8080a7c300f49f0564f887a012410c96008e1b1c34344564d8f562384940564b820a49c4195827a809b012c026564980b600c2b23c1310105576611795d8ac8b4cdc13487eaac87533c3db558d888e56323f5c7eb053558fe020963eac8301041279170ac7f093c042563d82524532b1dc8e110664922b1cd49f08ad58160279604ac6f016c444841702ae120c2835605ac0a21e2954c8e1255158d62999626ac67036c0c855ef80b620dcaf78877085617dab18c055265558be299844cac5b11ec255562ba53e1342b14c2732a11589ea708456ac4b5384228415d80a2057404854cda99a019ab11c15701aa06c2b10c049259d587e00e8084ac3b1c844f352b7803a4adab0dc029171a10629f9c03927e55866220840aa6531104994840aac2f1c846634c6998d21d2465e561588b22802b09c54d0afd584639086b71925583e035960da52e02c2b05c6b713c558269ab806aac0f10f402484512c0b527c0345603887a0124b00c451293e48b2affc879293e4b9aafec87927d74fac41955fb803a45c28abc04f22ae4d5c995522f87ae48baafcc145049202120b3c0a702ce041aafbc31305b557d60a28084abe715a42b18688a623026c8bf815704c64c42af8d5212a3957be41b882f10ee20a4285850502ae120c050841d04c615c42fe55ed833a2222aaec5132ab957ae37385a9243957a618a80e6abcf05845f155e58876188c22955e38c86115aaf0c53301be567aaefc43b08a157762d792c908694f0e02a914110324f0c04955db84aa022aaecc3b9053d51e698f805528f2208aaebc04f090e4d7c20455d5896e045c07852e9825e145c25a92e8aba704ac04155d190ce170aae7c41f07f951de25a88292282145c9fe8161008e51da205c04f0815573611c807eab9715842b395c9a4c213aaae3c0df12415716067848eab8705a444455c1883e0ffa9b1d363109556fe0548472ab7b1a6424055a18a66037cad08456ab771c142f355b987a2087c15f553faa7e0202adbc0352b3d501602e9404ab6b00ec03e832f10f156ce024939088ab14c422a55b181c62ab2828c131024a41423fec0430805013602687fcab5f30342528bfeab5b187422955ab889e08b4a4a55a9906a113aad3c4c900f9569602492f6ab470364511c2d514455686a4f927c928b016c20b4943929a250c24b8944ab3f012421e94d5a9aa019aa09c01d2825567621d863108a122c602480351161566e21b9596ab3300bc0f855978a42113aacac33d1361222e221888aab27244449e80ad1285564621e844eab1f1e7c3d5558d82c64c6aac5c7090dfe4372ac4c1312b0f08ec041557d89c61a6438850e387621cc2352c14b01090c3e352830f017a1ffa5eec48f15592bde998928e86ab0d541ac834918592bd657b833f15ea0cec57c433f95ee0cfc1a28bdc991b0904abe4beb991a2e642c78b9497cb091ca804be3809253340344aff88720d7628c844e81e7029401d90e301e50d36165835d15fe2f8c1a68af497b7123c20e4af795ee2f6c1a88be495ff0d741a3834515fd0d7616682cb17d62f6c1ae8af6ab0b346c0b18d16ab0708d419390b0aadf0b34165956eab03121c798557f82920e3aabec23b20f52fc6abe8bf117c60cec5f5557daafa2f941a38bdcaafb0d041a98bdaaaf7030c0bf55798432085c6d240c58862030606280c1006155de21e80929feb01247fa8092aaeb182420c55739a9a0124677557182921c1c279556f82920f6c383838c913b44fc8a0844711391f363e68834aadb084c16a81d0aad7191ca8055698092015471a556780aa540aab2c0cb0061541e2bd841ca1c71f343d68082a1231ac4357861aa1031a841704c83848208fc840498f931e438c11d9088931f08d41189090912b26444c7849b1331215636395070dda215444a4c7798ee320c54c849b1541320e24f849d190531de63b8a97094e31f21e2c28d03ee0f12ab1c2e70d85558602a8443012d557e28c955d88721152aadc43d08a129ae10c82131d1d29a65378a6b0b7a29a2aacc42f2aaf191c2ef4b358b262cd2646c59b0b223232aaac6b10d5e184aaa9c05500923a92aa8c04900d1553e08f8080aa9b017420c53d78092540a650c061243d32560528c94993b029408d8c95a7ae322689e8874955b2ab44068c87990e127424c8ca0990f32742518ca8901b1294406849f19292e4e5c98c89190e16646474c898b2e166c6444b93972e2e642ca8b92aa97190c43c55498c9a116aaa0c47b2a81551e2d4843b1001551631e8452a69301249a487a6aa87055c241850caa8304cca8e953fa2da1332a9ec055081554ee1d6827aaa731494227540182225002a9bc11304720202a9ac7210a1554ce0a595318492022aa97c31f044d487690e8082aa5b0f5c15d552b827a1c6a9a7c4b7269d54a623d933eaa4f202c42555258fa2212aa91c169013554861978452aa3f4b64a8ec03b0266) (q (ReplayFast.packedGroup 6 0x52949df57b990ce1132bdbd0e70aea43d2afac24f2be95ed604e951105960c4423257b3846e1b9c2e457b190625b1abd7c6e702461342bd6c1692a555eae419955eaf53096c1c957a7a32e1072bd2c8670b915e8e1d083e6af430e8413d526b822a036416a926aaf3f16a4a1e579d8776418abcdc7c928455e661958302a4f7056c93d9468af2f049c05957958b52110440057938b52110441257918f0a0faabc7c3b92ebf036cbaf578d93a62854bc5c3a50e61486e23a8141097e021490d84f0af131b6419a57878afa107290dc22d24355226a4481c8af0b06f42ac5427808e509abbdc0732ef55e0e2d485c4af031c643c4577f892e1672bbec38103e15dee25b9546a8e30be4a38577985960b3c0f8577783ba0c4c1c082daaeeb052c12c577388a248cc14d577185fa0bac072576f85ee05e2bb6c4872eb95dae0618302a57f08dc95f5729ae5220ba07fc0c901fd49be0ad926eaed30e9c13d5767805e07aa937c11524dd5d961d783a10f154b1e11b92c6ad6f465c0184843896e5d92405c197108613523e7c80b10dd1f2e06c94690f9e1f2c3f188e12d6d5d9608b84cc814f030c053871aaec70efc2918192aec304fc12c575f824e065a3e3c0d928d2044405287c6aebb056c25c8506a6cf01cc25c936728d15d6ebad829ea4474ba43739222aeb7062c3f657598e4231bababc1412eab12fc084572780e65c9aa36d46d086954ee444953b2a115d4e0ab920e81ff0ea407f8178aea30efc14f55d1aba24922ba7c26f24e20e8c15d4fd3823204940998fd2a76300849d8574d85960b3c0f953b3808e4ecc95b574bae42042c05493ccae93163c5045747847641daba2c3d707255d0e21785e2ae830164982573f80b622240b69304ae7b1ac4359805b08395cee0b48108a09f04cc098904eae7310ec3168454ae6b5cd483e573784de05bc0505735847642fa066c2732a2216bc3258617019a0aec34083e30e5d5cce125870f0bcd5256a4a8450ae631ac420e572f84964a6a9b2c12d26c95cb62ef842f09d55cae21d862908995ca621c972789722002b92c1ed2a260aa48bf5723809e4caa9bac21f26e95c8616882cd02155c7e09e81692e3b1c6c013809aa73f130c9cf571b885e1792b8cc6b709615c5ea89869b05bd5c56a90807cae2701fc21d87b0ae2315d4994537585b207b2909d4e129f511969099374819b09cc2d784652642185c15c82bb24e203341d8831922655c3e2a484eeae1b1acc0678302ae170e2c07b8392ae131c14a7f570785720aec18c8226a60311149804cd78aea189c3908cd6ae0b1c8450a568d8a8206caaf5c4412d19579e12095eaaadb00fcab643c586120f12a0cc11728313f468f78fd0a31710f48c5430b8e9e0c2aaebc43f2bad51e6221947886ab111caf3433f86aa0cfa9efc4b927bd03ce08c80f290ff00d443f5499847e52622fdc6250bf5593e321964eaceb45ecb3a531f88864c7aae9c0352ba5553e120954eab070ce4ac14c838472320a193c239064d203606a880ca5df090497757038cb24baa232c27329f90fce1f98464ae03155cb75553d888654f2b7fc6930d8555c629e957086ef0ddcb3156fd80860ffa840c31521015bee06391fca32f1acc8cb4a1b943227643a78a1aadf30f5c15f56f785be07b2b7ac4bf08695bce25f813d09dd5bc641885332b215bbe38796daaddb12d428356eb8db216e28edd1db0c255ba62a6912cadcf18d422856e581b202c2b71c53908b55b8625e9454adbf18dc2e156dd886e102ab6dc4bf028613c2b6cc13b065605ac08256d784aa45c2b6ac00d0faa1efc059515d8a3a121c21f850690e70154221887322b95b4e2999632ada314ccaf156cfad8a5b363e69468ad9709648c956c989b210d2b63c4392a715b1621c9596ad87120c25756c180924ff2b5fc4b509a11e663cc88870dd94aa695487aaa8130124a049244a85b050425f8075010e0084a165469822251a290cc2530bc91f1690c87a50f8a51aa9ffc11127fd5af634986bcad77492c0c584cd0856170ab5cd3c30f355ade03296b5801e0732b59c7df0fdd5ac623e84d724e95abe21d862308a1520e1319482ad5b00748bf56ab8aea277ab54c65108bd21f601a887d25b65732b53c3f1096a10fc40056a58c2a18641d885b70e5d5a8e0718914ad43013c9df54cfa99e1eaaad4c4cd087245acad4569fabc65a76a4f927ea9bb1494a8e813308f65372b4dc41f08bd51de2239476ad33195c22f55ad88721464ad65697842e00e4b03534d82064d32b4ac43d29515a4e2238090ad230fbc9ac568f8a76118ab21c0492c86456ab46c07100aa529ab45c467091950f625a943cad1316a430f85c2ad0f18d443c56858462020a1b8c371272d4cd602f9334a77f10fc9df5683826604c47584fd18e6243841d2838e8c1f183c21a481582c63f42403c6c90dd909fe403827e8dd70a643ac90b486170c2c34583410d920f0c40a86ea8eef1ddc18e9154ad0301dc7b9567f847e41dab3ec68f0d79597e03c965e86531b24194567b875e1cc2b3cc3a7066d1fde16b87f7078559de1d38616aceb00b400f887b232207c29a4c43d26924c8ab39c70709dd59c617e8282a85300d4024942900d12f963258be4acdf0c4c34f81e305c159ae34a966a80a3014402987fe830f06048f48186acdb029405c566b862e) (ReplayFast.packedGroup 6 0x63cc20280e330c638e429680db084218a454c8a9f0caa152ac31c441007a0494c314a799d3663dc71598f3080a17a407180db14f2092c38784210aea2a74b09857f0b62179253cce2b01b6038cc7984051c660b542108a78b1ef3a6cada8e70b0c7618c03e58f39c5e1104c7998f5a9c239f2c79c03d0882188c11f9494b1e3056c98e4a7994f20b8c2b386a107f963be22084872d421c84c76c81f10a61412c73c03931cd63ae32c8460b1d3013ca53c441294d639e10b9156b1cb0fc425a981d904e5a82b0cc6e1303953ce2ba861f042e157ca799618b1c70924c1dc13f0115582602782172c124caa3e7d83b0f9e1722c70d32b240a170ac6fc13531bb1b9c26a58db8a9e16e2c6cc4b52bad1a6e34d82e2b1af18d4b1a58d58d6e121c6544897a79a617a1dbc3b7112d634e38396dab09f00ecc2745a38f2a168ac68c7e50b85633e94f9528a71712e49c59346ab37485496c88312b35633690a98cba5b220c4b6258c982664cbcc53d8a70f594f460ad93d0ab0f00f4ac358c78a3a121c65258c58aea121c4f958678caa619ac61c82727b963060ab931cb17f21942e158bd971a07049dc841cb177153c2dc866d0add62e64209528ac2f331c8c38ac690af1adcb0b47d18fa2215a197c32f29f562de24f892aa7a312e49e8548f887618a4a4758b58c525eac9ee58b3b0c601fac58c7a710324f72c57c4fd0bed4f46243915d26ba4f42bd5c81d2f5562b62af8b60b15719fc38948838abe220ac40c03f024e6202b66d6cd2abd620616a80b0818f031c249562fa5b220c4b1741cf85aa073ac31d2d930c55386a70959690a3219cbfb4115890e056cbae84b9022a213c42887c9103a620407858a988b23292c53d16b2a51629668e8d1b0605349e6938d250605628e5d58caf0b3632c2c50c5750d6e189c66a53678f92213c28547e1888a4d9a3e1c7c30fc1627e3908f1eb13b18fc7af4c13acde0e2a5b0cc1316c2164c60a4e1f8232400a70ece1d1c3e0c0a22ac63f08a960ce0b49832a3bf19c48ef4bdb8d0e19ec5ed58978496625ac4dc8770bed60f61258655307956d609286292b69429e314863f214d31d663a8a9f094a323ac4cc10d020e04ec19858978caa615ac4ac70f2fcd220e11f85a90c3e220a386c7072fcd1bee37d870cb1270434083836706de0afa053c143014d6246863823f20e9470e33a91c2b11f1c4cc46c66f0b714bbea90807e991b4bbc6465871863603927bed8711efa04ac7d94e599cb204b40898e669b5f35f40968dae97d72fac6478c8b0b262e5ac45c13102323982b8cc5312e31323664690bcb113149cb8c58878186039ac42c4492999620e10f821d060557560b5832b2ea9226e0ac889b2ba95d1eba390b8b10300349df4203aa2a080c181587f9f3208ec7c240638392003403180b0b0fb3a5c11d8e82b0f704940988e74b0ef0bacc3b5879931a0ac44e4587785d20a0ac3ac5130a3e3b2ac39c24b0bce1c2c9e55871825a04dc7bb586f8dca49627b5c15b1ed561b6243986b8a361c8465558699ab2356c34458678e0614f43c654b1886e52c2addc24b2b75619621784f0b0c720c4acb585d887a6172c30c4472999617e38785e4b0bb5544a4192f09cb3396473d585b84c6082c15b5535889212e40b19534ae7360b44339738b0b30e9430b56f1a5b25bc2c2bc3d9057d615616582cf03d5614e0ab947caa7b090474b45efa29617bca9e5851821602a4344584f824a020ac26c23f2041612e8aa91f30d2613c2c24c3cd05795f3616597cc917b23849f8418980fe4b6441887a7228210f445e931b03125642c23c24302864ec438d584590321e9ac21c77510f548069009322b0830f6415b583fa9c25aba0c1c43d106220bc41992d922822384991931b03064c92c1ec3d9057560ee37183bd06c160e62998e70b06f14cc73f58358e3a49943a1874914015e0633586750d5e5e02c19c13b03594dee9bd950d231219b43995831898a10d2c17c3e30cb20aeab88c61f2e2160b63719782a6eb090c9ba582b90ee20dcb575829847e41f2912c3d72449609e12182b6b04b45ac26958238cfe1c42c10ca030352275ac0fc6352ab560762d486210b81606e29d84eeb03316a430f85c0b02f04c485c54cd80925332c0ac6af0c31604e25a84cab02310ac265580f8c4216a4913580d84823e62913c6e3244d5e0e3109782b017098c15a58098dc6047c90e5807906260160c597f8afdf0f5cbf75803881a2ab2c00c2d521715ffe35686af0f1d5ff621e9494818706dc06181b2aff71b7c3c857f98b52188c2e257f78b52188c2e157f58a7e118abf9c7b7103a4c7abf8c13d036d5fbe12182beabcf04dcaf357ed847e3e12bf5c2eb01cd5fa629c9548aec7044c0ad97628d4f1a9c35485f6afcf12fc0a184eeafcb046403e57138c465c4aac7c2112b1e4f82a1cc49528715f8e2399272ad7f145cb5f57e187b61e32befc7070a915d5609e9754ae7704f425f973aafbb04cc370921cae4f10fcb9357db8432455abecc1bd00612cc62cc8b30afaf08142c257d5897e0432be9c11328455f4616c8324a2eb45d4ae657c188765f02be7c14909e55f361888302af9708c483d55f5808257d2be4c05b08325f1ea8482052a755ef6bde9312af8b1114b9357c381ba047405957c18b5217e2bdfd2210b915ef600e9522af77)))) (q (q (ReplayFast.packedGroup 6 0xf94c9885db0c86274acb3c17532ca35fc14282f105ce0f946de83b9131565964d8817532ca654411a8dbcb2cb26c417982f105ce0bd469381750462367ccb1c04504a2651acb0c22f1b79657e17882e7059a0b2c1c483910e0a0fb2cacc63d2b6926c64d8964132b1657609f994cb2b365646cf595b82964ce2cabc0e132ad65666bf82f505ce03840ba82f3050a088467999578422655606f8914b2a708b48c95949806e5b4e32182192c0926c66de96d302ea35fc14282f105ce0f94340867305ea0b2c1dc9339136264c438c84e913960384056891eb2630b341659807936226f41a389d6ade333fc1088da8ada7357c0ba8d7f050a0bc417383e505e6367c6de83b90446084c4b756bf86a60d046184d5f8086094cca348358856134a0bacdb9106a35fc6af8174ad2b01d4021921e82eb05d46a85407806a18d4a4a531b847e373a6b9d94d021e0204a0387a682eb05d490a87a7228235ca0c4c035031135ceb608cf29a370b3416897d482eb346c0ba8075059e0b44a0380471ae505d60ba882f087a5a54b738e12839f00fc0e74d79849205420bacd1b02ea64c46b64d1b82ea10f468d9955329a043c6bc91412636337a6bcc7d32da505d621e96bf02ea34d46bc882f2d2905d617882f501da05d4088815901da24d4c038150ad7f0bc417a80ed02ea6544a9981590596256442f8d9f28970b546de534982225b4a6afcd7f106a0bcc17882e705ea512c6af8d271aa2044c0ac93489af3450489f889a9abf512c6dc8d7f106a5bc4ca49955242a4b644188d5f1af25a546a24d5fa42a4b6441887ad22d604940ab82cd05a265340868155049605846af96bf32a65572caac1611a2d6526ca49950b2a71b7c30e9742b2a30bc417382f5329f0bcc6935949824a6522ca6c2f105ea0b34168817d0209652e382838aade320d46bf944b059a0b44b789721097e043c08681573296345cca4d21532921eb2ca5c2f105e60b9c17a93491a4d652692696d2a6934d2467956f185e60bc417382f5314a3514b789214b28f0b3c165856b03e5578601a95e0a89735fc41a8cf31aa2010c03a921f008e4ff40218075243e011ca254835906a35faca2c21724fd650e10b8914b283049406c93230f562384b5b54d7886e535ac9fc23b1b7964f63738a02b26b15bc2014d7b884224826b9c043006120d66dc844b05e20bd441a8179262a2224c9a815b1af629e46b95935911264d417382f501c2036448959359a1a29e467f4835906a64d4c9dd6c7327320c49259937825254a2a7ec2730b5e53f241ac2cd05a212fcb90810d021e05040ab85210872569c66f80d90322493441a96c4ab4f00ecad344c989924c8ac9acd070a42112c17382f501b20384c99c543124d64c60a09720b25f056cc96c4b92bad4fae21b804f27d652a2c95c0372bc12c6658c8347161964a60a19720b24f0b9c17a80e8b24b4bd4227592381b6246a403c68d100d648612a8084ae4312fcb90591fa7961c242f3590d8d862ab2aa3c05b00ee551ab5bc21724f9508e0899422aa8f2514b0d96b68017002c0089546b1bb1adc3b2545ba8b649f2c1fc7d30321508e89f97c5002e508ac16c12f31b950ce120982c809b0134a198a79307e3c92b75c42107fd5b0eb35838a809b0134a19983f1c5d53062b885932d861072026d43301c614cc44495e51066238441b8877105e01dcc86804d259e10d400580110966551a026c05b0b7617a4026841d019e1a9e24782c58cfe5302026c5332bca20cc47080d924fa20e43ed8157032a0c2441792cf00160044aa3883710ee15c420685530c4616a421d85f70d4e03642dd85e9050a013427e82c52dd62a1ac86c05b0c4616ec2f48077128a1064b0d91970ae200c4be0804504c66434ae2920eb22b156c2e05433b22a38dc53c8eb501b650cac8aca79322a430ac8ec543323714744935915b22a3c9ac8cd36d09e1645e2a98580b22b0364a19c125242a1eb4926851d2865644e2c984aeb22316e421a590f891e033c444590d8ce21a0c233856f07f950cea198190901f145c88b404d8a420364311843b0b525f042fb839d0a021c840268191032a203c09383c0b217156ca435907a2da1352c82c0352e25626e1159613171a07baafec23f2e2552f63908a9bb136208253cca79297a2a6c8c9824d20792a6ea5e8e7129e62a6c81094bd94f252f4a299902a97b29e4a5e8a9b320a641cc8584411d3a464c11682492bfa3a5ac85d5331d2e157c11e9909afee473441b94fab20f3a0cc82c6232b69640e8c9824d1d3d64069bf8e8eb1ff4dfc86a58078492464aafec6230a5a1b9cc03844cab6b013cafe54bd9d3640e454d803701b2582483b4a9d879a0afa54dc85f14f329e47938a791d364fbc53c903895331954a5e4a7994f210142f495b50aea18a4a4b80e3084214cc06d8a99153a2a7c11596130cb61dfc5278a9b0b322a82c7cc703048e15ac32a85e6ab6b56d4a7b8e2aa9db4c3c02284030ab615942e0926129d956d6ada98f8b1fb1014a4b58fb8dbe1352a6bc03529ad63e6a7b8e7094f329e4c7c90291d164fbc78b58f9888253dc73794e11c5929e6c738a78adc312ecb7057abaf565a82c7bd2f7293e5aba9b3c15b28d212e49b347cf824e0b5411e86e30f9d618e36f96da94f33a6c53c9862b1e70c841135863b0c638aca6e8e7ab0c7) (q (ReplayFast.packedGroup 6 0x19bc2405519aa325c8a96ec7b325b966f620f9268a8eb1124a3a59bb8c1245f2cdcc48f05f20cc2cdbc0cf021966d620a954d26d965d60d79975036566ce1748278af9708e4be559b18d6e323aac3c1372b0d66beb189327a64e66b630f85750b5211042fc577d82c64d7a641d77d03dd263e641898eb35704cc44159a9b2c609eacd3c3a1075a06d2cd2ca1b18e331c48d08cdd334931c639f87470e7231c266ec7590e863372cd2c73f0e6e31b266ec74f19b9668e39b874118c966865fd8bf3094a2982ccfc2f50d0e123a3f5c7eb012558ce28e9632b33b00dca18540f8252503accdc163269e44f4a3e58a7aa3a04ccc535999809e5a84a8cc8230f4a4bda9dcc94500b6106422f888922fe033c9dc9518af7718341029916a9b3493ca6c535daf76113a8aed3bf26ba4572ccbc45710662384ad251d5824a475490a599582824f92cc9c519089e529498f53d38e064f4acc8c55b0ff9663e3fe808b0bba13c2999c273266566362a7856eb31701e421a598984aa1a923e2c47b0f89226e3e491411135661ea5c8434b30b491496d94dab307007402f9379080166062d48625258d65fe0718912b2fb0f643c6597b808e4c82cbcc6512d3565de12a956b8e0a55aaabad57508bd65d618d80e6b2e71924230597182424c8acb7c43b2a7158fe01a80828aab04fcb1f4201840215542c1535f888e121c9af888a961b1a4ca2e4af58d7a1b1433782eb0b010cfe57a833f161a2c1419e8b06961b0d3c1a18b0c8ebb65bc3ae8c630e8e331a639c23b21511d763a2875d18e565be3ac87570e7e319a776cf3f023a3bb2cb5d8351409659e2d88558afd70bf4bf55351819203d49a859658c724302cb1d17f075a026acabc7032ad5032e23780cb01555a4e0249692b29b1a4c8f9554f92fa25bc1488968a9e353c4b6e4d6bb29a65946a899672a9e35ac6cf554faab620c496c80331b7a553ccb19956b2cf18d40194d6b806616ec0ba86810ce60b3416583d71ad6090c0a48711071565966a881750066653c41892d932ae55bccb1954f1b79658e0ba94b11ad9655e96c951d1b95653ec0f8032b29b00ccca5c635007a08fca4c8425292964fe02d841881e31f24078573b887a4bc2b78c70f2f9d592641b95de99f3085c67c562f8432581aac7c1452bb554de16a8b7aa98701dc16782d12c9152c609e97209ad70b3416583d704860e224dfc2cd05960924ac7440f937e26cc1a38a028067373c019840f298652c40e18cf3009210f48b282170f3623848a088330126098c6b593a729f658bcc9f4d6b9ad6530ea588cf31b72190cb4b54b19b3e357e17982e7328e357c1238228a897084c14d4ddb859a0b2c125994a8f5317644be440f8f5235440198dcf081e0b3c16880770062016c02381750ce60bcc1738687059a376ca25822132c64df4ca3822d09025cec9d38cff19ce622c21c94c32b4d512e6ed840f059e0b4403b8031008e357ca6b93a719e5376e20782cf05a201dc018805b0416357ca6b8ddb279e33bc67cc21319f1376eb788dda9abf0b3c165856b03e1103ea25840f1abe367a207d44b059e0b4403b803100b60b9c17a8cdf1a5a348c9be93af081e039c06e84871249512eca882e705e6070c11096d71b7233cc10882cb289625aa900c4810ff91ea66a880331b9e0b3c16880770062016c0ba87a9019a374ca9b8cf29ad74dfcca847a9a6fe0bcc17882e705ea349c11687a9007a01fc3d588e1059e0b4403b803100b6011c6b592f719fd35ae01e807f296233ca3d4d37f059e0b4403b803100b61ea411682471a4633bc9e78da88f53651c6cf40339ad6354401987a92402373aac7c3d707114806022958f240154b6125952cac5f0bcc173822702ea092c1eb82b70c3a192c68696971b65563e131817505e60b9c6798d9f044e593cb4b8db90c3a092c1eb82b6a40310f40228cf31b3e012497887b711c245923d4c04332a100ce02182f305e20b9c17a8d2719e635ac02280332ae6369c09894cf264500ce6798d6b006664fc03f87af0f561f8c47087c10f52355c16a813125ee018e00780628f5364fc679804900661ea26b5cd6b19e536be38282569ad7373c0219951008a00740ba8daf29ae4c846e9958f1112055c0b4962f1ad612e408c9201268d58be21d822d02ea0b34165993f07ae0e2c382870f1baa372c316851f2be1563e0228daf003a535c9908dd32a6f53dc6df54d79b7208c46cf4daf8066364e03f8d73a5b220c457f49b181ba563a0bac2f305ce0bd40ba82851b5e26c403b8d731b263424a6b921f008a36c41109956a9af36bc6b989b11a12364cca7805b29ae37f26b9c175329e08e490181750c7a557a6a2c25b12cd26c64d882f305e20b9c17a8d271b5e05d46b98d491ac208e4b17883125b20204a9b810f329a3512b17c1751b5e35cc6b0863d249235226b9c1751b5e373c31e843d1afe58bc0ba8d7f1b5e373c11c807f2a6e00046b98d6ca31720c441792d92282462acafcdd304d23542ba9d753110136becb5994f32ce65946bf8175050a02049f08daf021e044cc94995f04a235aacb5cd7f32d64b644189248b2db1ccc3c34dafb29e659ccb28daf02e9653e17882e705ea26c4ca74daf850a02049f0810f1b5e0944caf5233a466115acb5c64302e965a63219228b2cf05d46bf8dbd07720a14cb382f105ce) (ReplayFast.packedGroup 6 0x697608c81251f9d696e39b89829fab04640928fd4b4b3619494d5a578e722d02d2ac3a105560fb28f2cf29215e08c483c4fd39fa64792d29c239215d3cee79d86e11e6d694633c8480b09b04747754b49969208cc7875325b09a40f2610c12520751d3621e93248e771d3439d8c20b49f10cc0185a4d8742545242ac73710a9692e25f84bb015564662369918af975f2c5a4574185fe5d025e0ce31042e3c42597c11d02323d62577caef17822cca577cb2f15da162c5774b2f8b26166459752dfa1524b7c85e4c1796d6166460b4b1d963a2c82d24c5170a264112d23c5831909659625f84eaaf2306acbc85787826a42e28f3c131215125960988fb292bb659427c896509ee25724fcd0c10a3e42e227cc4f909f627e259ec3a302f1234602f9786919f2cdc3a587371679233646688d1092e233a776c1bb03dd387e8f38eed0266387a776d1e71dd9691629895b6b2cb28144f8850312bd2d0e85e996521712cfe35686af0f0d2cde59d8b3f0e7e2d0a59acb37166a2bbc2c78af0966b166c59a4b3795e62ce42c88b3682f713cc0bd84bd09d92c7657585931639690e2c98a0cb48316445075a3f835603a2beac1552faa05328f3c1310236479a897c737177537d64f1859912e134de5af859918192f0659b858d15e52efe5df912f199e2f046664d2b9bea348469b812f1a5537d6d1f8df502563642d1fc12d026e361ad1ec39f066168ee02c809ab47301bca535a37881a1242be1c03708f65f0ad1ac6b7173168ce0208086b46321e4a52888ab45f120c3e85a2d822260fe0ac889d307d060e01a8182b45744fc3e99632b453107cae084e508b9689e0b085172d821ee4926963cb44b55d4be45a238c4e1adc66d5a218c1609eaa6cd4d91095687e01e86c0b43b1b8492c5a1b809e4bd2d0cc2172831685e97a96e6adab0584a0896d52c6568563818548aaeb016caba9508ac5b121c40f883d2c5961860b09860a7531adc66a51458b5e027413994fd239249c430b91450bbd110e02a84432751684e35e917b0d1e177ad08c5af028212fc126864b011a4fdc2f15a0f82c251d2d06c28505da0bf41f282212a9d682e369872ab413121c28d84a8b40f192422d5a0585aa001a57bd33115ee1a2435081f2b40701dc8b1584b8a7a1c0c279579b9112026c02b8492a9130c74c2541d180721fb43f787dd11c252220e5c03900c9001e0e8800703955db6bb6908704323a32bb6c213042e3aa208ac43f02293db60b08f6c909f147425c815b087e5db48ae884f001a5e6a812c55f204946b633691ac902f205c26841c18aa20702d00cc4306763192c72c6830cfa1312c12d82510d560c621f98e4aa1b1e0c2a2455783821a0c33e855730612b6e56d8aaf092e2aea665d50d05792f062c88bc0977f68046658bbf0b162f12665c5990b26332ad00c59b0b1e16545de4815902a3dda209d1970062104c0688492a833058c5f153f190d245423ecc1172832056400281910fb24fc2cffc5cd086967f630b8613040a160abd8d2d92f6167b62f58caeaf2f058c9c5513da78e44f4ac655e5ad424f069e095288fa34d3c3e896eca9ab029425b803733d946f6a6d87ab0f82238406c812508f651aa8d0c51d325d214642895e4986704a43e24c2d809e535245ec037117a2112608c1612c65301e052811b01652d2e06d93fe8de309dc05046ef91c21f04a35427584ea4ac2333c6ef0cce1bc247dc61122f923d6165831306051b5e1d786d686970d2c1a1835b06b22c421a5c34b160a0d7c619434b86960d2458548f186b60d2c61648db81b25e5a46cc7710e61235e46b88fb11e2140c46c48d791ae23d427c88da969346f48384b47968e300c5a4850318212d1e6038b4709ee2d2a603c4f909f6301a19ec33d06ae0d3c6194cdd8eba31c48d08cdd18dd67ee6468f22ad8b5b14a5693fcb3f315849de59d981be516a2d1c5a31041456601c9158b34708641098e86a82f056ca0b5583ab066762638c71d18e15f963a199a29abf01146af4807868e201a639c23118e55cfe01d97e4ae4f0fc4b9356f580f25bd23e3c0370f8d56e612195b8a7af5cf4b9f4c878c6a4f5a185c395061520364068c868bf711242fd59d78ac6675a4dfc145137d651e02299469bb70f646ed55bb8caa56eacfbc01d28cd36360ba8d8c9c1300cc7045311888a4c42a15c079285546a6bff91a88bfb11142fe55ef888a57bab07c0372c1d51ae01b946ab3eb1b4c21a59f3a1c659ec93859f18f2a1e8a3cfc2190f3d54fe294953eb3df036c258560980725822cf6c47b255e50ecbe152af8a4a4abacf5c139267167a699c99e7821e1f12cf2d2d91062578acf1c0370a4a0374acf59e18f364bda9d4c6170c26098c2b893a8b32710f4cc9535d887e013c28c935cac5b1444b1659df888e01c48a0880100224ff2ceec09d2a221192a0bd4690a42044406c9416af83188cbe059db87e25e52cecc3272179226e418889b105d4e1601c9384b39f0864ce759d7837a15eccb359d58caa1c0cba193d2a64b1144a4f9324b3a700d4a4a59d181ba245a8a9c03922a65542a71d321013a538ace7c6432b41535621b94d48f8b00dc29280dd0f8967362d4880322a1672e341856eb393094c2f059c784660732ce2d1db04f1670e30991db2591552629f9548a45318ac1349228b3831904ba859bf8d06))) (q (ReplayFast.packedGroup 6 0x19643968c17069a22cc17982e705965c9411386730cb247cc127867b0e82271464284591a6d2716173867323e62d8246bc2e70ce647cc5b88c2b0b2630a2459c9c51b8a2d6cca88cf3069a235c5b9855b084a22cc2d4861d293522ce46b8045069a0b9c339865923e60bc4340824f0e5a195c7108b7505e60bd420f80611166487a5bad87913c61d0c4f348d785e60d3417382270cae19cc342856f0cb247cc1788681049e1cb433d88d7190a0b9c34382f508b2107c1fb84911845235e33986850ade0bcc17882f50802100c22c841f23fa018490f807902fe235a5adc34d0d0a19cc17982f52d2a018442f8b5b083e465432b856e96b727146e24a0b9a06195c68449c5941610940198175069a18746b58b5b0ab62714bfb4b5b96b6348c5b9c04534d60abcba64b5ba33e4802505c34d1ad6070c39dc0330b7605d434286731a4a467c6a84425849e374a1a6c34d084a309ca84434d85e2093c21282f316ea0b9c505834d0ca619cc8f9824f0cf636e4179822916e6699c5ad873b12f52d6e6dc8a0b069a0b9c179822916e6699c329867323e634a42ec8b5a9a531a141799a4696d309ec938473b85ce0bcc505834d04521164339865323e60bc4340824f0e5a17642eb8b5f16d21cec6ea4b7396e65de2613c2f305e2093c13d49bf97122f4c39e874f0eaa331a3bdc0352fb50d366e7834d05e6093c212953b137e309c6dc8cf31b7e34946e5931900de5a9c3d3434d884a093c34086850b7201dc21a84bf1ada309c21282f1049e0bcc13d92710d021a142dc8077086a351425f82f502f254ec6dc8d290cba1decab7825d069a36f2694c9bf1a5255bc32e4d29859a0b2c12e833f19fa34a46f893192e4e1e9a6a2c2f1097e0bd40bc8157059a0b2c0a484e1033609745f88d29263a35c2613c42500ee093c342868105e60bc417a827b0b7245fc9388435003a021c07c8c27247605e2613c42505e2093c179827b24e245fc00e808701f21a0434384c49847039c5564bd993722e2a5bfc41f327d2dd600e827b22fd10962128db896e71764c2a4425984e2dfc17982f1049e0a0450586810ce60b9c2128d451ac2338c32982190e5a47cc6b38c2316ea2f645b984590e822dba6a2cb7f05e60bc412782811a8a086461189689a8b109461382f305e2093c1408a0b0d0219cc1738d0d1a1209a4329872d23e6344c5ec845919df268c4d48741135910965bf824f0c3a10946a28d4d1a1a33bc66f85a90b8621944379141249e456c000807e9a9b08640248b791a7a657c8bb4d459aca338cd3a8d1716db48dc89d9150884b093c5bf82f305e20a04505861d05ea3514d31855b18465a540238061083e1094671821916d91096679821908493516127861d34ce35146a6855f1b6655cc5bc4d4d849e16ec33986850ade699ccaf8b709a8b16ec33986850ade35946718d4d29e6653c6ac4c27849e19ea611d95f1b712f666128bd9184e17642c58c2296ff0b9c179822896f309a422487ea96ef20ccaef4a0b849e371401985bb0cbd274621d88651056450413485fb22b60254280800a938b4734b2449c185aa2df24dfc5a91ba526e616682cb16f20d1c5bf49b5859a0b2c92d82cd05960d041a98b76849f69c433982f305ce093c7049a690ca2193411491f31c4237ac10c86b712fd093e12786511bc60b9c339824f0c9e47cc6a286850d020bcc4df885f0e26089c2b789b50abe26e46da8da70dc626024dac2cd059626d44e0899314162824158834734ee27424dcc2cd059616642af89c51372285c1a38da6849f33cc6a28da31b72199417382f304520b34165821912ce25ac4b68d7d1bb2093c85c833b068e25bc3bd89809bb31a14339856f326236b26bec2190d0a19cc0ba81811bb215bc4bc8d7d04b13766166896d059625ac3408673008257d491c871913020d1c6de4da39a8a193417382f304521a1433997291bb259042b78da319f264c62af89789bb342d4340867305e20b9c16682cb07ce1c4c6ec86e3137664c2b94c2e70ce647cc17982290d020bc41659a612c820f9c3899729043225fc4b5896f13020d4cd3bc74f21816986342867305e6699c2b7897b0b06107c4b8594f883e4652b94cd1334c233f2a4ec5bb34dd378e0ba8dc49aa315bc9004d459a8a35446f18dc532a2480cca74de38c9a1924328861d2e52373c17382f30452378c67982e70ce647cc10c8dd51a4a4c645eb87af077e47346bf85c926861d3c3aa8dcb0a762eda212c7eb05361094a4e87ec99df156c2af9a6b19dd69d62ad855f34d635326f1c55b0abe69ac6cf4d459a8a378cb94c6511b71378e6a28de31c1237146dc81750c3a1a1434082f305e2193c13993152a121cbc0b485830c36169cca8806f34e633fc67383f12e525a1ad39c035087252526f1c5bb0c9600cc6f14d459a8a69c62dd864934df00cc6e25a6da86a45dad35c0452ef125ee4bf897b0b1625e26a2c2e7050a0bcc1149a6b008a3512d35cdcf298633cc692887d1b7d3516d338d44a40319cc3439200b4d300cc68186491a1135f62af9a5f1af9699e10c821319dd69962ec9192b4c70104bbc5a25883e68924e3c0dd0e9926ee4dd833b138d69861dd9930b4bf051499c5a439402280c39b8a0496433aa40998e30963f690c5084aeb96422bac2cd8b1eb4936924823598d8b966632610c1331841) (q (ReplayFast.packedGroup 6 0x32d22fbc61f294e122634082f10e5e19cc17386c301c24c2c701422396ea19ec070845f0446357c70484891bee38342ba861f19151226070873a844719ec070867305e60b9c1138222884b36e4ccf80770912109467f85cd243e011c9df881d106617dc68180330c6a557a2fbc4870ce60b9c36180e105ea542cb818ceb01d2344c35b80db1571109634282f30912160c070868105e2109445997030bee1cbc70082730c3122ce0708df7084200cc39dc63513c117de33982e70d86038417a950b2e0603a46c48e0301be1adc3138ad48b9b1a1417985830ce60b9c36180e1008a089c5f582cf0841122617a805b26422f6a212d99f0d0a0bcc20285830ce60b9c36180e1090e10942108c7918f6163c63e4425878a4fbc243867305ce1b0c07082f52a165c0c0748d9b0d6e037455c43c581c219cc173868705ea0f142128d310b9a107c3618cdf092234b4244950b2e06347c0748d4101be1adc2438ab889130f142128d3109120384230850f0b9a107c6968cdf009e0bd434384910ce60b9c361868505e6160c69a84b5277e121caeb882102ae21dc938826304e634f42ba99ad314634e411382a1328d12261e284251a621734167841f1a5a0bd417382f305e2345c03084891a6a487c03c999b31490b3e17982e7008a0fe411382ce89130f142128d171a62173420f8d2d05ea1a1c2488cdf0d0a0bcc2c180e10d020bc498f848710461eecb608d1f2cce52c469e873302fe561424445cd878a109469880e108bd161e390936689132d3c5a885ed169910963398687008637149bf885f010e109424484e5090112260708460884b1a143399934878b1cec42f8d24869b15d424398a2859f0384342867305e60b9c20f86c30583160c5df424f8d862efa111c6c317d50386127822d05820384111994729ad0b060708db90446093c11c8dce8447088c12780e1045a0bcc1738229059e367a111c2c10b7600cc1a682231b890d36070824f32c236e2111c2c132a2563c17382c10ca60bc4070824f045a0b3416583ed0716175c16086490cf6038417382f30386088c339865323e633e44bd42c19b9e038412782331b7103861e28d25049e0b0432b931b0582195c6e782c10cb2195c3408673084a1c44212824f045a367c16782b30582235c127822d0cae19641a682cd05960e2427382c10ca21a0417386730cb247cc178872d05ea03846798dd51afe0364c1a8932884b0f14127822d059a0b2c6cf82cf05660e2c69282411b790b3e16782cb008a07aa1e2d953049d0b06a4e824f32a60b046cf824f1c1208fc692434d87ae1222160ccf31b8a093c11682f305e20b9c17a804530aa217c1058d270c3a35acaff83c4849f0b042e68e091abe17341608033069a382432a8e1105ce19cc8f982f10d02093c396867b0b0e42e41258a0b084a0bcc1138dad042e2d8c5b58b670bea1d0c5ab82ab16b11736459824f0cf617345bf85f68b9b0d3417386730cb247cc1788681049e1cb42c382c10cae42f4710867b0066282c21286850aea173415882af048615bc6d88c85042e11645c48bcb0e862f1a2e6cbf71836306422c87411811161e1a682c10b0e195c6e745878b0e0b046af8e088b0f0ce41a682c10066282c212824f0d0a0bcc17385cd0b0e17dc4e2865711ae089c6d882170aea26d45b18bc9056226e24e2c2c134dd173619c82c1116601dc1a686810ce60b34165950905560a945f8833f11ae382432a85cd24c61c5246bc6810ce6195c32c87128bef0b04019834d1bee195c6fe44898d0219cc16682cb07160e240a48710878b530c6df42c18b760b041a688b300ee093c34286810ce61a1c42f93390ade16e43fe843509be1202160c2f10d02093c1a682c10cb21cb445989c5054a5424157867b084a16a430e83c51a5a33fc70180350912090c9138df0891316ec34286730ade36a42af821711ae2ef42fa8bc2878b0d344e282a511660b048bf804705ce19cc32c91f3055e0ac4127867b084a16a42dd861d0d0a11042ba83c50ade321422c932b104221dc2fb85750912157ca798ccd0d6e344a244cdb50d6e31a21e2c4250aea11041a689c5054a22cc16086592a1216a42dd8077049e1874342868116e616e42ad8435096637545b09723103620840c588770f2a17242fb873725f10b06459834d138a0a94a8482c116b637da160c5bb049e196c39a88b3069a27141529509055e0ac433d8425182e308c60a85750d0e0bd4248817503020b0462d8b9518f2309435584890789308e1a688b3138a0a94a848420982b30546964c178d0a19cc12280430ade4c0a5b8c04d1b19271612788b316e22dd41a69193084a271466f8d2d2e4653cc40d8d2303162dcc2ad97f6938b093c33d8425138a451c60ad90519fd27164e2842096eb0bd402d8bda96e30d3445989c5049e19ec33982e716b637dca619509327e011415483f91b5a1b0cc564b5b869a340c21285a90c3a5c8ca79881b1b5a062c9598b72938b464c459824f0cf610942dd80770c3a1a143408673138a156c2b7804516fe615410585b9086a12cc5ad8b618b52337c67f806f07e25e54c5f4b5b96b634b4a7c972296b701bcc748dbe938b0b9c339834d0cb247cc459824f0cf60bcc1659725044e2d6c4e298ad1b692d6e60a8b670b1a30624e2c34d11660bcc17382cb2e4a089c1788681049e) (ReplayFast.packedGroup 6 0x37ae35b8a1b142e1cf44ea4de3aa424f826ecc8310a62578a6eac63d047252526e9d17b2d7a100a6e7c48718f9372e2ba8ca49b7f45042d488010022456a6ded32727b936d635b9a08840f16148e2820722fd2a6e2ba8a9b2e4536ceb8d84ee8f3f35f43cf812502323f3c7f599bd33323fa26d8d26128d936a635986b10829369eb70971a9b471adc28d84ae9b3f1c3c383865c9b3711d42584d97897612f46c0d4550bbd35e602793bf087e15d4a5e4cc9846252523cfc1190f3e35e2633d62301212dde6638cc90e9e319a4d8c64b2a011e7e08c89b11fe2365c0988119024a3f3c4d8879f00c2043c7f28fe7045a03741eb8d9b0e1e5d14abf8b771b0201dc15a826f066e19d433f866d0cfa4ef26c0c0dd007653ec314883110661d343df88e125ee5adc0068d811ec1366e11683d701ba3fbcc7b96af008e013c41b883310ee2384416927d04160ad47f482630a325304be04b77841659bc93e973311c218745bb4d97823226c4a478ff08f3f3fc406e959d0f3e20ca6c0d37d0ad611d49e281ec936300ec4d88d929aff498494549b181ba046409889b11afe146421c844f1066238497b80471fca4c847b14d7f8a3256da4d8c22d136208e47eb8fef1fce16bc2b5985e9afb04646bcc1331fd935c61c58bf1215135b63879a589ad7084c14f4cd5880a15d4b098cd49acb0c4418c81f09abb10ac2e04d51896a1b849f44d4d842200e460a4d458d9e490a6a0c2f705d208a269ec3a302f934e6bd68169004e028269bc4b5088a10b269ac337071934a62d786493425349e12680849a4b48e4a8593451a470074152917e80d3013c03485912db9347e28984b52b51345e20f93b89a1b620c15e4b618b522d82684c23922a221944379141249e456c00095cc9a0f48a48544cf9a9724e1a666d47d295a5a1a5c4c31903f208825a0d3251df92c6e1f787fc81e356340b184b9014a03c43da472d84721cb481e49ad9a965cf46c5472d8e5a08c42b590208e5b08d4118822d171240ec81a872d29ba40e2396d02122be40ec58d870520821be47388b410e5a26b481f828504321dec81b95092a760bac10281f922aa25ea4d6d03f050a3dcc13e82690e4226b25a0ce7122be40fc14282f705d22d04cb18f7304fa09a41148ca3843225a25a0c2e905ee08a495b4b1ba9ba40e42f386532082149c35b93af26fa5af4b0a4b17965a2c5c58d874116252cb65968b410e922caa596c7430eb62cb25c4cd7f204240d46c08b88992f107c9d74c8b8c9a4baa63cc62b04325912634d96302f1316e28d98d4985711f4cfc4c29a2f61adc5e64bf997f24b5c5cb4c2780be15f420c4c258c92185a611d2a10899306e10c969c98331a6460bc4690901305602495510f66456a604c4b526861b8428a8bf7a99221aa5edc1312b4d2f2602498f6978f0f643c44bbd8c6a5a5a5d7c4e509be13a49464b89a6fa52e4c2f4b7f8b5e192cb974b75807a4e749f94b73a32635e499c4b718b52187cc704b6b847e48da5b1c47f2d612d8630f949896b705e41d886190c2e154c2c14b598cae4584139950922892d5e02796b900d11fd610b902c873346cc20e42c385860e643fa82d696a30c748f94b4f874a4b225a6c3ad2ed50b5e346835305ad1a561c291ce831b1a549d540f781ee06320fdc695062e0b82068c0d12ac9077e0fd81de9573682c8f785e2941f11d4cc84a0ba3265dd499c49f38296576a4e2c51b31dd235e64b849f194522d625b95408d0f05a498a45cd8ae25f02212c0a52f85088e06c82d5123501866dc8223084a05d40308dc489231a1c2404425884a018617982f501c25a6c03086850b0619cc17386c30b9a487c45b88b50b1e22e2212c425078a35ac6818e071aba122602487fa884b0f14a588d6b1a06357489e8d74844736e407086850d020bcc17882e7084a088c13984892642542400e85830c321cbc92b83e326660aec11381e1260512262488273078a45fca8480470911124613980e10d0a0bcc202858311ae0bd417380e90d0e124433986c3078a49c44e2846113c3108463b49c582ae038430a842f0b4e186403782f105ea0b34168850f2d4a1dc40bc82bd0216082c08799d93062363a46bcd0719d645fc938804702ae093e25a915c8447109403b8db9078a038433982e70d0e0bd433d8223049e5a6c230845f324e1b0c24882cf243e011c24488d71a0e33ac68685752656206c92589c5090e32c24e2c48726ca129455a49b9941e62dc4f948d78ce60b9c361867b01c200d446b89b91c2d235e287867b00de038446b94db1b2e15d4995881f10a6110425a8487306267b428249b98aea455c507859b1419235e01a87a70f5620644709723248a365a244cdfb19fe362401a9984849f05d433d83c500f6038433982f305ce383453c8b711bee3824a61993f1abe0fe4113824e8447088c2dd80331b8a0bcc1738d5f044e2dd433d80e10ce61a1c17a84610a7e1b0c24884891c0234347128db30bef1adc2438217175d122617a8687092217dc7018627091117de33982e70d8603841a642239b72088c5ba867b084a01dc1e280e10ce60b9c2108461059e143c29f86c3243e011c2fb8dfb1c26385c70d85750c3e4ea22fbc06f05e60bc417382f5096a17dc6848dfd1c3a63bc71045f785ea1a1c248867305ce1b0c07085f71c02389435b8633090e))))) (q (q (q (ReplayFast.packedGroup 6 0x67b606d80b4a5ab0ee496a4361845e0b543728360a92701cca4959d98c96676267cc3f519f1615e12198568593091c9be856b08fa52e42f286f70591676612586f92a0166b628c86c0b3231b3c2625985a8aa4e1acc1c3b130a9658611c9032b2bf144c8345951a9d64fdaca3c2570bc144de31a913696e3157c5b84c8999124e32bd2c6e72f494fe60a080a927f15e9631a96870abe5e92c98cccd10615df625c977cb1a3101c2c584a8885366fc2014019803210a4c6881ccb1c320c492594acb15b22744175815a8aa100cb6ec4751a3d59962af8213315957fed0184bb097a5154a434f7d8db60cd2666c7bf0fba4a72034c0691ce1321e987807708020ffc2b28d7e843721143e080b480d340dc10d94a100d12dd6358981496af57ec99047e784921a92034c21b038640dc3f38b5700d21f9c10d9665206e5b746668c870b5e192cb978f7d16ea08b411d9957218218fcb4b4f7d9eee08ec9e74ccd9daa4fccc73879b1e1616bc32593c280d31f9c10d81c3206e01a45abcf0916824f3a034c21b2cca40dc66685af0c965b740348f7d042e2d5a7bec21710fe57fc7be863f2cc23e0a034c0391e0e3b54b4b80692d8d5b76666821b2cca40dc02794fd0ae25b7441187a522c9333610d9037190f639c81f47e7b1c240f2187c11b01e1086e81b821b34365a1a10dd0210896525c81e4069905e20cc40c88e100d102fe6438ccd073653c42bb804f29ea21e441988e1106e1e5435480bf04d6086c3f3927d061e1692c93c4212df963be1d2876b29fd63869bf9665acca40cac5fc4bb08fa56fab32d665317e18f481e5665acca40cab69c3bb053d599681b96d32cc963562b585e6b17f5eac81b57b9a9ba3bfab69c0392da5599681b99490896525c8115503a6d626c403b827329fa680c36791c928aa0bf417582f709825f723a6d49f2d8d085637385c508465ee2106c049087a00e4b03874d08a2540c1068215105e450404880bd2cc962de3149696b15b17240038353053d62ae31a89c6907f29e481b47f1827a13c2164c1ef03da06f43508688858f20fc3f8401b858e0b2400d559d8d4256720fec1fd239114de31f8536a287058c223812122854ae603c84c324e9385e34e92b899571b9c70b40bb99521d0c65540b58176001405a58a58f9251a2c3cc25d14cd61661be825c984f0bdc6138732b0ab4b24cfa872eb09b281c2cc8a10b01f00ec3cf8082aff3121c21f8504a60f0fc425a9306afbb05e492d556784263a429afc1630a364d7a05fc635199a68c4ab380bf2cc95f2e0c596888b9b016ca8482630b9a1072be1c41f082e660c20a54a7809e12d4a53566587365992bdfd33d08015e561ed87909f4f00d47d3963e96af00d45ab579382c65332bc0c1f90c295dd6bba90f30c56447abbac6370c3e43d294ac2ed25295dae17782fb07cd5d3609f9920a3c30e1c8f0574b85de0bec1f25735ae6a3cb2b94c6ad0d5e1e22b87d0ad04d23e721e0c2ed05fa08a2184c309072a0d041e048db806e236a913c241244d5b961d79a209be305246f856618496598218dc31b347d23c61ab88f0a9ab0474a6a5673807659ca46cc3a511b15b863b88b4eab8b11b4ae247cb806e1f2a031c00100c55ae625d970ea44f00ec91356b180765f72944c12925115a9e01b96e4abfb00f4afe404d83020132b39c241301d59263569780a4d700e4935527b822249eab22c3f12f25588e217974aaadb08bcab655db82c63f3aae6c39f06220d8c1f355a986de2b72acec31305c156261bc916ea6cb0e84c2c519985d6466216bc30705ad1dbe3b7831934aa186a8f9c2e70ce647ca978c31926c917be8a088190bdd47ee8fd92f09feb00d47fa55858d420b8aab9c33b21815596419952591c25882915c6b105f60bfc357922a913714b444d5521802a072260ac2191829511613199aca78f128c2528bb69c47388c37d41e7a78e511498f41d983b2079c018520d85da4832a8fd46109552c66778811d1e992c4658c833b06a62c42a7cc2f505ce039aa64c079097e458aa5ec671315552b625b811d255d30962d78c24822b147408a549d8ca64952a4dd525268d115621c8454a93318fc85a504f821e387c26093f69e7f413c0938f3ea91f47148e48612a8db1ac43568beaa83f547c40d53e9a18208d485a53c5932e259c1478984a7732e349bc81f0a7575bf48ca84750ab65efc26951758c4a08e45bc8269000245d25a6c31f169935f66be984d1e691dbe18c82b30edd4ea61d9861d0532553a4e8c9d12ff1413e8278f3f026a3c1a8dcd1b90946129c6004f3fa75204940948f3ea753413c780539d87460e84938536587420a9c1f64b89854e2e221e0c75305320f02993c307038e0b5a98dd6fd260766fc99e52ef89d2453a96fc31f0183030407352b386de03da945c319055a0f92931c7b10101496ea0f80a0a48713bc1f75201863a65328e2c613040a185a8d9c56b0bc1456e01e9588a28f0804018489b887a226c22951458c7e114a712c2f702f938865a497cb1e55387696f9583046e3c825a4d7cb1691386e2d490c89c2f12dc091823d2f7e1342709c5af2aaa4984d014b4d83f22d32708c2510bcd383622c84009c0f094444b4e0388b232d2700c4bd0d9e13c26fec43d25dd37ee65f8cc10e9e31823cfc79f023239726fbc78b29de06ca6f8c53d2ce5) (q (ReplayFast.packedGroup 6 0x21e46664dbb8e1e19541ec96611ada5ca4a5c487990f218fc314803d1aba08b411d8eb31b760524cea4879886e00f443c9495106208ec96c807d021e08b4cea8879106e1e546dd86b7038a15d4759870f07ae3f44ba2966b1bd536eec5a8ed09b6361bc21b8cc9007a10146dd97a500d236c431f90b532ae08b49a44db1886e33242028069242216bcca58033007a112c43c9495106208b411d92d932ae42a403e85490e1e617cc4a810f02265ae42b385611ade36c2bd2d94b006610dc66497a50c3a18fc85a870334c214f42b38561167e498427598e188fa515439387870f1a0f8436157a5b29600cc21b8cc9007a21e4a4a8833045a08ec41690a902921c3ccab90b50d6e682423a8cfb2d7536eec378437199236ec31490b29b77652c0198437199200f4225840510f25254418822d04764b64854807d021e36ec33197a5024a01a26ddd29b1b7635b2bd2d7a50f3d62ce90a8068b0df652c74f5815845a08ecb6257a58a7a6252b62c5af32ae5cbc8604cc9807a190c66456bb9b4e13c2b02c0a5023602e2aecc4bf27ee138c0108402ab6b12f421a559b8a8227fa051c0a32a55559e09b9078aa434f7c72d4799868e1a343cc55058dbe641aa78c4bf1be152a611d8f98a9431e7cb8a53eb8b5e651a6ddcdbb29714d2621b98b2a5231bcc3c44dd58d42120241ac18b24961b9c9638135106936de01d8dd49abb10dccd64ccdab3601a2623c0bf1e1d311609b986e98834b649f08e82986f02fc7174c2d8842321a046c141097e625427785d5011a4fda403d9991ca5073e10c9566817f02fca238806817f073c0448c2d017e4352616c1cf10be541405fc1cf10be02fc0e784052f4a30b4034808927d63a7a616c13927ce42c4ca48e9e817f101405f96871062492c034818b34ee073cbd2855527d63a5a05fc1cf10be073cafa97a52f7a02fc31a8e97026a1b9c3c240bf8c6a6524a7880372c0a16347cb8db7017d1e1625a85132c5655720e7c785039e010ca329a748f0b010c20288072692073c3c28f9f2f7a01a4bb69a71186e3aa47638643007e5d346168eb0986f201c0e7840526923e7cbde8069339e42ba616c22f05aa576409387ed0fba54846664785a0f2073e94894a1039e10dc202880733d601a4a54883311c24fccc8141cfa9424a4401980432692201c21b844b080a56d4034852d295220c441b88330f7e1f743f988e127e630b474f974d2d7642a409782d5007e5b147568d5d0c5215d4007800d017211d43fe855b2c26159c0e782e3188a310433185d70f0a311c1ab8c36ad8b33ecd0184c109866052b5dc0432e9a190c10995d91d2d30b602192411c9230b472555b5a9424d2440397bd1c8e1d349f954a1886e1014403934925225284034993929515286bde8f911c8a4dfcca48f86a523201c20296870c6a20c4925818b33d601a429686a925225284ada96bb31c63a5ab5dd4a11d2956d62af852d2d0e20c431a8233025256d2948c405100e67ac03492911d055aced4490a8a9eb00dcc305349880a53d402a9348ab6b11ecb5d54f5b3d6201a6aed4f51d5930b6109929c900f35746168405100e18d4ada8ffa900f201c72e5349ad8a01a26aecd5d100e4dfc7f74d5d9aba201c7f252918c6a56d293bca791d41400e93b93489ff7467c0344807ad9e101440380689abb201c7fd8d5d0c7a1014cac80689ff73fec4038405339e01a23d4c7a923253fee202880700d230b47fd9655011242f432190029ff735747348807080a010c0348c2d33123fea801c53333f13fee321844b290e396c730855b042655b4b5995d89abb201c20280690f9b14843e69468900f467c616427f900e09fc4434c2d9aba30b4bd298e116e63fea6aec405185a01a4bd282851aba101461680692f4a638480b8e67009e514c10c92cf203223844198537203665dc0a8900327ce4a42c70c405185a5e9403494171d3932260528c88a2b30a14d3d47cd8f9a578a616c0432f4a4564afc885f20f24ce408797a5086e00fc74e804f31c2400c16a92f701ba1e743cd8c2d0f7e2064a2780b4b1c3013c052803f2672043c85d82d525ee0374b065159af4a4564a82d0af1d3a686ca82515980865e948ac946521a94566bd28fed2f4a010c8578e9d21aa0294c9090bb023645640449078a2b308448ac822f35015e96d438b7300866a2cd4391932bf208b4c708fef10be3f5cbd28fe6b5174dfcd43da8731c2652472e58fd889663f2d44c1350f896a1ec708fe4b50b18d431490f6b50714b4034529d807e04d411782d52a4208bc16a929cb2430514c90469f8d3e1ff2d40c2d5199a1e72c70c43731c254e2d3fc21912e169f6c708450b4f7697cb6558adb15a5b1ad3cc151010d322602a8c88a523190c83c8e9d2bb2013c9489164b4ef14b431a86a8b4eb435483c9a71a9423a72d37d165214169a6321897cb0231b9cc0892c6b4c7149474e5959ab6a39726aed0af32b23a72354c6a9141e60b2354c6e71aba1aa2d30c5af270d67decfb9320b4b34a5c935526fa4ee49bad23d4671cb968fe1dc927a9af701a422580e301be35eacfcc3b933f2115ad18d2d5216a0ef48545a218f3a1efc05a4015802a073a920c13f26711aae1398b748d531b9c92044078d521aac2034b57849a2d5a2f7d2cf0bde1e6acfcc8390fb65d7acf6c2d508f667b2cfac2d50169) (ReplayFast.packedGroup 6 0x12f4b9e80390b5e525430e93a727d7177c38793eaa74f16ec0199454a74b08b4639945530bd4796b14864b16fe085c8f280492d2e4e9c31f9814a3cb10e401c94a9335918569d293a6819b033474180cd0c2a41e27d6c0dd2b6d185606694dd0c2a678c76b4615b20e0334a6e8f152c523c4460d96c68afb3e24b2790a8819b6a6474e9a99352a00f406685af042e3eb402496972aa24e9c30e879b045a4504b9d82630c2a15f4b8391e49f5b6a54d4c80cd3536085c11299691f5a190ccf2897d0c8e14c47e35969b52a6a64066950904c665a48575a9bac523e7ad4cd4dd35296a5e3d6924d22996a567948e2f351e5b1ad49c4830a096a46304841cb51f20ccd0fc8e1328967e6aa88ed8b2f712dc091852a819b0334c8390c4819b67bcd0f80cd320e144c21c99f8819b6a3410b85bb00660334116997b274d6a36c838e98b43f641c862990729ba687ad45c0490e996a1e0249164b43f38d476e99e31e891d363a6916498d331a404d47d18872144c3e859f9b3f2687ad40c0db095569dea21841cb4eb00b42ab5a71b4622502d30d075216e08bc8555a1ba0ea686c792447188e2131423688d0b3cb67949f054998c865262d20d5c5083942366399083046a4232c70c2570bcd4d26bc28647269214f4381856731c20ffad0dc23b216d4a8628984b525425572d04d907218567e611890aab3df641c79259e182a6387c45058ad824662b2ce2c27107960aeabd2c83124965e92cd4c4b5026a308acd1c8c303694fb69f68402a28b00fc16a956d0f8602e2295c6e52c5614ac8a259938d9e473aa93c4bf34050d8609a83bb0dca4964a938360a6bf12e49af5959877a49eaca4c14d11414d6e32582732916680c03b85af26b65e142ef985509ba0ec4201801d014158ce9269632b28f095494d593982c2576ab23c03b2c8d4e3602a938c9c27156cbc24563af0a191c2b185691c2559d612b995691db59d447659078036666474d58fd8782471ac59c0d109255fce0a290b8a71b5fcc9c653c1a7824c7aa7ec01b21594d6e3258273291616bcaaa9a0329fa4f3c05e81fd23924b2417e82eb26665f72674c5af26b617842f2864719d14b6e96d963eaa7f04b4a9f579d846241da238c4c50aae11c4018577586ba4d649be56d3880e5a1e1098e2caa971b2c3b48714aa07229445b8299115d53de38e8442858f19041dd86e50a4e1adc7d782c70ec94a763df87dd253951f6ce28614a88b13049e787fd27db56f42ef406784a6019a9e7c07928ae10d29a7ca6b042e42228a5c0dd12293ebe32096d29c474f8c9a74b1f963e166cd204e11b34642a269cd0b934625e748224af38ace17741718c1890f321e43fe4aed95e22bb42ca8af292f325f44bc859512fd306660c898099d31b3c38a4c1992d60d1c4b6487f8aae00c423880aa8817102c74d48799832177a3f4d615142111e611790768817086410b9084880f08645e040cda9fa0334358950283ef66fc3fe40bf842e25c205ec2f72392476a033c56b22bd006e00d86351c21006e2038479017e02f421b81f700ce006c227850f08a24c8c0198879008a112c202863f084210041ff856508fa04c43cf90bd08165f9a203d90708f243520fbc407017a02fc202847927de01a470887e903ee04c43cf90bd097e37c405e94f7100f18fc89247e98066641c05e87e92ee9101e2038033320e02f405f887908961014c7e93ef00d221fc3cf8e2319d2201c1398d389c4701148798faf1bda30b2708d7ab017933a60199907017a1fa69e78fc288171c1c7114407b29202f21aec5af04a246ca186c541036107deca380bdb326391c21b835d080e07dc186883125b202f441b8877017e00ec03e879f1a725114750430d9c8e07dcc9c830d10f2101c0fb80bf080a4b64205953d23fd102e142827327da01a404e8d3925b2018412194912e7e33a2203c1f72d0e3a7441892d92a3a02fa186c30d25b220c4b43830d25b220c423c954b1d550e6e2b58e10861b07dc05f91ff017e0b9611c8e9484d7656474a41f788f23a7a05ec0bf080a62ca033c0bf009e10dc3d387ab25b220644708831081648b42c88450803702fc91b8035009e01bc21b83f1105e20cc8a08819003623848a5947d080e48b4033828703ee02f41cd830d05ca53dc3f4826ab2b308d474b53cf9c2a02fc43c94f7279e447c11694a2969b06cc0db8b4d0575651e43f80beb27320c4b43592182920f1c0d85907a9ba02fac81d9a922fd2cb63cf95a696272cb4589584792ee0a4c4e74e118e1e384257bc4bf008a090c0a198470e3604242b2802f01520cb457b58b5808a30b261bc5af186d61be128985e986f1c3c128856b0bc902fe05f9687343630dabc2c64734c152d6987804508065e14a5a53498c8e4d22c09c6b7196902fe43c84050896525c05f57af893e278abd2c51330255ae625b97aeab9311f49be5599804256626aec1f3078223d223cd8fd10f111de23c84770cd1311e236848c90f3357443c8c469abb3574a17d42f27e54d7623d99eea6931c0cd30853d0ace15841fa95c89b6318a43218f389abb21e461b40bf817e3caa666d3c333c121e69ae8e8326ba537474e986f007a112c2028db110f216bc3259993199a01a49a48533045a6054cab863f0d6e684c2a48cbe999b21e42d7864b2e5e00f46ae822d047603347cc4879880a))) (q (ReplayFast.packedGroup 6 0x21fa579c037274d07260e4802a8aaf39cca348e5e80bf00ac02f81c984aa464a02fc05f351a072402f99070aad25b6bd296c68aaf4314d458f9a8393017cc838e990056017cc838557340642dc5ab90ab04223df403a82252672464c4b68af303921ff44b7846906ee13143678c188aaf641c02f802b16ae69842d797bd00d2155c1088bb9077214843219234977300acbde80690b7600ccc8385af21f237cc9e787fd08ea04a468f45578b7600cc6ef90e721524f3c09796dd0ff9017e4c585571772089402f8e9719ba084c321897d0c8e61d42a0897699bb3aa472f98ad1c91305e56e96770661155e015805b00be262c03a91630b7600cc2ab8225008611c433686d50d9e21fc2a18519182e21e4bb68e1107d61af466e8b770dca5f946624cdd842642d243fd73d00b601d48b199dd013a0bb443f4c178a86146443c83eb08222e14d188e8090f316bc32392c5250d1856ae288888aaf00acb9e898b00ea458c2dd80330b5e1304112804313f64f3c32389b319d103161f5896d130225bc4bb87550682430202fc98b0056017c3238217177201d48b18225018a01742a08615098a123c33683ef0aad1856338846d08d2155e35e9182882318545c240c580562ee4021805f00ea458c2ab847080bf00ac4c58bb9018a010c2d7807522c621e42b3822519ba017ca3e8411182e5bf266ec4710daa1b3c30991c50c2e510c13c841305d20e8420b86c307ea1e242a08cdd216a08448c140c58056010c02d8bb900ea458c23880c50aaf699458d40c5805601d48b18bb900b6010c23886cf0daa19b4b9e85bb006616bc8e285df0aae21fc17680c501a267744a283f50a8664325dcc98b17720894323802b00ea458c2609193136717643fe92170a82120435089b2977300ac2dd803313f716bcaaa8075288a458a4d9c9b312ee071c4fd498ba6fe00aa066c3b129fd00ae015907700560334d0449898e6a15024c3c98713120cec4c540cd80563c9c066802b17722dfc387840b044a376445291631b2608c46f38e129b272dfc2d7922b1b8a22948b184bb097a1c3c4c0803d299236aca2a97850f3e259c04189370f4e0dec26d8d9312de1d544bb4dd9819a2ee43878b7f2e7a680c6ec8e13845a535c6d34dd9807a01fc01580cd299200f45dc8b7f081636ac3d787ab0fe623846ec8dc5340612ec25e84b32e7a2dfca2a93eb0c3a0a6c13197529bb349fc7534dab9cca1e7c9b94d93913a3f026a7d4c91cca35d46bb8ff928aa5e1480a8faf05aa07425dcc02b019a53245dc8feb217208ec01e811f01061e9c44e8f9c977300ac85c823b007a0334b14840b2c5200ac85c94c92cea2ee43cf80830f5e1eac3f988e11f5e49fc7624bb99d4e3fe408f9372819b00ac0668f268c2b2ee439e8bba83930cec1a0896b0d362602066c1c90056353c30a80cc9a9f08c48564615839200ac2058614965b003c9c24615807a4dc403f41c980563c9c0158e9b005600f40e4822d047642e430a85af0c965554142806126d64f3c7f590cd1f3a01248a146158c9609cc907948b07625c244d841c9805607222bec7ab11c255420e4c03d00fe1eac47087af0fc6085c8b2800f227207242ad936b049660020c4d5c50869033674d802bb20e18540158f151d1236ac06685bb00660624841964f1f16680ca9384bd0976515421c9785165a42620c4cf150b7600cc5bf9a1b246e4b64418935b1f161464ac8402b8c2a3c3c30a8e830c2a0334a6485af0056089470981890c3a191c6c9822d0b7600cc21c8451106220bc96c91412646043c6ec857d30be3e5410c964f114a25c46a793a09f2b3f64ac68f869bb308d408f8fd89b2700d491b97fd25b23e1c6ec8f94831316ec01985af2aaa4e947c38189045a655c2f094990ac222dc6c94189806a16ec01997fd031252649a490229c2700d4a6485bb00665cf4d0194a10c3a191cd39822d1c264e6aa50da03097612f4b9e85bb006651549f5c5af27d54e9610c9a68a7374fa421c851f294100ae2dd80330b5e192caaa91ed045a655c4d8936b0e121bdc2b094551b26498423e802b003e0ffc239840d23b659a28f6cd73246d47961dd851f2469364e2d791632736159c93046158c2a38bc06686151b2600f421c91ed23ca1874a4a82311d29479621c803d0b5e479494d51ed887200f463999ac9b2700f4066861516fe61f46c94b2d8a3e2cb230ac61533de10e406694c90c2a00e49d29697080e47b468c94191a3947b621c94c9007216ec01991ed2c5e6056d478454ad2f4e9406686152d2d4d26bc285670ac24d24930801f22c55a5e2d7864b2aaa10e4a6480390b7600cc10b91ed2c5e115441988e133f158be77294191df147b6a6497850ace15849309163003e4d240bb91ed1146056c77353a5819a1854b9e85bb006658a4d0184bd0976101ca2a9785274a1464b4f53a5a74a42d29d3c6432c5d4e9693f949f08a9479611699aca11b03744584615a3ca0334c838439274a4234d018615199208b47d4995729325a5a846c5bb00661854664822d211a377c70953a5887200e45bf9a1b3359479606691e5274a089421c85bb006616bc10b8615199222941168c73086a655c38794992d2e35546d353a5819a479421c93a49c271c3c6d34615842e00e4a4a86151c2652629d2da03097612f42dd80332e7a16bc9d29a030976) (q (ReplayFast.packedGroup 6 0x6dc16885408de70fac79f8155128224dc4a488a134621bcc578894f06a624f40c68bf095e3176ccc981ec8de742a410c8e74879f0f3c168918712f10f3e1e782d111a625e21e7c08505a20f3c379815318a21dac3bec54103691dae2d7898b02d253fc8e291f90c2d1bce16883cf0a8206da1e7cf3f02aa30ea168c77d0c8e02142d782d1233a0c7c6a082f311e10b4604286470efa30d42d782d1033e0f3c4448bed0ed627ca168c02b010a191c3be8c350b5e5554ceb82d102a6069c0cc80791abe1bcc37e8af08de7191caac87910f1a063439487272b326262168c02b010a191c3be8c3533ae16bc5f68c530366262c1688d5f162255ea168c5af0c8e1bcc015877d182e021461a99d734060b4462ac4c508d24df2629c77512f131462d785de986b3cfc0aa894931fa30d44a54b0b81f210d24c3c9af130d1df65f6877d02a601e437e85af0c8e555401599d71abe2bc23becc5117da191c04285af0efa06dc0d7876b238a2c2c30b477d98a22fb432385af0ed21df48e28617035a0214585cb0b23f131463238085005616bc79f81551abe25244a58c511a8223c41908595129931463238c3b9296252461ac597126d2fb62d7955697cf26ec6298c39068e31b25efcbe717be0cec5f64b15a1721e1485d430d810a466c0b4830c85a32c440b482d102092c462d795550dfa1bcc9cf8c1730a12c2e03b86cf0b5e10d401599d72aaa5dd437e8d5f22d24df2581d3af00552c0603c85af03b203ec21a46a380f20384ceb85af0d462bc69cf843495d32ba458a8af1051a2c0a574cb0105220a3c5744b0195ce0a645804b0795ba59dc8d547519bf61d44662875918c91d463a987510e96318a582cb11160a2c2c1a08b06985f0a3449b4b57a336229c8fb8b5693032604d2d897e981f24dc4a48bf18b3225325e9c93f129a253c1858940972f303c606874f17d92dde5e9912f176d2d5e9f48f2e86b72ccc1ad49dd9bea2772577c9b315dd27964f289e30e6e279a378c1730de12cce5bb97e5198a1cf46314b318d665cc21adc35b21812bbe50d90c095db5cf49154a1bb06a286a4ded29127121e224d7c9af068656524d7c9af069e26f2504ca093402315a504ca0906a60d1c6284a09985e0d0461a49fb93a6275439f89d892f325e4c26859b0b2e28224f9d1c504f2185a4dfd0c10a3e65aa4ddd6bf18960cec62c49b3b00e26ec1a08353135d23c61e088f10451262e1d883ad0c2d23c6899978090ff1a648e048798ad600aa3e6d39f020d1ea601681ea8c071d748d28cbf0e863182238caed08e2166c59844719672165c59941c98056091c0e44391826204d47ac427184e22fc44788c3b068631521adc39106b6310c1a78c6486b70d6c1ab8c3487232f7c607835317d90cf6ca885e684e30ecc19e8bf08393192c138948b074a0aea042d3f50055017e290995e8057017cc8390c30056021403a9163097a16bcb7a81c904aa052c387985f07220cdc1c882e9073e46fc1c9439187220e3c18891be8393017c74d805f20ee02142d796f500be42e43d487cd00be42e402f802b010a0724238840b00ea458c25d84bd0c06353a3e6c02b0086017c85c80850392102c112807522c612ec25e85af2dea5cf48cf94c328aa3df4bc287fd1a720fac5d7847f05c646da3d4c11b1fd5180e0788f9c88e311e485641c9850a01846c9408580be3a6c0e4805f20ee021402f898b081600ac021803900be42e47ce95510f3a433494e90ac83a32c6c97187fc810b07444c5805f0816089402d802b2d2a010c43f802b00b601d48b1805f08e2150c36a86cf10f202120e8c98b044a017c6e2802b232601d48b184c113f6191c4d940859a720fac90b8b8480bf641c042805f20e90316a008fda80bf00ac02f89f3010a641c74c99070056017c04280c5044a00e40e88603042e1f3432187a9290d1f369038ff728323ea2301d907010a00ac02f81d10072031411284bf0282085c3018643290e464ccc785d907ea2e5a301cfa906aa554403488e127a620cc22a90b483a3641c015805f010a16ec0198dc12bfd0316a698b57342201a474c8039042e0d54a0b8f68810b00ac02f89f3010a3a0c015805f0b7600cc6c981d1010a08948388219018907460428e83010a00ac03a91630b5e017cb9e805b0b7600cc6c98225097612f48388219233e010ca2a84032f0a152423f84dd2d7a0fac93085df2a0e180c4df907e810b00ac02f89f30056017c04285bb0066364c11285af2dea16ec0198d931d2a190c10981d1045e25f43238cdd23ca467c74041d19cc2467c3e68e74810b00ac02f89f3005616ec019805f1b2608940428217018b00ac03a91630b5e017cb7a85bb0066364c7be922b097612f4021945508065e1423f8baf16c6137493080c50bbe15eccb380292a0e44acae2848f0c0606c417697a30c350216015807522c616bc02f96f51efa5cf402d85bb0066364c11284bb097a467c021945508065e142a48baf08fe1374b5e83eb010a498417185df045a15eca83861d2b8a180c9078263042e2bbc4df90c1216a46dc1a881d10535364e03a91630b5e192c12689b12aaa655c9cc857b3385347e23d92a080bf072402f4ce98e16179260cc6db0661017e60c805f1d053066015919300be306483c4cdd8772148491a4c198056144c12696b317730864b4f487faf7a) (ReplayFast.packedGroup 6 0xaca64880f33ae15a49309163340647a445188bb115e68c440a835306ae22ac0f488a68dd7021461b802a83930214a64802b33ae16bc142864b048e2dfc9b48be500c255545839957039215a437b93990e5e1af48fb82bf114e5b140f189ae8617021401585af10f261bcbc2936906161bac17382f107cd1bae185802b10f2228404285af101e4da4bc299d70dd61bdc9cc85db24ce01dc454d36513e51bae042802b261e21e42d780850bbe00ac9b4986f2f0a0c2c8cd88a1101e675c93091d923c6458a185c02b10f2228404294c90b5e61bc40793692f0a060418582f11a8222a438491b50dd522a618582e9010a21e4bc286c500564da46a082f1114216bcc378181261e00ac04294c9101e675c93086eb22c644c4b2f88e511522294457828d21690c2e01588791142094c04293692f0a16bcc378181299216ec49e82cb05ce0bcc07080331a6247cc11485df0f3e0c2c2708470927b00ac43c88a1010a16bcc37880f2f0a0604ceb893d03ba464418588ada61e4982185d4c9235616ec8b188b9115a22bc455830b067622ec86085db29fe0e8a49ec02b10f2228404294c90b5e61bc8d5880f26d25e140c0930f0dd700ac04299d70b76498435e9163117222b445288af0dd60c2c45b85db1175228601580850b5e61bc40793692f0a675c2f085e506f203849cc801f005a01d40f78d4129fe2d5a407c2fb101d1ea6ceb82e7062249848b1801f0f51103e583926122c6103ca8190a8901f16bc17f973d2aaa424432582788efb111cbcb4759ab5e299a02fc05f0a3e24fa3a9d9391ed63dea3a5c2510b5e24f42f141df997e077c66046bf997e327c2528ac0870b318460582931769067e0cf83850ea61d6450b438593aa1d2c4eb437990f646440f6418d93220a2c4d14085810a0e14015818d04a255ac2d78d5f10f2179437c837924ce07b418c877c870b00ac0c682512ad6150404289490056063412885af0d7e21e42f286f918aa16bc01582510bca55ac21a801f005a01d40f988f1070a228202fc05f101e418a4a4c02b031a0944ceb85af00f2458c57684c10986357c9cf95f319d11afe042802b031a0944ab585af10f2179438586f90d7e252462a916292974994c1a996b0eb628624a4c01f005a463c0f78d4129fd24fe291851520b924f6b8489f28d7f21ec35f81ec91e32cbc478493782d2041a478c79f1df11df66a083c1045244cc0fc861a850f0a1c9e2476b929e25343a5894a8de759ac3c442878de625f414389a68eaf1484d24474f9422285439b8a128e8b330c660873d18c11d0e3ab874514311bce14a828b12d10636015808903191b4617486c28d970cfc85c46a38a861e42077c8a701de229414388a88c8b274c4e183411425103e45688ab068e22ea0c6c02b0ad606321c8c0212ecd0c366a0831911e10b465728afd05322be20efc7371985063616881df010a252418686cf239e458c2ed861d0dbe06348cd8391021e054c07e898716290e461688085031a466c0ef830d0bb6252436791cf072235048b192c90e2a19c48c8840f0c8a06b48ce912b11a1191679f8547162d103e9a68987217215044df4391a1820e444a0893d069e24e2186c18d0b5e02140158d5f1a8223c417581df05a20c340aa81530ed6222420743a393f60e8c3ac87471431103e015827929161b2cbba430d831a02146a081df0da20c321e7d2bd21710e8e508874314290c360c685af010a00ac6af8d4111e20c4c168919123360c3470f894b1282253449e893f0eb255ca186c18d0b5e02140158d5f1a8223c4189831f05d6077c16889490d9e4d64c2a95930c2e3cfc186827883bf25242d781df02a60e8c07e843487470214168818d232235048cd8949005616bc1e785e483bf0214168818d2322466c4a4802b0b760e8c6f58add03be387cd388bd2874743041c883a31282253c0ee83531279077e8c88d41233600ac0ef81092e360f3ec2a81dd1bd626cc86043a3a1820e444a0894f06ae24e20efc02b0b5e17946a0919b03ba458c4d9810130aa43040ef890d1bd50e6685c90a9218219140cfca1314221d3c4e9418d810a2524168802b079e1bcc1d1918715e206348b9819f2f224aec17c839f2bd224dcacc8104831b0b441d19187031a054c03c83cf22c603f42d7808500562bb41d182d10de6069c1cc890726f90e66a098aef0d46181c1cc418d874600ac04282d1079e1bcc207971b03da4ec40c68c0f1c3e041c08581a115ba286c1c88b10881f0e8c015808505a20f3c37981810b76103c70f918711422f4c7be9162881f0f3c015808505a21bccb4683cf00f2458c2d7808500562bb41d182d10de6357c0b5934d020261542078315280a0762207c02b010a0b441e786f3074606848c3840e87470f3c015877d0746176ca6343a38efa00ac04282d1079e1bcc1d1815303362c2c5808b510d264df2585d71b03da4ec4ae6810c9603021401582d10efa0e8c0a980792416458c07e84c1169e2c2c580966300ba2f72585c2d1081d0e8e3be802b010a0b441e786f3074615040d743a38056021416883cf0de60e8c0d183e706220c740f691e322c64d34964840f9616485c2074b0ba18227e4d2149379c3e303a3bec02b010a0b441e786f3126e1df40a980790b5e2c2a588d0a9218227e4c238b96929301e4cf049378056021416883cf0de6)))) (q (q (ReplayFast.packedGroup 6 0xc8c073475382ee1d4c4af4b1184723c9a587c0e315812c2e23a946a96132fe48ca4afda32a5bf4c9f84138a9a4cf20bad73d00b6010c03a8175232a5bf44a2993f291a1a74209856f171a321c57e47e58fca001a583c3ef12792c0ea38925a9603038c06e892c802b0054c404afd8a8614646404af18c7a2bb62a1851913fd17e631285a904d2112468491750b1a17e2572d6b9289e134a05cc0b9153750ec2694a198e0e4c3c02283db1be255c429e84bd097649843c89331037a27eeb3591a703e11fbe14d936f0fdd27ceb269318931300ec5a547198e32453c98646cd850a0184123930f0d991d4639087508ebb085c5e846cd8ad657249e546038056180c39086cd0ea3146c1a146cd8c4e180a316d5cb2e59180e30181df8d9a1cd431681df13e62622366c1df0eb918b601581df0e6a18b4366874e83bf077c39a802b03910db62b385de83bf077c390836c8c5b1cd401596bd22f6684c36286bd1ba60ff417682eb0ce20074210848f322e10721a1c73519865e2c8f7834286db18b439a802b06da47bc50a436d805618b439a836d142a1b36bc5819e86db546c50a41df83be091c116863f26fe10e428f802b0d9a3c7422a8833343e38f21a1d51b0ea1077e31f937f03be1cd4015836d068627ce38489d78d7a4c221a1c02b0a3e077c9bf863f0e6a0db41a185412e6a302a1b6c5e70ad65cd44cb41df86da18fc39a802b04962ae428f89d70a92077a1b6c02b06da275e31f87350a3e566a3a2c79f1eae047477b41df84961c3cba1873509d6077c900874492a704ac9514903b4161cac36a84348ebb147c4ff475980b61c8421c851f105e1d64af7882904c615c4907954308391d6e2a498948eb3016c316851f088a1c8441b882f2bde21dc4148571260210742159a928e93121c65b47418e6a566a366d20308a5180e01590d0838f45ec6268bd1038e334a1b6c7350e1e5cbc0a4824b07ae5d14d05887b33490d668ad916d18890d26ac6965b2a690636044818c868b46e43ac4343a6fa46cc3669358851b0a3457e8be1068a2fa2146c28d06b20d24618428d961e0d0c58442878eba180c143875b0e92336a143c6030eba31bc3a08c6a839352644a9418d8392063438786f706da00ac13e91ef008a15ac9be899908fa13a42718743216a0a1c2ea828d12064664bb5919b277252d2146c28d036e26febf5919c850f647c3d48286831b07240c6825123be56f49be418d86da00ac13e81c923de26642a08743216a485c0c689fe8f0b04ec084436d83920db438782470ad64df423e991f292e1a56177971716610db6123802b039247bc9be899923661b349ac83d7135e434c01581c923de4df44cc85410ad6091c8d986cd0b624d641eb89af26ea11d4a7586df0036275c105821d225a27cc1b6862926b2006c34c86df0f0a1a544df8ebd1e96580c7dd49bf937e485c4788b288f0b0e24a89810f0f0a517420e436da6ea0f5c022837306da544c0f9802f13f6041c0d89299066d27ee10e83a92e1a0cdc20e81671c0a620a4f9c96d2245275e123802b056e545c5df49bf82ce26fc1b6810b0212009c0b58b31060526fea89838916625e624d7d2170a82180a147d4fd21550a36aa7828d27520a3a146c9d3051a269a4d1c42f097a12ecaf985de933b13ac0d484f092f3091cc6a49538c4e190487841c992a6072446998d5048e466c2b58978933711d49be43999832662c8d541c9b1aa091c4a9899b03ba35048c88399039226cc60c83310db210d24cdc56b12f22666b5e937c930f274c1a989b692a70944c6a474392a61d0c50887411429254e5028a010e7e27fa4a7c23b2acd2536294935c929312ec9fc493f88822a6a1bcd17b06f121fe357887e927b1acc70b47f1897e1fc2472cd290055228617988a08c1701d4326860b330649c2467c2f9341922ee2dd8e1c915f01c46df48ad8bd23352455c5bb16910b0e18382c2914f01dc5d748a580564eea450c2fd2e8121e635a88ce84f30bfc13c4815aa0642d213cc2fb04f22dd2147c28f134105fe9a5817e8e971d2c09b81231ddd203e337867d0e291ea617782ff04511e16882878522151dbe23484348e973cf4800812121f11bae6ea95988c9701a4829440fab32103a323c1631ddd15a63cf8f45023a3bba2b1c99913361cdc4ce440f820a387a18ec2191e6100ae015842116050c3616c838a8617123455641c9915e22ec1a988aa81df01d479740858a42146c786402b810a00ac2d7830b0392103c07782e705e203841f28251253503be01580850616072420799d70b5e03bc32385632f0a55549b2830d0e9615a493083e522c60c7445b88b90b362292077c02b010a0c2c0e4840f0b5e0fac128929b0c9603bc1779a55212103be2d7840f07d661bc2b4825125361c3cceb92610f52458cd2a80ee8c9748346a0831922661dba207c5af0c96091c5bf93692aaa4d94cab856907d2087c3d441c986160214a6485bb0392103c17a82e705e20bcc01980611a0635d46c68179045208640ad8952881f072404294c90056675c2d786eb0c8e5e14cab87032e5215a412881e103d2103a375c1c906160214a64802b33ae16bc375880f102a4e648f488a3115e68c4aed9680902b00ac04286eb101e072418599d70b5e21e490c88ad2992458cd0191e9115e228cd188fcf1dce205408f994890f3) (q (ReplayFast.packedGroup 6 0x2ca60ee8b4b16522f3c77f8e3101be18d49694bcf96522d2c0ee98cd20652ca60ee8f211652077485a8323179d286638383db2e5228646284bcf969607745e74bd7a93654a25e7c43929ba3aa401a851934a61b025c3c01b21552e0611f98c896f704cc9574b4b83ba42b2594c1dd215a2ca4790441b8d62106a594c439215214645ed43e18a7a04f40b497ad035e06cc1f091ba8a431484937924895e71f942e445f990ee17e2560ce4302b639024e8c11b1139261eb1987b8915f036ccbf4787887e60722fdc2f505e63282283c50709061732280c07330610e963c883a50f0d05fe0bf81b48527140445741dd852617ec0ee801b218d0a4e14989870bf607748cf85190c862742535d6f50b6a12fc03a9655261e49d46bf894893a3274473e96d110721f6c73e80e32f1e036c85e9655044a29ac52d49d19836115a4c3c5fb03ba261c32185190a86038c56089b781ba036c73e498783ba190c0ee85fb05262744afa90bd0a32115c41988e1106e1e5421c898708ea4a044db49878ffa156c4c389ec936f66a47634987930e11ec763498784321694252927c91f723ecd3d4293936e07742fd82931e12673c71d4293936e07742fd89870c8638244e8851913fe15241498af304fa436c4d382691f412bce022930f116e09e45b183ff13da4b4c45b8499094a27d4508840d232e1db4361933533661862149c045116e0a4c4cbc05b2a765f1cbd393348527016ccb188892e7a011498788b7013a2d8c201856524c22f9493a802f03b6075c239899712fa5c34ac1829307aa274a4dbc1dd0bf626dc28c95e31066238459449b783ba190c0ee85fb130e10e428c8de3136e08945358af3214926de86e853d136e0974ac18c0a96770dfc0824b2f8a26148483249d1844a29ac4be498783ba190c0ee8439130e17ec4e84b29a50238ea4e8cf2b2be243524c3c51903b91d3611b96648c8b19acd2845fb8c8a07744e885fb233e01a431e924910721f6c2908a0b00d2006cb2a978f216d17ee0ee864513a217ec31e898700d2492441887dd00363a6400d8219290e156c83a90c504661d3401c96b4930f077432289d134f617ee2fd80690c7a492441988e100364aac74c45fbb2a6006c31e84390a325514418818b2bea4ce48c989ff290e06a42ad81e90b92261c85b45018bf61404a3a4af38a7a2ed2578c55f1f1d27464e881dd044a2bc431e897c95e308641098e8293a3191402181dd0c7a10e459789d126722bc4a3380e302ee24b44b099390a32557c4ff882f09ca20a44f684991ee65d747b149d1965e191403a81dd2bea2cec0a3930f011608b428c84392a8a20cc470863d15e64a047518e4719e633dc29e8b290236397425f94e92de611f436f927513a23a8259dc645165e077428c84392a8a20c40c5924b2bea2cec5bd4a0f941e5eca59dc63d16762d2c507ca0f30212dee85d8e9733c63e625a5c63d16765ecc579ce9715e63e6259dcf9f15e63a72597c645165e2dec0ee84390a322cec21c954510721f6c41b87f32caa18f45a583b9257e098c9078157024e064a59dd5451066238459d4b7b83ba2cbc5784b4bb39e3a5a59dd2811ce12cbe32281dd0c7a4ce4af6919f13fe23ec90b4b118426157cce34b098a32378a56ec2112d39281e00d8f24937750fcbcd4727893e31ea322c1dd0c8a10e431e8451106623849408e2e8c8b10e46db455dad42208c3d292d083bb0774867435184320cd69b8963e83bb18dc5f6855d233e3a6c5f6855d03ba2d2c10c84211611077674d8c3b17da1574afa90b916960cd488b87170dce08645e78c1d1a8207748cd8c4b18da0d444dd8b3b027246aa19ac72704322d2c584833507ea4ce48c981a703d207845fc8a5a866b57d485c804516361c645978b1b2bea4ce4322813906691c9e5c0856d0aca086447d8b4b00ea2b7433f8b2f0d021c9c5038b1116c92b7610c95f52172011438c8b2f23a21e4456e966b23622dea5c0d5f5008a1ff458d8719043242e459791d10f222b74b3591a716f52cbe5a583b3252523eeafa8075008a5ef402d93392326542444499632bda066c0b68b2f03b600c48cb80ab083a19fc47d91d096f72dec5c0833b170d2cbe03a8b1b03a2474430787328e4f09e43938688962307844be4727a4e61c9c36788a90f1926deab783db0fef14f4bff8a188abb2fb461d855d136e1fda503cd4126f526de4db89f31d8a34146818a18936f34c47a98d33143115765f68c3b0aba1fde85c823724a115765888b2f04320ce40e18181132e25f40ee92d7136e281c2ae8f2717ae45dc18383970fed315e71184248fdf08643f74c558f221e34b3587271a692cbe5978e36987718dc61d4c5187b630d438381492cd65ea261dc225081625f261bc2d5213530d629e87072f2930c62438ab7196a129464d4c0f8ce2672a3c2da4b086905ae0b5832b0f092fe65d280ad16f52fc606e8ac0978b15d45e24bed8c6e038c49680db01ba39e25f4c0df11612f96b9e805b22fe530c018926117c3465c21a97bb08392f4eb22881b27b91b2e1c486ca972f139499c47d78faa1f5c3df88e128d52dfe06f80e3124d2d5e25a85110dce132a5a8c425287654a2511c12714452d2e11682372fe6022a597c239165d2d2625a953e965f632475f4b178dbe5bca58ac23931910c8e29e814907b61c1c06181b70f22) (ReplayFast.packedGroup 6 0x69f47304d1f889600ac74f45bd8b7a1352684d4ad1f9d335666a8c6c9a0b04d40948e7499ab010c043810f0a2618a421d98cf08a531b6a6e8e2e9583397444d8e7090cf64e456046f384961c1432a86f307251b6e06d891084db03d41368030816f219c05b46d98db21b6a21bc077086d219e2258c6d10ce335426385430a32340e07180dd124d33e61c48315036d335626385e90a57570ca84852b1983016c03b841d086f545cbdd84368a5722240ab843b090614aca9c4caf867e1754582452b905e20a42954437b1ca10d21ccc567086d0cc619886d9073130ce17682eb317909b602d9509111209b40b898bc90cf33544338249195d219e66a99e310ce30ccd448f7690cf67ac66045c190ce170266ad4dd19a933a621d8f890c5252a4ce94cdd81be328266ad9e31db1333eca28ed698f73b9406e971898db112c63d8cdd232608b466a8c6d19ba67ac8c9822d10be31ec31190750072333c4328fe90abe085c00c977a99bb27b46368f2499ab6a0cc858850999f188c2d4844b3216170a661c421198531ee63689ed18f5330e98d919498db14946364c7ba18e4dfc7924437a79a4f3a05bc0b7086e31ec619903e98f702dcb148c7a990330849914c7b816e10dc5a1cc3300d110de21b94dd1685032ea84826d2b86222402d80770086217c99c9a750062032c9a8841d26f21ff25a1cf2d33d653547f845579e924dfc886452b8872144cb76443780c2155c21b852b10be18d498a81690a265574418882f24962d0c1218ee92d723c8a5a1d31502d20274b14949118f634bc68e85a72e4d14ae22580610aae10dc98a9629005601dc2638c812326697c99c822d021e06740cd896d1686112c28984b50a5608563738214990318d4bd58f2496870274327933331e61e42295d0c108422d0c37093aa886f4c540b4932100ae5444b14844b005614ac42f8f471dea34ec21b94a33106144c1219333217a65ec7ae452ba62a05a40ab9629089600ac2958f4719023bd2295d315089600ac03b84c72326697c99c90bd01ee25b498a819b033a043c225802b0872144c25a852b14124374bbb933292db1b3c97791af0ff9155e98a81692642011cb14827312da330c31a801b006a01ec26384392c02155c10592249987006c225802b31225ec491b496d80364c540b49629089600ac80497b132e102decf180b683bf112c0ef90c0816f330ccf480b7199e112c01594dd1dc102dea6e86352aba20c43df883311c200dc3e292f724fe037423d810f026a003410b80b71db63b5c16982432e8a1b7c4b64cd3842e4d02667d4dd1dc5330ecf199e9198533261208ed899871f1409981291da93306a6a8f6295e70b545794843908650ec9ff421b8252086cc164cafb3ce022a650d4fb293e5ada64fc841326d326e08e80f0990312dc28995d698f7528c139909098db5c8ca52972a842b18d410a4c65887a569a631d5c32cf2542262cc20b304d1b6e36d843498a304d468f4c3ba6a200c260ec6e70a4a085260dc55f2ad9302e37186e521e52fe611a92cc97ef119c2754bed8dce2fdc96345f9847217e403f4be7812a2f961348f2c91a323448cb93348ccb199401586628bf317e43d74bdb8876332214ec235007604c414e4b7f9ba618cc984444d890e604a211c01b2189085610a8423085658ac2264b7b8c764c225a5c6b70abe333a594c55f26850f1e1e983c706052c3e3c68791226259ac5f34ae58dce0fc425b94931002206c4208ae495fb04ec0d94aab8036432250cc62d19f232024f6c4b532de4a7c5bd494d925a27d424f84991422469c4f648afac2610a42bf47538aea121c657474b807a5a12392c70313464f4a2abc5130e965c52206c38d071e094417043a5874a65b2029c05303ba42c21dbc1dd00a643bc21c8f37076e538482443b780a6077485a83b721de018428c8f37087228645ed90a8876f014c0ee90ef21e6144c25a95411e6d064e0ed87fc82eb16544a6405380a607745948be5032642d41db8b8700b640cc28c80e30e4a18d49248175106220dc41987c90f2a2384416855701be49f4a608ad1081a2adc3a987fd1556156cbbf475388ea0fd4258859915951c965f28053165207740c990b5076e038c8198519008601d40a084bf2ca610d411685a70c6a4924ae888330ab6157c470882d0ffa11d439280df28c649f2392ce8501b659543928a32876f41141db8ea70ea63fe4a348111227e1f4c9534753a08a3a9c06f80e30ea61c1cb2a96db210a2bf4112840b07ea157c52b47538086594c0a08de700c242a40938a330c3e43c453582588e4b049c85443b796963a9a0c9cbe503ba064c3ab8543206664ec75480df0c6a2c3a0c9cbe503ba411487685170a8641145bf8ea682bb49e4b1e40539652010c5f281dd00a605740c98f7528ce5b3c7b2419382ba010c0c9816128ce0e760bb88ae8327146421c8043089e4ce4a33882f021e22747e7415da08a3eac28e8ea701be4ce40878141307e3fe2029cbe500a618d4576405397ca2ca40ee8de51bc241148768fab0a2e014c85c854324821d4a029c4470a2e12d49748053108216a4cef405382c212d4974812f1082212c8a0882933be1f6c9fe815d012a142c2d6819300a61c941ce83b697cb2ca40ee8be5233e42ba5f2c1dd165242d474a90ad098e0a3c47d8bcfb3c63e5a5a5d99921c9))) (q (q (ReplayFast.packedGroup 6 0x253c0ef89ae8d2b091c2b586cd0d2a25e20efc61d03be429c8ad89f98f562384d4349af8c5218fc7e649658bce178cba1854109d5253e01a85192b5623ee38185190bce178cba1854109e2132608784c885bb0b743e2c6291eb50b7630e818d0e0625e43e28f2311f6146416e48fb8c523c7478588978072502216ec3e30a7a1e343c883ab05ba28223e2c6291dc5150668194b8831b18a4c4e4183a1aa3ca421c8857031a146422781832075063642b8f290c3a112c0c6850f242e0f8cbff8897264648dc11687c526fa25e48d986fd0a824f3244bc049006a18743d387ab22822384b9d955104c6082c15b82470c5269ba42bc6291f89063601a84390896113c3608831106608b496c88e126461f149be856b12f246cc0c693b30dfa16c42d98b310d121506235904e869318a47ab433d867a15041a485190eae10e428c87f1806a0374acf94e11efd15061a490d508a6112c69c95d529e21cc432d8519087200d4a4a822d1a3e3f24b828fca88a714643ab441bacde46fcc3b82b48693106c21c844b08a6147c08792f30286092c2a08611008a5724987856b26aa4f34add83488a83143c042966107b21954c4b842f2351147e387824b1b7615242a044538e1e092c21c83d702926754ba2957f0a3e00d42a0850f2e2a114c41988e10de65724987856b27661792379c32d0f3d15066828db2865b5bbc196847f08fa0b841779455112d147e0a4870f0a3e26bc30895c9261e15ac70383498692347228fc50f0a3e369c277441b9e52092c21c844b08a220c441792d922824c8c087841b0a86146457686551fa228142a08721024a419a2a0d0692d823f1a20dc24b0872112c1eb87f10de6485c2a0841b18ce26647e288571f8d1fc61d58fd10e0a0e3a20dc3d70de6335219ec33d1e5600d421c8451106623849048fa0867b23ec19e8d390836146425f8079006a10e4225971508a620c441992d911c248dc116894f2b924c3c2b58a99276615242f299ff13fd106e21c8d35006a10e4225813d097e4f4c0b387f10a1e27e4a7496f308fe11f437b93f7091e0084013802f083634eca4a82ef045a08ec16f81f31b411fc609e84bf27a601e401a843908965c54229883110664b644709237045a253c2b5818d276667fc3f8847f08fa17924a7c9652e6a04c4674433d91f60cf469c45e58bca2cc49e6433d8872112c4a792170caa00d42289495106208b496c9323021e1f149be856b12f20cf405495bc8693346469f83491a85353e2788b3124c123ee794851908ae353c23a88fb31f218426a7d37d0c21147e28f8d429a7712fc03c9986883751541fa841a91f720cc470882d11f534e621c8d3588a234c641892d918f5347e229882f228200d402495772906581a684cda709d5341627784f31b4e340e1fa8da899ab10e4225854118ce3e3c7e28fc7042e1adc3908cc723222eea633c04918ce56da667d9392d2531ee3cf932298db029408d82d52c1d259601a843d1bfa5c54b9a8131316e41ca4a7c03508725c5422986c1021e20bc11691410f8a4df432299bf12ca4df42b580350092581c048820b02ae506c9d886a10f991f164a787c4935f115c41988e1105a3ca409e84bf0c224f4c9be847511f7569463d47c59f6643f4c5b908e8eaf665c770461188ae20cc4708215a5ee012466741d1874e0cc205bc0b71d2a02dc0e882150c22006c3ab94d51fed1d5ebde8b428c23006ca6e8f30800b001400694de83a302dc0e882148b8320cc41c88e10fb649f40cb87c48a5b170422b41d183a2112c26385430a5a340a0e8c757089600ac02d973d00ee131c0308c6d00865ef4d3d99dd2a1222248c9808705da066c0c9841d0c1a1824308843511f6014c0e8917b135d064e0219197091e00c4233819298db5b1c41892d92a3a3c82611c0df209114b6263844b0a591d5e0308757179f010c02d950932c6080ea38805b2e7a01dc13d82eb040a080a3e2c21720451d5e3e2844b098e1d5c2a180e3124e037cbdc47c580c21f140218c228f8b2f3c2638d7d0f893146cd290b49847016cb9e80772a122224cb1816d2a765f1c1758203883a465c1014c1d8eb20eda5e7c4c708522f3ca6e8db08853016c9d18169027651c460e951722fa0814bb48105004210a260ec05b083a041e8cb848f0982041a5e7cc51215118e6225861d0c72014a296c52d349108565e780b7816e085435148839cb61e7c4418e688d47006c74c4513847e4cba10ac0b70a26464c021937f045a09240438e97021e149410a8e9e84db010c043888900b64c8442f807704d9144e05b86a32c52144a3e8c43b1c5218a4d3e4513816e1a8c28987d08a57013473845138a56537421d85131c5612d4314847b0252308a3e8d8a71c7914ae26395c32a1222240ab8cc1090614ac3e88e6a9137123cae2867f0d066442295c4c70a551a8e66a8c6d0d46391a354ce41247e52b2351cc1d1d42347c35482492482022c08786350a4a10f422988390fb620cc41688312496131c2258d091136036c23d819709625c6426a83b30d6a39b436f86a28d5310f460e8ea11a3e18d468284c7089614942298831106620e4925818b105a1f6c3548e7508f6036ca3984d5032e12c486086df07661ad4351c64f0d451aa63548e70983b3a8468f804333d6697c8c9822d010e043c60e8d29887a391a60ec635183a) (ReplayFast.packedGroup 6 0xf861f18cca85c31c7449f4183b0ee1b0a042c0b700c2060c042842305c20f84034841b0896525c00d92133282425a20dc0690036484cc6b910c87c3112c1f094970835155e10b969d15fd106e00d8aff10624b6491b9323045a686c087870f07ae5d14379838e87c3112c00d84210aae011457f883125b24c8c3cf83e10cb6374c39d910f083666c22abc01b312247b2170c42305c2155c225949700d2006c78a8cdd1e9118b631487c48aaf18b422594971e3a16eca1785568c5b018400d844b292e3c5410b86291a5e108406e851914323d2c35b87210c5a546c4f3462d97322a84bf5952e8a833d1cc738f1a85c30b847964507ad421326243951e85c30b8400d8f4685c33c9431197aa810b060c05b80610a0e150404282e10c5a10e428c84c88d7f092c3878d088993112c03b805b2e7a063435f803512ca56ac47d85490992539a47dc65511f526be90782fd2edd1afe23f847d29724ef421a8561097e135c26f84dd0a3e319c2f285df05c63df448196bd05622bba316d5c3087214644b24553b27e45f41fe42e1806a0b8421c973d00b601dc28c844f0d8220c4419822d25b22384991810f01ba18b4828927d008a082caa39a5d097e2bdc21a8171113610745c6855303de16e41fa8e008c5b10e428c844f10624b6401a86c1242a4c92170c43900b601dc9eb87852a12222417683dd11361074cd697bb2a2e10d433e8c63059308b464681492afe136467c408580c25cf479589af010a063698795c90d9a091c2b582c92e4a381c16f408580ee5cf404280e3031a3cb2042c50f010a1c0c32a8c590c590636b9e807708960b8425f8435297233042a4818d32ca67fcb3e86be99830b84b9e8077097e10d4a5c96ef0e061954633810f0c52115c418883310721efc47087db25ee0034ca28efb1e26037c92f96a706a62b5a170d73d00ee112c660824b0e1e369c21a85b3297213ac2a486552b760f642b382e105d21ccc19b96c30f110b8636182e10f120eac1c54cc18c525cf403b814d18ce3cbc63dc75908a9319e381865518b213c470098650976661262cc47f08fa52e49de8561270d26be79680612e7a4f5c16489ae965f092c38781492d7529ce02d807708fa02ac247803107ee251250cc7030caa14f450c42c9808a087c16449af8a3218a422b883311c20374b5b8f0e92cb34c422748078c521846b1d96b68be32a8c53985f1153d17368cb99b7091d150628380610b76201c2a087850b9a635c81f45cd808a16ec3c2803500b601dc225843b009a188cc8296af045a090428c8759206a5c54820870707b2043c308838f083a2e3401880ff111115062e6854130522594c6592368b9b16ec03b93d711120bb444d85cd305210e4a0345cdb05617324b2d94b205d1846022930f2e7a016c03b91972fb2498430884348f0b011402d807727ae542444482ed113610745c697bb0f0a00c2403c44b100e3bf442bc04d1e59201e9eb82ed1e5a188c44485bb00ee226c2e68877106e557a256c55b0b324a3c23a84ac8f8b58e4b5b46118b7219fcc874541806a16ec225843b009a188c5a094948a0f5cf403085071e5210e430887c50a3215042278045048e15ac41892d926463f4c79f888926ea05cc0b892b131063bb22a0c4390a32113c41892d92646201c2a090d6900f049481547c5a23e419459786292c4d184679495092b863304241888902ae10e428c938b1fd9150666e903a8a0f435c225804d2076141cae18623087600d428c8fed02325c52283c44b1eae013478395c31de612e444481570c4610ec28c955f106e20bc43b88290a0d12ae06e9a4486bf578481e434981c603744904215806a18a44e341838306085219ec5191f59085600d8f9b0a32281c21c8349332d060e05b80610306085419e835f087212ac2a094e11f011506255862309fb1464b138f7289573e8cb57883125b24c8c419882d11c220dc43b882f2bfa12ac1eb84391f0a63dc06e879f001649f4a78820b0a32188c2dd844b0cb6609c13192fb2f8213f4c8944ab806a6034b89435f842a10e40ef83498c3a0b7601a82dc842b112c030833d0b7610e41af852d1dc6188c28c821509563b942a48721069112ae1ec86232abe20cc4708ed501be49f4105883710ee328476b824330ae0ad407184ab0efe098c49785932f81085677186230b5216ec21c83d70c223b8caaf883710ee3b94980826310662384225865b042a316493f452d8c6a15021afc43900c21a547718edb0c461464aaf883311c220b43e28ee50c223b5406f927d06ae156c6508ed70b32366c94743578c46557c41c87db0a3216a4428852d06be0d5c92f47c599925ce2308c53d0957188caaf882f31ee002c06e8833105a238441b88771062062c28c85a91a32184493f94ed08ea12c42558593315d1a5621c80490a3264922a0c04925ea557a1a4c65b06850cf631a8f9f1e52077e01a89c683070cf40c1834903bd106e31488068693112c30e83490f8a00d430e843905ba253a1a4c24b07365cbcb99870f12ca16cc2a096ef1ada05242a4824b07b260f420d96790715077e30e843903be3d5401a8fc305bb146457f86c1045a1a520efc24b0872146422788570692187434a4183867a060c16e81df135d2cc6a678c7a935f18a486d494f8c523f2234ac83311c220bc8a0803530b9077e30e86950872)) (q (ReplayFast.packedGroup 6 0x1f9c741855f1d423a0c74b853308350b268cf8e70831b001405b8061031a58a4225802b059238bc1ab8e5331ae390a1abc43d29c239c2197c0a924e90b267238e9d1c5e112c0158e9f0592011498786350076607cbfe88312a7a4b6467b83d7029212ac03e8dd30f3e01e425f81672baa234493a9883060611f457b97d1034253a2164c44b00563a7cca58e82831b018405b80051d3a0d5c16484fd1c8e38bc750973d031a01dc225843b095a0cbc125870f1b4e10d4a5c86bf0a1e569a197c44b095a00ecc3e832f010513f61648e2f1c8e016cb9e95c327ae063461982ed111229cc0ab8b2f30fa603c96c88310a325cac98e8e6a859338bc16484fd1d9a10ecc7a44fd859238bc31a84ff09fa58d473f44ff9caa484c72144fd889614aa164ce9f1c5e0b2472a805b2b86026c735878502ae60a498e42c99c8e01dc02d95c327ae45fc04d878505da0f740ab889b11061074a8b97bb0cfa10d463184b305922202227c2412c8d0d5e0308005016e3a741ab844f1c5e10f4c7a844b095a146463244ad821e147cc3d444f9d4238bc74f86290076113c987856b2b92556c41892d900fa04c474b8cf71c0d113e01d843d0a325c546fe810f0f3e08b4c3e83d70e1e0e3c196974486af001405b8e9d06ae38bc31a843d2c4a39c2211d0032dcd0d5e0308e2f1d4218d42dd843d08962d8467b803b1d065b9c41897fd25b208b4a9e973f07ae052472e84bf02ce53c4aea865b31060afa042c2411d0d01a60988e86800b02dc042800506ae01a4211885f0896521c00d802b00c23e6c99c9927114e19dc99e406980d2108a1abc005010a02dc0218357089e12b4a33919f089600acb1484fd26a6043c7d0844b005603740249411207913f67c8902d28023f82256c0430fce467cb14844b0056519c7d080390386037421e8049299a08340ac8fee841b08347e7444f889600ac86a435786ae113cb14852d10be3e12229cf7d2f1210d2227c0430fce467cb148bbd1ee6037ca3396b71f3269647b14357a32658a4122803706ae62ac7c74357977a3e7a002c085016e0014211919f1af509b6171847f0d3d00160428005111254248c9885f26fe4ce4116824905464acc15282a101e2467c071826d01ba42f448f8915123a1fd41a0833b077a24c448d958b05c509b613680df0c6a24b2136d03f0c46577cc8489c313a620c48128341300903c613680cb16e501a68cf992b00d1001604280b7000900460ac940d2899001600298ff0022217c02192390fce03c46939995021e0d5c06f84530a66113a229cfb51f263dbcd2c96b6889f18b47c243579eee3dc47e7803701ba0b54052960d2d6d03c64a78f7f01ba18447c84011802210f40218357332a037c0788037299a0d7e0ac8ff086af10f406e8037299a05640789467203903c601b85330092491447088332e550046021923901e2004216ec21718d903c602192390282043c0788fce841b42f406e87f518da40b2008cd272079002e585937c800b010c21c820d0fce00440058005048a594cc9594171edd001621c992b1f263ed410b823d05aa049c00299312b2d002e02187e706be09149a99653021e0b74b5788390fb620cc41688e1105e14cc06f927d03224a9c7b392cf06ae002c27f84ac86bf2f24b5788310f7e062c31185a90fce037c00296cf194241cc7b0921b11b50046021923900221a547c04011808648e43f385a906be0914b298fcf2d5e20bcbe2801131ed106e11e885086bf0d7c5e48bbd205d0d7e7b88f7705aa08f489b855f042e1f9216ed5652d5d083631a9193045a091416e8dd11f8a386410690a085bb5abc418818b2fee2f2457841df991e1c9c54f4085810a077c139841b016e018416e835f00d214cc06f9391284e47521afc061016e021420d81df05ba0d7c21c844b0056146401a86c1089e20c496c93231faa0494087973d00b601dc0159065097e10d48288b410b6a4c3c6bf8d4f2fbe13b21afc08503be018405b841b05ba114c21c973d00b601dc225806106be18d4ca5940708a2090441892d903164c8c0879215097e10d42da85a7204240d49878d7f1a9e5f7ca7644538a3218d422b883125b232021afc63508a220c496c9a5d26450b76225962908424c8400e809d2c52006c21183ff080211fc23e91c90c7e370493941df816e021420d844b00560b740ef835f1efe14cc21c87f086bf18d427e41df85ba077c225802b06bd0b76225802b08a60b747d044ab87ae193c3fb42dd887a112c01584ab0c9e0b72255c4ab21b9114e03086d103be00d431a86f3261e354c21c8aff0a32501c4199715048220b47cc80dd0f3e01e425f94f124ea114c7d246f38a3210e4bf686c083bf18d40ef46d1889600ac368833d1f851b4631a8035138e3e7a20dc0b7010a106cb148a068c7f5444139807725fe186c32798548837106c225802b0c7e3b84c958f088c7f10e4225863508a220cc47095a51daa14cc06f80e3125a249c327854888a711f4adf84831b45106e030841b089600ac39d83d702921bcc229861d0c7e3d7429e94f12ae21c1c61a8c5508fe1b4239dc439089600ac37985191dc21d5c01b80dd0c7e53347ae815702c614f477a96f32b161cea379c4390c6a114441988e10de51cee25f80792eaa54ac19880a905f649d2379d5a51db1106e76f8049087a112c0159a171ea9) (ReplayFast.packedGroup 6 0x3fea1d0c033081a0014019844b292e0e82214c01b0066112c015843b221210a4225802b1686006cd2f9a8921f510ee21d8089085110ee0198005003641d456e94fa885300cc00d8f2500365374862440d889600ac55543a180363c945ed9074840b09f432f89a683135eec21a4033840a06242fe8033089600ac75080891d0600147238269089600ac002828504fa084c30840338742112c01581890bfa00cc20695c9261e15ac3118ea11c8e38bc0028269050a556c67b918b1c0e09aa206c5fd000a112c015840d1c7a3a446b993e0881b17f40c483a10896001414284c7005618c4206826904fa10a44d389850bb2095c2ed89a5067226ac112866312d21cd4333888d0ff216644d4966b0f02267c99389a0881b10e40028e451612389a1d0c3a1011206242fe83a1089600ac02196d70c463a8421d80051c8e09a40028e831d2e084c1179772874317f474e844b00563a844f68e2e83130624102c5fd1d3d06260c48033089600ac0028285179d080ea568e5c831317f40198e9f081a0624225802b00b6001414283a10e1e081404d950932c65f24a38820302f20fdcb6d42058e1e016c0a4917f0056016ca388205083a646424743a1889600acb9e80770312001414282250852016c12b84512a1212fc21a94b92f76154c20e919707420fe44c989670b1a2652228c0050852016c225802b286a188c314862c831311440028189085318d47174189b4c6112c0158623000a0a140c484290c7e48f48ff463f9c7a1f4471c4189889600ac02d8077000a0a142a1809b2f8e2bb44c8841d0b9e062231cd66b155918d61188e8288a3001431a844b0056542413184508c6b0a141358e2d045e38ca228c6290c46114474e462d800a18b471682130a3248cc14d462db116498a314c623000a10ec71e8e91039e45e2228c005050a1144bb988311c224b64b2896868c47190c0024611800a0a14044822512d1064e02d973d00ee677499c950923260bb4af68193352227fa304c045261e016cb9e80770c12181420e8435232e5f6493045fd800a14645dc45c1850a388412d8219044a2d922abc2851c42096c10c93768a6f51c4050440d88960014142802b00ee01144cb40ad922a25cc056896a8743100ca3f8030840b00acbdd951722fa081433788a504f65da412b82e907421c3c0a4840c8a5b0a1410c822512f914860028e971ce2148472e452b8ae217f228fc1f924b513fe0398e5c89fb1eeca5544ad85060be407399a6887b3554ac68d6e884751c46344357876606b2187c26f2a1d0856a1b81908193016c4448c69019e69dc9a540b7843a3bb2002c0051d2a00142258061042a032402180b706ae0c3c00d8ddf185a112c21e430f80865cf491d844b005601841878a6b08464124a0b8ffc88470c3c22580612e7a29ac021923b005618e481996cd1fc90c3e021923b089600ac1878c2321124124b5b853311c220cc22b85370c3a014a187c44b0056010c91d863901ba40cc299845710662384b5b9070816f032410a8005061e02da1dbc65f00a61cd46e989030a920fac143430f861e0224d42844b0cbe010c91d8b00861f010c91d830f044a0edccc490a904da03740718423209612ac8454423a15218a42119023324614cc093941708ae17047ec9a3106a605043818a368847085c16a8a4c876f308c87b9089100e4122187c043247601dc22585bb0cbe014c39a8dd3120615243a140b78192085400280b7061d0cf6021832f80ee265a187c30f065e0224879432fa1ea006c8738629089616ecb57865f0eb2014a187d0f509fa421a064c0c9000a08541ab8b8708965cf4015807700c20c3c79b833d261e2bfc21c883125b24c8ca70879f065e412219ec44b00560c3c79b8e2123d90c3eb9e807700c23c84187930f08721464a7095a720661e7c197d7ad097e0cba187cf21089600ac455923725b220c431c955e819300145c38061000a08541ab830f01920cf41db40c9ae7a016c987804500ee4df4ae494b9277a10d4bec9a4b05da0be40648b02876f112c87b9a850cbe3074aef433d800a0d5c187930f089616ec31a865f076e1cd44eb430f86ae08540028b87061e0cf42ab908a867b108cb9e807700c210ec19e862933a6114441892d92646043c22a870f23cd1156709998709e1108e22590890cbe60541db433d89fa3c42187c01b061e108c798430f8b76112c32f83b70c7231ec79c994b21150856002821506ae3e5c225833d005601842968ded08aa4224b2a8a6b21520c3c7fe44558092112c015916511c220cc22a95ad00a510f60158a0a867b3e5c256833d087912b60218225067a12b4b6b90a904da13fc845821705aa25aa27fd07109fb146406e862c895b112cd42865f2112014c35b82170e6a374c5e6443d811242c219ecbc92165085600282151f2e112c015852d067a3cda211d0eb2bfa420a10ac0051f2e0014790821521650d5e05b8005215d0b2693b8e98831b12e48ae4005800a1a8c00280b70896063474e835700563a7c8cf80432c520b2473882452ca6108cb678e408847108c72e42c9ac520b2402187e704da467c071843d1d2e12ac722443d8086691c211c43d02b2108a1abc18d016e001474e885f06ae0b2402187e704da467c07184ad09566402256c0430fce3a5a255c2d53245106e5408a9106762a2a1abc2c90086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14744f8429b842618ac119829b00022de214dc21304d218ac119829a95e320843ca92f895db4cdc06f92dc95bb54943db46cb806e41cc7ef80dd0d952b069c6904295572e5cb7e4aa19c62666479846cb814a046c60393e310e9001600286ca953f001461b43cf800a0f3a23cc00508f1102e002840a95230014bce4a8b800a5c3a540c005163129ce002978694d70014ba34a4d800a605a50cc0052cfd283e0029118940f00146bb49ff800a382a4f6c005217127760028f5093af00147a749d1800a41824e3c0051c6d270e0028f049357001477849a9800a3d4a4d3c0051c1d26960028ec0933f001484e4995800a44024c9c005219d2646002911a930b001482f496b800a43ba4b3c00521e1259600290ec929f00147a648fb800a444a46dc005222d23460028ec2917f001488a48ab800a4472452c0052089226e0029062911b001482e4883800a372242cc0051fd521460029010907300148094837800a3f72419c005201d20c60028e64905f00148024813800a3fe2403c0051b851ffe00290ac8ff3001486147f7800a434a3fac0051f391fc600290d08fdb00146e347e5800a440a3edc0051d691f4600290928f8b00147a147b1800a43fa3c2c00521c91e060028df88edf001475f4759800a3b123abc0051d4d1d3600290848e8700147454741800a40a239dc00520ed1c9e002909a8e4b001478b46f3800a427a368c0051b591b060028f328d7f001469946a9800a3efa351c0051f1918f60028e4e8a4b00147de42dd800a3eaa106c20d2076083431e8f290bd218b416e82e11d6e3edcb2190e685c30b84439863f1ca10b8631f8ea885bb217cd2f937f33d60b8475b909521f2401c06e82dd00923eda170c5250c7e3b1a106c63d05c208342d28efc8bfb01d402197c3083e5704b0d847d01a30344247420d9dfa1a8c10685fc8d473de431f8e428bfb17f473b9643208517f6439863f1ce50836021885f0fce5194a33820d1ef214647bf420d9f9e083473b904d0bfa409a34fc0dd05b9083628c8055041a39f2170d19f05c11a5632987248cd3121c4fb42e185c23b6479096431c5d190e3218e270c7e3b72321c6430cc73cc4b218e348c8721cc31f8e3085c30b8431e463f809e5462170d9bd05c108aeb09822b15ea2772170cf250a764584170463d8b9216648cf8484876f001474d429b96f20a6c00783b70fd918d6313930a8c63331c47b89028c5b5a6c07086228c53196492a4623b29e5f0c02195c10c2366fc58345fd81ba012416e45c9800a43322d2c04334524ce22ccc005207114ce35b8531842e157c03599f10b490f868d1937a85c314ec79585a90c3e0b847178d791e5d0b8630f85a90aea0b84713893f26521c7413183e085c3187c2d499af04c638bc17083e18cb20f82292ce9d29e641e2290c0dd18d9146673894f3204112160028f2688af5cf4697444b87c652bcbff8b4c825f04bccf64439a152302c85a4293897e0a4a1e1c23d15e50ede3ee8b10874314f40d9401581b600521cbc47b31bd02e616a84b7014a02e2149c14109dd080e17c9670832711ecd40409188f60b5406d821a80a31c0c29e84ea806719549c3401bade62c3a003c2d5096e00fc052847b0171001621c8005006618f43d88005000e4c5c0194007800e006c2fe8e98800f064c1018519006600142fe8d292a8a20dc3ca87f310621f740c5882f0a4201441498043080a18f467b8cf3000e0edc3a68e8314d6274472e4007806600142fe8cf519e218f4b2a86a51d0608b42cc855f042610ac2d385ab0b5a1724003829b0d1a098c13280908527001414280330b76112c1498531060f197c02942938a4217f469480050066551441b882f10ee45041498ea080a317f4d318050812317a401980050c7a167c2b885790c36216438e8669090a22fa028c033000a17f46949545105e450441b87f310621f740c585210c7a14946788cf507423a5cb2084571d06157c109818104664d0c003829f05360c1c1cb82650786204c3ff805102ca0242292c5fd1d3914862fe8e4688af17f40028285006616ec8c9933904b204fc2928e9d0bfa00cc002863d158217f401980050c7a1aa21dbc5fd1d2d064e0c982038bfa38ba0c9d73d00b617f401980050c7a5a541db8193233e115c101965514d6148222bc5fd3071080e019805b00ee17f4002863d2bc620c441b818b0fe61e5474182330abe084c2cc829b0b3e169c1318571086a69049074193876e17f401980050c7a0a142dd9a630406016cb4a819334f5080e00285fd34c6578c418818b2496112c2a18e9d08ae070c1014457850a0894741821312ed0ede02180770066001431e82850b76112c32f80530e6a240c299919f076e374c22b85490d4a0a1c41b822d07661fcc6b586228a67112c01985bb000a0a142fe863d34c61842101c5fd0066001431e8a0f0a66080c2aa8e968a6717f474145258bfa14942998e7a8c4717f4c1c845710721f6c2fe80051ce23a0cb2a978f1d2d115e2fe8033000a18f4a7d983708ad16660028599006518463a080528b3308cc89b45538e422412228cb2d039910ee1088b7888530fbc24085b90edd10369c09412874300cc002863d2a8a20c4925818b141d00ce00d83a100663a621d0c01b0066431c00d8033089600ac8648005074210a400d8033011241d431882112b42) (q (ReplayFast.packedGroup 6 0x23bc35b852716862bd44fe4b43997a15fc2c28683337e0bf4bf59a37155923be2448e928fcf1f9c32b969b11de3a74c7390c48fcf17a43f3969b083e5f0c32c887115b22bd45a189e316c21adc8904b43ac3a428a3f3c8ef0fce2d84c7391068fcf3adc3f38ec691df3a3431f909490c71124b18848731d9132630f86b7099121765a1961889932174b0c44a995ce225c431865711de5a6c25444b1ad4211ec06e8511099112a62888bc908f655a42548e351e9600e410b80dd0d6e01ac258883d0f4112a6b188487103e208c41e87a509521adc9f98e3e979314fc8b04bbdb44201aa431c86315cd2ee625a89c4970f60c47a54863912e23bc2f48b872d36107cbe1861d0cb221c456c857115ea218a5cbc6b70dc21c844858d3690c72e5c02488632c223d72431c2170072334ca408862972f584471f4b87aad22e1c71a8f47250a085c2af861f01ba01ac298879d0d6a1adc0c58f4b303214fc1f186592ff52e1eab4844900e258c441187a527e638ec2d4930691df23bc32b8e2d01ba2dc4b4d8f1496e358b4b1848ef88f638b478d8071169a3c542d485e92d36107cbe1865908ba21c478f989f0a1e23bc5a9c6e11a6d2d362d4807130612d0e9108d50904f112403883f1104e58c2401c5a900721124038855f0c3e085c2e3801910052c664f68b1184766322573c01b090a1724545c489076d07160e2932e944704cc9e041c58c4e1adc0e24a07879e67d44f645f99d4a17e475c4743a046639c821445590e63ae221ec15701610d0e76795eb1d7902c601a94cc80d36864428401b80d20894263820d010a02c400d804901ba590c97b879d0f364b648a09071042e456c85496a30e1e36e429d8149312a606c21e879f08621154b1f401b898e083403480850162006c73882250bd214ec1a181490e1e6254c0d879f086212cc3a18269042609f457347439b7233ec72f816308aa22021a1cd0718e6456c3d787f31d2a09a4315944a80373a1473782690c5614ec00d98950f3e325472d401b8a763a1c14e83b307763a4c3818653003502c6058964320e22d8485840b1807602c4196cb611d3d02c674285f91d1d021622483b701ba2a2c7fa4069810a01a4263820d089217a4058865706860124c73916501ba1e747fa92d904c6456c19680e3206a5cbc81b841f15e2682c2f843439ce20cb632b950a818717a475e87210a36189c1a140b1810a01a41428061098e08342cc803d076e01248b280dd0f3a4b643df915b13da052412583d70e1e0e4c169838f065a1e7c05a80b108ea02945038b2e810b01a404284c7041a030c5b0903c818766f406198e716c2431a061ce9f047e157cb448865103258c474c4085898e08345b0899280d3131c106902100d266f439d4069a0ea1d0cb18881b10464b643dd8085018600ec31f80690105030e29d814907ae614c0d94085ac62208c3dd87430a7608b406191610109030e29d814907ae48bc0d980c301ce055c18f980b2ac1021631f80851d1d1d0e3a1863f0fa125a684181e71fb11f9e02a823f16e11a8e3e096048a4b6114b1844fd8482020a16ec20d018a225a14dc1272891081606d8a22818b031414d85e910be088c10285fd1c8e086406f927d0f362064b918f9a853717a442f8223040a17f47d494531c9108162f482dd0c562a2c10242238bd2088c14282690c5608142fe887315da3a62102c0890409088e2f482230bfa217c74a94532155088e0c085e904461d5c06f827d1516038c48c4223a6a6050458c40c5844603142f485250bfa0a6c72398e71f350a6e2f486a31c8a3e1c2fe80df04323e2c93e93572e45031611185e9053614942fe80c509fa21cc6a68e9889fb03140219989030242a43f38ea501be038c27e826d0282288a292c2250bd2102c13e8a8b12d10a6e2f485250bfa0314588829b10e6353475c4b11818a010ca3384fc8fcf639c74a44fdaaa613f475294011fed13f622498e72c62397c27e8822818b010c0629653045a1f9c51ed0830c7e3a123f3c87318f23a2231ed4792105031631e8873018a3a2231ecfd928023a12292c225008617a4205865f12fa519c30f8b1084474dfc11144ab81b60b5451e42238446010c3f38f85030214942d280e304da12ac06f96091f3512ae2558e968a4b3e1431e80df0a4a010c3f389ed047a085c2af927d2f961e72111cb2d2a66060407185a504da464c5a18b4d217a088c74f4b4d8c3e2d4c5a68e9696a7037c10b892d055e24525a6c55f0bd23a6406d82d50aea29f4b098a7e96873a0ca299074965b010ca338b19876e500442c4b11934a50044284897912e3ca256cc419336a0074ae04897890a2b6444b4b0f8ca64baa3b1c51d0c561d8a56ccad90bd22c2e20f92cb008a5f0cae0856508ce123c584c2fd0b025532583d4791e492c0e9768affb34a09c48604ad99c5e18fc792470d8a721c323b1c3bf0d6e1c843b148ad8c4e1adc4564897890a083476c88971c5e037c1128aff0bd23c4410c826904fa25a244bced9112e2b64580c6572d352b6671780df15fe2c0244bc8971db1231e463890315b1225e44b81811c5e037c20f93fa95e31964b7148979602225c5784aff80726182578d5691c6a2bfc2438af102c2147432c853916a650fc6534b01a8f23c52299c0390a652bc671d8e3f2656157c35b8af095ff187c71d4af3890e) (ReplayFast.packedGroup 6 0x17a45858d5f0ad64c3cae4826910e618ac36b8d011c0e3abc64e829d1cc60eec09e86951d79030e2f48b0b018605ee74a863f2155030e2f48b0b10e61b5c01d85f881830b8475b40b785c2439a051c085012e00641428061014502c636787108147028c2638045089201c42f48b0b0c5202c42b5824726fa195c4bc91b3016e11d41f786df2b7a4d642d3916108d60f5cbf795b92a5a143c10582030506039c1d696d9035a043ca1484d5096a2104216913f07e2005c43a8e62816317a4051862901a601142638b0b115e030c96583ff0ab611d41f7968b0e5602c406040d3ad7a45ec94740c3814617a458586290306034c1fa817b08b21224061417b8a4e27ac5008497094a27c4063892681a7028c2f48b0b0c52060c02284c7115e4a3c1f786452d161cac0bd80b7034a55f422c99a507ae0f2c1ee81a30356598c0f983032a2600bc06941a58a4e17a40e989fd140a17d4677417b8bd2131c1f7872b0306090c0bd871708b266940d181a92cc60ab4d1e840f0ed5060e244834282f7131c11682430e2e05ec2939a4282f742341a140b1889202c2061c343115a030a060d6ab0b3902c64ef89e313b6279c24f85f51fe9028e05885e91616028c2b5856d0bd22c2c022853b02f60694a7481831ba60ad4267950b01820f5c1599246818314ec10e8149245e472c0d988c30181087629d821d129618fc86542b5a3de1cac36a84ea83070f8c32c8183305e078415e41a587ea49a20bdc53b0ad617a458581d703b606ec0e99225056a0b7c15c982f11a605ec0d28aad091a11b4a5e899c85bf0fd422e41d3b0ee12b2058c5e9161602c4051928f008a14ec987847d09f207cca8582af056207c448397f105bd02c694785e9161611240168b8d0c5202c4123865712f22ae434c86cf2a161c54209952d01ba098c7fa40b1a51e5af40dd85e916165a2c051853b261e11f427c835b03a6144c10f84ad05765e2c224821d01ba02c40ab895c8a2707b4b3182be83a717a45c681d3177d0d6e947853b261e11f427c802d0bd22c2c267835a89f30f5c9ba88e7310e48ba1adc5e9120614ecb5e968b1a8a5bcc16f81ed05660d6c224821d01ba13e405842df920e0b7cb3199a2899f08b4121908d043b3a8c74f96731d2d07ce0f7938303e5028e74e863f2189021604b80a3010905ae11c89928167090445840a3850a018404b8019043a2a2c9be8475076e028c4f6816b0b91028e01a804901ba4bdc09884cf310a1e740ab87bf0b92028c05944cf806a012406e92f70f3a1efc6038858843b0a14030809700322a2c4c985c9043a27b41db816b81ba00ec0a48883227a621442c8157097e05ac0b3988315ed0876120908d2ce604c4120803b0b521d6430f853d27be487458b8830812f0064242821d275e107c04b8642843b025c2f4821d1616198a10ec0970439112e31285a908f612d42888bec843b225c28988731e6d025e44b84c7089217a4225856b048e4ebc9be8657083e11d44bc91b329d655a436f85b322c2143c29f935907ae4dd4bf7952d043a098c101828302d60eb407381ad096a043c26788412282206404b96310c8d112e44b83c50bd217cc3db8b0b0fce090c03885e90b522d342888c9b08f63bbc09d844b06f22e1c7e88b96889714fc32c844a8f6f17cc2f48b0b0f6e1f9e7a380dd16e11ede22480710b522d3479e9285096a11ec06e801a8be717a45858e3b0a2638d200dc6e7026a134c420884510021f0400b80b28033006c00c85a3314e40ea2d1c0191df907162448e70817f15d42d1401995ce071400c80bf24521b5c74140bf80362b9c0e28019215e08942f9841f0f6e02fc74a47b789123a122f9c7b7096a14442f990ab0a2211242439631096a206c40f92d910a6561c28290a90e3a1c8485a853f0ca61c14bf045f388923a14841882710c658c42f991fa8f6f554c25a87b70fce2d8487447e7889201c498f9307104616a43d29a871d551ede84495eb210514ae32997f480331edc44b82250032353411280190bd22f0425a85110a5614fc85a89c50e423cc420f97c310e22e72295cb91083e639c79840198bd238c425a851104d2084c31580191c761f9c29f8e3f0e42218c71a841f2f862b64241852a8fcf17a45da8b6f0ca659ec71f8721177500663158213089201c4119855f339a002400c47b79e2238b499b87b7103a5a8478a841f0f230894d3f478f896e1094a1d84ca8daf00d460a44a98dc22d2c2af967d19a107162548ae7003607122ceceb910ba3af20c1c1830b39030e224807101860d0c75c850f0d6e189c2d486e1096a1c84480882511321d7a2cec78f0dae1e422b8c5a916a50d0e25a83428a2712d4af544139d6e335c765422b883e57042008413336907163f381c50912195cb4d8a231d3107162f481c52d36107cbe1861d0cb221c456c857115ea08ac24488ef047e157cb44886910de20ec927859d0d6e144a477d6111d9d08aeb0588ee838b07145a18c0b11de08ac31086b70dc22846508967d14252d0e2f4853f07c60f8415f822d319108ae2448e8e838b187432c822b038a2f6c2448bcf1d7108ae5a18bc90bd215d411589de968711645a14c0b838a1224cd58eb897b7122475e4bcf8b5208fcb5841c5ac6215d440d882110464b643ca87a5350e0714289c5131d9d2d0e2f48b430aea2f262448e889687))) (q (ReplayFast.packedGroup 6 0x16c4271887f01a6345417782fb025d00462248e9f090614c422480110032021430f80e301b6485437587a70a6a206475196311d32107c57845318a62120c224832d002200642f48b0b0a8258c4a0f8e9c8a83049475c8eb70cae14a4a8e847b2a0a25e2298c48308920064042861f1d3a149629480e309f3036c3754483876e11262248010865b00441968449ab6600621f4d13b2d110cb61968019002202142f483b709f20fa432b841f08b65f0c142806100f60e5c092801d08321124ae785672dd24de48be82eb0d862bac0aa824b308215121f4c3b7065a195c27c841f08b6143c2f497c3090636a4142806100220214578835d0a3215842b396e926f245f493082fd05d60bdc9b683ff003e10d42e885d330ca0adc1f481430efa397228cc41f1b520ff420094b909ae007c21a44f9802200640928e83007a01f42928e9888930feccdf8b0d225a2e4a196c011065a3a0a1cbc41f2b821844200412f87d20a1a00cc01109f20d3c042807b011e00642f48b0b0c7e40da008c12f26fe00420e5d8e7105d04be008812f072e037c042808f112e14a4242865703964ebc4bc841f011e225c26380e30c5a1bac38286270b45072e7878085025e00442428449011e225c1cb812908f6038c32b84c701be248c48881550496072c36f85e707ea5a620e5c52901be012423d8129101613541d98841108a4504470809330b6072a1cbc01126fe1462008c541025e0f1400883970f0e131c42f85e90c4614c23c3c08f05ba43521cbc12f072e1c6699c810f28910e5e1e2812f011e083442f84c7010a17a4311839729e640da1cbc085204100464c9812f09f215040088718843727b429488bd072d0046008924113da037c10d40118892037c294801110b11c6604782dd0b9117be9e482e30d421ff22a0c12f010a15042f787191e111dae99892ca8e33275c2f48b0b28a63d1a2f7c12f0bde1c6404788970a52037c042875181c6187c3754719825e023c44b85ef010a14a406f84c701c664ca2f7c5410c3e04bc04289c3008a023c44b84c70bd2038c585847b01ba3c0c45796310aea207c568883d0cb262247864011822e00422d1c0490bde3d2a2a0c085025e038c0478897003214a406f85a30dd6150438ac41f1241150630f85408dd724b4321c92108b2249a316c1551e7e24422d1c0e30e4a275c2af847b1252248c1fa89208a33021477e44f9810a16621a7c0851ce104be097885f1c5d086e094847b0a5216a437383970436187c4058849069e21b20eec85f090904be0ee83b7078a38bc9bf91930492131c04285e90c4613e47418529025e206cb188eb901223aba097c7bf025e3a5a27cce7d0a3239da1f0d24b31f60e2a0eec08f05ba3a72042c181011e0774042417fa6c64cfa042c181011e05fc1f0808901090f862f48643011e1bac0c085a304fa13e41f084c7008618b411293130e2a326c06e8fd92c123fda38ac269194513e60bf8715011213e238ac5e9011e1bac0c085a307c2131c021862d26263974ccd8e988dd70edc32196430ffd190e0c0808f0c86217c042464382fe0604047937f0b450f860478181041a077603d808482ff0f84047818109f201ec10681dd00864c4c0bf84c70bd218b42fa96430c13190c874417f89f2077442f83e100864c4c047818100f6083426380750bd218b40bf85f5218e2ee486e45f59d72666c73444c9828a54c21f0c1dd09f2464c1169339021e010c9899a5f011e060403d820d098e17a431683e1099231e4854861f0be9132625a86092bd63a921f0c5e903ba13e4047818100f60834263862d2672043c021931334be01d442f86eb02fe13220e9c86b22d60e5a0bfc53f07c619641f082bd03a60bdc0ff97eb02fd1bae25a95eb1d311a562f487508c87666c7fe451388f6190a21dd16b267d0776289808f030213e403d820d0d2a10ecafa89ed2c8617a436b8269134a16a4cc088650cbe20ac98081dc887717a436b808f030213e403d820d076e012421d89ed028a022c1168b7904221cea21dd3370f6a062c0249981133e08bc21d46d78c3a47c40ee46958ffe144e1db84f9011e060403d820d10be464ccf59a5f045a27b42898c9b10a1198e422882d3111192623d842528761352323c1350795190ecc086e7304918261348609335e3aba304d9810dce2194435881922d6494c25b96311cc517e6c7390e88beb16a437385c510ca21a440c87c12c6210947fb45f382ce65d22cec47b0f1d14c686398e720f51326024808f030201ec10685310abe53cc10b84c9219514c62d499eb011e060403d820d089201c4839907515ca3f5a289c6e70b52187c2e288690f82144c25a88028a27109441b44f98302023c04244cf80ea25b2256c0390a61032603b80c8885b03843044413808a1c62207c3f10f0d0f2e01b94b2832714a40c940cba33e032a1d6c43f2909030633f80c086bb107c56c41dd850a07721adc42f3385019e033802a868708741ae42e185d6228216fc4c12b7d0ae6612802a856b2d6401542b3a2be00aa156da0700550a76cb9802a85074524015421d8c9200aa101c0790f3e3b9c03a811100ee058476941f38f162bba0d2c4e72bb1060e23f8d7e82f710fc98340c38b523cb2060c6752571028e0228c86812f11ac37540858032025c04280a30bd22c2c061817b03061b5cc5380c08307) (q (ReplayFast.packedGroup 6 0x86c008845521ad029e05380e30022086c06d808f02ee0d7c48940a78f721c34053814b00320a1404780e5241a34f4bab871b06ca008435240e58032004410d80a70f72036c38690df077e038c0218dd30e1a004454986b721bd029e08480a70766086c00880db01ca49ec80e40e58022086c08480e501b6029c1d98019084e4c5c3d6924d031e05641404109814e1ee410d8019050a004425f81430e1a4834a44987101b648340a184bf098e0ce4047978b1a7a042438d832b06ca0da41b183ed06320e447108a6d147629bc538868b02be2152053c7b904360064008808f014e036c13f901d02b2038c0bb891284ff3d6c092870d0fb20efc89240a7814e1f54263827e850300447f8427f8022086c07280db00320ed41df808f02ee0d7c19c8285011e244c49a828112ae0a244aa838106de0e1c4ac895b04fe258a3eac0a70436006400880db0fcd109e00880e501b63bdc0ac818f0faa1f4c3e49141084e2f9a3f3c0e506be063c3ea87d325b24c5c44e8ef681cb04940888ef6814f1ee410d80190022023c06d87e7077e1c347af812502860a1448880a70502039449d831f185d1f9e10d801901b61f640928285011e247c1408be513411f660a189408f73086c09747b784c20d1231ec6370c823b3a300c601086917f6b058f58869f11741a7845e8b7b257c22c89608b470d94d1e4483850a19945bd429b8472121210dc29b0436006406d829b01c6647428e85bc87375a6c20f839a8537038c14d848301b6023ca2381770b4650047b689128b47036c734851d3459120e14d8e9f2b663caa14dc29b01c6168c00c9447011e05dc06d82852672052c24145bd8c6e1baa2d1c019011e0a6c07180db0b4605dc0b089128b47036c44f8285097e10d41e28b07024a08e44888917028609721e2d69b0c020d7214dcb2d076e56cc24241759a5a34bc998401982ea0f1400c829b00223ab401b8967286217f4875429b878a00640ba829b32b6023c0bb80e301b6168c241c161090614e4d1883eb147d120e28e8161148d0a6e1e280db0032168c0ba8483028248446dc90a90116096498785bd053633ea2dec4bf086a16d40c1894924e5120eb2a87190c7a00fcc3084828957052cb2a869709e100661e280190b7a38c21e2c7b7078a05d4047885f2a66038ca23817704da4ce4087944900223a44759816109551ede1e280190f6b004406d94f51c791e3e3198c30878b1e3c1e28b2d02e91e3e0ba83c501c61944230970310be023c021933932f2374ca3384e502ee1ff4607848d02c2036c3c3ca491486125c522462d890e09a21e2c019090a006406d80e302ea023c1e2862d083e05dc0b08a408c5b0064a3c8e3528023bba2e6c5350d6e2b0a1e2c62d28f23c9403c84bf086a16dc32883c5083e116c6d48b632b82573c00e8045181e105ccdc85cc8efb18cc375462da8f218b438cd92900f212fc21a85b5083e36a40c196db2b820ff437d8045181d18b62de8e348c231b8431986b7142105d60ba84551d5216f656e96c08b471c643ab45338c6614ca2a0c6cf082514c6021994f26065702254c52901221cea0bac1750437115486a417582ea086a248c633095105d60ba84910086021c08794491d39124600c8f2902eb006424886510a5214c442f96a90086038c043917132f2043c12484cf2892036c23d854115ae2abc26a83f5108a2b3c41681748a831b9c9e08eae8a630064d138c9f02c214a441483ad1c6a107ca3b44afb1761ff2248c01109223d5c38c8ec889230044294844910be010c0439171021e0924a248e9101223aca224c011344e38f210dc01904360edc2e4852901be038c4938921025211ecb10854b12461e7432783f5249624b42de89288437004446889dd117e14a406f801104361f6441c421bb1c6086a1cdc45d069f19342a2432d80224284764823f11610b76cdf945884d3102440f883d095d04be00887f0816f25ac3ab874d010b27e45b54011802202dc1a7401184d204bc22480b7002217a40478085018a168c1cd82dc810b02140718529065a036c31586ea88ab11ec09480db281e0004298439b8086653c31195c10ace1242196c449016e00442f48db90a82036c5b88ea4825f09a419684490bd2023c09780c50c220e6a097c44904d20cb405b85e9098e184422a852901b60214071812f04d11846021994f0c462c2cae08685267917e6cdf84288b47031475445418bfa188a298c0db2da9120ea3c8ea488930cb40478449112e0584d078125130d11261969a0f0f7249340948c10865b004405b8e9484fb049402a941084d30044042832d04d2023c2f480e301b609f2140d77105020be4449439b816e0b764398eb68447187c50640b7ac86021400880b7206504be31286ea816f590c05b844901120e6c224812f05ba00441128db901be02142f480e30c46650c51e40b7873611242419643011e088c00885e90a622c2c05b453181be004404285e90a52038c58586eb0c3e18fc874448388920e6c09782dd15da037c00880850bd236e4857852901c6188c375861f0bf228f2224caed025e004479042dd811e131c16e439bac860cb600887fe825f56cc097427d84fa2462097c0350022021460a90328033049490a81612c661eb2008c53108920cb4142808500c2120c00882470ad64df4ae48657073646cc4bc8a99323e) (ReplayFast.packedGroup 6 0x3ca424280190a76111c00c8391073600dc06e999900cd0e6ea58827e8723666469740ef80320db420f80ef2a9217f40b1d6bd22f6573a077c0190a76107c6d4968f01c209fcbf480ef044a00dc203844717c62e440b1851b1df103be070841f2fd236a402292cb0aca57040c188eb0a3603ba1b6c0191c72338466f853b04fe38a41b6938d1c690db629d8e3119be338420f97e91c7e146c35b83631c5a08942af8213176e45ec5d84363883e5fa402292cb01a61594ae088f703050b1e16398a7090a0064cbc8651058e495c195836286cb468c97e432b8a2211ec06e832b0a0e3d2a1b1c6111c7d0cae3318d50858f0064163966732f23a74ccc90c4858f172416383b700922cc4059828500c2220c00c827f003204f425f8079086a2d8c2d398650dbe012497b908d0f3a28643fb818b251e18ccc8a40b380920374598801929e202cc4f642c780321214328966724ae38e4cbc84611eb2111c0248f450a1e1adc140c0dd0c5909fe03c94e904375bd42da818281a31b8406841c5903e169c42994f70a090346501967d1401019ebc98eee80330064008903f0436071413f8281009208742d780d100320b1c03391650f364f0c81b406781a209fc10d81c500320a0403382c7009208742d78ccd204d0b1e2d78075086a010c10e82032b81086e00c903d0502012400c832b038a09fc0689037058e0d8c10d90332042157c8b282330f3a1e6c0c596df2686169c820864d27850d8e328919308c20924287903b204240d410b847b31be211c96842c78032034413f81c5050240ec1b182190c6e01d48c99641045a40d42a086e7058e284c326904086c700640e2885f20650d7e01a9319043215f20e2c1c504350d5635b863315a9071600c81c51df90d26070994f083e5bf434e804300ea12041cb84690c021052195c27f01a20e6a185cbf5061629820e2c01903890c2e24f8bfa85eb0374740427d8dc23c3210dc019207603460088019207e034410d944700924bdc3d98cce81a3086c00c827f19d633b407194471f9e03449c68e7681a3010c03a841f329e5704bf4917b08fa060c5b18c770aa2034210dc011003240fc13f827d06160a04024801904363f3c17a8ac1043248b43cd91412b190bd620f83488437023c140821b05e90c2e142806104fa0a0417a804916610bd600c827f01c60bd4ccc903685eb5bd42d785b500f2107c38c97e91b52060cae795c122f6011412f8b4133410a0600c8e7084ff00642cc427d80323bf20a0c21d0b5e0acc1c385de812b0bac8e4947c8033025400c814082c3195cb994019812a00642d7802b043a058403a843500864ce40c2815104060954cbb87fd2b820a4ca80420388d2029a0cac02b2f0a1c0c29c97e907ea13ca0c2c5af00ea10d426d829c82c3023c04a8177030a3f4c0a780e302c2036c50e418fb32210d20c2c019011e025410180e3005608742d7817704fa05340c783eb053a5a6c0c280b5886a5b2425e80b50bbd063e10e85af11ca09fc37b818f003e0a0414982b30806065427181868527523c05e94fe850300ac20f95c109c60ab20c7c5af086a5b240c784bb09ba0c2a13fc28500c216bc10e95550bbe15842b3926109e20fd4141427d811e02540bb8019005608742d7870f0bbe5a6ca4780bd02c2228caee4203805608749754195843a499c151948a831f08742d784352d920d6c26e9803055902d605a948e8213232c10188d4816b1cbc1ad82f72391025600c810900865d3404a8011031e036c75080e50022588485f852908f604a43ce87a124961efc92684d5016a0d4c972418fa88e04220bec0111e59042604a818f04fa036c0ca8095031e042400c808f2f86667c20f8da92f860e5c00e841902fa1304a2b848f2b9e0bf4cdf858082fb107cbe18397003a10648cb8da900f210d42d985b1322e0bf417582f7184e123c0be867108ce1f3408686c32b9e05541b383730b961e242a2845a84fb00442248f56831f02543da80db031e065210dc2f505e205f468d419584fa004475d928530c1063e00c80950212107c9d796f50b6636a400880db01c6023cbe1999f29720ffcb7783fd003a5cd4a2a85d3083205842458a3b1c4a645a084c01113ba56cc468409580f2006404785af00560874aaa8435098212fc04a8043014e100cae085fb0731029eade836d090102560538339003216bc03c8435097e12cc00c851d02c202543e98f3f18210256223821d228220a404a850b04c61c74a4540a788aa042414280190b5e01e421a84bf014e010c033974d211e3844758803f06a9029e00c85af005601e421a84bf09660e6c053947b2b663ada084c0190212063c9bf90a8831f0954c1d410988aa00642d78079086a12fc0848f3f28923ac2084c0190b5e01e421a84bf09820874aaa8061279e0accc39822d1d522fa479a40a7a8f63d1200cc18f0032086c05383b908aa00440848ec882b3004475040a78436029c0a0c01106be023c1ce40a782b2029c3dc8019050a023c06d80e3031e0ee40938141144e0fac94a92c10a72041c1498a2d14561ddc24d8a34831f004410d80db014e53d4759415f81b6247a0acc1590032086c053815f02560ee45fc80810f5a493428e895282bf2fe40088be91d65056600c80a70436004471e8f410772042606f851d02c25b04a05819481cb004486b40a7814e)))) (q (q (ReplayFast.packedGroup 6 0x23c445b91eb117100b61a480550056006429f853b043a16bc2ef856b2a0265e4b5483650496523c1fa872f0cfe123403c802d003e009407d8e1f11990d2602a85af0056087400c853f0657177cb4d824da91e02f4c2a41b98056563c10e950b24aa01d42d786cf23be477460b818f05664c4c09c824d00420b1c08280cd131606e20a2c14511c90b1ec7788a8851f0dc487082b88373230415c40cda9fe03340dc427f91c620520dcc2f905d206e207dc15300f210d407d803084cb08742d7861323b65c220a2c6fd043a16bc3b386c305724714cd940b785aa310a02ac01900aa051492b8267233e074cd2f8717016e42f402193132672099413f85f50c12006414786e50a4e0eecc10428fb332443a13fd19f24ae697c38b933900ea217c32890dd08c20d940d498553349099eb5e917b0ff90996890901726be441a0e9c3492d3505164c980b784ca015405b8019028a697c2f7919f0a624ce426780432626074c3fe919534f61944230801924ae5af4b45810f0a1e069c0d4845904ce09fc37382d5189e2a0c24f8c3e84ff006492b84912181099eb5e847520e61b9c26a8849109a099c63886332769099e74986491fc5074e8c9822d2672467cd2f84cf00864c4c92b80750ab6303c8d6917b098a10d4d3d85a70ca20d9423098550a1e06a4cd290c10dce074c2e34265816e006402a915900aa02dc00c814534be17bc8cf85312672133c021931324ae099c3fe9195163611d4cdf96bd04fe09942308651044a10e4854976d1381099600c850f0352116413299a50e5e0bdc8d182c084ff1b2c746426780aa00640a2919f016e14c499c9a5f099e010c989925700ea45ecd3d865106ca1184c2a850f03526694132d01b2efa442a0dcc0e7035902de0a280550032495c42f8041346659049899239021e034c05b81b904ca09fc1334279896e1b9c23d80a509a620d442288990f820f2c75183bb04f109fe25b86e708f602942698841227e21d213cc52731b9099e3738ff308f60eec31d85270d6e20d49614265a1821b842938fe7096e134442287c1084a3a5a0dcd0b50872149c7f286491d2902de38b90bb21b21adc05b4167806e02e20b2c4b708f62a6c21240b988f602e20a2c27f04f2059c1db80490ffe05144f6840b006e0374032879d24961f740b28c1b0e4d059623d8b56828b059c02a83b704f209fc3ff828900320514045822d088e0124008840b19861fac20287ed100e1cec132826725ee00dc06e855f0f462f8c25691530f2a059435c81b90b3e201442d85788513187431d805284ff01541db81672c8227b413c87ff0432172409a9529108e49fa13cc0ef00a90716ccc87d082cf015400c9a5f232609142f7933913da67ac8cf807508a6133c4d983e30352485c50181078dc61b9c46d40efa33e0062060c717327a172205bc6e3142d02ce06e8532812725dc4bf84a10936129c4b989752df62452038d9bd0031019e338982280ab01c402a80673332431a034c0dd1b45019e033807100aa006420f954902c601a420f80192a92058c04984892c164482049c019083e55240b18da90a760e6cb05913d203d01a6b058f5c80cf01c402a89d700ce122447d4067806a111c70489ff0032019c4cf821700d22f8c03c84bf027a09fcb7a815716c6059c27885b5020e0b7c37d86970349019e2238067227a2142033d30f1c1227fc00c8079097e04f4b7a80c124ea16d403380dd08de10f43e6407180aa3a7a033d30f317e1a2202ac067038a0d7c03380b3038a03bc22380b700e23a6402a84870812310440d407184723a642438055008a144425a844700e24c7c0bd881b103e208c2d392d910a61eec040850501261e7c38e826319e601e4221861b212210d410084c1098662cc3b5845913e102de0e28067016603bc74e8019016e3a649c68e5c816f52c467b80b6838b02cc03382c7051e0714c53801900c20214144853b04f242d419586ad01a609fc4b4432b8d6e146c5004289b332439a13cc64d003214fc0248061011e09e413f8b30838b0a3c00c8061088e495c85a851b2aa63a9467d84870c661adc445862d2efa206c410881f01aa397c925884d10a602dc75486e1343a0eb43b2810f02ae0d5a05bc53b04fd02ce05998a700cd02ce05b80b3058e019c0e2835f038a058c751851b0472107c00c86b705120384195822506c65db44bf4363883e36a429d839b176e084ca90432b80323a7420f8da90a760d8a144c0192d1e3a720e2c163083e582c85a40b781660b1c033866500a602dc16380b30cca014c31d83b70a5a034c24140b78cca02dc0228b7e81670064059841f2a9102ce1638067314e02cc077c35f076d02ce4b280b30ead019e1638067051207141c8836d065638d471f8e2d263e4814077436d858e019c14481c5072218dc28884c7090a034c79786e10d6e1fa41b64391865638c20e2c067096a121400c853f05120b1c288864d038a18dc7178219176a0f042498ca7090e3c920e2c44700e238c47989581081e071498f428980ce12141638019083e5524717804907220e743c886e10c7612d4223841f0a22011496595c10ab611d460484cb10922104426914101260a24c6e439d803255247974391898e42d479d86b706da08942038b9b2cfa2e621b6c0d3259623b4648856d016103be1198b2880cf1214163836d01de) (q (ReplayFast.packedGroup 6 0x10f6213843993d227dc2528924884f109c4f7849f1245109e24c8497125d1026d159468807f14a406d803f080f11ec42143e98e4211142919366879f0d041a38a76878762c422743b580221fd205cd4db0f5a493405c43ad809a1f921cecad70e6e2b521cdc8f3120632da1c8c0111f2d0dc61709523256205c42a2821f15390db624398ed277d0d9622c8c7e86c700447cf435f8c421f3a1abc6e3078508f611e9a04869316a43f8408d811a5bd219ec70307d50cb6062820c865716a430f893e812b01d40dc821d0b5e495c04a42f78c5e5d620e5c1cb106d0b26367988e858f08d43ff42938a46161a0cfd78d142a0ecc8f7951b033d0a3e2d4861f1af108aea5c972e842b27b44c982410909079eaa782bd215104be11f855f07d2020a078c00b0fe903bec1692213301002e00585c880cb12e4207400b801601949bf80f1025e5ef4077885f31c627b42548137941e29e44ca412f80160194097800b00ca03c49bf80ef34be27b453989930dce216425b847b014a134c42287c10c8e0eda097c18116e501960058065025e051c09b80ef059200d4a6d87ab11c207d43f2804d1329051e4e1885713ad04de02d800b025e04dc294812d03ce036c0a341e7934a0134468412f80ca079c09782c9237a03ba0f3c06503ce270c06d852908f604a410a89dd01c6150c55383ef111253bc563872113521954382997c83cf079c1db421581c605542a18a2c83cf04dc06d812d0a52016c0a3d4db0f5a493410a413780ca1662097c9dd14f21f12077c83f13a102e6294914c80cb0194ae18485026602e2032c065138e26ac5408b5080cb04cc03280b9876e57943fc40659112055c25a8bd710b1002e005859900c7038c06d991c8037187c2e2400b8b92002cc539a5f0909002e00580630b921fc44f698a700ca1b043ab896b2f7a037423d80370b52204c19e8073096e1e14220801a80cb264c22589ec80c727b403180ef00ca234437989dd141e00dcbde86e7026a02e441c40efb4f6253a032c9ed00ca1b043a6875712d65ef401c81350dce02e44094065b4f627b44eb8725138e660406e847b10d21f04503406393da01ec4c783cf00c603bc58c86f280c700ec4b2876f0e4e2a7c041821101ba1ebc3d587e311c21f04031806481df01ec1e7803b131e27b404187af239a03bccc08b190e9903be58c899e801703bc0448485011227b409789650ede08d41e780dd2c7e1eac47087c1001504be4f683b70ffe04dc11a835081df1fc4077873b025e27b40a3894f12ca1dbc3d897bd0422013c2908832828f04bc1db89ed028e5ef43fc87ff10b2013c06e821118d9051e36087c50422037423d92d1252e281a097c5c9090a016cbde97c710b2222420e84450a22055cd1740fb842200e447087df08a103be077873b0ffe0edc9d687f881df016c1db87ff152218acd3640e58c4a66041dc975a810b04440ad8a1c80e316bcaaa93ce80ab03f44d94049ada62f02016c14734650066bd789da802303940089999025d0046077805501ca012407d8085005a0064008841f275e14ac0b18071044a1fecbb69a35224503be07d80850cae0064b4d805501ca542c0f3408fa8c236d202ac05501ca0124042802d00320044047937f00860224d2f9313006e03bc10c95510f3a41f494e90be81df422c854869f1ffd015600c808f233e0152042c02d010a03bc147801902fa010c043810f262608aa0bec04302f90a3e077802d002222fc07280850032326ccf5883884ff66643f240ef81de0212115c22b005a00449e090c8845700b4008910919124062042c02d00220214766822b33324432115c011005a02147ad8071314e447a038c07101f5079e0168011314e0a3a042c08f01f6079c0728085002200b41af999921d50216072802d161600b4008835f010a422a0f3c08f01f6006401680110076079c02480dd314e08ac59892f70f3a1e6c96c914100fa043cb49815704fe0a3eccc910884ff14ec25f85f2845700b400c99bd16160cb20f3c019005a00441158ebb263e121c0f3881b103e39ac96c883d089e3acc13f8a231d9109fe29d922f0e1a03546d18ed0845766f45858ec917023a420becb0b0455056623a8db4828b197422f412f805a004486440fb805a04ba072c02d02b1023e016817c80ab0394016c019011e01542d7802b043a00b403a925503720caa04ac2b90bbd00b602a802d0056023c00c80fb22c205142d7802b055a107c10e85df0ace025436140fb805608742d7853f342500b602a802d0539033638784dd26fa095a016c05505060154015808f003200b4147801f0a7e14ec10e85af083e0a4c201869901f6050406640fbaa9603ea066c01900aa16bc10e802b005a14ec29f808f051e007c20f827f058e0a4c20180cd337e67f2147c28f05050ae610e85af04990a3e015853f043a16bc21a835b0a76107c149828f0282203ccfe858305ee53fa147c5af043a00ac29d853f086a107c14982b30572080c14742b9969e0df407d428f84fe00ac29f821d083e16bc14982b3051e14ec20180cd00420ae48e299fd31ca47e4082427f805614fc10e841f0b5e0a4c159853b27ea0d9412594ff01f7203ccfe402d80aa0a7402a8283005a0d2402a802b003214fc29d85af043a177ca80841f07ea523c05e92d70e5e19fc24680fb035209fa07dc8cd00f2) (ReplayFast.packedGroup 6 0x8940e6833903ee5554a4780bd2dc24b2492a8151279e0184d3389b517b107de04481cd067217bc03a91930ba610d42ec84610086021c26d85dd03ee114c11bc151035226ca0fbc03900ea464c2e984350086021c2ec846109b6073419c97bd01f215140f39270839b010cb6b804313da021c0e690c10ca649545878151007208dcd0189ed039a4304329846126fe689458785af03ee1da4aac955524aa02247088225279e038c67e99551b0907decfe948f03ed08de4f681cd218200e43298461161e4954044804326fe38441129a252326021c854807503ce45fc46792712a9e0164a868b3d0b0a03e421a85d3177d079e01c8653161e4954021808726fe01d40f39a3b01365da413d802705f60bc40a8810d085e51120f3d471013231a4c8180f503fe00c20e6c73513da464c021808701124dfc03a82251c2207340f3821d0b9e176c2ec8903086a1ff48ca84df2d7a116487e851116ed079e4f6808900864dfc70882250e6a021c03a84612416079c13383a3041b0ebcc2a41cd80724dfc854862f0bd227b40448e11044a1cd4d12919300ea1c844818bd10bb2081c3fe8bc317965af42c58bd4814359e419b83a9014106e6211917e830b53bc39983af24e1039645297db0c95029ec81805702f22da204ac0392f7a1312042c58306b500e610680750b5e10d404284c12dea08740538043041a01d42d78435010a1304261821d2aaa00e407287fd2b8217eca2a4085846e083410e80950302061404293e727ca156c9e481b90c221bf4352861b01b268fa0dcc18102ee06e409382d515c20734ad18866839b060407141b9830205dc854867f0eca084406c811102b61f2c93d829715c5021604a8181030a05dc11b820d043a16bc15999c9039a038c32382050cfe1d9406c8084830b08dc106818502a1025610685af043a02542ef81b90b01025604a820d00ea16bc21a84bb097a0874aaa804328aa48e4241409584a60fbc04a4253841a01d42d7843525c60256106803901ca010cae080950b0108de11b820d043a0954a80870b0566563c03a85af086a5554cae939f0a9a099211bc20d043a0954a8086f90b5e651c03a843525c6083412a82b332ee00e407280750086570415c420d8072172a0e6c21d0b5e0954129869b2792177a091c219070a2d7c14b8b8481cb00ac2d84039a6fe00e2062c07500ee17ca01cd193072200e40c0807b041a094c32383b50072527412a86cb06c214aa048c4c700f60cb201cc2530c8e0954365839100720844293403984a609541da85810a4e0ee4112896f0c560fac329852c80370ed4007c01b01ca070c0488233046e149c01c8211018a454443488e10fbe0734007925c818b156c8ca409181ca031426385e901221dac6dc94f30959024600d8181018a131c26986cb00360314072809101b24ba4420884500261f04c4040918302131c26980911d2d039600d80c501ca048c312801b030214940624123898e060426985e900c2048ca2984ac89a7638c5b940e5803603142d480e509a6186c8c9822d0b0f187c91144d390be0e42256c6230af1048e3b5885f0c210396293801b018a1b2c10c80e48037006c02193130b01006e06284ad0e4e131c091801b34be1b2a091cb730bf9006e06286e70b52464c116801b018a048c3738043096e01cc432886b33b645ac26984752b8215f2256c727095a031425b80730c1263a42a88483098e17a431144ad8a4e031408e84b700e6131c2f498e934be144c25686230b0d031603d820d018a0d8a11bc803083e1ae428582330abe03ec9f840e5846e0392401c8032656208c3d2880525a2149a402c2190a4d200e02785268feb4a3c965880108b223dc3fa8cc4900323fc65f8cd90ff71b3cabe47f58d3202c23f6c20308691fae21f862c8fd31234249867105da1b0a1bfc4ed06fe13aa3f3c0790435005e0718a608027005c009979e8fc708e41c847d98f8e0eda0b5c16b0ffd1f5634e8c2a867b179c19e8bee8f035cf43c042c7858e12123e9c64f04e64c8493894e300ae05cc68640918a2e02420aec51728d2056c0ae47cda38e2442144c5bb05110046008987e8f7700444d647b9802261a23dac0111ac11ece0088d628f2300447294785802239523bbc0111f711dbe0088f7e8ed70044724476580223d9a393c0111ec51c660088e408e0f00447b446fd80223d82371c0111a8d1b2e0088f988d8300446ac46b980223932354c0111ab51a960088f868d3f0044728467f8022392a324c01119c9191e0088f848c3700447c4461180223912304c0111c8518060088f828bfb00447ba45f58022389a2f9c0111db1172e0088fa28b630044354458780223ec22c0c0111ee515f60088f9a8af300447d4455180223de2298c0111f7514ae0088fa48a4f0044723452180223dc2285c0111f1513560088fca89a300447d044cb8022395a256c0111aad129e0088ce2892300446a5448b802235a2244c0111acd120e0088d48853f084c315829e88df1eb492685352ebd03c600880f085371b0414d89d688cf119c5328c05094a2ff2233c46714c6127c60044678932125c536445598062ffc24c849714ce461c606422f845e08d439244518e06572a227c25d168d112e38396db02f107260e4802b08931904319896a888f111c3cf89c2888f04443cf89aa8887272c4ea84971399))) (q (ReplayFast.packedGroup 6 0x398c28e97f886b30fbc9714159b3fa1c740ac83591d6e213c73343598a2e595c3d387ad105249340fb8e6302b650e4284415996923adc28e81f680e3549cd0185af056a087403b802300aa689414e82830a8a4b140ac809b020201c41cb82b3226a1c143098257008a451a038c21d00e20fe490f4159853a143c15a9a03344a12cc10e85af008e0564038948f19fe074638e81f682b3007410e85af2a4e680c10184028047149c011952302d2009c9388159126e043409d81d082b3527468b802302d25e6cb8f9523003a056402c858508e60d64208807924e2083421784c134260d0c2018399089a0182208cd151a023444313875286b35c7c74e816924e2548c02c8027293a195c27984112db209ea1a1c42f2e3e080a0acc079043a16bcd0182b909824fb2011c527004612b401185271a2e52741a184731d3a1e7c20884f308c2143c0ac8ebd1da24f549ee847510364df496c95871d2505663728c4506b22124422884d105a14347488ebb02b24df2286c721276d13ce32b82070c3a26ec28884f31d7a14ac76844f38a221b946228849109a13cc75683bb31b913ce39087610b023a92208ceaf218215fc75940238a4e345c4dd949d00ee0d0ca85853b043a240c20880231d5e4304c368eb28823345468883338a361432011c527293a542c10e84731a2e081c32b80e10a7626ec1a181bf082212f425d945508060074011809b32ce0ccc930441180ee67fc275433382ae19b4384833309e613acb8d819b033212cc11684110c722822208c8810a3639b20dfc07708fe11f43ea93bd037e659a1a1c34300c21494208876b0c921a7c32b822b165d104603b949d1a2e26ec2d885e91d3a1044481950b0a76195cc3690b48b63174c7548ead043a542a292c343098e14942d88d170ba63ab4256c4ad3405174e4dd949d00ee0ad412583d70cae0afc76889031d76464424386b718be32d43a38cb88b631dac3c299790ca267641259257338a4dac2d7872f291d1496292841b0e32144445a45258686527468b85250821160685a857f8a220f9a292c5e900ee240c74a82e10cae1614241ccd71d450f9e39083e68823345c74c4343850a0d0c241852700ee5274239843512061e7c2d39a2513761494741804504a2626c0698411089914963a587a71cba5c9c74c4483868614943c284830ca6132c39080550be61adc28d98a71d3a14ecb7896bd0c61120e2928649085e0d0c24184c731ca1e14315845f083e311c35c857f0ea5149621784310686527448185252a165a6cc7289bb342615fc226c5811da23aec320844c8b0318ac3a9930b1d7914961a18473086252744818d17137610461a18d17040e5274208851b0a223b4475e8e9d0aea121c0a4879f1649104614285251da23aec35b848708224ebc11281cf171d104622c8ca9246246444cc967d039e1042292c5250a5715d42438ca508b24f62292cebd0a1b1c84282c61d075d11cea4e80551c7a38fc390851b1a2e0f9c71a434388e60d0c2d7821d050a680c21a8611044a084c46f8641099614fc6f888dd0a221a7a239c21d0b5e555423984832a1612b6c7280848907129c34f870f1b2d11ce26398e50a4e021610e949d013a5a6c04242fd85fa015cc8142238aea088a211d9db3171106e01c85f487cf1114243857527ba208440f887710a61414286842b02ae52fc2ff43af940a279c22c8a14872f5564d0143918ca20af21c2c21921690d8601b80dd177905d61fa8057005201140ba95e901ce0c7c0f8417587ea011492b9511013a05d422c865106c211a41b681b7036a137c07c83ef09890db60148d6507ce08a495b8375282505d61fa802924ae034c022951100ee615420f809d08c2542ccdf83ef0c8a160ccfe86190b5e09ccabe8175334a3594bda822903e105d692b817521690d861fa8475005201dc21a804524ae107c23080e10ca2027c0ab816906c20db408781b71aca67746a18d2f0a3664b21b6c0a507961ef489f942086c316d403b8d1d1dd6060c0bac057008e00a4013925701a6011420f89bb0b6a02742c185b7085e544406e8037050a0864035879d0f361efc40c8175251e11d4322836108c2038404f830302d235940db810f07960294b508eee86c311d4014802724ae544403b98550b6e16bc217809d08b2186404c98992afa0d845df8d6504510d860d6810f079666940528ef882eb0fd423996a102e90d6e0518396865b052429d865d1b3e37c41ed84bd04a637da132da3b24e25e840d94253829248c40db91872cba55c20f3cd431a5e0a3c67040bda33e166202ac055005603c48cf859900aa02f40f384750fb221620f3c055005603c401c804300ea1ff41ff85610ace1084b9e94c324c210d42e99192817b0154015944701e10256b9e998680ab010c01c937f039a0ce403a8089010e464c1128d17017a1ff404a97bd285a17bc129805508c2177c2a285af03ce22bc93880f7136654345df425581b60b5420d8a7d0b1229fa11bd04b0e8639ca02ac3390b9e194c21a83eb00a9025605e87fd2326010c04381cd067201d411b85cf086a137c23483ef012a054211bc0750086021c8c980bd0ffa094c04481cd067217bc229846109ca08da129c5d50bb613a43f641bf805206fcc8141f7887e0db205ec03900ea464c2e984350086021c2ec846109b6177468b937f0112) (q (ReplayFast.packedGroup 6 0x3de21784eb19e652e2065c1c3038e089474a83b7033e39c4065803f046203dc109814a81ef39c474a85cf01ee0444b7a879e8297036c0718a4a8197071c74a83b70a4e00040a581c3044a067c0958007019608ec1368049000e30a471f426d838e070c1128e950462084c5b2423b9ce2001c2f3870f1c6609acd18833c838f0edc29380010256195cb8199f3047609b486087210c4e688c43d9191038d09b611d8527076e5c0c00099f30cae05848bd86351d4508ee293817d82fa0eda0cfc023076d04ae09583b68327107c22d412b8a4e04ac32b969b00020b842c291610a1e008c7388077007e064c481819f22fe3a8411d8ea304ab1c8431383bd18de0a8c60f419f808e067c2418e9883735bd4c5f94b90732100a0cfce711d763b4435b843f01b618b20c9c03f02565c0c5888e9c825700fc01e80231ce208ec0958e9501061ebc3f983b9053e05f60008ea082bf00b4087879f02d2548c9389a3b004e5da40824111805a032c2e78ea31ce205f43c280770a4610d40af8459022212fc2a2417d805a3a8c0be8721018a240c4ec965912a105f674a802d1d4639c4116814b02fa3a7429796570f5a493439097631cba01e448183ae82fb032c74a85cf1d4639c411680810f5a4934b7a97631cb9057e4e79659128d052e320862b1da103de1df8ea281973a8c0168e95004639c41df80cb0f0a01dc28e8641120603dc0a540cb9d2a008c73883bf005a18bc0658077120603dc29a814ba55a318207bc8d307d60df43a740cb873e067a044c6cf22cd00b601180011ce216bc74a8283053a1474044854509965bd4320802c8113106c58798a70d3d01d603b843480e3077cb458c74807f001c717400f866205cc1d39270800f001c02a8e9e800f01c48c9822d007e3a7400782491d2e001c7388ea10b52161a003c071007e3a742939193001e092474b86e710be08b40218087021e67ac06584b500ea3a440038e6a80eb13fc2d4861f0b8a2194ced8e98801f01c401f8e9d00860edc043810f0b76003c756817d08f64f54752403f876e003c01f86511d2900fe2938071076e02748c98043010e003c030845f08c25a6c03a83f5007e217c1249315264217bccdf86451d2e055c07b819d008e015c2a285831ce2038c1e682551d12093c7464075801e3a5403883b70a4e5a6c04e8043080647242309193010e16ec42f824904e64c542f784cf1d2e1864b5280f7287e06743b8876d1ce2038c06d8adb0dce0f3c74682d514e901c600780610086149c03a83b70b4a01c4b8182e101121944139931508c22dd4077d6a516c647242014089876e01c442f8043010e16ec03a808908c2139426d84af08690226293919f076e1494038970304ce010c043814b10be09b4a33807508a63a5c07185a52326116415889bb155a13a44d94071a33e39c41db8043010e052ca3385a5001e01c2020c2c92d9100fe0078e94805b0ed40bb88670b79003e00780890afd003e1db8e9f008215fc0168e9d0afe010400792572c8268cc09c810f0c7a3a5c13c8e5c801f00fc7418041001e5ef427f95f5005a68cc1978e9d021e12d474f80ef1d66108c75740ef896a144c750404182be3a740af81b908f639c406d83b70a5668cc43080e3050a010420890bd0772689485e89bb1d72121c5528a8f07de4bbc1bb85a3157629ec1a38a86808306e423d8e710a520edc2959a33021e010414280752a5221144168581001e265c0778487032503be75780ef1d7516060af8e71076e14acd19810f2a5221144168193090e074c74c452b8a5606e601f96411d05057e73883b7050a038c0dc8c8b0afe68ccb2088612cb24b540af457f807e3a0a0dcc3b7001e0a14021852528ce39742bf8047037115fe7508e71076e107c74c932b314a206a01fc28503860154505803e8a4b2aac22e83b6807f3a742928e710afe4ce409f803f1cb915fe02a81c30a570a14b65452580aa070c8ac451f842e0864811450d842e08648414509a33e17ca279d4bd17ed12b628f830288e71d34392877b0de511b67a38e3b1e3658247ad433b8dce2e0c5be833b17150a6e18c88f504e105ae0b5829a83df35740f7439f89961c843c24367873e0d9c1984127824e04c4786444d81be0bd2197c04110be0cba204c2e12a22194413985b70b6a1cbc2c18618822f60c48064115885e548c0b4802724e204341d39898801f10440078784822316ec08b8111022a0eda08bc3b71cba06043c8845d08123ae42268539022e3a72226ceab1d9e0efc35b89c911a6278a208c0390f21102602d8889128a658c0678178872f187c3a942ad872e36bc1594195933654fa0acc3f1087e5142088c1111cb904560118e711cba056c20440719cbe3a9408a90a88003008c02a821d056a16bcd01955500e2000420f8c97128a0ab4112846d02b21314336848f05da1b0c7e9814f15d5056620f894508da01dc25e96c9333e3602000c071043a16bcaaa9a03004639c400084bd097603349c3819528aa043c673884f19fd0336d0185af056a087403b805505720acc06685de800301c40118e7100aa00047148e391c6a045e08b884e8003008c03b80713406311cc7285af043a67f436a92e300020874159950105721da43b395b0800308b403880231cb2680cc7284b3043a16bc73899fd0e3a0564000800d01061e9c89f88292fa6) (ReplayFast.packedGroup 6 0x20c3d3913f00124d1c72e411daa1614ec9389a3b04ca5e6cb728149089d020601f81cf31e23972001c03f0076073c1db802300025c7c73880e3024a000c755808323a60472001c03f076e5c7c738812501c603cc01d81cf0006008c000800701061ebc8e681291d5a147406d8081216a50ccbc198632151020629c8080825300fc0e7803b076e5c7c738812501061eb492680e3023b147406d8927032e244429c812881e70edc000811d1ce266f44dd807701e65444c2a803f2e3e1e7ca85853b039e000c01180071d46146c22a825d04a60524be798591625047608e80f3007e00ec0e78181024a020c07187ad249a63c472e851d01b61b6c0cb812982864b5208ec0231d2903ce1db864d007e00ec0e783b72a1639c409280830f4e44fc071853900460004003821f0a3a036c040c70d30f1004e0b48afc801312e472e400380023a7c07985a70856002420280032d1600fc263817f010211d411c85a90b5a16ac3c28d0f1a1601d4243803b00265bd426b84df09ba1e9c3d587ad0f3e39ac5918b27227e1f04052966d265a146c1f9879881e7000c004803f02fe020423a8001087e03cc76687850472121c31b80130f5e1e9c8e697270b8639ac135971f025503ce0008e9f0a4e00fc0bf8239002662c40044013807e000cc07984f2e3e39c2004c17f0102000400487db1d723aec31280131ce2038c28e84f8802700243ed86b900065c7c73184b92a16000475c80811d7616a401f817f0472189423a8023065a00ec3cf980f01e63abc90e87ab068e1a8a004c3b70006107c23e80810046149c02d8945091e033c29b4003800e093c0408e3d08ea3a740008e3b023a39c428b84b502521334420884500261f04944800300125e7a08ec0070102093c71e84451d3a12d40bf80011c7618942d483b70be611d4011851117da38cc08e8e2902760a7a08ec0070a2212d42f98073023a13340ac884104da38d2127c08104f23a740968e710f3e043c011824f2d060a7ea918169004e0164b25427984f2020474e83b702fe11d4000829f267e21044258819249e1d2c7478b0b27ba3ae214fc17f04723a7423a803b010610ec3d6427981023a740bf8001162a3b32127c007026617ca0bfc08108ea008c0008eab1d5a16a4222824f1d3a008c0038b2102fd09b6414841f2c6d05fe00380231c6201bca28800902fd093e011875701023ab40008eab000e38c41278e712a1666f4752832d078642a2127c0230eae1dac03b80811d5a001c718818101b60494071824f0a721394481946f2169093e0c080e3000e008c718812501b614740008eab01023ab42d48a2d118a13a43f08e5d2fce073cc3c4111824a28b2040ccf3007e093c73881cf08ea0444040421fa8d23972088c21f022201dc67b821a81031e7c72e80810f561f044c4426b8f4e1eac40c882d31a1087e1278e71007e11d410f4111849e39c41db8475007e073c5a4869f1916129c32487e70221093e29383b7049e008c3ab8cfb1b726774176936d24ae5af468b90b50d6e19a4752424fa4ae149c03b803f039e093c6898d1533ba0bb4135971f0a762ebc73698c132e909ae01f81cf31923b2a127c0010c7a149c68b968b00ee5444c2a96bd049e118428780010d6e200466d8cb50dbe31c428181a316a9093e28d86b70a4e345cb4596bd007e073c127826b0d6e63246e78eb684d71adc000845907ea32a465d84871d723adc2af86e10fea3a22127c5271a2e5a2c03b951130aa5af401f81cf2e3e14ec2828ca90a06121c98e8e62847718ecba8421f839e2d2474e41cf804600041728e9e838f08b41868e20833f0ea40818178832b19b4c46417d8ca203ba0bbc4b517a5057e1f199dd04e64ccc19182bb043e097a0a5c633302503be2308d17050a0184170970300ee09cc9908b7524e20074077412b8a3a39c2088c4cb0d6e1c6400385f3076a39c40bb88670f3e213c35c816301c6036c52440f78db20cda011c023076e345c29340238a4e3a644dd8487076e149c0118e9d2e063a8c28d80011d3e18cc35b83e71d4219449908cb5003a374a011c3b70a4e008c0658e7104e649c40ab9321008e58a41278e98819709cc93896290ca201dc92b99830812185a011cea100023a7c2d480071c5e01bc1db8527096a111468b8e9907e2630a000c023019633dc0008ea1000e38bc0cf8e71076e195c366937d192e3a7423a8e99024a4f52065c0011d42032c751819f1ce23a540038e2f242a1ebc4268762819733dc679852700460edc32980cb1d3a14e438189a3297601d2065c3b70ca6001c717802301ee08b4065826a81ef12d40cf8e71000e38bc0ca802280030edc000852681971c14c6a402d92f2138c9be40239d060edc065802d1d2a008c0e182250ca63a84109862b12f9032e01f83b70046032c0e185270ca6000474e803d30fa632201ec2e10e0a092cb3083d9312e5d3c2d9822706422042011c0071c5e149c011803d1d2a17a40e1822500ee240c75187210426260a01ec3b7019645840cf854480470edc01e80231ce100f607b8e95007a032c095817d0cfe1a7c2658785049626c436f94d9025a496207bc03d01960edc0e18285046200b43c28e9d1da2073c07b80830f5e1fcc01199c11ce103de096815f1ce1032e29383b70196194c29c8703167e01dc07b8435270e12ec25e8cf328a9))))) (q (q (q (ReplayFast.packedGroup 6 0x45fc79f85d107325ca43568b891669077e00481eb043e345ca1f82b505c2161402a828500c25c0c0b491610cae077c2018155003a50ac8bf842f29d6177c1508775177d077e16f805503be0e620f5c009043e458432b82850136009c00e946503d6003c082810d00c208e4a4e97d48473002426184bf085e684c2a281a90686100ca2b91dd0256375a0f5c0090496026c02b821f22c2195c170803d03d608fc11c95b9238609342a2423f8cae346c11596ee8473002410f86570136015c01e824b22c208e42f185b3022a151211cc009043e195c04d8057007a4584125802705c2099415f952f047107ae004821f0cae026c02b803d0496009c15a82e124e20bbc11f8dd703d6089c15f826586d22cea0f5c01f0d5a19d44818029003a09341d192f12b1207aa127c7bb19ae3662126c009022a46ca11fc00905de195c04d824b004e0b84ba1989312f2089a01ec009056a00f46ed98970e0a0f64b949882847360cc2a2421f801209bc0b9927083bf34ac0aa86ad1285075e2b582248117022c00441d38012118415482af2bf645fa045c0871a46022a0e7c00904e60e420c3d27105420c920b1c45902c6585424a89ee82c7125c24d89ea825312545294109a3265bf43fe845925ae099c0628c50818f002417091c30b7219dc3429304818b24b448f82991229024607b838a80f3086477f4077ab0622ec795405d81ba000201fd9611df900e67a58f1f2c123d7a012c24934f1007e03b800880375b242ef401184722db2004c01106c6002400d83b5003e107c00084b10af9007ec5385f32dfa004400098a70be64654cdf84b101ba0ed400f9193267211741a7933d03c2069c10c8a4e803f007c1da801103a615e200fd6a90769006e01c801a8023000400f8011018a01e40e7401f803e15f2008c01f076a009400080110a1e14e405a821f0eee14c406e877c802300fc048801f004a000406380e300221b043bb85510212037428e928f157e157c2854011807e024400f80250002031c0b181290be6038c0c381d7251e100c010805d039e17cc25f96f532ca13b40a1801104be0d1434787e92fc5075e000818707ee17ec10d81cf809e2cc20c3d3ef0921058e00080c7007e010c3fe85fb02124ce4a33810f175e1b8c4278490821311d4354855104361f1c38340c78a120ed401f9667018e086493f879d25b24c64ccc8776818f66642bc40b3887e121c06e804f0d6e146c1344091804a007c1da80910a7614e400080b30bf6031a059d17b003e010c02283f90be602ccb0585308167013c9c885210c0202cc3b740c7876a007c048803f0a7245ec0638001016a14ec287802507fe116412685b70b6a04240c381cf02c6139c976869731664ce400181d7040217cc3cf8b34839f02441da801f0a7245ec06383ff08b2000405a853b0a1e00940c3816309261234c5982f9181e076cc2a91930be64fbc300876f0c661d3a0c3c5310eee03741aa41638002013c618843f090e5a8440f8823107a1e940b1844d25a2166c31641638c6626dc6d141098d661ecc354878f0915031e1da803f016a14ec23e847f2d160fd426b83fb086a16dc2da87b90bf62d8c248848701b62a5a05ac53b01c5024600f803f076a0244328864d22f611741fa8001016a031c4df9183043215e462d90b4816b0ed401f845d07f20fd4048864d22f61944012801f155a1234623943f316613cc3418c0f06fe06d425581db0be60d143f189b7039e1dba048c4610769009600f83b5007e009414e405d859e0ed2012c21d0b5e14e405a401f876a107c01f8283003e0094062401f803e0ed420f92cb0aca0114ae0803f2fd2058c6d4818301c212243da94f9333e18cc0ef4025876a007c02295c108fa107c9658565007e5fa40b18da9004a105c20c999f22564db449e82f9019e017429d84e50211017603c847d007e0ed4bf484630ca2181c02e84e90df6475cac1879f11910176219843100f213bc36e83672356061c8c781490c01007e1da841f007e007cb7e8090803f017420c823f0af6007cbdf405d803a0174200936d267a15ec20a423f9b52105c20c999f0af6060a048c5f3076a00fc000841f2fd2058c1fe83ff181e007420b8419225615ec34b8091049e0f14b7a82650a421dbc2fe879f047e0d42132d5c70001093e1da9979007d04a622e83b4812317cc1da853b2cce5f3c4c787b6807f00fc000824f01c6037438a83b4807f093c01f821f0aa100fe00085cb049e037c07180910be600d401f83b5012217cc28e86eb0c3e18ac3bb81290af1093e1da99bd0afa172c31f80008173146c35b87210171087eccc8000839f173426a41b3a8464d820c9c529080d05660ac8acb02ff2b242c78acc82b3235c2528499195904aecd288e330a904a60948657000200d42e5857d31ce00fc24886cd0a4104a632b82850b96000420f806103262bc4071851906ba15848be917b2f862c24438936d18ea189c22685f0823b461c46340f3848e0de455c9a22817348bc0a483d7230e06cc8718cc6810300d401fd72326ae07d2004c009003500ee2f581f68047055c05c401bb14e17ca004c5cb003600e426840018002149a003d9632a2a45fa000c0011d3a00fc0e798c880075b6c0a186fb317e02a4a1f871a800303cc1db803f039e008c000800700060204738811d02ae00fc3cf803b039e) (q (ReplayFast.packedGroup 6 0x6e4011824f1376034406a81692a46009c28d83dd01fa0584261845924e20a9400e8315034e041460c97452afa0ffa07ec00902d2004c0da8717230e2cca06ac51b0a8a40fc39080d50d6e585a06ac0d50a361c84c35826b01fa23e447e84990ae24152068c51b0002060406f85450d6e0934b0b87212212034488640238012345c00481b9005e00f417080010b0a26ec12a80230266060406f851d0a8a09b4c71885f01c61c5c860800f158a2a248c985ef05620f3a099c009137604cc7a597bd20b504ce00481332f7a05a47ae927104c636f2099c4870a8a41a42888dca804700240dc82551376087c398803d000201bc0118133027641a4a53906c827700240dc82550002087c39889bb004604cc01e816924e2098c6de84b1224104ce004801f000200d401782e10b0a06e4070861d015200f410f8e052216443c82d83032bce548c1ee90c1003a00a4009813b30664b7c0998459230e2c72011c18127de1514885895d025a008a12ac001224612c488841b9801200bc054803d05c20004b8f94472dea645c12a827903723d7c83793ef222109e6004805b0d4e10720dcc009288e5c7c4dd81b904db3d2c78684870aea4f6422c98c6837300244dd96f50b4e5c7c30e800100de06e482d84870aea24fc20793d909ea62a20dcc0092e3e000406f851d0371095612a802e84d71c84243836530d9095628d825484cb038c551425580120004b8f80dd0371093602787ea8373038c32141a5809e10fc243862d156e1cfc55e40fd8e4261b456380df20ad02a6004805702e2026a017c28500c20024017809b004e007423080a901fa1c6c272840281fb007c00480a9005e49c404d84610052007401382e11112161410f8731007a151420196bd02c210bc26185592afa03f4082813b0352069c21486450d42119419282a115fd03f6004802f01361184054801d043e0b8444485850a8a100c01e802724e20584261957d2d7a015c07e8c1907ae60ccaf4839305422efa0b0c01f021a1b64c4c40a9801200f4017809b004e02a48bd8461043e1cc422f80752dea130c1fa85452f7a0584082813b03521c5c0958dd7283a4f2412f8b0282c3002400f802f0136118401e802701525bd42a297bd111201d48bd850f008e0b842c2979b043e000460c83d7306603540d2866f0aca02c4a97812b2df200e41168160834b002400f802f0136118401e802701525bd42a28075043e30641eb983301aa5ef4260917b0a1e015c0238029003a0b8444485852f36000407392df05de56e4b7c8089045a04ac01c8161806a0584c64910a82c310fcb50862d090e208cc5187a50b2601aa054c01f085e153c08686d90b7100be004803d043e05c40b4802f01520584b7a8461034a139c947800901c6153c8bd82e1322e1cc400085b90cea620c0dc8239889a07ae0f58ad514b6164c56841eb83d629642c78a5c83d716442cd8ad2834b007cb7a803d1c02636c9474161801205a407f40a9801200bc0b48171007a038c05480ff2dea06940b041b9963e26020b0d6f5007a05840ca86bc834b0074c5d840282c30024a2396f5007a087c8bf80c705420a8c12f832507065b6a054c00902d200bc0b882e12e0e026405480ff8a8a1182054c009003e0b8410f8731007a5bd4a238461322e031c0ca86bd0152050c1e88e010b721a0c247841d0746038c000844d0072245c5a093ef312102a6004801f2dea065435e98bb001e01041718aff06322efa017c00902d211842a284e5005e009ca68800f003e0024170816902e211842a284e5005e009ca6886d90132011cb7a845f07ee021c2718d172d7a087c398803d000216e433b830307a256e415d99a5057a08b4226820b007200d49c7806a805f00240b484610a8a5bd422f83f7007a00bc07f9701349d00be0048171043e00f4170816908c21514b7a80c722fe12fc272845f07ee0fd42718d170b0a5af4398810b005e02a400482ef010e0b840b0812b2f9a35941518563069667ea0b0c0012182049c226940281535af41e895b9071a56745df403d8012087c32b91612d3207ac0b88169015200f42a2816107ea5bba054c00903d605a48b0865701521514016801f0012069415a8657043e07ac0b480a912060b848b085452dea645c11c824d01c605c4000824f20b6413482c902703720b54313872111ea3132127cd17001106e612a9026834b007c00482b50cae087c0f581690152240c17091610a8a5bd4c8b8239049a0a1403080e30a1e0004202943f317e00b41cc81b9323e069400e917f05420a8c127844d20de5824818424f82561ad4127902f04ab0374ca1424f8882013c140424d849e367211cc00922c207ac0b480a90a8a511c0ab850f0cae0ad468b802d049a049411c424d803e00240f58d17287e45840b480a90a8a195c016828500c20ad4a2389030a1e000406f8039047e115cd0d8f3d1e9206e412a96ac847f013c24386b7087e09a211cc001047258fcb9a9453343508e6d4b800083bf16242ca8ad281530024b8181eb02d2087cb4c8657056a0b8414280611a2e16140ef83f5015201540aa942b085e080a054c0092e0607ac0b88657056a087c170802f0152659c322848107de0f3418186bb030a26f20efc009003e07ac68b943f056a0b842c28055050a0184b8181690cae4df416f81df0042009c07a81010806) (ReplayFast.packedGroup 6 0x3b408681010002051c9f78125026e0564c69888908ea055c3eb92a482b3056428789ed000201ecae98a4d0f5a4fbc926819102ae04cc09bc009075a04da0acc22d2326085209dc101001e015432a96ef005a04ec5358484827712fc38184f1021e003c02a8485001e04b406d81010a1e000401a963f0f561eb4470924d03ea06440ab87f902672224004412d81da003c2cc410d81da003c2cc801f001212fc21a85b501da003c071828500c2193c1398b750436031ccfb802b0202143c00080db021a04b424998b5000662fc12f89ed149a085493995d30dfe1eb4537924d032e0ecc1a982b72bee297a096c0090056016c90786f102ae112c4f68a4d042a06448e995d2821b002400799f709090416004800101be051c0718110820303b400780e30b32000407ec0df323503d68e3832113c103b6004800f02d20f8c98a800b027a0e82074c00900b26122063c00905da0be40b8925a807b0024958925a80471fc453c87f8804300243c08a790d56269a00ac009013649c400e82a522e1003e0048015001e02a4011865904e60a140308b7505c20f340e7820b2642011c000933b25a10056004803d1a2e431c004800100465c0c68b865908c214fc0079321008e09cc142806116ea1f4c05482e1079a0aec0e7903701be082c01b806b0f3a1f743df924b045a4e4400a80fd212a638c9749072802b00049c88f250abe638c00a90b6801f0024011865908c214fc68b9703007a0004007810f2672008402e80e9018e03b482b906b2c1240b2076d03701ea03b477d40f580de40ec0768177205d03b6a79903e818f0024007802101d2008cb81810f2672017468b803d0002031c07693ef001200f401197031a2e003c087933905c2008402e80e9018e03b42c28f2d0cb2088a076cf25025a44245b09094818f031c7a3812d220d03a600480a905c20a14030821f0606008cb81865908c214fc08793392b723cfa063c00127de11b2010c00905c202a401197030cb2118429f800f021e4ce401080471a2e161428789bb007a000417786750cee03a42dc80750966031c06f80ed021637fa076c00901da34fc1cb845681db04b46e640c79b2a34846cc9a391b15003e00080dd00120b8405480230cb20a1403084611a2e161406380ed0042087c00783d90576026407a86ad064212b207ac0090042009c0118659018e003c1ec82bb01320414230853f01520b8468b858501da471c08080f4820b00240c283ab0daa0432080c009004600840138d170cb226ecb818bc706e6043426095bd087903d600480230cb2031c230853f01520b8468b85850f9a03b2007c00900461964230853f01520b8401e828500c2345c2c280c7232603b48e38021001e03d493882bb07660f343c186750cee16e403a80f907be28c42c78a3481eb0024011865908c214fc01397030132055408240ed857e1e0c18d81ea818f00241168021008e345c170858500461964230853f0a1e26ec14280612e0602a401e821f018e49c407680f5057a082c080830331060c8409998e32672133c07c878900ea1b4c0c241338002042c0008f25006a4b6c035410b890e093455b858f1569040617796490486089a07ac58507b21e0c94581ea81db0c6c8e382bc818f002468b82e10b0a008c32c84610a7e0a840718915125a164449540218012007c011865908c214fcb81803d01da45fc010800f01ea217c2a080c705460a84071805d1e7e05545128a33146e287c513839506120d044048328818f002442f917f0136345c170858500461964230853f050a0184b8180a9007a087c1b882ef0d5a592469580c7054e01d407c8b3481eb00240108d1705c21614011865908c214fcb81803d01ea038c02e810081eb007c004809b2672010c07c80f50062517c03a410184be3cfc0aa8a2114625cd42ba9a1a804300248bf809b02ae345c170858500461964230853f0a1e26ecb8180a9007a087c00098e30042043c07c80e300ba01d40ca80c705ba56e4c5d80af04160a848c4846728b62d0207ecf1509623c62057c133020229642cb8ac8804300240118d1705c2161432c84610a7e03f4010877501c601740f540218012008c1ec809b0cb2118429f828500c202a410f82e12e520c0c01080090152130c0cf8185071a0c5c3c44021801200f468b80230cb2118429f805d01c603f4c2b83d9057e0b842c2970300ea62ec16e84030042042c1b580af143e28cc2cb8a2e815f038c00080dd015e04ce5688a5b0b1a2b2a057c10114fe02bc55441018b12164452b40fd8012008c1ec98e322fe026c68b82e10b0a1964230853f13765c0c054803d043e471c15080fd0712067c03a80c72b725c2c00086f50eea1c042dc86830a9e12042338b4101be03fc610846d02b216fc49640ff945628a424b8a3481fb002404d80a9007a087c1708313018e089c03a804503aa04048c040d5860638542588dfe81a31474c6c40238012008c139927102d200be004865102fa03fa011c1b9005e087c398803d0046093c07e866b0cea1c4409980091376000406880d4826700240b4927105561ab46f540fd801202a4170802f01c2087c181824f1376008c0dc8731007a000428d80d101aa5ef40b483dd24e20a9407e8459026660cc38b800f1bd659acb5e837904e267ec5f98bf509322982099c009043e000401e8731005e))) (q (ReplayFast.packedGroup 6 0x3d5a05dcb01004101ce004801f0042195c17080010b0a01cc05d949d12063d2c39080f30c4e688c78a91910eb902ee00482e10b0a01cc7a2800b1dde00040ae8f0280e700848b0850f001600040398ef309722714aeb8f5902b618a47834073801226ec01091610a1e195c00580011dd2013c03984b700ca07dc2f587528037007c9bc99170036031a011c0090042008c31481050d6e030c01e82e11a2e04040748731050a0184077846507ba02ec29d800b000203447a48ef70a023d5a061c0210046040401e80c281a3002401080230c520414319803d05c2345c08080e90e620a1403080ef08ca0f7405d853b0a1e00042d484450e420a3c0688f450dc21d7c44c9493121e59f448540bb8012345c00489bb0a3628143908f49090e317405d873d2cfa280a082c0090042008c080803d05c2345c2c289bb1ebe63147a54101801216ec074828500c20b8442f8d25099218a402193392326099c2f78101020a0a9415082a308c2069c19284650cd619dc3229934820b002431480e9050a01841709271033606740cc81d3064a375c2324101801218a42648d250e2e03a4142806105c204048bf927100ae066c0ce819903a60c9423286790c8a2f72080c2a5054604aa077c1e71a7d03a61878008819719d433b8679098a03a201ec0cb001100be004800b0079008e01780212d36008a068c00b00023bbc1958ef680470024010802f01ea03bc011800b00020134b81808b0b5203440ab810124e2098c08240d18042002c011802f01ea03bc02697030002041c7778ef301a23f3a083c023005e03d404585a9000201cc25c840f020d022e785851d0115041e010802f01ea03bc01180011e965c0c62b8f44820b002c00097111ddd0406039815b1e0e60c478140f580120b840058273264249c402b8b5a81df002439a802f0046008400584611376143c04584450c421c841cd84871e060a4c777408b8016000477b8f0b325e3d22017c01f01160084328802f0cb2240c011800b000203bc77b8f0b23423d22077c0010e420a3c781851b0d6e037cb0b845904c9022e01780210ca21964011800b009b3be47af8f0d27a23d2a017c0091a2e0082011c0210046007c42f802f002a022c32886590b76002c8c98249056241cc229815101de26cc02682da81df007c00486cf09c21c4c0ca807481d316e403a402f90be00bc839953309a500be2dd802e818f10dc00440b7b1ca01d2017d33900120ce4230800b02a2139426d80b700e9008e0108023005d02de004885f01de12ba012c00b004a45c201ed17f057a49c402b8b3c805f0024230885f0b760304b81802f2672136c27284af00e9008e010800b16e6000410b855f2a66196430e802320820d5c81a40238016196432895330046000401e90c107d242fa01ec2170abe49ac3e1823c80473f3c7f98ff11fce157c1af4021807a00840ee8485004602dc060c00b16e502de39d800901821fc453c80b681830024a9989ed1326187432796290fee642c3e78598804700f44c981dd0e7612140108023001202de8c982a52a121fe2011c021090a002430e800b10b2008c3f8864f26421fdc00e855f247657e42e489ed0a2a32aa011d4f300010086242885f00162164004803d090a0084021923b2bf227b44c980012672043c2e486e702ce1cea010c0090016008442f80430191008642f8023001200841428061001609cc98a9321013a013402b8303167a468c15e405fafba0022026c2ed284900f602a8484801f007c39986d32b69002e004803d2e3e0024007803d02d24c54005403d807a003c2cc80b7001e0434242403d803e002402f84bf016e003c074803d050a018402680950fee16649be8001090a27b41de8a6b08de574a026c009003e01341398285001e0184b9e80c700be086c25f80e9007a1524071928d297a59f45ee404d816e00f400780010cb6013407a854901c6146c5f8405f8012003c02f802b0015017e074803d0e2e003c4f6805f0182264447d86e52829017e01e800f00bd0306007803d0a96003c01e80e9018227b205bc009001e03a44f6803d00aa5ef48c98245288e17bc38b854700be02dc0838c43153e12a42cc40b79322267c47d86e5016d03a600480e902024c8409f82492c3d0406080800f020a270c08887c5025b66740004111801258a4074c009001e03a4a99800a81d303a400441058012040400797bd0909040600481010d0e0412086c00f021a0002082c105001e00042cc810da7de1fe2082c009020209cc007802b007a00049078157021a0444007803d0a8e038c08285988223017c01a810f00fa1eb4926916b022223ecb1e89848223017c8a6889b343a2232086c1010286002400f84bf2e7a003c01e828500c2152410d84ec820b00f400787f701b614d40884101801201ec074c03d001e03a40a1810102d2043432d804d01ea152428d8695020a2742086c009001e04040b480e9007a1d6a080c00901d2050cb8e40f58c66189c50740ed803e0224cd2404d801200f4007889b009a22aa074c009001e002a026c04d132100f60048285001e018408080f10c9e09cc5ba80c701da150c9909629262a0274074943f02e603d401e4101803e00240078101097e03b414280610002038c096810d0caa00b409d802109ca0254115958513da08140e2410d8012511c007812d01b6) (q (ReplayFast.packedGroup 6 0x84314828500c2195c9be897900665a4201ec24f0009006e004800505c2008432b9161056a002c00d40338012001401091610cae00b42b5937d048e5d3c17095bb2b7215143228464801f1ce41ce40058012007c01e8021056a03c41428061002a01ec005806500b60014007919700d210d404a85b300660284c9f80b3029a092c38784eb0a9256ec1ec83f9071600c48df82eb038102ce004801f00ca008415a80f1050a0184002800f00d2025421a84f1342a5392034c6150011003e00f8009000a019402d803d001610744a28033086a003c1fb80c88067002401082b50016645cbdd89ae801f0024032805b083a0014071973d00420ad4078828500c210bc25e84bb28aa00cc2a48af515590016004801f00420ad407880652e7a016c034803d050a018400a800b27ae5cdc020950911120b8417683dd001e03dc0409867016610745c693792f76545c01884350cde0fdc35e8b2f13da0b8c08f80b9160a00142ed82a108e102e626d8199155902ce00f800900420ad4078828500c201949eb83dd00b65cdc0079867001603dc17688892a125cf4034803d002a57149b6848f086a2cbc33889ed14d60b8c35e811f195e0664af6832505420d12032c03d0e76002401082b50002085c032855d0fc9019600080dd2c121fe2020c009003e2514c9f9509111257140c4403d803e002401082b501e20a14030949726fa57242b5930f048e016c04a84dd0bc9009606e80fe8043010405980210ff2008405c803d002a009403780010692019205cc009262a055c059803d09720a140108061002a01ec00087f91106575c288851b0b921fdc327815e8167002400f80411112055c142802100c24f5c176962901e2542402d803d002a009404080b3086a571420e8b8d0062011450c931c81670024170991704f1020600f800900b6692c5f04041804200f4020859880d3002c42c403d80162164010c00900d2008401e800b0196007c05c8069004200f43148903049e0054012806f0016000404085a9017602ccc1880c08167002c00a807b11e202cc88540bb80120a1403082e101d2119400486210b52143c12789bb002a01ec037800b0e4202ec2b480c3096a68749888849108200748e6943d2c3224142ad8e0c8187002c00a807b0ad2000401a812f2ce6279c84a90f908b256e205dc72104d61d2205cc0690042093c01e8025010216a42308629003e002448189bb002a01bc0058001017202ecc3680c180ca406a05dc01f12060ccc88540b9802a01ec037800b000260c42b480b380020054037800b16a211eca9480dd0cc6045a040c069004218a4127803d002a01ec00580010e8a02cc8058b51221101a603480210a76542c314824f007a009405c8e1b010102e6010803d00d218a4059c0010166437a040c61d002a002c88886b70a361e7c91390fb0292094c5954069804a16a4010950b0c3a18a41278069010200541208001006a002c86598091fd1020603480210a7618a4127803d219602e485b40698012008429d824f13760b8401e8585002a0094037800131d20cac2ba8023890e13d46524021804a00842d4800b00463f3c1278015000201bc032903680771164649402f8012658c00e826f07fe100c22c802f2e9e07848d140218046008481f40238042093c011812d2191008612780208047008c00080810029008e127800b1fd200942d48001002a00d40114025804a093c4c940258012009425c8015000200ec01089952d42206c3e493932629008601e802080770054000803b141e4434b50848727de207c835883d0c5201a4892403b8076264a026c0452dd500ee00f8025002a000401d804d20ae03a43149855221e146c39085052a16441c045c12116a101360128041910a005201dc00913760b8401284b9002a01bc000804f27de2714020906d2e061964c75858520ca143c3a9803b02f5010600f800901d20004b50881b0f92005401284b9138a121c02789bb05c218a4c2a858527b215d4659804108b2329427d9346808301bca858753224217ac0bd402580120054005800110a2402417089bb27de3f3c074803d0c521cc480e8585203e09ac66b4023822606ca010c65101e90056011800900420054990801d007a05f401240238012008400a827324e2055c9908047056a00f4b14802300163bd47a3818d1e11005600f80230042002c02680550082022c07484c90c5203dc85e871701760f7406080c3062a2c140d38199002a1182061c08b01760f74010804d0c52132442f80c303a6099c2f78324818702ec045804d004200241ee86290992217c99c919304ce17bc0ce8186818342f409a811b202d02ee004808b01d20a140308041009a015401182e100024f5c06a830108c9022e02080c1009901060048021009a0154011800b00025c0ca998d25217a0374020901d20d6656489240418012008c02680211a4a0154a9980e300020374b81800b21ba007c0048453217a240c28d8721158e2a34020903d15be0ef41a38a95150a4e748b7404d80460134795407390f22cdcd2b8b38809b0024005802105c2195c8b080730a76006cb81850f009a022c1f3800900424584039853b00160b8432b801b01165c0c0008f0301be02ea00dc00900b62224a848c690036033c89340bb803e240c02687210c4e0474d114073800202ec0398f490962) (ReplayFast.packedGroup 6 0x38414e951133ba0b641e981f12826004cbe881bd013645fc07b8199030618141c68067031d024e10c8092815f0014012829d00663884004801b004a345c92b8033001226ec14e80af0012007c002829d2a220004b35918711a659f40da816901ee155c12d8d70815f001412d8894812b001418e4065803e0024cc1820d24e1006e00f8009000a009468b89bb053a23a4019800101c6037403280d30d8a0ba4c2a825b1c42006a032c0090002009468b80dd01c626ec01e405d84b6388444a403d925e249c24d892480670024012804308c21ff499c80e1006600f426f9467114e027c18082fb02f100f60028009267200944749193006659643fe994f2d161184b5e860b013a00048f08a1b089a001485a8001007a144410c8093233a249a01ed06915e6442a019c01f0012001499c810f0ffa11d401288e908c25af43058055000269ec09c919f34be15042298b1b25c610d404f8605033645fc50d804721820e1401b80dd06c201ac169879d14121efc2888c072035009600480050002009402a9195329e1ff499c809d08b213940199a7b0272495c0d380d3005e160c0324033801200948ca994f0ffa4ce404e84e508b2000407199bf0b0600cc10580688067038c3fe80012296469c000919508b2038c0324025803e00240028025021e000402e853b035257b4a889257033a0274c2a809b003a00a4023840108061164b5e803307de66fc32299fd007a0454cd28153216a025464181ef041602861168fa702ea002204ac557000101760048005004a025427284db09ce4a3c1fe9a0304b61164112805c812b00142a2864d01c6000404a822525964a3c20f91a7337e47d40324095804a05540a085450c9a0254b35877501420dbc0f6805d800a3884071800100ba29a49a78a4a814300140aa950d2cd615143ba80e300020e2c12d80452596320c20f820100d1025600480e3004a1514326815502820254cdf80a10802107c04e82c081430fdc5c940958012001494795cf1376096c7108466804b00240028001004a14fc3268539012a4a3cae7840301c60074112809d22fe026c050825b1c4201a449c86b10c1a160c7e98f3f00ea1a1413a83d50206314c1c740958012009429f80e3012a16bc2da864d000202bc20f809d0b0602cc8d38064816714fc071864d00d20002057c0050a7e14e4965825b1c42089457d8f3f172654340fd8775072502560048075004a193429c853f2d360252050c009000a0ab204ac009013a11a400080e3337e12042c1869300cb03740328ad115aa162c565406583be05fa012c009004a116420083fd003a45fc302807509ae0fbc2a2952325c500960048005003e009494795cf080626ec00e996330aa019405a80cd04b6388404a866f0d7a119a04ad9fd30ca59f423340658012007c002996330aa026c4dd85452a46068c0d080f7005e67f42d7825b1c4224e470f846703f60e22017c0090b6a02da016c67d0b6e67f2012c01f004a19d4340867d03060fba012c033005e151400f80052d7a00b45b182cb059a0b9c17883ed30aa0bcc1149a6b004900b600287a9005900be00f8009000a00cc01e853b08be544404e969b337e19141fb96bd30aa67f408a8065005e007c00480052a2203dc04e99dd05da025412e82d9078e0e3204ac01f0012001417680f703de00a404d81a302560e3c85a88f1218201dc14d82d080cb001412d8e211272158c478403d803e1fea019c009340616bc26b8202805f0b9c1149778805b1ac45df4025800a55f412d838d15fd0086002851e8037299c53884f714c90056002825a8017121c7814005803e0024002800b0042009407480f70036131c00a879f22c2143c32b8001006a01ec06e847b005a054c0ce81a90496026cb7c8047041601ac1b0879d05a60f82016c009003611ec00080dd000a0094074828500c2131c00a800b0f3e0084170865722c200d401783cb001a00b4470806b041600cc425924f265e08b415f83dd035611943228a288067006c23d801500161e7c99f402d803611ec00a800b0f3e00b2017c01b08f60054005879f0f8200b6422933e804b006c263800500424584287801500f6002c000814f00663f3c212847b0f822114a65401b8012007c002802122c2009432b853b003600b44dd82e1056a161407197031206005403d800b0002037401e84e509ce0534017824b2e6603dcb83917b15622b6c0078239054e304a01ec01f0012000406e8005004200948b0853b003626ec17082b50b0a038cb818903002a002c3cf850f0cae00cc5188a33147217b482c81a520dd00960048021000a458428782e10cae0ad400a807b0016000401e8585004a038c0a789bb0066415406e810a80670054005879f00020364a014025803e002403280a5000a00848b0802507ae002c07480f70496195cb7c82e1007a00cc11383130712067404d80470c52464418f820b056a240c4dd80150f3e000401a80dd00d61e743cd87a10f7e206441e83cb08ea2ac43c3800101ba00f4b5085031b46442a032c00b1fd90096004801f0042001415a86291206002c01e89bb05c2161400a879f0cae01ec0008153004a01940399187232245ec034c0dd015d0196002862921b1009600f80090016005403d8153000a0084314879f22c2000436793592cfa4774201801d013606840124033800a)))) (q (q (ReplayFast.packedGroup 6 0x156c00980110e5a4e5403390588027004c00e800524ae42d428d8009000a345c855801f0012001468b8007013a47244dd925700ca45ec15c90b5007601ac22e83f5101a08fa035c6b70c66121c7018c7c8077002400291291b7243a46f68de90a365a84243843f009e677435b881f197232a41348305196220f4391871f0a76035c2b985771b6a1e4c23b90f2803b001481940138012001401a80070ab6004c8258d17003a410c2ba804f2e46208441187950f4a00ec2d0806b0b3e129430e861f08be41241fa81d7174500ee00297231036062c03d855b004215ac824803f2d11004e00980238012001401180070ab6345c00e89bb007614fca4e845d08c243a41fa861d2d42121c034c5751042329464c879509424be201dc023000e45ec0028065216a1c8428d86b7344600ec31840238012001400390f70ad6075c68b949d211643ac4dd917b0bee42d2009c009000a004c2dd80071a2e43ac4dd8487004614fc8bd90b50cba052a011c0052d42206c96c803508c2008c25890f48047002400285bb065a5c7c8548fff023e13f2009c009000a16ec01a806f000e156c2d48d17002649a429d950b065a5c7c1fa861d21520c9c2e1886f249e020c087811f09da3fdc25998e8802700240028d171376007403780070ab601a429f84610c3a004c87397b70656008c5e94013801200142d4803500de579c85483db002660c40458ff680d300142dd90b50cba0194034961910ca18842a9979e80d3001414790e680cf002420f8945006a001c2ad863700fe1ebc8bb91cd04c65b7c90785a72b8a01d202ec00500f100ce24c8ba88037037452840078012001400380332596116400d8d17003a0114947805d177e00948ce8bbf251e5a2c4dc894d0b125d2202ed66b234e0282019c009000a001c033853f00ba089400d8d17003a00cc00040678012001402e82250036345c00e8001177e461c034405d80120014112801b1a2e0074003845907fa0174b5e8c8480bb001422c8225003a1dfc642403381c601a200ec0092fae161402c917e800f001400d800108ba107c00386ad0f5200cc00e8093000a377c6f78da529e637b200ec009000a00cc22e80070f52006c230841f040e187400080911bbe37bcabc801c8067002400280070f521abc35682ff05f6118400d804500661cd432e9903011e0db402e4033800a002422e80070f521ab418086b30036118420f8207000200cc85a8ddf1bde194c2ba8ded0b525c44131917f282657a44dc4033800a002422e80070f521ab400d8461083e081c000821912f5007635980870aea2ecc24d8baa800f0024002801b08c2001c22e841f0ca6025c00e809100ce26640228207000208644bd8d41004a00cc47a836d2a26176c128833103e5024600480050ca6081c0008225043225ecb3596bd230e02b200ec005003611840038653012e42d4048801c812f007c4814091803e0024002800708ba006c230841f040e038494781bf0ca6266402280910142025c04781d90bb6016450d939d06d9023e0048005011d0246002801b08c2001c0338653133201146a08025006623d41b6951300bb176c50d401d88c2001c329845d083e006c02e801c810f02fcb91405d803e002400290b50002085c286908b120626ec135401d8012117420f89bb0012001422e822508c2001c329801b083e081c00e96bd12f500760048005044a100c00e990305d61b148c140298052295201ec4a3093a2e7a014c12914a1001e004800508ba001c00d84610cba00a400e804307ee658c04d99031c42096cbf5834524621dcc01e966b008d00f6198805c8053001400d806708ba001c230865d083e100c8fe802904b2464c03b803d05d20cc444a805d800a01dc12c80012cd648c43b985571ae100f6b7f88948053007c00480050036019c22e841f080647f40038029013645fcc8181ff05d600c4b7f9351010e0172014c009000a006c00384610cba000402c803d05d20f5413d927100520244710825b008e4204ce840918012001499c9a7b027e029a023c01f2e16024201ec00500ce118432e80e12dfe0c0c0148009273a02ca014c005003e367c34c85f8800f0014004801b08c219740708045251e011c0148067007a5bfc05080af000e016495b830306ea0e0c059d7650f160ec493840078012007c00340af812e11ac38680aa8143002400281f1282606ecc81403d8012001417582d92826640a014c009000a011c947804508ba006c230841f040e03840148067007a021c12e808f9dda4adcc81403d801200f4206996280cf002400282fc807b002400f830300b268ec10493512a2900a60048005008e4a3c022801b08ba107c00082ed05d647f4c818029282627ec18a803c808f0014947845d083e0f048d391fd004a4674000803d81ba00f2019c0050012009400d9902804b002402c81f922fd006e00f8009000a0004012803300361174a888461013a0384033820b044a0f043d4919d11ea08a4947918d063205a40db810f114e0fbc97184350c0a45fc02380a12a25019e0028009003e009400d846101c20a7401980af008a4a3c04799dd00ce4b84483825d24da0c449d895232fb206dc0c18152811f002400280af251e11d400d9257004a034c68b8001012642d46ef804f011e4efa033c009003e02bc022801b24ae0094069928f08c2) (q (ReplayFast.packedGroup 6 0x4ce4087919f2f7a697c0008019215242bc3738165000a12c47fb401984320002009c0050012001c00983f50016345c4dd801123264b5c8cf80550002006401982190037001487984b121d10066002800700260fd40058011233e697c99c8055000214fc0d381a900ca1c5c06e810880270014004800b0022467cbde933900aa117422f96fd0a7e06741ac809f0cb900460048005003e002c009845d0a7e01940109575000e02744dd9511003645ec9348001002200940118049003215b405889e4804b0014004801f044a078c96b919d045215b41858319016201dc02381c7306649c436c967880472e645ce8b8f093e293c0d0850316890086002801b0016004c22e853f0289006e00280090016004c22e853f00ca001c22f917b000200442dd856b03ae345c14185d7004226ec0008b99173a2e6c5c78737093e00e2009c0050016000400880070026006c79b80230ac200240429a028043001400080490ad6086479b4013800a007c00380010022004c024856d0b76002c010917b00ca006431980250a761164058874e804b0024010800722f6107c4dd83f500de1182010c00b0a7e118430e8009000a107c003800b24ae584c29f80010022004c04a89bb07ea156c00d95811e7201a4b50401b800208640094019800a0e12009c009000a002c20f89bb000e0fd4000801100d60064012890d233a560421c400b8012004c20f8001002200fc02e800b000e006c2b583f5137600cc0108066807f0014004800b08c2001c00d856d00260fd420f80012326590496b89bb006600fc0718aad0d6a1b0c17582e9014e50b406e8219000a410c8238511049900fe32680d32b61002e009845900160024002801b00020044009841f000e15ac4dd96130ada0fd40108067007e013c824862b20d5013e002803f0c6e187c825403f800a00fc10c90430ea6412a01fcba5175a126424b8a5b230a2f32010c005045a464c01f8f08801700240028013083e26ec22c8007003615ac1fa80010022008477f805d1e12002c31b8bad007e019a010c009000a001c00d919303d24b5cb2093390026107c04e91c9137611642b5856d07ea0fe40718021005a1864a478277007a4bac2738dd32cb204ac17a8108807b1514209815105be00f4b9487892ac649ca01ec0052e960f9417392728043002404e80010d5e01943b8876d19161ca4192815101520c0c6c784b11b11006e002801f0012001c00983f5083e00040108225009e01548c99339181e46b403a803308b2006c50582590a8a038c09f837b07020e1c262802f2e5215bc33986910f120c94394860f00be015c8bf401b800a004c00383f500020084112841f009e015403a803308b2143cb0980e30002006c4db810b20ad006e0028225000200840718237003618dc5d6849914b500ce8c18691230a00a6014803d00662e8203ac9bb0011013e002822500020084003801307ea107c0088efb1e0601d402784590ca60874786917b1e161adc5d393c72c11013e00280750002004c20f80111e06013c77f82250042001c230850f00f2584c785862b178901e600485611e0616bcd0199fd0966074203ac005002600040088eff1df608940108f090c6e17040008011083e3c0ca798f0b009e001c1fa84590c9a3c348bd86b70a664f1c5d340138002004400980431df9004e00280010022001c009822503c2464c77e401380120014009805b000e01648e483ff0d3a117422f800100ea15ac043807923262aacb2081e900fe0bec6c18d951b225d2c6c3833104320cea03fc009003e117422f801300b6001c02c91c900ea0ffc34e856b010e01e4555807f086a0d3c004845f0026016c0038059239201d422e83ff0d3a15ac04380791556159407585b880ff002422f801300b6001c02c91c900ea11741ff869d0ad6021c03c93392c822aac2b280e1273e054203cc001002201e203ac0090026016c003805923920ffc34e845d08be00040088021331a01d426b807f1e063c1c5ca85751e16087432680871e123c343708b9a80ff002422e80070d3a117ccc6807509ae11a402a91ad098a001499c919300aa5d82009c009000e0ffc34e845d08be45fc04d99bb02ae004ccc680750966135c03f805526724cf407c98e480ff0024000993f08ba143c00895d71e05004e004845f07fe004c003917f3376026c34e845d000200442b5807f010e01e66908078810f007c3bc84e3016101fe00f91932672076c61d40798012001c2b5993f01c200040088f0300ba3c245cd8b950aea3c2c051864d04fa3c1a009c009000a007c04d9963000e1a74070800100221ea4012822503c2078c1e0822903ca15948c9831908d64d44344808907261b6414d8f008023004c0088219003101be0b189f113d212844fb40198012001468b89bb000e00740378971004a46c48ce8019124101be00480051a2e26ec00383f500d600948d8919d04520c6455684270886116414b89f4803b002468b89bb000e00741fa806700d725d44b984950932125c4bb891512fe14fc8c34067800a009496b91b1233a119a00ec00512e24b5c4c64011849e004c003855b002215ac3969237272a00743d54011a07a004400993190f56238439680070ab608649738067003b03ec81340118022004c00e803b80120114b9e841f128a530c1ad401d8e5a4e5481b4011800e) (ReplayFast.packedGroup 6 0xac02e8475009208d42ad856b0ac20fd41fd81012c265a2c01384bd2486043c030807727b6234203bc0490c961f44b799145014a20ba013c47f167e009ca5b405d967e13acb968451097a159c013c2e70d860e92002c0050e06009c02a8603008727b43ac89a901aa010a013c461000b1c0c26c84e7000a4304025950b010a034403285d5004e610c8aa94c5067d012e06180550eb226a411a8042800b136406684e70e121c0c025950b010a034403285d5004e1ab48aa82eb05d20cc4b11800480971bdc38184d9019a1cac27384e30e1201544f6811526fa0b8c02e804b347a00e4146404b809227b41dd808f02622be2021c9a902620182013c02700860acc384809300ea5bdc019c1f90065010e02c9513256e0c4c01940278e060acc04b85e10e12010ca8589ed05c6012c19f91b5272e02cc01380be80974d14a8589ed0096012409e84e709d25e2404f8bdf004a086403b40438e060acc04b8025014e0a1c04f80c32182048c10c808d09d201dc2308042811b1c0c860808d0d360cfa046c7032182030c8da9397011a049c57440a78e06000c2a4409f850e11843ac409d82620cd204ac55d0f89023e4f6804907760bdc4ee406dab8a032a035c06b000602f4001806b0b32000c03699eb34be27b400085c910b21444373859c80db000c4c9406b8006264c00183b7009201f404780370c6e00b403689ed012a59542aa806b0b91025601283b7005a0604071995480db0ee4036408f81be0eda045c0d330e102261db818101c64ad2041d7bb004501f6ca9807c80d701ac42c407d8006044203bcb6709422d7203ac2eb05d201da037c7ef002d01ae06d8192801f1b7c00740698a5a005a030c351002d016e0099920809f00b48ab400980120122025c22f0091011e36b8048808711e4024403f8ef6005a01ec87d002d00ee08e804880731cd407c402f8022541a016c219002d008e008841c803700dc00180830f562384377927d08ea4df407b401780060122006c61d0226014a005cb8d0041002639689c2800f00ac0884003849e001c001800d012a47248c980ad2672015400581810002037c00480e900b6038c09f8387005e005ca2081ea8013002c003800323264ce402a8009030259040f480c70046042400b8461003615143b895a91365008e005800101be00340019339232600240c08c8b01c6099c061809f01de1adc549401b801606040018461000e00341a783f52c8201542b2856d049e02548e48075267267f4016861900d200f200bc00300160604006834f23264ce400484590c9a03ec13380c3013e286a006c003049e01d402a800900160604000800d01be005c044803f0a3a1d4200bc00b0002037c003824f2c26000c99c810f232602b4004851d049a121c283884f0d6a11d4037834d2dfa15d4c54400d8006093c03a9339021e464c116804300aa002400581810002001c2ad9467027e038c06e80c700360034023803f0a2e12d437385a9102d00360008007049e584c005851d090e2a5c085848708b22aca001c0030012093c08340098016060407180010016037c00380092362093c490892f03fa0fd449589230b1e128437540098002002c06f82191229000e005800127de000400591bd002e00ec06c812500120864030820f000e15ac2b2856d038600d42ad80470112022c01c939124c201f4006804b010a1ebc3d387ab0f5a169c8e6913f0f821bbc92696a708ea51a492f92a5011e0b0c00180f30b8d005e00b8009000208640308007042e0274053801f0016000406c80070ace1584030818124c2038c06880cd09d6008c28785390dd6189c06140178012000410c8061001601ec0c08007235a48543d3913f042e03649f78121083e030405b854d127a1a5c053946900d65b6c646804f002d029e00498a70191002600580012552002201dc03b1615002690a800a800b0014053800882430014286411f8f02002208ec0050511046e00281bf0011039600280e4822f00142394115800a0b1a00fc01f0fa9044e0028448822300140b5410d800a0c1a084c01f0a81041e0028aa0820b0014bd04103885a0022080d547001103fe00298e080a7001402940fb8c16002207cc005039103de002840a81eb31a400440f3800a0c9a077c005346103ae00f81828147028c00440e9800a282a06bc0052505035600293e881a7001490640d1803e1742067c01f34990336d01800881975e6c00440c9800a5db2063c0052151030e00290b4818364fc00440bfa746002205dd963001102e600f97d8816f251400440b5ae7a0022059d7ad001102c60029470815f5c7c00440ad800a4b5a054c01f26690286a848008813f0014b2c409d800a55e204dc01f243d026600f9514812b02740044093a2fe0022048c01f03c9016602c800880af015c004408f800a3fda045c0051bb9022600290e8810f00143324085803e10d203fc0050cbd01e6002866080ef001413d406f800a3ffa035c0051fb101a613b800880cf02640044065800a0faa02fc00504b90176002825680b7001412c404f800a0982024c0050ffd011e00290e6807f00148754039800a377a019c005045100c60028220804b00141124023800a422a010c01f006100760b48008803305b4004401382de0022008c05b0011002e0058011232608b400e8009000a004c0058d170022))) (q (q (ReplayFast.packedGroup 5 0x3ac201809103b600b45b2401f816a008c017860d00374984042401781420004ccc80030ff1002e001800a801f6664459400b8842028a004c0090006467c000801713e61c941088095002208cc01d806f04c6024a004c005233e000c000801713ae267c1088231013a27b4004808729e21e7c030400980060004002800d00d100160018001000a087402a800f009200d400580e301ba187400481251222006c11a823113da050c00f8011014202c407a401f88424ebc08b87d08013274400480e500de098c0504019b332047a005c0050006021c381853d2de60874000801700aa003c016800b000610849d7827f000600fc0e587d102320374118801a801f000c1db802d001e0044002821d0006021c05080bb01ba002c07180d71229002e0508041026602d4008853d00320204005805130964df40368199004a00a2005c005043a038408d83f70015003e01b8005043a000c4ee804f0f890016001800f0fee00ac0078005009216643f883b7077e036431789d3011624b2002c00506720734242800f0fee00ac007801f2f1600140a4870f07a61b1403980af0f3d007e01880050292003c387802730ca177c8bd801e8063003c0158096804f0014007870f2d7a007ecd287f6801f00ac002870f001e007c61a95711be214f4b2e84bd0f1a016c399401f8b32003c0028049076e00ac04480df01c6007c4968251052e245a00fc049076e022406f80e3018a24b4148891900ea07e4018400f800a0f6c2cc800507b60ce40e683b707921cd401580490e1e16ec26380df01c624c44968667110e224400f9895088e24441bd891705160a54007401f8f061dc449789330b362424007c91501ae2462002c5bb098e0014007818100060edc00f8735004e037c0718931125a00e43c18771125e24cc34586c70dd2221c448859b1212245448c8319006500e60c083b701c603f2013c00f000601244f683b90111007e0078181000601244f683b900ca0222007c00300aa001401c93af01fe15842b393c913da00ac01380430096017429e917b17d6003c33d801e80974ebc012404385de0bfc018946c8073015401c8883008500e6013807713da00ac002856b07ea159c2b093c9007214f4007804b0d62269cc50811e8073009402e400f8056012429e804b00720eec04782d5187a30e46248c4b011a06ac252800e811f00e436892610d6e2674635408d98722364626405d80ba012203bc05513da00ac02486ad2cd6010c2b591b122f614f402ec9d10e8218ac1099536808700142ef80ff00ee4a3a013c46100aa121430189ed00aa00ac0028043167e017401385df01fe01de6af94b8804f) (ReplayFast.packedGroup 4 0x1aa002c0030012000400280e301ba002c03e891680170004005800901ba001407184c7001a003c0e1805f06720e1c1bd836f070224c448f891d12361a3436482d70f2e223c37687350eaa1524493400f800a0052006c00b000a0054004800100160374071822d001a245448884472e420014024804503c2100c93e879d0f464b643f9800f024a275c35f823b0fce0432007c049000200144e193191309003601680008017001403540098006005c005800f001211f403a80b1091e039c0418005008e108403f96ff00e100260078009008a003404d80010006002c00c8017000a0134201856522fa01fc08680230e6a465cb3d917b0152041416280ec801f0024022800d013600040018019261e003c20185650035003e00680010006002c00c80170012011423e800f09ca04f403a80b101ce02accd38098801f000c0058005008e005c007853d09c601e4029967b00ea65343a7400f88fa003400080030016006400b8009008a01d405880e7001e02ac04c80cf002606c2007c01d035d003600180090022013400b806700b2015c005810500ea039c0da84e50359002e001800900020034008800f0015003600480450006000404d800d00170064005400d8012011404d919f0006001c00b930f0002001405a8103001a007c8cb80b90042)) (q (ReplayFast.packedGroup 1 0x14006800b0056001c00788fb002204cc3d8803d000100460028157003a4c74419400f80166324003c07b000d0036001859880170014078400980aa) (ReplayFast.packedGroup 0 0x280010302000c03140018006000400484848003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41580 : (runProg 6 (evenMask 217) (s41580,get4 s41580 0) p41580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h47 h52 h68 h72 h74 h85 h98 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s41580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z7344,(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R (R Z4886 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5478,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2833,Z6594,Z2833,Z2833⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3861,Z7501,(R (R Z271 u8 8) u38 38)⟩,⟨Z1199,Z4987,Z1199,Z1199⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5770 u36 36),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2941 121),(R Z6792 u68 68),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z657,Z4711,Z7773,Z657⟩,⟨(R u91 Z1392 91),Z5104,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2398 47),(R Z5996 u68 68),(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨Z3197,Z6935,Z3197,Z3197⟩⟩,⟨⟨Z777,(R (R Z4797 u8 8) u72 72),Z777,Z777⟩,⟨Z1543,Z5359,Z1543,Z1543⟩,⟨(R Z2642 u116 116),(R (R Z6300 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3308,Z7080,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z7398 u21 21) u85 85),(R u65 Z21 65)⟩,⟨(R Z1036 u68 68),Z4906,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),Z5507,(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨Z2861,Z6706,Z2861,Z2861⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3978 u8 8) u72 72),Z7555,(R Z352 u103 103)⟩,⟨Z1228,(R Z5018 u36 36),Z1228,Z1228⟩,⟨(R u44 Z2235 44),Z5799,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2982 121),(R (R (R Z6816 u21 21) u68 68) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z680,(R (R (R Z4741 u8 8) u36 36) u72 72),Z7841,Z680⟩,⟨(R u91 Z1429 91),(R Z5154 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 Z2444 47),Z6044,(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨(R u47 Z3219 47),(R (R Z6959 u21 21) u85 85),(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z810,(R (R Z4815 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1584 91),Z5383,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 (R Z2671 u36 36) 52),(R (R Z6352 u21 21) u85 85),(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,⟨Z3355,(R (R Z7104 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R (R Z7422 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z1115,(R Z4927 u36 36),Z1115,Z1115⟩,⟨(R u37 Z1970 37),Z5633,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u52 Z2877 52),(R Z6732 u68 68),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u91 Z541 91),Z4078,(R (R Z7587 u21 21) u85 85),(R u91 Z541 91)⟩,⟨Z1254,Z5038,Z1254,Z1254⟩,⟨(R u101 Z2320 101),Z5848,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),(R Z6860 u68 68),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z706,(R (R Z4757 u8 8) u72 72),Z706,Z706⟩,⟨Z1504,Z5191,Z1504,Z1504⟩,⟨(R (R Z2482 u108 108) u111 111),Z6098,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨Z3270,Z6990,Z3270,Z3270⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4843 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1628,Z5405,Z1628,Z1628⟩,⟨(R Z2774 u38 38),(R (R Z6416 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3415,Z7151,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3799,Z7466,(R Z139 u68 68)⟩,⟨Z1147,(R Z4956 u36 36),Z1147,Z1147⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z5734,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2909,(R Z6768 u68 68),Z2909,Z2909⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4526,Z7637,(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1357 u74 74),Z5060,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2365,(R Z5956 u68 68),Z2365,Z2365⟩,⟨Z3172,Z6898,Z3172,Z3172⟩⟩,⟨⟨(R u47 Z733 47),(R (R Z4780 u8 8) u72 72),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1526,Z5321,Z1526,Z1526⟩,⟨(R u98 Z2573 98),Z6158,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3288,Z7054,Z3288,Z3288⟩⟩,⟨⟨Z922,(R (R (R Z4864 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨Z1651,Z5439,Z1651,Z1651⟩,⟨(R Z2802 u102 102),Z6461,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3493,Z7317,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7367,(R u1 Z7 1)⟩,⟨Z985,(R (R Z4891 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1787 u36 36),Z5489,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2839,Z6618,Z2839,Z2839⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3874,Z7509,(R (R Z296 u72 72) u102 102)⟩,⟨Z1203,Z4995,Z1203,Z1203⟩,⟨(R u47 Z2188 47),(R Z5776 u36 36),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u121 Z2945 121),(R Z6797 u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z668,Z4726,Z7785,Z668⟩,⟨(R u27 Z1399 27),Z5123,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2405 47),(R Z6018 u68 68),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3201,Z6943,Z3201,Z3201⟩⟩,⟨⟨Z784,(R (R Z4801 u8 8) u72 72),Z784,Z784⟩,⟨Z1547,Z5370,Z1547,Z1547⟩,⟨(R u52 Z2648 52),Z6314,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3312,Z7084,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7403,(R u65 Z26 65)⟩,⟨(R (R Z1040 u68 68) u116 116),Z4912,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u37 Z1883 37),Z5572,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2865 52),(R Z6715 u68 68),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3994 u8 8) u72 72),(R (R Z7567 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1234,Z5024,Z1234,Z1234⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5820,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6823 u68 68),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4745 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1470,Z5174,Z1470,Z1470⟩,⟨(R u44 Z2448 44),Z6058,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3246,(R (R Z6965 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z819,(R (R Z4823 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1591 91),Z5390,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),Z6366,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3373,Z7109,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,Z7431,(R u1 Z89 1)⟩,⟨Z1135,Z4934,Z1135,Z1135⟩,⟨(R u37 Z1974 37),Z5647,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2888,(R Z6736 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z550 91),Z4130,(R (R Z7603 u21 21) u85 85),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5042,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨(R u57 Z3112 57),(R Z6872 u68 68),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z713,(R (R Z4762 u8 8) u72 72),Z713,Z713⟩,⟨Z1508,Z5215,Z1508,Z1508⟩,⟨(R (R Z2486 u108 108) u111 111),Z6110,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,⟨Z3274,Z7007,Z3274,Z3274⟩⟩,⟨⟨Z904,(R (R (R Z4849 u8 8) u36 36) u72 72),Z904,Z904⟩,⟨Z1636,Z5410,Z1636,Z1636⟩,⟨(R Z2779 u38 38),(R (R Z6420 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3443,Z7170,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3813,Z7478,(R (R Z164 u8 8) u36 36)⟩,⟨Z1158,Z4960,Z1158,Z1158⟩,⟨(R u121 Z2096 121),Z5744,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),(R Z6776 u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4550,Z7657,(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1379 91),Z5077,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,(R Z5968 u68 68),Z2374,Z2374⟩,⟨Z3179,(R (R Z6919 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z752,(R (R Z4785 u8 8) u72 72),Z752,Z752⟩,⟨Z1530,Z5325,Z1530,Z1530⟩,⟨Z2585,Z6168,Z2585,Z2585⟩,⟨Z3293,Z7059,Z3293,Z3293⟩⟩,⟨⟨Z927,(R (R Z4868 u8 8) u72 72),Z927,Z927⟩,⟨Z1655,Z5450,Z1655,Z1655⟩,⟨Z2806,Z6481,Z2806,Z2806⟩,⟨Z3540,(R (R Z7323 u21 21) u85 85),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,Z7374,(R u1 Z11 1)⟩,⟨Z1001,(R (R Z4898 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1801,Z5493,Z1801,Z1801⟩,⟨Z2850,Z6626,Z2850,Z2850⟩⟩,⟨⟨(R Z322 u8 8),Z3880,Z7519,(R Z322 u8 8)⟩,⟨Z1210,Z5008,Z1210,Z1210⟩,⟨(R Z2220 u108 108),(R Z5786 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2974 121),(R Z6804 u68 68),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4733 u8 8) u72 72),Z7796,(R u10 Z672 10)⟩,⟨(R u91 Z1421 91),Z5136,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 (R u44 Z2436 44) 47),(R Z6024 u68 68),(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,⟨Z3205,Z6947,Z3205,Z3205⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4806 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1551,(R Z5375 u36 36),Z1551,Z1551⟩,⟨(R u52 Z2654 52),Z6328,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3316,Z7092,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3690,Z7410,(R (R u65 Z34 65) u97 97)⟩,⟨Z1107,Z4916,Z1107,Z1107⟩,⟨(R u101 Z1902 101),Z5594,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2869,(R Z6719 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4022 u8 8) u72 72),(R (R Z7575 u21 21) u85 85),(R u10 Z480 10)⟩,⟨Z1242,Z5028,Z1242,Z1242⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5829,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6833 u68 68),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4749 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1495 u85 85),Z5179,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2452 44),Z6070,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3262 u111 111),Z6973,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z826,(R (R Z4827 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1598 91),Z5397,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2732 101),Z6390,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3380,Z7119,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3753,Z7441,(R u1 Z99 1)⟩,⟨Z1139,Z4943,Z1139,Z1139⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5656,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2895,(R Z6742 u68 68),Z2895,Z2895⟩⟩,⟨⟨(R u91 Z558 91),Z4178,(R (R Z7610 u21 21) u85 85),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5047,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),Z5858,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3138 121),(R Z6883 u68 68),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4767 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1512,Z5291,Z1512,Z1512⟩,⟨(R u121 Z2523 121),(R (R Z6118 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3278,Z7014,Z3278,Z3278⟩⟩,⟨⟨Z909,(R (R Z4853 u8 8) u72 72),Z909,Z909⟩,⟨Z1643,Z5414,Z1643,Z1643⟩,⟨Z2784,(R (R Z6441 u21 21) u85 85),Z2784,Z2784⟩,⟨Z3449,Z7296,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3818,(R (R Z7489 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1183,Z4965,Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z5750,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2933 121),(R (R (R Z6780 u21 21) u68 68) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z640,Z4622,Z7665,Z640⟩,⟨(R u91 Z1383 91),Z5084,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2380 u102 102),(R (R (R Z5977 u21 21) u68 68) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3184,Z6924,Z3184,Z3184⟩⟩,⟨⟨Z761,(R (R (R Z4789 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨Z1535,Z5334,Z1535,Z1535⟩,⟨Z2594,Z6250,Z2594,Z2594⟩,⟨Z3300,Z7068,Z3300,Z3300⟩⟩,⟨⟨Z933,(R (R Z4876 u8 8) u72 72),Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5462,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2815,Z6498,Z2815,Z2815⟩,⟨Z3548,(R (R Z7330 u21 21) u85 85),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z7386,(R u1 Z17 1)⟩,⟨(R u52 Z1008 52),(R (R Z4902 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5500,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2857 u103 103),Z6667,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z343,Z3888,Z7538,Z343⟩,⟨Z1219,(R Z5014 u36 36),Z1219,Z1219⟩,⟨(R u44 Z2227 44),Z5791,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2978 121),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4737 u8 8) u72 72),Z7815,(R u10 Z676 10)⟩,⟨(R u91 Z1425 91),Z5146,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 (R u44 Z2440 44) 47),Z6032,(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,⟨Z3209,Z6953,Z3209,Z3209⟩⟩,⟨⟨Z804,(R (R Z4810 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1559 27),(R Z5379 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2662 52),Z6344,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3341,(R (R Z7096 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R (R Z7415 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z1111,Z4920,Z1111,Z1111⟩,⟨(R u47 (R u37 Z1960 37) 47),Z5604,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2873,(R Z6725 u68 68),Z2873,Z2873⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4038 u8 8) u72 72),(R (R Z7580 u21 21) u85 85),(R u10 Z484 10)⟩,⟨(R Z1250 u72 72),Z5033,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z5836,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨(R u52 (R u44 Z3072 44) 52),(R Z6853 u68 68),(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z699,(R (R Z4753 u8 8) u72 72),Z699,Z699⟩,⟨Z1500,Z5187,Z1500,Z1500⟩,⟨Z2475,Z6090,Z2475,Z2475⟩,⟨Z3266,Z6980,Z3266,Z3266⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4835 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1620,Z5401,Z1620,Z1620⟩,⟨(R Z2748 u85 85),(R (R Z6402 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3386,Z7142,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,Z7459,(R u65 Z126 65)⟩,⟨(R Z1143 u85 85),Z4947,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2054,Z5703,Z2054,Z2054⟩,⟨Z2905,(R Z6764 u68 68),Z2905,Z2905⟩⟩,⟨⟨(R u10 Z576 10),Z4226,(R (R Z7622 u21 21) u85 85),(R u10 Z576 10)⟩,⟨Z1344,Z5053,Z1344,Z1344⟩,⟨Z2358,Z5869,Z2358,Z2358⟩,⟨(R u121 Z3149 121),(R (R Z6888 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z726,(R (R Z4771 u8 8) u72 72),Z726,Z726⟩,⟨Z1517,Z5316,Z1517,Z1517⟩,⟨(R Z2537 u97 97),Z6134,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3282,Z7026,Z3282,Z3282⟩⟩,⟨⟨Z914,(R (R Z4858 u8 8) u72 72),Z914,Z914⟩,⟨Z1647,(R Z5421 u36 36),Z1647,Z1647⟩,⟨Z2792,Z6450,Z2792,Z2792⟩,⟨Z3472,Z7308,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3830,(R (R Z7495 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),(R Z4981 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2129 44),(R Z5763 u36 36),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2937 121),(R Z6785 u68 68),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z648,Z4669,Z7699,Z648⟩,⟨(R u91 Z1388 91),Z5091,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2389 47),(R Z5982 u68 68),(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3193,Z6931,Z3193,Z3193⟩⟩,⟨⟨(R Z773 u111 111),(R (R Z4793 u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1539,Z5341,Z1539,Z1539⟩,⟨Z2620,Z6270,Z2620,Z2620⟩,⟨Z3304,Z7073,Z3304,Z3304⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4882 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1754 98),(R Z5469 u36 36),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2829,Z6572,Z2829,Z2829⟩,⟨Z3566,Z7335,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z7347,(R u1 Z4 1)⟩,⟨(R u91 Z979 91),(R (R Z4887 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5481,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2834,Z6598,Z2834,Z2834⟩⟩,⟨⟨(R Z272 u38 38),Z3866,Z7503,(R Z272 u38 38)⟩,⟨(R Z1200 u85 85),Z4989,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2170,(R Z5771 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2942 121),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,Z4714,Z7774,Z660⟩,⟨(R u91 Z1393 91),Z5111,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2401 47),(R Z5998 u68 68),(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3198,Z6937,Z3198,Z3198⟩⟩,⟨⟨Z778,(R (R Z4798 u8 8) u72 72),Z778,Z778⟩,⟨Z1544,Z5361,Z1544,Z1544⟩,⟨(R Z2644 u116 116),Z6304,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3309,Z7081,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3651,Z7399,(R u65 Z22 65)⟩,⟨(R Z1037 u116 116),Z4908,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1879 37),(R Z5545 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2862,Z6708,Z2862,Z2862⟩⟩,⟨⟨Z406,(R (R Z3982 u8 8) u72 72),Z7556,Z406⟩,⟨Z1229,(R Z5020 u36 36),Z1229,Z1229⟩,⟨(R u44 Z2236 44),Z5804,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2998,(R (R (R Z6817 u21 21) u68 68) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z681,(R (R Z4742 u8 8) u72 72),Z7842,Z681⟩,⟨(R u91 Z1430 91),Z5165,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2445 47),Z6046,(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨(R u47 Z3221 47),(R (R Z6960 u21 21) u85 85),(R u47 Z3221 47),(R u47 Z3221 47)⟩⟩,⟨⟨Z813,(R (R Z4819 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1585 91),Z5385,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6354,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3357,(R (R Z7105 u21 21) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3743,Z7425,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1132,Z4928,Z1132,Z1132⟩,⟨(R u37 Z1971 37),Z5636,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u52 Z2878 52),(R Z6733 u68 68),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u91 Z544 91),Z4094,(R (R Z7597 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5039,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),Z5849,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z6861 u68 68),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z707,(R (R Z4759 u8 8) u72 72),Z707,Z707⟩,⟨Z1505,Z5192,Z1505,Z1505⟩,⟨(R (R Z2483 u108 108) u111 111),Z6100,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,⟨Z3271,Z7001,Z3271,Z3271⟩⟩,⟨⟨Z883,(R (R Z4845 u8 8) u72 72),Z883,Z883⟩,⟨Z1629,Z5407,Z1629,Z1629⟩,⟨(R Z2776 u38 38),(R (R Z6417 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3417,Z7160,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z149,Z3800,Z7467,Z149⟩,⟨Z1148,Z4957,Z1148,Z1148⟩,⟨(R (R Z2063 u72 72) u102 102),Z5735,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R Z2910 u116 116),(R Z6770 u68 68),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z4538,Z7640,(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R Z1358 u74 74),Z5069,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2367,(R Z5958 u68 68),Z2367,Z2367⟩,⟨Z3173,Z6899,Z3173,Z3173⟩⟩,⟨⟨(R u47 Z739 47),(R (R Z4782 u8 8) u72 72),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1527,Z5322,Z1527,Z1527⟩,⟨Z2574,Z6160,Z2574,Z2574⟩,⟨Z3289,(R (R Z7055 u21 21) u85 85),Z3289,Z3289⟩⟩,⟨⟨Z924,(R (R (R Z4865 u8 8) u36 36) u72 72),Z924,Z924⟩,⟨Z1652,Z5441,Z1652,Z1652⟩,⟨(R Z2803 u102 102),Z6462,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3495,Z7319,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3604,Z7368,(R u1 Z8 1)⟩,⟨Z989,(R (R Z4892 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1788 u36 36),Z5490,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2841,Z6620,Z2841,Z2841⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3875,Z7510,(R (R Z297 u72 72) u102 102)⟩,⟨Z1205,Z4998,Z1205,Z1205⟩,⟨Z2211,(R Z5779 u36 36),Z2211,Z2211⟩,⟨(R u57 Z2947 57),(R Z6798 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,Z4727,Z7786,Z669⟩,⟨(R u27 Z1401 27),Z5125,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2406 47),(R Z6021 u68 68),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3202,Z6944,Z3202,Z3202⟩⟩,⟨⟨Z787,(R (R Z4802 u8 8) u72 72),Z787,Z787⟩,⟨Z1548,Z5371,Z1548,Z1548⟩,⟨(R u52 Z2649 52),Z6316,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3313,Z7086,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,Z7405,(R u65 Z28 65)⟩,⟨(R (R Z1041 u68 68) u116 116),Z4913,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u37 Z1885 37),Z5574,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2866 52),(R Z6716 u68 68),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z3998 u8 8) u72 72),(R (R Z7569 u21 21) u85 85),(R Z455 u74 74)⟩,⟨Z1236,Z5025,Z1236,Z1236⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5822,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6826 u68 68),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z685,(R (R Z4746 u8 8) u72 72),Z685,Z685⟩,⟨Z1476,Z5175,Z1476,Z1476⟩,⟨Z2449,Z6060,Z2449,Z2449⟩,⟨(R Z3258 u111 111),(R (R Z6968 u21 21) u85 85),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z822,(R (R Z4824 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1592 91),Z5392,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2706 37),Z6368,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3749,Z7432,(R u1 Z90 1)⟩,⟨Z1136,Z4937,Z1136,Z1136⟩,⟨Z2011,Z5648,Z2011,Z2011⟩,⟨Z2889,(R Z6737 u68 68),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z554 91),(R Z4150 u36 36),(R (R Z7604 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5043,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2350 u38 38),Z5853,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3132 121),(R Z6873 u68 68),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z717,(R (R Z4764 u8 8) u72 72),Z717,Z717⟩,⟨Z1509,Z5221,Z1509,Z1509⟩,⟨(R Z2487 u108 108),Z6112,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3275,Z7008,Z3275,Z3275⟩⟩,⟨⟨Z905,(R (R Z4850 u8 8) u72 72),Z905,Z905⟩,⟨Z1640,Z5411,Z1640,Z1640⟩,⟨Z2780,(R (R Z6426 u21 21) u85 85),Z2780,Z2780⟩,⟨Z3445,Z7171,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3814,Z7486,(R Z165 u36 36)⟩,⟨(R Z1170 u21 21),Z4962,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2100 121),Z5747,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),(R Z6777 u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R Z4562 u36 36),Z7658,(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1380 91),(R Z5078 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u102 102),(R Z5970 u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3180,Z6920,Z3180,Z3180⟩⟩,⟨⟨Z753,(R (R Z4786 u8 8) u72 72),Z753,Z753⟩,⟨Z1531,Z5326,Z1531,Z1531⟩,⟨(R u98 Z2586 98),Z6238,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3294,Z7060,Z3294,Z3294⟩⟩,⟨⟨Z930,(R (R Z4869 u8 8) u72 72),Z930,Z930⟩,⟨Z1656,Z5452,Z1656,Z1656⟩,⟨Z2808,Z6482,Z2808,Z2808⟩,⟨Z3545,(R (R Z7324 u21 21) u85 85),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,Z7375,(R u1 Z12 1)⟩,⟨(R u52 Z1002 52),(R (R Z4899 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1811,Z5494,Z1811,Z1811⟩,⟨(R Z2853 u103 103),Z6662,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z323 u8 8),Z3881,Z7531,(R Z323 u8 8)⟩,⟨Z1212,Z5009,Z1212,Z1212⟩,⟨(R (R Z2221 u108 108) u111 111),(R Z5787 u36 36),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R u121 Z2975 121),(R Z6805 u68 68),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z673,(R (R Z4734 u8 8) u72 72),Z7805,Z673⟩,⟨(R u91 Z1422 91),Z5141,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2437 47),(R Z6026 u68 68),(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3206,Z6948,Z3206,Z3206⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4807 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1552,(R Z5376 u36 36),Z1552,Z1552⟩,⟨(R u52 Z2656 52),Z6338,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3317,Z7093,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R (R Z7411 u21 21) u85 85),Z35⟩,⟨Z1108,Z4917,Z1108,Z1108⟩,⟨(R u101 Z1903 101),Z5596,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u52 Z2870 52),(R Z6720 u68 68),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4026 u8 8) u72 72),(R (R Z7576 u21 21) u85 85),(R u10 Z481 10)⟩,⟨Z1245,Z5029,Z1245,Z1245⟩,⟨Z2276,Z5831,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6837 u68 68),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4750 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1496,Z5180,Z1496,Z1496⟩,⟨(R u44 Z2453 44),Z6072,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3263 u111 111),Z6974,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4831 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1606,Z5398,Z1606,Z1606⟩,⟨(R u101 Z2734 101),Z6394,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3382,Z7122,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3754,Z7453,(R u1 Z100 1)⟩,⟨Z1140,Z4944,Z1140,Z1140⟩,⟨(R (R Z2035 u8 8) u38 38),Z5659,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2899,(R Z6745 u68 68),Z2899,Z2899⟩⟩,⟨⟨Z560,Z4210,(R (R Z7611 u21 21) u85 85),Z560⟩,⟨Z1307,Z5048,Z1307,Z1307⟩,⟨(R Z2354 u38 38),Z5859,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3142 121),Z6885,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4768 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1513,Z5294,Z1513,Z1513⟩,⟨(R u121 Z2525 121),(R (R Z6120 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3279,Z7015,Z3279,Z3279⟩⟩,⟨⟨Z910,(R (R Z4855 u8 8) u72 72),Z910,Z910⟩,⟨Z1644,Z5415,Z1644,Z1644⟩,⟨Z2786,(R (R Z6442 u21 21) u85 85),Z2786,Z2786⟩,⟨Z3469,Z7301,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3822,(R (R Z7490 u21 21) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1184,(R Z4969 u36 36),Z1184,Z1184⟩,⟨(R Z2112 u97 97),Z5751,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2934 121),(R Z6781 u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z643,Z4634,Z7675,Z643⟩,⟨(R u91 Z1384 91),Z5085,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2381 u102 102),(R (R (R Z5978 u21 21) u68 68) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3186,Z6926,Z3186,Z3186⟩⟩,⟨⟨Z764,(R (R Z4790 u8 8) u72 72),Z764,Z764⟩,⟨Z1536,Z5337,Z1536,Z1536⟩,⟨(R u52 Z2597 52),Z6258,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3301,(R (R Z7069 u21 21) u85 85),Z3301,Z3301⟩⟩,⟨⟨Z934,(R (R Z4878 u8 8) u72 72),Z934,Z934⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5464 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2821,Z6500,Z2821,Z2821⟩,⟨Z3550,(R (R Z7331 u21 21) u85 85),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7387,(R u1 Z18 1)⟩,⟨(R u52 Z1009 52),(R (R Z4903 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1815 u97 97),Z5502,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2858 u103 103),Z6670,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3890,Z7540,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1224 u8 8),(R Z5015 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2229 44),Z5792,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2979 121),(R (R (R Z6810 u21 21) u68 68) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4738 u8 8) u72 72),Z7816,(R u10 Z677 10)⟩,⟨(R u91 Z1426 91),Z5147,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 (R u44 Z2441 44) 47),Z6038,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,⟨Z3210,Z6956,Z3210,Z3210⟩⟩,⟨⟨Z806,(R (R Z4811 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1570 27),(R Z5380 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2665 52),Z6346,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3351,(R (R Z7098 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3703,(R (R Z7417 u21 21) u85 85),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1112,Z4922,Z1112,Z1112⟩,⟨(R u37 Z1961 37),Z5606,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2874,(R Z6728 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4042 u8 8) u72 72),(R (R Z7582 u21 21) u85 85),(R u10 Z485 10)⟩,⟨(R Z1251 u72 72),Z5034,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2307 101),Z5840,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3091,(R Z6854 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z700,(R (R Z4754 u8 8) u72 72),Z700,Z700⟩,⟨Z1501,Z5188,Z1501,Z1501⟩,⟨Z2476,Z6092,Z2476,Z2476⟩,⟨Z3267,Z6981,Z3267,Z3267⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4836 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1621,Z5402,Z1621,Z1621⟩,⟨Z2753,(R (R Z6404 u21 21) u85 85),Z2753,Z2753⟩,⟨Z3390,Z7144,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3792,Z7460,(R u65 Z127 65)⟩,⟨(R Z1144 u85 85),Z4948,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z5712 u36 36),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R Z2906 u116 116),(R Z6765 u68 68),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4250,(R (R Z7630 u21 21) u85 85),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1354 u74 74),Z5054,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2359,Z5870,Z2359,Z2359⟩,⟨(R u121 Z3150 121),Z6890,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u47 Z728 47),(R (R Z4772 u8 8) u72 72),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1518,(R Z5317 u36 36),Z1518,Z1518⟩,⟨Z2541,Z6136,Z2541,Z2541⟩,⟨Z3283,Z7034,Z3283,Z3283⟩⟩,⟨⟨Z916,(R (R (R Z4860 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨Z1648,Z5431,Z1648,Z1648⟩,⟨Z2794,Z6458,Z2794,Z2794⟩,⟨Z3475,Z7311,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z247,Z3833,(R (R Z7498 u21 21) u85 85),Z247⟩,⟨(R Z1196 u85 85),Z4983,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5764 u36 36),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2938 121),(R Z6787 u68 68),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z651,Z4670,Z7703,Z651⟩,⟨(R u91 Z1389 91),(R Z5092 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2392 47),(R Z5984 u68 68),(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3194,Z6932,Z3194,Z3194⟩⟩,⟨⟨(R Z774 u111 111),(R (R Z4794 u8 8) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1540,Z5348,Z1540,Z1540⟩,⟨Z2632,Z6286,Z2632,Z2632⟩,⟨Z3305,Z7074,Z3305,Z3305⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4883 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1758 98),(R Z5470 u36 36),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2830,Z6578,Z2830,Z2830⟩,⟨Z3570,Z7337,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7362,(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R (R Z4888 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z5485,Z1765,Z1765⟩,⟨Z2836,Z6600,Z2836,Z2836⟩⟩,⟨⟨(R Z294 u72 72),Z3868,Z7504,(R Z294 u72 72)⟩,⟨Z1201,Z4990,Z1201,Z1201⟩,⟨(R u47 (R u44 Z2171 44) 47),(R Z5774 u36 36),(R u47 (R u44 Z2171 44) 47),(R u47 (R u44 Z2171 44) 47)⟩,⟨(R u121 Z2943 121),(R Z6794 u68 68),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z665,Z4719,Z7775,Z665⟩,⟨Z1394,Z5115,Z1394,Z1394⟩,⟨(R u47 Z2403 47),(R Z6000 u68 68),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3199,Z6938,Z3199,Z3199⟩⟩,⟨⟨Z780,(R (R Z4799 u8 8) u72 72),Z780,Z780⟩,⟨Z1545,Z5366,Z1545,Z1545⟩,⟨(R Z2645 u116 116),Z6306,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3310,(R (R Z7082 u21 21) u85 85),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,Z7400,(R u65 Z24 65)⟩,⟨(R (R Z1038 u68 68) u116 116),Z4909,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u37 Z1880 37),(R Z5546 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2863,Z6710,Z2863,Z2863⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z3986 u8 8) u72 72),Z7565,(R u10 (R u1 Z411 1) 10)⟩,⟨Z1231,Z5021,Z1231,Z1231⟩,⟨(R u44 Z2239 44),Z5818,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6820 u68 68),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4743 u8 8) u72 72),Z7852,(R u10 Z682 10)⟩,⟨Z1446,Z5167,Z1446,Z1446⟩,⟨(R u44 Z2446 44),(R (R Z6050 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3233,(R (R Z6962 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z815,(R (R Z4820 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1586 91),Z5386,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6356,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3359,(R (R Z7106 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3745,Z7426,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1133,Z4929,Z1133,Z1133⟩,⟨(R u47 (R u37 Z1972 37) 47),Z5643,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z2879,(R Z6734 u68 68),Z2879,Z2879⟩⟩,⟨⟨(R u91 Z546 91),Z4095,(R (R Z7599 u21 21) u85 85),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5040,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2325 u111 111),Z5850,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z6862 u68 68),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z711,(R (R Z4760 u8 8) u72 72),Z711,Z711⟩,⟨Z1506,(R Z5198 u36 36),Z1506,Z1506⟩,⟨(R (R Z2484 u108 108) u111 111),Z6106,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨Z3272,Z7003,Z3272,Z3272⟩⟩,⟨⟨Z896,(R (R Z4846 u8 8) u72 72),Z896,Z896⟩,⟨Z1631,Z5408,Z1631,Z1631⟩,⟨(R Z2777 u38 38),(R (R Z6418 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3420,Z7161,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3810,Z7476,(R Z162 u8 8)⟩,⟨Z1154,Z4958,Z1154,Z1154⟩,⟨Z2086,Z5736,Z2086,Z2086⟩,⟨(R Z2911 u116 116),(R Z6771 u68 68),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4542,Z7652,(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1377 27),Z5073,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,(R Z5960 u68 68),Z2368,Z2368⟩,⟨Z3174,Z6900,Z3174,Z3174⟩⟩,⟨⟨(R u47 Z742 47),(R (R Z4783 u8 8) u72 72),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1528,Z5323,Z1528,Z1528⟩,⟨(R u98 Z2577 98),Z6162,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3290,Z7056,Z3290,Z3290⟩⟩,⟨⟨Z925,(R (R (R Z4866 u8 8) u36 36) u72 72),Z925,Z925⟩,⟨Z1653,Z5443,Z1653,Z1653⟩,⟨(R Z2804 u102 102),Z6463,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3496,(R (R Z7320 u21 21) u85 85),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7369,(R u1 Z9 1)⟩,⟨Z992,(R (R Z4894 u8 8) u72 72),Z992,Z992⟩,⟨Z1799,Z5491,Z1799,Z1799⟩,⟨Z2845,Z6622,Z2845,Z2845⟩⟩,⟨⟨(R Z298 u102 102),Z3876,Z7513,(R Z298 u102 102)⟩,⟨Z1206,Z5001,Z1206,Z1206⟩,⟨(R (R Z2217 u108 108) u111 111),(R Z5780 u36 36),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨(R u57 Z2953 57),(R Z6800 u68 68),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,Z4730,Z7794,Z670⟩,⟨(R u27 Z1402 27),Z5127,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2407 47),(R Z6022 u68 68),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3203,Z6945,Z3203,Z3203⟩⟩,⟨⟨Z796,(R (R (R Z4803 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨Z1549,Z5372,Z1549,Z1549⟩,⟨(R u52 Z2651 52),Z6318,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3314,Z7087,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,Z7408,(R u65 Z29 65)⟩,⟨Z1095,Z4914,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),Z5587,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2867,(R Z6717 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4002 u8 8) u72 72),(R (R Z7570 u21 21) u85 85),(R u10 Z475 10)⟩,⟨Z1238,Z5026,Z1238,Z1238⟩,⟨(R u44 (R Z2247 u36 36) 44),Z5825,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6827 u68 68),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z686,(R (R Z4747 u8 8) u72 72),Z686,Z686⟩,⟨Z1483,Z5177,Z1483,Z1483⟩,⟨Z2450,Z6066,Z2450,Z2450⟩,⟨Z3259,(R (R Z6969 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4825 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),Z5393,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2708 37),Z6370,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3750,Z7435,(R u1 Z91 1)⟩,⟨Z1137,Z4939,Z1137,Z1137⟩,⟨(R (R Z2032 u36 36) u38 38),Z5649,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2893,(R Z6739 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u91 Z555 91),Z4154,(R (R Z7606 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5044,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2351 u38 38),Z5854,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3136 121),(R Z6881 u68 68),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4765 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1510,Z5287,Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z6114,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,Z7010,Z3276,Z3276⟩⟩,⟨⟨Z906,(R (R Z4851 u8 8) u72 72),Z906,Z906⟩,⟨Z1641,Z5412,Z1641,Z1641⟩,⟨Z2781,(R (R Z6428 u21 21) u85 85),Z2781,Z2781⟩,⟨Z3446,Z7172,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3816,Z7487,(R (R Z167 u8 8) u36 36)⟩,⟨Z1180,Z4963,Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z5748,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),(R Z6778 u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,(R Z4578 u36 36),Z7661,Z618⟩,⟨(R u91 Z1381 91),Z5082,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u102 102),(R Z5972 u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3181,Z6921,Z3181,Z3181⟩⟩,⟨⟨Z755,(R (R Z4787 u8 8) u72 72),Z755,Z755⟩,⟨Z1533,(R Z5330 u36 36),Z1533,Z1533⟩,⟨(R u98 Z2587 98),(R (R Z6242 u21 21) u85 85),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3296,Z7065,Z3296,Z3296⟩⟩,⟨⟨Z931,(R (R Z4872 u8 8) u72 72),Z931,Z931⟩,⟨Z1657,Z5457,Z1657,Z1657⟩,⟨Z2811,Z6484,Z2811,Z2811⟩,⟨Z3546,(R (R Z7326 u21 21) u85 85),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7376,(R u1 Z15 1)⟩,⟨Z1003,(R (R Z4900 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R Z1812 u97 97) u103 103),Z5496,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2855 u103 103),Z6664,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z324 u8 8),Z3882,Z7533,(R Z324 u8 8)⟩,⟨Z1214,Z5011,Z1214,Z1214⟩,⟨(R u44 Z2224 44),Z5789,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2976 121),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z674,(R (R Z4735 u8 8) u72 72),Z7806,Z674⟩,⟨(R u91 Z1423 91),Z5144,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2438 47),(R Z6028 u68 68),(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3207,Z6950,Z3207,Z3207⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4808 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1554 27),(R Z5377 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2658 52),Z6340,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3326,Z7094,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R (R Z7412 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z1109,Z4918,Z1109,Z1109⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z5601,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨(R u52 Z2871 52),(R Z6722 u68 68),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4030 u8 8) u72 72),(R (R Z7577 u21 21) u85 85),(R u10 Z482 10)⟩,⟨(R Z1248 u72 72),Z5031,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z5832,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3052,(R Z6848 u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4751 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1498 u85 85),Z5183,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2454 44),Z6078,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3264,Z6976,Z3264,Z3264⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4832 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1614,Z5399,Z1614,Z1614⟩,⟨(R u101 Z2738 101),Z6398,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3384,Z7126,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7455,(R u1 Z101 1)⟩,⟨Z1141,Z4945,Z1141,Z1141⟩,⟨(R (R Z2036 u8 8) u36 36),Z5661,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2900,(R Z6746 u68 68),Z2900,Z2900⟩⟩,⟨⟨Z565,(R Z4214 u36 36),(R (R Z7620 u21 21) u85 85),Z565⟩,⟨(R u10 Z1324 10),Z5051,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2355 u38 38),Z5863,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3143 121),Z6886,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4769 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1514,Z5307,Z1514,Z1514⟩,⟨(R u121 Z2529 121),Z6124,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,Z7024,Z3280,Z3280⟩⟩,⟨⟨Z911,(R (R Z4856 u8 8) u72 72),Z911,Z911⟩,⟨Z1645,Z5416,Z1645,Z1645⟩,⟨Z2788,(R (R Z6446 u21 21) u85 85),Z2788,Z2788⟩,⟨Z3470,Z7304,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3823,(R (R Z7492 u21 21) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,Z4979,Z1193,Z1193⟩,⟨Z2117,(R Z5757 u36 36),Z2117,Z2117⟩,⟨(R u121 Z2935 121),(R Z6782 u68 68),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,Z4646,Z7676,Z645⟩,⟨(R u91 Z1385 91),Z5089,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2385 47),(R (R (R Z5979 u21 21) u68 68) u85 85),(R u47 Z2385 47),(R u47 Z2385 47)⟩,⟨Z3188,Z6929,Z3188,Z3188⟩⟩,⟨⟨Z771,(R (R Z4791 u8 8) u72 72),Z771,Z771⟩,⟨Z1537,Z5339,Z1537,Z1537⟩,⟨(R u52 Z2600 52),Z6262,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3302,Z7070,Z3302,Z3302⟩⟩,⟨⟨Z935,(R (R Z4879 u8 8) u72 72),Z935,Z935⟩,⟨(R u98 Z1752 98),(R Z5465 u36 36),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2824,Z6512,Z2824,Z2824⟩,⟨Z3563,Z7332,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7395,(R u65 Z19 65)⟩,⟨Z1016,Z4904,Z1016,Z1016⟩,⟨(R (R Z1817 u97 97) u103 103),Z5504,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2859,Z6702,Z2859,Z2859⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3891,Z7543,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1225 u8 8),(R Z5016 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2230 44),Z5793,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4739 u8 8) u72 72),Z7817,(R u10 Z678 10)⟩,⟨(R u91 Z1427 91),(R Z5152 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u47 (R u44 Z2442 44) 47),Z6040,(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,⟨Z3211,Z6957,Z3211,Z3211⟩⟩,⟨⟨Z807,(R (R Z4812 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1571 27),(R Z5381 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6348,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3352,(R (R Z7099 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3727,(R (R Z7420 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z1113,Z4924,Z1113,Z1113⟩,⟨(R u37 Z1962 37),Z5621,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2875,(R Z6729 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4046 u8 8) u72 72),(R (R Z7585 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R Z1252 u72 72),Z5035,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2310 101),Z5844,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z6855 u68 68),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z701,(R (R Z4755 u8 8) u72 72),Z701,Z701⟩,⟨Z1502,Z5189,Z1502,Z1502⟩,⟨Z2477,Z6094,Z2477,Z2477⟩,⟨Z3268,Z6983,Z3268,Z3268⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4838 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1622,Z5403,Z1622,Z1622⟩,⟨Z2764,(R (R Z6406 u21 21) u85 85),Z2764,Z2764⟩,⟨Z3412,Z7149,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,Z7462,(R u65 Z129 65)⟩,⟨(R Z1145 u85 85),Z4949,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5725,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2907 u116 116),(R (R (R Z6766 u21 21) u68 68) u85 85),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4286,(R (R Z7631 u21 21) u85 85),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1355,Z5055,Z1355,Z1355⟩,⟨Z2361,Z5871,Z2361,Z2361⟩,⟨Z3155,Z6892,Z3155,Z3155⟩⟩,⟨⟨Z729,(R (R Z4776 u8 8) u72 72),Z729,Z729⟩,⟨Z1519,Z5318,Z1519,Z1519⟩,⟨(R u52 Z2552 52),Z6138,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3284,Z7035,Z3284,Z3284⟩⟩,⟨⟨Z920,(R (R (R Z4862 u8 8) u36 36) u72 72),Z920,Z920⟩,⟨Z1649,Z5432,Z1649,Z1649⟩,⟨Z2797,Z6459,Z2797,Z2797⟩,⟨Z3489,Z7312,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3835,(R (R Z7499 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z4985,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u98 Z2148 98),(R Z5765 u36 36),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2939 121),(R Z6790 u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z654,Z4671,Z7721,Z654⟩,⟨(R u91 Z1390 91),Z5098,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2394 47),(R Z5986 u68 68),(R u47 Z2394 47),(R u47 Z2394 47)⟩,⟨Z3195,(R (R Z6933 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R Z775 u111 111),(R (R Z4795 u8 8) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1541,Z5350,Z1541,Z1541⟩,⟨Z2639,Z6294,Z2639,Z2639⟩,⟨Z3306,Z7076,Z3306,Z3306⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4884 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5473,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2831,Z6590,Z2831,Z2831⟩,⟨Z3572,Z7340,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7364,(R u1 Z6 1)⟩,⟨(R u91 Z982 91),(R (R Z4890 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1786 u36 36),Z5487,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2837,Z6606,Z2837,Z2837⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3873,Z7506,(R (R Z295 u72 72) u102 102)⟩,⟨Z1202,Z4994,Z1202,Z1202⟩,⟨(R u47 (R u44 Z2175 44) 47),(R Z5775 u36 36),(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,⟨(R u121 Z2944 121),(R Z6795 u68 68),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z666,Z4722,Z7784,Z666⟩,⟨(R u27 Z1395 27),Z5116,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2404 47),(R Z6006 u68 68),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3200,Z6940,Z3200,Z3200⟩⟩,⟨⟨Z783,(R (R Z4800 u8 8) u72 72),Z783,Z783⟩,⟨Z1546,Z5369,Z1546,Z1546⟩,⟨Z2646,Z6308,Z2646,Z2646⟩,⟨Z3311,Z7083,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z7402,(R u65 Z25 65)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4910,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u37 Z1881 37),(R Z5548 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u52 Z2864 52),(R Z6713 u68 68),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3990 u8 8) u72 72),Z7566,(R u65 Z443 65)⟩,⟨Z1232,Z5022,Z1232,Z1232⟩,⟨(R u44 Z2242 44),Z5819,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6821 u68 68),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4744 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1469 u21 21),Z5170,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2447 44),(R (R Z6052 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3239,(R (R Z6963 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z816,(R (R Z4822 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1590 91),Z5387,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,Z6358,Z2700,Z2700⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z7428,Z88⟩,⟨Z1134,Z4930,Z1134,Z1134⟩,⟨(R u47 (R u37 Z1973 37) 47),Z5645,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨Z2887,(R (R (R Z6735 u21 21) u68 68) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z548 91),Z4106,(R (R Z7602 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5041,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,Z5851,Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R Z6871 u68 68),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z712,(R (R Z4761 u8 8) u72 72),Z712,Z712⟩,⟨Z1507,Z5214,Z1507,Z1507⟩,⟨(R Z2485 u111 111),Z6108,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3273,Z7006,Z3273,Z3273⟩⟩,⟨⟨Z898,(R (R Z4847 u8 8) u72 72),Z898,Z898⟩,⟨Z1635,Z5409,Z1635,Z1635⟩,⟨(R Z2778 u38 38),(R (R Z6419 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3441,Z7162,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3811,Z7477,(R (R Z163 u8 8) u36 36)⟩,⟨Z1156,Z4959,Z1156,Z1156⟩,⟨(R u121 Z2093 121),Z5737,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R Z6773 u68 68),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4546,Z7654,(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1378 91),Z5074,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2371,(R Z5966 u68 68),Z2371,Z2371⟩,⟨Z3178,Z6917,Z3178,Z3178⟩⟩,⟨⟨Z751,(R (R Z4784 u8 8) u72 72),Z751,Z751⟩,⟨Z1529,Z5324,Z1529,Z1529⟩,⟨(R u98 Z2584 98),Z6166,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3291,Z7057,Z3291,Z3291⟩⟩,⟨⟨Z926,(R (R (R Z4867 u8 8) u36 36) u72 72),Z926,Z926⟩,⟨Z1654,Z5447,Z1654,Z1654⟩,⟨(R Z2805 u102 102),Z6464,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3539,(R (R Z7321 u21 21) u85 85),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,Z7371,(R u1 Z10 1)⟩,⟨(R u52 Z999 52),(R (R Z4895 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1800,Z5492,Z1800,Z1800⟩,⟨Z2847,Z6624,Z2847,Z2847⟩⟩,⟨⟨Z300,Z3879,Z7516,Z300⟩,⟨Z1208,Z5004,Z1208,Z1208⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z5783 u36 36),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u121 Z2973 121),(R Z6803 u68 68),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z4731,Z7795,Z671⟩,⟨(R u27 Z1404 27),Z5134,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,(R Z6023 u68 68),Z2435,Z2435⟩,⟨Z3204,(R (R Z6946 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4805 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1550,(R Z5374 u36 36),Z1550,Z1550⟩,⟨(R u52 Z2652 52),Z6326,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3315,Z7089,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,Z7409,(R u65 Z31 65)⟩,⟨Z1106,Z4915,Z1106,Z1106⟩,⟨(R u101 Z1901 101),Z5591,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2868,(R (R (R Z6718 u21 21) u68 68) u85 85),Z2868,Z2868⟩⟩,⟨⟨(R u10 Z478 10),(R (R Z4006 u8 8) u72 72),(R (R Z7572 u21 21) u85 85),(R u10 Z478 10)⟩,⟨Z1240,Z5027,Z1240,Z1240⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5828,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6830 u68 68),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z687,(R (R Z4748 u8 8) u72 72),Z687,Z687⟩,⟨(R Z1494 u85 85),Z5178,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2451,Z6068,Z2451,Z2451⟩,⟨(R Z3260 u111 111),(R (R Z6970 u21 21) u85 85),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4826 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),Z5394,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2729 101),Z6378,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3378,Z7115,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,Z7438,(R u1 Z92 1)⟩,⟨Z1138,(R Z4942 u36 36),Z1138,Z1138⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5650,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2894,(R Z6740 u68 68),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z557 91),Z4158,(R (R Z7609 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5045,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2352,Z5857,Z2352,Z2352⟩,⟨(R u121 Z3137 121),(R Z6882 u68 68),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4766 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1511,Z5288,Z1511,Z1511⟩,⟨(R u121 Z2519 121),Z6116,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3277,Z7013,Z3277,Z3277⟩⟩,⟨⟨Z908,(R (R Z4852 u8 8) u72 72),Z908,Z908⟩,⟨Z1642,Z5413,Z1642,Z1642⟩,⟨Z2783,(R (R Z6438 u21 21) u85 85),Z2783,Z2783⟩,⟨Z3447,(R (R Z7294 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3817,Z7488,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1182,Z4964,Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z5749,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),(R Z6779 u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,(R Z4587 u36 36),Z7664,Z621⟩,⟨(R u91 Z1382 91),Z5083,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2379 u102 102),(R Z5974 u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3182,Z6923,Z3182,Z3182⟩⟩,⟨⟨Z758,(R (R Z4788 u8 8) u72 72),Z758,Z758⟩,⟨Z1534,Z5333,Z1534,Z1534⟩,⟨(R Z2589 u116 116),Z6248,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3299,Z7066,Z3299,Z3299⟩⟩,⟨⟨Z932,(R (R Z4873 u8 8) u72 72),Z932,Z932⟩,⟨Z1658,Z5460,Z1658,Z1658⟩,⟨Z2813,Z6488,Z2813,Z2813⟩,⟨Z3547,(R (R Z7329 u21 21) u85 85),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7385,(R u1 Z16 1)⟩,⟨(R u52 Z1005 52),(R (R Z4901 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5498,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2856 u103 103),Z6666,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z326,Z3883,Z7537,Z326⟩,⟨Z1216,(R Z5013 u36 36),Z1216,Z1216⟩,⟨(R u44 Z2226 44),Z5790,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2977 121),(R (R (R Z6807 u21 21) u68 68) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z675,(R (R Z4736 u8 8) u72 72),Z7807,Z675⟩,⟨(R u91 Z1424 91),Z5145,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2439 47),Z6030,(R u47 Z2439 47),(R u47 Z2439 47)⟩,⟨Z3208,Z6951,Z3208,Z3208⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4809 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1558 27),(R Z5378 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2660 52),Z6342,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3339,(R (R Z7095 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3694,(R (R Z7414 u21 21) u85 85),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1110,Z4919,Z1110,Z1110⟩,⟨(R u37 Z1959 37),Z5603,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u52 Z2872 52),(R Z6723 u68 68),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4034 u8 8) u72 72),(R (R Z7579 u21 21) u85 85),(R u10 Z483 10)⟩,⟨Z1249,Z5032,Z1249,Z1249⟩,⟨(R u37 Z2285 37),Z5834,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z6850 u68 68),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z691,(R (R Z4752 u8 8) u72 72),Z691,Z691⟩,⟨(R Z1499 u85 85),Z5184,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2455,Z6080,Z2455,Z2455⟩,⟨Z3265,Z6979,Z3265,Z3265⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4834 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1618,Z5400,Z1618,Z1618⟩,⟨(R u101 Z2740 101),(R (R Z6401 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3385,Z7139,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3757,Z7458,(R u65 Z125 65)⟩,⟨(R Z1142 u85 85),Z4946,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5691,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2901,(R Z6747 u68 68),Z2901,Z2901⟩⟩,⟨⟨(R u44 Z574 44),Z4222,(R (R Z7621 u21 21) u85 85),(R u44 Z574 44)⟩,⟨Z1329,Z5052,Z1329,Z1329⟩,⟨Z2356,Z5865,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z6887,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,(R (R Z4770 u8 8) u72 72),Z724,Z724⟩,⟨Z1515,Z5313,Z1515,Z1515⟩,⟨(R u121 Z2532 121),Z6126,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3281,Z7025,Z3281,Z3281⟩⟩,⟨⟨Z913,(R (R Z4857 u8 8) u72 72),Z913,Z913⟩,⟨Z1646,Z5417,Z1646,Z1646⟩,⟨Z2790,(R (R Z6448 u21 21) u85 85),Z2790,Z2790⟩,⟨Z3471,(R (R Z7307 u21 21) u85 85),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3824,(R (R Z7493 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,Z4980,Z1194,Z1194⟩,⟨(R u44 Z2118 44),(R Z5761 u36 36),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2936 121),(R Z6784 u68 68),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z647,Z4662,Z7685,Z647⟩,⟨(R u91 Z1387 91),Z5090,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2388 47),(R (R (R Z5980 u21 21) u68 68) u85 85),(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3192,Z6930,Z3192,Z3192⟩⟩,⟨⟨(R Z772 u111 111),(R (R Z4792 u8 8) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1538,Z5340,Z1538,Z1538⟩,⟨(R u52 Z2604 52),Z6264,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3303,Z7071,Z3303,Z3303⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4880 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1753 98),(R Z5468 u36 36),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2827,Z6570,Z2827,Z2827⟩,⟨Z3564,Z7334,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7396,(R u65 Z20 65)⟩,⟨Z1026,Z4905,Z1026,Z1026⟩,⟨(R u98 Z1845 98),Z5505,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u52 Z2860 52),Z6704,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3974 u8 8) u72 72),Z7544,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1227 u8 8),(R Z5017 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2233 44),Z5798,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z679,(R (R Z4740 u8 8) u72 72),Z7840,Z679⟩,⟨(R u91 Z1428 91),(R Z5153 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 Z2443 47),Z6042,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨(R u47 Z3214 47),Z6958,(R u47 Z3214 47),(R u47 Z3214 47)⟩⟩,⟨⟨Z809,(R (R Z4813 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1580 91),Z5382,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R Z6350 u21 21) u85 85),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3353,(R (R Z7101 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3729,(R (R Z7421 u21 21) u85 85),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1114,Z4926,Z1114,Z1114⟩,⟨(R u47 (R u37 Z1969 37) 47),Z5630,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u52 Z2876 52),(R Z6730 u68 68),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u27 Z531 27),Z4054,(R (R Z7586 u21 21) u85 85),(R u27 Z531 27)⟩,⟨(R Z1253 u72 72),Z5036,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2311 101),Z5847,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3100 u116 116),(R Z6857 u68 68),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z705,(R (R Z4756 u8 8) u72 72),Z705,Z705⟩,⟨Z1503,Z5190,Z1503,Z1503⟩,⟨Z2481,Z6096,Z2481,Z2481⟩,⟨Z3269,Z6986,Z3269,Z3269⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4842 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1626,Z5404,Z1626,Z1626⟩,⟨Z2766,(R (R Z6414 u21 21) u85 85),Z2766,Z2766⟩,⟨Z3413,Z7150,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,Z7465,(R u65 Z130 65)⟩,⟨(R Z1146 u85 85),Z4953,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z5729,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R Z2908 u116 116),(R Z6767 u68 68),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u44 Z583 44),Z4298,(R (R Z7632 u21 21) u85 85),(R u44 Z583 44)⟩,⟨(R Z1356 u74 74),Z5056,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2362,(R Z5954 u68 68),Z2362,Z2362⟩,⟨Z3158,Z6895,Z3158,Z3158⟩⟩,⟨⟨Z732,(R (R Z4777 u8 8) u72 72),Z732,Z732⟩,⟨Z1520,Z5320,Z1520,Z1520⟩,⟨(R u52 Z2554 52),Z6146,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3285,Z7036,Z3285,Z3285⟩⟩,⟨⟨Z921,(R (R (R Z4863 u8 8) u36 36) u72 72),Z921,Z921⟩,⟨Z1650,Z5436,Z1650,Z1650⟩,⟨(R Z2800 u102 102),Z6460,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3491,Z7314,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3854,(R (R Z7500 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),Z4986,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u98 Z2160 98),(R Z5767 u36 36),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2940 121),(R Z6791 u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z656,Z4710,Z7770,Z656⟩,⟨(R u91 Z1391 91),Z5100,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2395 47),(R Z5994 u68 68),(R u47 Z2395 47),(R u47 Z2395 47)⟩,⟨Z3196,Z6934,Z3196,Z3196⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4796 u8 8) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1542,Z5352,Z1542,Z1542⟩,⟨(R Z2641 u116 116),(R (R Z6298 u21 21) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3307,Z7079,Z3307,Z3307⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4885 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5474,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2832,Z6592,Z2832,Z2832⟩,⟨Z3574,Z7341,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41580 ok41580)
