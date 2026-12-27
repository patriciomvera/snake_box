import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s35125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 117659288076374) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8523358271) (lf 140749501890679) (lf 8523358271) (lf 8523358271)) (node (lf 1117020816129196200) (lf 122055186694156) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 774706007795548188) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 10737836064) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577299093589848621104) (lf 10738073632) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 5838659603) (lf 1008913529384468508) (lf 5838659603) (lf 5838659603)) (node (lf 797232803100295312) (lf 8265006123018195828766) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510256153) (lf 1112519963132674118) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 8707908134668730171440) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613844549654) (lf 1008922877850550356) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12953526425) (lf 6862999539014284247086) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 8707655911099364409352) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 8658067553))) (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 954865385248292922) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 806229005090111500) (lf 17114325151) (lf 17114325151)) (node (lf 8389501029) (lf 6493992588950267789338) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828892453732493) (lf 3375485) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915728511141) (lf 837764099160358940) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 90165322604580) (lf 876635) (lf 876635)) (node (lf 2023603) (lf 9445777888822361391136) (lf 2023603) (lf 2023603))) (node (node (lf 2214797321) (lf 1135014319756378152) (lf 2214797321) (lf 2214797321)) (node (lf 11363716797751741530148) (lf 9297996775047603634216) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846119067) (lf 140749501890640) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 999907975236288582) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140627843104918) (lf 1117019164512288870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001528610971) (lf 9297996781644673400884) (lf 138001528610971) (lf 138001528610971)) (node (lf 134705812644005) (lf 8707863076682223829000) (lf 134705812644005) (lf 134705812644005)) (lf 1157564759124410560))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 11745419427) (lf 138551888052348) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421857) (lf 1062947927746248716) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927727) (lf 1153006175592775706) (lf 7449927727) (lf 7449927727))) (node (node (lf 88520417976457) (lf 107214061830190) (lf 88520417976457) (lf 88520417976457)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 135801497845808) (lf 7449862223) (lf 7449862223)) (node (lf 7852564565) (lf 9445624768634053771300) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404369013426366930962) (lf 878304193998700596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 93696104730989123072213014) (lf 9150611973642008690728) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 1112516666208354398) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606910140) (lf 9445795924111591833670) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88521357631633) (lf 837755302262030364) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570810909) (lf 9298167921729048674362) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143526599) (lf 8560009903114404757516) (lf 131407143526599) (lf 131407143526599)) (lf 3195149))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727649128457) (lf 8264843990133075312664) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595545776) (lf 1044919782925033498) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449944113) (lf 8707601881097975398432) (lf 7449944113) (lf 7449944113))) (node (node (lf 14295670931) (lf 878307490654584856) (lf 14295670931) (lf 14295670931)) (node (lf 3288719401) (lf 8412670146501176623132) (lf 3288719401) (lf 3288719401)) (node (lf 122609976631495) (lf 1044938474622779443) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 9445777891021384646692) (lf 974935) (lf 974935))) (node (node (lf 10805813403) (lf 963877535526600768) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 1116998272247857216) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 693629114774667272) (lf 70925010329633) (lf 70925010329633)) (node (lf 140203773386943) (lf 1153052355081388112) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454617) (lf 1116979578671136798) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 1035953272043389028) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258153) (lf 8560081960708442816524) (lf 7047258153) (lf 7047258153)) (lf 3277089)))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 136350985748600) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228243487) (lf 806234502379896840) (lf 4228243487) (lf 4228243487)) (node (lf 893035) (lf 140746884644876) (lf 893035) (lf 893035))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 128105521160329) (lf 9150296715071022415900) (lf 128105521160329) (lf 128105521160329)) (node (lf 963880284776317062) (lf 1044923081459916832) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 958515) (lf 1071944679627030560) (lf 958515) (lf 958515))) (node (node (lf 10268893319) (lf 109964250300446) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 8412499016312405999656) (lf 1466419) (lf 1466419)) (node (lf 1549304248956272664) (lf 974928) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8255135803) (lf 8560181066288524214332) (lf 8255135803) (lf 8255135803))) (node (node (lf 122606352326811) (lf 1026938375871692886) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622809) (lf 9297996778346138517550) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 108860778528776) (lf 7315726437) (lf 7315726437)) (lf 8657838145))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 1135009370343440442) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222010401) (lf 1112485874379390988) (lf 35738222010401) (lf 35738222010401)) (node (lf 139104127590573) (lf 792718202181648410) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745353873) (lf 3359103) (lf 11745353873) (lf 11745353873)) (node (lf 130304812916909) (lf 1008900885000749084) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 12013830180) (lf 1925325) (lf 1925325)) (node (lf 1859795) (lf 7305703376888051138596) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 107214867365946) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702591025317) (lf 1008916278968844328) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701911) (lf 14899634270) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020102025499227553852) (lf 1153030364848586822) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 53328528793629) (lf 1144050657881211000) (lf 53328528793629) (lf 53328528793629)) (node (lf 1126003273486450842) (lf 1008916279774150708) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099005867797004452) (lf 8781713103371979554824) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3244363) (lf 4765048839) (lf 4765048839)) (node (lf 15503515783) (lf 1026938372449140822) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744801) (lf 1153019920293822476) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203773452463) (lf 130852219371546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 13423370384) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8412553052910864777244) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 1044933531652653104) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 1062939679261327396) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407194837147) (lf 1035935128759353396) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515671) (lf 109962841129006) (lf 1515671) (lf 1515671)) (node (lf 140202699579551) (lf 1112519965414375528) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 15838576720) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863954585) (lf 963856091828633628) (lf 123705863954585) (lf 123705863954585)) (node (lf 11658900736126696718364) (lf 8265105220901695832128) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9076870068535266394278) (lf 6493992581253686394892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326221))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 89464347826477860678565896) (lf 8264952076524132401176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9445602263833815416992) (lf 1071955127940530202) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8657936489) (lf 792721500716531744) (lf 8657936489) (lf 8657936489))) (node (node (lf 12147957893) (lf 1008913529116033048) (lf 12147957893) (lf 12147957893)) (node (lf 97318524526761) (lf 9150593952646429409308) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951430) (lf 1071960077420576828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023639) (lf 108863462883376) (lf 2023639) (lf 2023639))) (node (node (lf 12684861595) (lf 1116999922857476160) (lf 12684861595) (lf 12684861595)) (node (lf 8120639541) (lf 117661167353942) (lf 8120639541) (lf 8120639541)) (node (lf 70925010214945) (lf 8191075019440519381000) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881518900173848766) (lf 140752387571806) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8265006124671624741008) (lf 864783497096069160) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905971885) (lf 9150548947436481200212) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608659657) (lf 7305757406889440149516) (lf 128108608659657) (lf 128108608659657)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 1135002773273673774) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 12013600776) (lf 12953575599) (lf 12953575599)) (node (lf 1007723) (lf 8707908114877520871436) (lf 1007723) (lf 1007723))) (node (node (lf 147336437276676) (lf 3375481) (lf 147336437276676) (lf 147336437276676)) (node (lf 8560118005452542083208) (lf 7084306414808068325404) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15570903238) (lf 1112518861070893088) (lf 15570903238) (lf 15570903238)) (node (lf 2023669) (lf 129753110380576) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 107213927809064) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 8412526037910170271784) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 127555362160720) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 127555966140476) (lf 16980598971) (lf 16980598971))) (node (node (lf 14966595743) (lf 1144031966183538774) (lf 14966595743) (lf 14966595743)) (node (lf 4094124059) (lf 1026930677881012270) (lf 4094124059) (lf 4094124059)) (node (lf 7315693605) (lf 1062924286098538504) (lf 7315693605) (lf 7315693605)) (lf 141304358969569))) (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 1116998270368809024) (lf 1368103) (lf 1368103)) (node (lf 35737953509409) (lf 135799081926668) (lf 35737953509409) (lf 35737953509409)) (node (lf 1135037413930598572) (lf 891797393983979546) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11678236816) (lf 3473791) (lf 11678236816) (lf 11678236816)) (node (lf 130303739076749) (lf 1135001674567352348) (lf 130303739076749) (lf 130303739076749)) (node (lf 128657491853506) (lf 1044925281490239524) (lf 128657491853506) (lf 128657491853506)) (node (lf 2007157) (lf 8560081973902582349860) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 125357413204068) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443154597) (lf 1135017068535447592) (lf 16443154597) (lf 16443154597)) (node (lf 52232641437727) (lf 15839158380) (lf 52232641437727) (lf 52232641437727)) (node (lf 139105067180221) (lf 130855172161606) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53330676293661) (lf 109961364504600) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026781) (lf 9298167918430513791028) (lf 35738222026781) (lf 35738222026781)) (node (lf 61029942616135) (lf 693631313797922828) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 1135030261064368224) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557105825) (lf 84667764465690) (lf 106115557105825) (lf 106115557105825)) (node (lf 139654017630382) (lf 8781695098869074690074) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10403111059) (lf 125357412974692) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 900825489059872796) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 1071955129416925232) (lf 14698569875) (lf 14698569875)) (node (lf 16980549845) (lf 127554355527716) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403986) (lf 878307492936286266) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466519) (lf 1008905284121002036) (lf 1466519) (lf 1466519)) (node (lf 1144037465621446814) (lf 1153057310265835630) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457138711701987074490430) (lf 1062971565098647632) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521223381137) (lf 1116978479159509020) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399665325) (lf 9298276011418640646208) (lf 103916399665325) (lf 103916399665325)) (node (lf 1908841) (lf 8707601870102859120652) (lf 1908841) (lf 1908841)) (lf 3293467))) (node (node (node (lf 110511187370117) (lf 3359079) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121824393) (lf 1117002668952191000) (lf 97318121824393) (lf 97318121824393)) (node (lf 21744091220) (lf 792721498770374688) (lf 21744091220) (lf 21744091220)) (node (lf 8657936433) (lf 8707655924293503942688) (lf 8657936433) (lf 8657936433))) (node (node (lf 810733705035399300) (lf 1135014318682636312) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 97318524493969) (lf 9150620974244193681436) (lf 97318524493969) (lf 97318524493969)) (node (lf 9076798001593970114710) (lf 13289021510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 1044931877553176624) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638221) (lf 117661167542358) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 136352865026168) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668512) (lf 738665111048454152) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658083965) (lf 130857722298476) (lf 8658083965) (lf 8658083965))) (node (node (lf 319523) (lf 1116985076229275688) (lf 319523) (lf 319523)) (node (lf 9298023808194401697964) (lf 9372063005305799114848) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608430249) (lf 108861046964236) (lf 128108608430249) (lf 128108608430249)) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 1008905282241953844) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 1071931485487259656) (lf 12819325087) (lf 12819325087)) (node (lf 16040943843) (lf 9445804899425009385484) (lf 16040943843) (lf 16040943843))) (node (node (lf 112711552966797) (lf 3473785) (lf 112711552966797) (lf 112711552966797)) (node (lf 163834346455074) (lf 8486258964412544385052) (lf 163834346455074) (lf 163834346455074)) (node (lf 127556839325832) (lf 1153019921635999776) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007219) (lf 8707863089876363362336) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 963877533915988008) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 900822191330246696) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 135805524607056) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 8560289152679581302844) (lf 16846250171) (lf 16846250171))) (node (node (lf 12819095707) (lf 1035953271707844708) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550665754) (lf 7084387492795500675124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474425509) (lf 127552476479496) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751809))) (node (node (node (lf 1155205) (lf 3293509) (lf 1155205) (lf 1155205)) (node (lf 11342766243) (lf 117661167124566) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288176160) (lf 16577036300) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135037413527748780) (lf 10335420442) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11879456909) (lf 107212853870620) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 7084360458003596869660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 1153019921904435236) (lf 6376005711) (lf 6376005711)) (node (lf 8121131061) (lf 108862657576996) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673615379) (lf 878307492130979886) (lf 32437673615379) (lf 32437673615379)) (node (lf 466983) (lf 8265105207707556298792) (lf 466983) (lf 466983)) (node (lf 105785658228184424664121374) (lf 15973376110) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 8781650087062056714310) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625756967207516225564) (lf 756690508969213980) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860061) (lf 1026930678686318650) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108608643239) (lf 6493974566855176880140) (lf 128108608643239) (lf 128108608643239)) (lf 3260681))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128485) (lf 1135043455203901560) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695665) (lf 12013748250) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449976913) (lf 738678305187987488) (lf 7449976913) (lf 7449976913))) (node (node (lf 12147957907) (lf 139651064135806) (lf 12147957907) (lf 12147957907)) (node (lf 16040583343) (lf 1008916278163537948) (lf 16040583343) (lf 16040583343)) (node (lf 958549) (lf 891816085010481203) (lf 958549) (lf 958549)) (node (lf 16443416757) (lf 8560289139485441769508) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477275) (lf 1116999922454822970) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 1008908582655885370) (lf 1368215) (lf 1368215)) (node (lf 8657838175) (lf 8559919828922833928200) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887615) (lf 1071984262045827152) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863938193) (lf 783713206245113886) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021021) (lf 1008923977697722454) (lf 139100906021021) (lf 139100906021021)) (node (lf 8121032807) (lf 7305703363693911605260) (lf 8121032807) (lf 8121032807)) (lf 3490079))) (node (node (node (lf 110512261177481) (lf 3178861) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121808009) (lf 8265105198911463276568) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229559387799623) (lf 891800691847618592) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7047094321) (lf 8560136014899087638560) (lf 7047094321) (lf 7047094321))) (node (node (lf 954862087519223940) (lf 878307490923020316) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106114751766673) (lf 7822176178857304195102) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967255) (lf 1112516664597741638) (lf 8120967255) (lf 8120967255)) (node (lf 9445854497302812360888) (lf 129754184122416) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 34636831121435) (lf 136352865214584) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622761) (lf 1117015864433901664) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 8781388844198808289288) (lf 15369789603) (lf 15369789603)) (node (lf 8658083905) (lf 9445804944504986124382) (lf 8658083905) (lf 8658083905))) (node (node (lf 1017911383462019235) (lf 102266125287482) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808193998979228) (lf 2023475) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835670185) (lf 1044912086343876620) (lf 136904835670185) (lf 136904835670185)) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 123156846215264) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228341807) (lf 806221308240166920) (lf 4228341807) (lf 4228341807)) (node (lf 1117020815994978472) (lf 127552744914956) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 7084261378811794538524) (lf 101716705222793) (lf 101716705222793)) (node (lf 127007083520135) (lf 12013797408) (lf 127007083520135) (lf 127007083520135)) (node (lf 13577380159482652917808) (lf 999887084515360800) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 5838725143) (lf 1116999920441557020) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544912) (lf 9150539910550412492830) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120868889) (lf 1153030368271532102) (lf 8120868889) (lf 8120868889)) (node (lf 8523849851) (lf 8781695110963702595632) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 1117009268907638868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711688377) (lf 9150395804158429397038) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 7305757404690416893960) (lf 1876069) (lf 1876069)) (lf 8658067521))) (node (node (node (lf 873787397950718084) (lf 3309885) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436549) (lf 1008908580776837178) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 806234502648332300) (lf 1581121) (lf 1581121)) (node (lf 1639378441399517284) (lf 738675006653104154) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 864785696924631068) (lf 97318390243469) (lf 97318390243469)) (node (lf 181426532859982) (lf 98417297195044) (lf 181426532859982) (lf 181426532859982)) (node (lf 2056419) (lf 8781713116566119088160) (lf 2056419) (lf 2056419))) (node (node (lf 3825410057) (lf 1144021519011135528) (lf 3825410057) (lf 3825410057)) (node (lf 103916265447589) (lf 900825489865179176) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331868826) (lf 140746079264848) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020102025499227619436) (lf 1044943972181082182) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1318945) (lf 1135033563021803622) (lf 1318945) (lf 1318945)) (node (lf 855787295844221082) (lf 8265006135112823734324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134706081079461) (lf 8781650052977196253192) (lf 134706081079461) (lf 134706081079461)) (lf 1157564759124213952))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 15503515811) (lf 1008922874427998292) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744829) (lf 1112518859728715788) (lf 141300197744829) (lf 141300197744829)) (node (lf 8523735087) (lf 122056126218266) (lf 8523735087) (lf 8523735087))) (node (node (lf 97316510998665) (lf 107214464483380) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288719399) (lf 900822190524940316) (lf 3288719399) (lf 3288719399)) (node (lf 6510223439) (lf 11811577904) (lf 6510223439) (lf 6510223439)) (node (lf 7852564533) (lf 11006509092) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426501148690) (lf 878307492533633076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515699) (lf 9298185926231953539112) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 1153043562411065438) (lf 140202833862815) (lf 140202833862815)) (node (lf 1139548161054703804) (lf 9445804931310846591046) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 106113677910173) (lf 864776900026302492) (lf 106113677910173) (lf 106113677910173)) (node (lf 11658630518499585720348) (lf 1008916280579457088) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 131407143526567) (lf 8707583855704349605900) (lf 131407143526567) (lf 131407143526567)) (lf 3244301))) (node (node (node (lf 1188972293469052934) (lf 3211615) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 89464347826477860678582308) (lf 1008900884732313624) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933595545760) (lf 1044919783932100634) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8657952849) (lf 8781388857392947822624) (lf 8657952849) (lf 8657952849))) (node (node (lf 10537345157) (lf 109964250251288) (lf 10537345157) (lf 10537345157)) (node (lf 4362477615) (lf 9150539909450900865052) (lf 4362477615) (lf 4362477615)) (node (lf 122609976631447) (lf 1044938475629772860) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 9445804912619148918820) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397517) (lf 1008913531800387648) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 1135012670757371968) (lf 4362543157) (lf 4362543157)) (node (lf 8657838161) (lf 84671522357256) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106334) (lf 127558247841886) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123708011454609) (lf 1134993977180651550) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472877) (lf 1117018065336205412) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500738601) (lf 8707655913298387664908) (lf 66527500738601) (lf 66527500738601)) (lf 3326241)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 138550009004156) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 891811141637423112) (lf 8523341871) (lf 8523341871)) (node (lf 8255299691) (lf 8560289126291302236172) (lf 8255299691) (lf 8255299691))) (node (node (lf 147336437276676) (lf 3473779) (lf 147336437276676) (lf 147336437276676)) (node (lf 6789194545579406164104) (lf 9371657643955939688476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035937878814244998) (lf 1044933530578911264) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007715) (lf 1153009474127659040) (lf 1007715) (lf 1007715))) (node (node (lf 14429659287) (lf 1116999920575774750) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 6862999535715749363752) (lf 434227) (lf 434227)) (node (lf 1549304248956256280) (lf 2023504) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114833147) (lf 8707755018878469062716) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805829783) (lf 1035945575126450262) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405299277976) (lf 8265006131814288850990) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930430971941) (lf 9445624753240890982408) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002361))) (node (node (node (lf 73733) (lf 3440961) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 1144016569598197818) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221944865) (lf 891811141905858572) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497500845) (lf 96767358402586) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95668115996806) (lf 3383707) (lf 95668115996806) (lf 95668115996806)) (node (lf 130304007577741) (lf 1026915283510263836) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 999897534573559844) (lf 1794243) (lf 1794243)) (node (lf 1859763) (lf 792723699739787300) (lf 1859763) (lf 1859763))) (node (node (lf 10805780617) (lf 107215270019136) (lf 10805780617) (lf 10805780617)) (node (lf 12685058213) (lf 1026930677478359080) (lf 12685058213) (lf 12685058213)) (node (lf 53332690001951) (lf 15570722920) (lf 53332690001951) (lf 53332690001951)) (node (lf 14020102025498824900668) (lf 122059079008326) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 35736342749209) (lf 1144052856904466556) (lf 35736342749209) (lf 35736342749209)) (node (lf 1126004372998078618) (lf 1026930678283665460) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820260004) (lf 9445795890026731372552) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227907))) (node (node (node (lf 1122439) (lf 3260747) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 1144031962760986710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 1153057303689166860) (lf 106115557171377) (lf 106115557171377)) (node (lf 139654017663206) (lf 140747824168986) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237139) (lf 116561319952468) (lf 1237139) (lf 1237139)) (node (lf 11142328850567662002214) (lf 9150422815860589019164) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698586323) (lf 1112516663121346608) (lf 14698586323) (lf 14698586323)) (node (lf 16712114389) (lf 1071946878650286116) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 1116999922052169780) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023609) (lf 837768498280611892) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479638) (lf 1153049059969204328) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 115457138711704186634747998) (lf 15972810832) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 106113677910161) (lf 1008892088102420508) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187765) (lf 9150593972437638709312) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076843046387410583718) (lf 738667310071709708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162395))) (node (node (node (lf 92919001325703) (lf 3375461) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824421) (lf 8265006119719660945432) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 1112519960179884058) (lf 1630403) (lf 1630403)) (node (lf 7315726417) (lf 96767761055776) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295441541) (lf 1026927927625547800) (lf 14295441541) (lf 14295441541)) (node (lf 106114751783085) (lf 9298167905236374257692) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951382) (lf 1112519962461585468) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 8191246178216592326704) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 1135014321366990912) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 123158725492832) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490593) (lf 8781370829800298774536) (lf 141302345490593) (lf 141302345490593)) (node (lf 9408965512754617893054) (lf 129757942218856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8265006124671490523280) (lf 109962438246440) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100905971869) (lf 9150593983432754987092) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608659625) (lf 103363488743436) (lf 128108608659625) (lf 128108608659625)) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 837768496401563700) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 999897532694511624) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 8781695091172493295628) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3408249) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560118009301034123400) (lf 900812294920142876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490503816) (lf 1071944679626792992) (lf 13490503816) (lf 13490503816)) (node (lf 2056437) (lf 130852622024736) (lf 2056437) (lf 2056437))) (node (node (lf 14429708439) (lf 878300894658461736) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 9150395800859894513704) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 127551335628880) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 129754989428796) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365609119) (lf 1117015865977405536) (lf 122608365609119) (lf 122608365609119)) (node (lf 8254890043) (lf 8412724199592309817390) (lf 8254890043) (lf 8254890043)) (node (lf 7852564517) (lf 1071931485487497224) (lf 7852564517) (lf 7852564517)) (lf 141304358969537))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 3154452519) (lf 1135012668878323776) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 9395658764) (lf 70922862469153) (lf 70922862469153)) (node (lf 1067481769849749676) (lf 108861986488346) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11678236806) (lf 3506559) (lf 11678236806) (lf 11678236806)) (node (lf 130304812884109) (lf 1144008873822109724) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 1071946878650048548) (lf 15906480269) (lf 15906480269)) (node (lf 8389599349) (lf 8707655926492527198244) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635278472) (lf 136352529481848) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424759972) (lf 7896161319033439420456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 15838666860) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 140750776959046) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293657) (lf 1008889889079164952) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311931) (lf 8265006138411358617658) (lf 68723839311931) (lf 68723839311931)) (node (lf 61029808365639) (lf 84671790792716) (lf 61029808365639) (lf 61029808365639)) (lf 3178761))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 1144037460319125600) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728433) (lf 98416626106394) (lf 141300197728433) (lf 141300197728433)) (node (lf 1144045712696983726) (lf 9445777885523826507802) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 126456924602470) (lf 14161207443) (lf 14161207443)) (node (lf 131404458762415) (lf 8265006121918684200988) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 1112519961656279088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549813) (lf 129753378816036) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621714) (lf 109964250529850) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 1135006073687605300) (lf 1564839) (lf 1564839)) (node (lf 1144036915530088606) (lf 6493884492663606050824) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358985967) (lf 1071978764487606352) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 106113677893785) (lf 1134992877669023772) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021045) (lf 9372062987713613070400) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274597) (lf 8781388846397831544844) (lf 7047274597) (lf 7047274597)) (lf 3326235))) (node (node (node (lf 110512261111941) (lf 3408231) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289447) (lf 7896161310237346398232) (lf 128104984289447) (lf 128104984289447)) (node (lf 21743960068) (lf 806241101060374560) (lf 21743960068) (lf 21743960068)) (node (lf 7315529777) (lf 8781442900588476366880) (lf 7315529777) (lf 7315529777))) (node (node (lf 954848893111255172) (lf 878294296783290396) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106114751783057) (lf 9371981903129110954012) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510272597) (lf 16577511494) (lf 6510272597) (lf 6510272597)) (node (lf 136905641238713) (lf 1062946276331094064) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12684861581) (lf 123158725681248) (lf 12684861581) (lf 12684861581)) (node (lf 8120639529) (lf 139651399909502) (lf 8120639529) (lf 8120639529)) (node (lf 17181712544) (lf 90169080578056) (lf 17181712544) (lf 17181712544)) (node (lf 70927023841377) (lf 140753327095916) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11208532131) (lf 1134999474738790440) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 9150621013826612281444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835899593) (lf 8560181039900245147660) (lf 136904835899593) (lf 136904835899593)) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 125905424130181) (lf 1135006071808557108) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 1071955126732570632) (lf 17114325179) (lf 17114325179)) (node (lf 16846282987) (lf 720660608143589402) (lf 16846282987) (lf 16846282987))) (node (node (lf 774704907479523460) (lf 3539321) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 163834346553390) (lf 9150341751067296202780) (lf 163834346553390) (lf 163834346553390)) (node (lf 15570903176) (lf 1153057305031344160) (lf 15570903176) (lf 15570903176)) (node (lf 2056439) (lf 8781650066171335786528) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768329) (lf 1026927928699289640) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 7822257249148155150376) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 130853897093200) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 8707908141265799938108) (lf 16846119099) (lf 16846119099))) (node (node (lf 14966579355) (lf 1117018065000661092) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 900822192135553076) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497681061) (lf 129751499767816) (lf 130307497681061) (lf 130307497681061)) (lf 141304224555201))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 125357748519012) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268019740704) (lf 1112511163147206668) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1957999) (lf 1044919782925271066) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 107212988088350) (lf 10805715081) (lf 10805715081)) (node (lf 1062952877965025420) (lf 900818891990007836) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 891811144321777712) (lf 7449747535) (lf 7449747535)) (node (lf 8389566565) (lf 8560181053094384680996) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404224882845128286226) (lf 109964250431534) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 516147) (lf 9150548923247225389096) (lf 516147) (lf 516147)) (node (lf 123710025195735) (lf 16577839214) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609606975724) (lf 8781695123058330501190) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10625756967207516225560) (lf 94568470151196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221977629) (lf 1135017069743407162) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407277777095) (lf 720652911562194956) (lf 131407277777095) (lf 131407277777095)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3211609) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 1144050654458658936) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695649) (lf 16577151002) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976881) (lf 90170691190816) (lf 7449976881) (lf 7449976881))) (node (node (lf 14295441555) (lf 878294296514854936) (lf 14295441555) (lf 14295441555)) (node (lf 1071961176731410598) (lf 1035937875927810076) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16376307922) (lf 12616958003) (lf 16376307922) (lf 16376307922)) (node (lf 991351) (lf 8707863092075386617892) (lf 991351) (lf 991351))) (node (node (lf 33537051025421) (lf 1144021520219095098) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023591) (lf 1135009372222488634) (lf 2023591) (lf 2023591)) (node (lf 6510338081) (lf 8707493781512778776584) (lf 6510338081) (lf 6510338081)) (node (lf 141304358756543) (lf 1153049056546455632) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454621) (lf 109961767157790) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138605) (lf 1117010368754810966) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047274537) (lf 792710505600253964) (lf 7047274537) (lf 7047274537)) (lf 3178785))) (node (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 9150548914451132366872) (lf 128104984289445) (lf 128104984289445)) (node (lf 1468220762757849094) (lf 98417028759584) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8657707057) (lf 891800692518862880) (lf 8657707057) (lf 8657707057))) (node (node (lf 954862087519273092) (lf 109964250284060) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106114751733905) (lf 864785697058848798) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510272537) (lf 1062958375723958342) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284664) (lf 130853695766576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52229017165851) (lf 138551888470140) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 1135030262943416416) (lf 12416622745) (lf 12416622745)) (node (lf 15772475619) (lf 9445471630853560107016) (lf 15772475619) (lf 15772475619)) (node (lf 8658067577) (lf 8781713156148537688168) (lf 8658067577) (lf 8658067577))) (node (node (lf 1351717) (lf 105564660170816) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 135805256138803) (lf 4362592315) (lf 4362592315)) (node (lf 1117020816129425608) (lf 1062926485121794060) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 125355869470820) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341791) (lf 720650710592782344) (lf 4228341791) (lf 4228341791)) (node (lf 1925227) (lf 129751768203276) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521225897) (lf 7895918118056491204636) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023044231) (lf 16577200160) (lf 127008023044231) (lf 127008023044231)) (node (lf 1007733) (lf 1044923081460154400) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 878300893987373086) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912512144) (lf 109962706878504) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8120967193) (lf 655411) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 9445777897618454413360) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357615255) (lf 1135023667417153620) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416524441) (lf 9297969756748374245422) (lf 12416524441) (lf 12416524441)) (node (lf 7315693667) (lf 103363220307976) (lf 7315693667) (lf 7315693667)) (lf 8658034785))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1026922979286351930) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260897) (lf 1112479277309526028) (lf 35738356260897) (lf 35738356260897)) (node (lf 139104127639781) (lf 8560027925209495666714) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671497351) (lf 3416479) (lf 10671497351) (lf 10671497351)) (node (lf 130304007577765) (lf 109962706780188) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679555) (lf 135800692539428) (lf 1679555) (lf 1679555)) (node (lf 2056403) (lf 9445795903220870905888) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 107214062059566) (lf 10805780631) (lf 10805780631)) (node (lf 12685090997) (lf 9298023796645367906344) (lf 12685090997) (lf 12685090997)) (node (lf 1826911) (lf 140754065293392) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 1062958370958999622) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18144022470681) (lf 1144040762276560998) (lf 18144022470681) (lf 18144022470681)) (node (lf 1126004373065261234) (lf 8412580087702768582708) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099008067021611234) (lf 8781695088973470040072) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 1157564758855778496))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 1135023663994601556) (lf 11745419399) (lf 11745419399)) (node (lf 106115691323553) (lf 1071955127001006092) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438291503) (lf 127553684439066) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97317584773261) (lf 107214867136570) (lf 97317584773261) (lf 97317584773261)) (node (lf 7449485359) (lf 7822257242551085383708) (lf 7449485359) (lf 7449485359)) (node (lf 184724396580942) (lf 12013928496) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852433461) (lf 999889283538616356) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421711769747) (lf 109964250480692) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 9150620980841263448104) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 1112518865902731368) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609204256956) (lf 14898937936) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 123705863954589) (lf 109961632940060) (lf 123705863954589) (lf 123705863954589)) (node (lf 11658900736126696767516) (lf 1026930679088971840) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 131407143297191) (lf 8781370831999322030092) (lf 131407143297191) (lf 131407143297191)) (lf 3260685))) (node (node (node (lf 1188972293469052932) (lf 3244383) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 89464347790445215167578120) (lf 8264925054926368129048) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9445602264933595480224) (lf 1112516661644951578) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8657952817) (lf 9445471644047699640352) (lf 8657952817) (lf 8657952817))) (node (node (lf 12147990681) (lf 954870333587488792) (lf 12147990681) (lf 12147990681)) (node (lf 4362477609) (lf 8265105201110486532124) (lf 4362477609) (lf 4362477609)) (node (lf 118211661586583) (lf 1112516663926652988) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 103365904662576) (lf 2089207) (lf 2089207))) (node (node (lf 103914654638235) (lf 1026927930309902400) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 1144019870012129344) (lf 3825639465) (lf 3825639465)) (node (lf 6510223393) (lf 7305631303900850290696) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099734106302) (lf 129757271130206) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7084274890716363292816) (lf 1144001176435408926) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472861) (lf 1117019164847833190) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121032745) (lf 8781442889593360089100) (lf 8121032745) (lf 8121032745)) (lf 3195173)))) (node (node (node (node (lf 1161947396767268868) (lf 3424565) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 125905692565667) (lf 139649520631934) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341855) (lf 74772159815688) (lf 8523341855) (lf 8523341855)) (node (lf 909419) (lf 8781650055176219508748) (lf 909419) (lf 909419))) (node (node (lf 17985282052) (lf 3539315) (lf 17985282052) (lf 17985282052)) (node (lf 8560118009301034123428) (lf 774711505353768988) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575395639430) (lf 1112516662047604768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1007667) (lf 122056528871456) (lf 1007667) (lf 1007667))) (node (node (lf 10671546515) (lf 1135014319085289502) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 7084360464600666636328) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 122053777408080) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 12617121852) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326807) (lf 1117010368419266646) (lf 122606352326807) (lf 122606352326807)) (node (lf 1531963) (lf 9298023799943902789678) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 9127460872) (lf 7047258149) (lf 7047258149)) (lf 141304359002337))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 109964048859200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567473) (lf 1112497969007476748) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127393965) (lf 103364428267546) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10604380294) (lf 3408255) (lf 10604380294) (lf 10604380294)) (node (lf 103915460010125) (lf 1035922482765021212) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 1044925280483172388) (lf 1925315) (lf 1925315)) (node (lf 1728691) (lf 96768029491236) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 13423370412) (lf 12416458905) (lf 12416458905)) (node (lf 134702859460773) (lf 1035937876733116456) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825498701855) (lf 16577790056) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768237) (lf 127556637229126) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53328528793625) (lf 702645114417414168) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 1135017069340753972) (lf 1548349) (lf 1548349)) (node (lf 1099008067021611172) (lf 9445804897225986129928) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 1035951069262037088) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 846761396367941658) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407344877742) (lf 8560289133987883630618) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269907) (lf 117660831580246) (lf 1269907) (lf 1269907)) (node (lf 11879702695) (lf 9297996768450533867548) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1062947930162167856) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 1153011673150914596) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590655615122) (lf 1135014320561684532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564851) (lf 864790096044884020) (lf 1564851) (lf 1564851)) (node (lf 1008928926708973726) (lf 1153057309863182440) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 115457138711704186634747966) (lf 17180917840) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954577) (lf 1026906486611935260) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187757) (lf 9298167925027583557696) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076870068535266164902) (lf 90169349013516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195163))) (node (node (node (lf 110511187370119) (lf 3391845) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 963880281621315608) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 1153006175592538138) (lf 1728707) (lf 1728707)) (node (lf 7315726385) (lf 8191147090228696973344) (lf 7315726385) (lf 7315726385))) (node (node (lf 14295670937) (lf 1035935126880305176) (lf 14295670937) (lf 14295670937)) (node (lf 97318524526737) (lf 9371954881531346681884) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108003719927611542) (lf 108857020432435) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955258445950943288) (lf 8560181059691454447664) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805813389) (lf 1144021520621748288) (lf 10805813389) (lf 10805813389)) (node (lf 4362543129) (lf 125357748748388) (lf 4362543129) (lf 4362543129)) (node (lf 17181712606) (lf 9445453616455050592264) (lf 17181712606) (lf 17181712606)) (node (lf 2105473) (lf 130857453863016) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 1026913083681701928) (lf 1335331) (lf 1335331)) (node (lf 139100905906333) (lf 9150593984532266614870) (lf 139100905906333) (lf 139100905906333)) (node (lf 136904835915977) (lf 8560136003903971360780) (lf 136904835915977) (lf 136904835915977)) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 864790094165835828) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 1044933528968298504) (lf 17114341567) (lf 17114341567)) (node (lf 15906726115) (lf 9445777877827245113356) (lf 15906726115) (lf 15906726115))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 8560118009301034107016) (lf 7822176177757792567324) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 127556839325832) (lf 1071955128343183392) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007267) (lf 140748226822176) (lf 2007267) (lf 2007267))) (node (node (lf 14429642887) (lf 878307491728326696) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 9297969753449839362088) (lf 1532083) (lf 1532083)) (node (lf 6107586587) (lf 135805256138832) (lf 6107586587) (lf 6107586587)) (node (lf 17114816731) (lf 130854501072956) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671579287) (lf 1135030264486920288) (lf 10671579287) (lf 10671579287)) (node (lf 4228341787) (lf 9150593962542034059310) (lf 4228341787) (lf 4228341787)) (node (lf 107598678076773038304280612) (lf 1152996279988125704) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358772929))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 1144019868133081152) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241712) (lf 12013633548) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135037413930401964) (lf 8560181047596826542106) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580074636) (lf 9150368772665060474908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15839371404) (lf 1071955128611618852) (lf 15839371404) (lf 15839371404)) (node (lf 8121131109) (lf 8781442902787499622436) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 138551552737404) (lf 1269787) (lf 1269787)) (node (lf 466995) (lf 8265096200508301541416) (lf 466995) (lf 466995)) (node (lf 105785658228184424664186958) (lf 16577822828) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719037) (lf 8560289158177139441734) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10625612834976808796184) (lf 1026904287588679704) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064504349) (lf 8412580091001303466042) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798886) (lf 8559982881516640485388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 1035953268285292644) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197728417) (lf 84670381948954) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449976937) (lf 9445804907121590779930) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161240211) (lf 136352529252472) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 9150449837458353291292) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1153019922709741616) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 130852890460196) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 954870335869190202) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 864793394579767354) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 630578719991365640) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 1153043558988234832) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123705863938201) (lf 1144000076923781148) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399599773) (lf 9372081002112122585152) (lf 103916399599773) (lf 103916399599773)) (node (lf 66527500755045) (lf 9445471633052583362572) (lf 66527500755045) (lf 66527500755045)) (lf 3522845))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 8265096191712208519192) (lf 128104447402121) (lf 128104447402121)) (node (lf 21744091140) (lf 792721503333777440) (lf 21744091140) (lf 21744091140)) (node (lf 8657903697) (lf 9445525687243228184608) (lf 8657903697) (lf 8657903697))) (node (node (lf 954862087519273106) (lf 107213927710748) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 106114751766697) (lf 9298275991627431346204) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120885333) (lf 999907980940656710) (lf 8120885333) (lf 8120885333)) (node (lf 141303956185273) (lf 122057602613296) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 846764701413228684) (lf 125357748936804) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8120639513) (lf 1026943871886327904) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 8191093033839028895752) (lf 6913040483) (lf 6913040483)) (node (lf 8658083961) (lf 140753461313646) (lf 8658083961) (lf 8658083961))) (node (node (lf 15235063971) (lf 95669055520814) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 9372081032898448162936) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835899561) (lf 9445624755439914237964) (lf 136904835899561) (lf 136904835899561)) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 864793392700719162) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 1153019920025387016) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 87971265249306) (lf 1941613) (lf 1941613))) (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 163834346553378) (lf 783720903631814684) (lf 163834346553378) (lf 163834346553378)) (node (lf 745551) (lf 1112485875990003748) (lf 745551) (lf 745551)) (node (lf 2023651) (lf 8707908125872637149216) (lf 2023651) (lf 2023651))) (node (node (lf 1677910025) (lf 1035935127954047016) (lf 1677910025) (lf 1677910025)) (node (lf 93091568025198314593337380) (lf 8412553059507934543912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 135805658841168) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 8781695117560772362300) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966579351) (lf 1135032463510175844) (lf 14966579351) (lf 14966579351)) (node (lf 138001528627387) (lf 8264979113515059462196) (lf 138001528627387) (lf 138001528627387)) (node (lf 134706081112293) (lf 130851011411976) (lf 134706081112293) (lf 134706081112293)) (lf 141303956119745))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 11342766215) (lf 126457260146790) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228420168508112928) (lf 1044933529236733964) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8523735147) (lf 1062934181703188506) (lf 8523735147) (lf 8523735147))) (node (node (lf 11879456905) (lf 107213659177000) (lf 11879456905) (lf 11879456905)) (node (lf 1062952877763625100) (lf 9150395794262824747036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 1112497971423395888) (lf 6375989319) (lf 6375989319)) (node (lf 8389566549) (lf 8707755005684329529380) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404368998033204142098) (lf 1116999921649516590) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 417831) (lf 9150593959243499175976) (lf 417831) (lf 417831)) (node (lf 123710025195679) (lf 17180917811) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513900345131196) (lf 9445777909713082318918) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756967207516209176) (lf 783712106733486108) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311925) (lf 8486457139288823463994) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777063) (lf 87970325725196) (lf 131407277777063) (lf 131407277777063)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3227993) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 774704908015468568) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197630113) (lf 999883785980239898) (lf 141300197630113) (lf 141300197630113)) (node (lf 8657952873) (lf 8191093047033168429088) (lf 8657952873) (lf 8657952873))) (node (node (lf 12147990675) (lf 107213927677976) (lf 12147990675) (lf 12147990675)) (node (lf 1450033) (lf 1117002669220626460) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 12617932860) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 8781650068370359042084) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477261) (lf 109964250579008) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023575) (lf 109964049088576) (lf 2023575) (lf 2023575)) (node (lf 70925010329681) (lf 8781280757807751200776) (lf 70925010329681) (lf 70925010329681)) (node (lf 140204578824415) (lf 1071986461069115472) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677861009) (lf 963857191340261406) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557138589) (lf 1117015866312949856) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500754985) (lf 96766418878476) (lf 66527500754985) (lf 66527500754985)) (lf 3211553))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 9150593950447406153752) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229558850871302) (lf 87968916832288) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 13577380159482921549904) (lf 108862389141536) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1237015) (lf 954870333855924252) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 109962706796574) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120885273) (lf 1071965570347876403) (lf 8120885273) (lf 8120885273)) (node (lf 1121531563521933496) (lf 140749300564016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52231030448159) (lf 139651400097918) (lf 52231030448159) (lf 52231030448159)) (node (lf 16711622837) (lf 1144037462198173792) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 792708306576998408) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 9445795942803289505896) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528894308389) (lf 13423181968) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 135805658841139) (lf 4362592303) (lf 4362592303)) (node (lf 1117020816129425576) (lf 1071933684510752780) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326251))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 126455381098598) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 720650715156185096) (lf 8523341883) (lf 8523341883)) (node (lf 7449976939) (lf 130851279847436) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399556) (lf 3539313) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 8264852999531353325596) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575462789314) (lf 1112511164489383968) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 958563) (lf 1062937480238071840) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 864788446778294416) (lf 1008900885806055464) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1549291054145634328) (lf 1466448) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8523833403) (lf 108864268189756) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805829787) (lf 1008923977362178134) (lf 10805829787) (lf 10805829787)) (node (lf 16711622825) (lf 9150422825756193669166) (lf 16711622825) (lf 16711622825)) (node (lf 6778806309) (lf 8781496930589865377800) (lf 6778806309) (lf 6778806309)) (lf 8658034753))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1116994971833925690) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862583857) (lf 806241099718197260) (lf 70922862583857) (lf 70922862583857)) (node (lf 139104127590605) (lf 8781388854094412939290) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745239175) (lf 3539325) (lf 11745239175) (lf 11745239175)) (node (lf 103915728511117) (lf 954857689472204828) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794253) (lf 11006271524) (lf 1794253) (lf 1794253)) (node (lf 2056371) (lf 9445804910420125663264) (lf 2056371) (lf 2056371))) (node (node (lf 10268893321) (lf 107214464712756) (lf 10268893321) (lf 10268893321)) (node (lf 12416622757) (lf 963880282695057448) (lf 12416622757) (lf 12416622757)) (node (lf 53332690034775) (lf 14898937907) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020102025499227619388) (lf 1071965570347958342) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 35736342749213) (lf 1135043458626453624) (lf 35736342749213) (lf 35736342749213)) (node (lf 9224227824150620029082) (lf 9298023803242437673012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1062977070778040484) (lf 9445777875628221857800) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 1157563659344150720))) (node (node (node (lf 4764917767) (lf 3195211) (lf 4764917767) (lf 4764917767)) (node (lf 15503581351) (lf 1008923973939626070) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 1112519959240359948) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407411994799) (lf 129752707727386) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 792721505079361672) (lf 107215269789760) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468967) (lf 8264979100320919928860) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 16577331248) (lf 6107603027) (lf 6107603027)) (node (lf 16980582645) (lf 1044925280483409956) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 963877534721294388) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515687) (lf 9298275998224501112872) (lf 1515687) (lf 1515687)) (node (lf 122610245099679) (lf 1071984262045827123) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 15570108496) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910169) (lf 954848892573876252) (lf 106113677910169) (lf 106113677910169)) (node (lf 11658900734477227950108) (lf 8265096213702441074752) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9076870068535266394310) (lf 9445453618654073847820) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293453))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678582280) (lf 6862999526919656341528) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602264933327044768) (lf 1071941381091909658) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449747505) (lf 7305703374689027883040) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295474329) (lf 963877532842246168) (lf 14295474329) (lf 14295474329)) (node (lf 1369129474381430824) (lf 9371909845535072895004) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976533143) (lf 1071960072789655603) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 891809488611885104) (lf 2023655) (lf 2023655))) (node (node (lf 10537361549) (lf 1035935129564659776) (lf 10537361549) (lf 10537361549)) (node (lf 3825639449) (lf 116561655726164) (lf 3825639449) (lf 3825639449)) (node (lf 8657838113) (lf 87970057289736) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099733975230) (lf 130856782774366) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8265006124671624773784) (lf 837761899331797032) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103915996946589) (lf 8265105231896812109908) (lf 103915996946589) (lf 103915996946589)) (node (lf 136904835916005) (lf 9445525676248111906828) (lf 136904835916005) (lf 136904835916005)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 837765197866680366) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 98415418146824) (lf 12953575611) (lf 12953575611)) (node (lf 876643) (lf 9445732841830971326476) (lf 876643) (lf 876643))) (node (node (lf 17985404941) (lf 3252619) (lf 17985404941) (lf 17985404941)) (node (lf 8560081976655523119240) (lf 6862945485923151052828) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 1062947929088426016) (lf 128106595147913) (lf 128106595147913)) (node (lf 111830139851395718072385586) (lf 127554087092256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 1144021518340046878) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 900818892795314216) (lf 417827) (lf 417827)) (node (lf 6376087635) (lf 127550328799283) (lf 6376087635) (lf 6376087635)) (node (lf 16980599003) (lf 122058407919676) (lf 16980599003) (lf 16980599003))) (node (node (lf 12819112095) (lf 1135024766928781398) (lf 12819112095) (lf 12819112095)) (node (lf 4228358203) (lf 1008916279371497518) (lf 4228358203) (lf 4228358203)) (node (lf 7852630117) (lf 1044909887320621064) (lf 7852630117) (lf 7852630117)) (lf 141304359002305))) (node (node (node (lf 106501) (lf 3547567) (lf 106501) (lf 106501)) (node (lf 8412526040113757855876) (lf 1008911879311720512) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567457) (lf 98415686582284) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135037413930598604) (lf 8560136011600552755226) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11678122118) (lf 3441023) (lf 11678122118) (lf 11678122118)) (node (lf 130304812884133) (lf 1116987276057837596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 1044933530847346724) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 8191147092427720228900) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393353) (lf 123158389948512) (lf 12416393353) (lf 12416393353)) (node (lf 16443220149) (lf 1117002670025932840) (lf 16443220149) (lf 16443220149)) (node (lf 52232909938719) (lf 15838576691) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224768189) (lf 129755660517446) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 53330676293663) (lf 94568201715736) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026805) (lf 9150593965840568942644) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 6493947545257412608012) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 1117015862554853472) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 891811142845382682) (lf 141300197728441) (lf 141300197728441)) (node (lf 139654017663150) (lf 8707908122574102265882) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1728659) (lf 123158389719136) (lf 1728659) (lf 1728659)) (node (lf 131403519221927) (lf 9371783744745506291740) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 1112518862144634928) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 122056797306916) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952629915) (lf 1144021519816441908) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466535) (lf 109963243782196) (lf 1466535) (lf 1466535)) (node (lf 1144037465621479582) (lf 1153052358504087662) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 115457138711704186634616894) (lf 1044957166320730192) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454623) (lf 1035913685866692636) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187741) (lf 9371954901322555981888) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076870067985174806694) (lf 8560027917512914272268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277083))) (node (node (node (lf 92919001325701) (lf 3457381) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 1008916277895102488) (lf 128104447402149) (lf 128104447402149)) (node (lf 1859779) (lf 738678303241830432) (lf 1859779) (lf 1859779)) (node (lf 8657936465) (lf 8560081971703559094304) (lf 8657936465) (lf 8657936465))) (node (node (lf 14295670941) (lf 1116999920173121560) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783081) (lf 9150611967044938924060) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 108863664291910) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 11811815472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684894365) (lf 116561655914580) (lf 12684894365) (lf 12684894365)) (node (lf 8120705081) (lf 126457260376166) (lf 8120705081) (lf 8120705081)) (node (lf 15101313184) (lf 6493992579054663139336) (lf 15101313184) (lf 15101313184)) (node (lf 70927023841401) (lf 140753058660456) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 303139) (lf 1035920282936459304) (lf 303139) (lf 303139)) (node (lf 7084401006900703232156) (lf 9298276029010826690656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835915945) (lf 891789697402585100) (lf 136904835915945) (lf 136904835915945)) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 109963243552820) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819325103) (lf 1112516660436992008) (lf 12819325103) (lf 12819325103)) (node (lf 16846266603) (lf 8781713105571002810380) (lf 16846266603) (lf 16846266603))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 163831125229602) (lf 8412471988117571960860) (lf 163831125229602) (lf 163831125229602)) (node (lf 127556839325832) (lf 1112519960582537248) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007251) (lf 8560289137286418513952) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 109964250382376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 7084387486198430908456) (lf 1466531) (lf 1466531)) (node (lf 8255135771) (lf 129754385449040) (lf 8255135771) (lf 8255135771)) (node (lf 17114816699) (lf 140750105870396) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218076311) (lf 1144037463741677664) (lf 122606218076311) (lf 122606218076311)) (node (lf 8254873627) (lf 9298276001523035996206) (lf 8254873627) (lf 8254873627)) (node (lf 130307766132963) (lf 122054918258696) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751841))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 6912598055) (lf 116561655496788) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 9396215820) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9298226494919463764140) (lf 8707755000186771390490) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805715085) (lf 107212585435160) (lf 10805715085) (lf 10805715085)) (node (lf 1062952877965025444) (lf 6862999529118679597084) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465223) (lf 1112519960850972708) (lf 5436465223) (lf 5436465223)) (node (lf 8121131093) (lf 891802891542118436) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 878300895061114926) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 9150539916047970631720) (lf 516153) (lf 516153)) (node (lf 105784551419033653416149022) (lf 15972810803) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 8707863110767084290118) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625756950164884652056) (lf 711654512695427100) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860085) (lf 1008916280176803898) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777123) (lf 9445426597056309575692) (lf 131407277777123) (lf 131407277777123)) (lf 3227913))) (node (node (node (lf 1630343) (lf 3293521) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 1117018061578109028) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115288670369) (lf 10335182874) (lf 106115288670369) (lf 106115288670369)) (node (lf 8657952877) (lf 6493992592248802672672) (lf 8657952877) (lf 8657952877))) (node (node (lf 10537345171) (lf 138551552508028) (lf 10537345171) (lf 10537345171)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 696403) (lf 1153057306105086000) (lf 696403) (lf 696403)) (node (lf 16443547829) (lf 140748495257636) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 1035935129162006586) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 109963646435386) (lf 2023615) (lf 2023615)) (node (lf 6510338129) (lf 76974940848136) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 1062977062656868432) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677893777) (lf 756691608480841758) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021037) (lf 1008922878186094676) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273498665) (lf 6936768482219049484300) (lf 57731273498665) (lf 57731273498665)) (lf 3359007))) (node (node (node (lf 110511187435657) (lf 3457383) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222821) (lf 9150539907251877609496) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 846764694902824992) (lf 1630279) (lf 1630279)) (node (lf 8657903665) (lf 103364830920736) (lf 8657903665) (lf 8657903665))) (node (node (lf 954862087250788484) (lf 878297595318222876) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 97318390276241) (lf 9372062967922403770396) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839167513) (lf 1044943977214443590) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284712) (lf 127555160834096) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1302559) (lf 126457260564582) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 1035951071141085280) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 8560027915313891016712) (lf 15504023779) (lf 15504023779)) (node (lf 8658083937) (lf 8781695136252470034526) (lf 8658083937) (lf 8658083937))) (node (node (lf 15235080355) (lf 98967590404148) (lf 15235080355) (lf 15235080355)) (node (lf 9298010295745849426076) (lf 16576544819) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108474212521) (lf 9395896332) (lf 128108474212521) (lf 128108474212521)) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 109963646206010) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 1153057303420731400) (lf 17114325167) (lf 17114325167)) (node (lf 7315742821) (lf 8560009910810986151962) (lf 7315742821) (lf 7315742821))) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1342130966965370914) (lf 810742501396086812) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876623) (lf 891811143516471332) (lf 876623) (lf 876623)) (node (lf 2023635) (lf 8781695102167609573408) (lf 2023635) (lf 2023635))) (node (node (lf 31338296188937) (lf 1116999921246863400) (lf 31338296188937) (lf 31338296188937)) (node (lf 11363716799950966136882) (lf 9150422822457658785832) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569883) (lf 140746078945331) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 13288210502) (lf 2072701) (lf 2072701))) (node (node (lf 14966841503) (lf 1144039662764933220) (lf 14966841503) (lf 14966841503)) (node (lf 138001394393243) (lf 9150422829054728552500) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307766132901) (lf 140746616209416) (lf 130307766132901) (lf 130307766132901)) (lf 1157564759124410592))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 136352864796792) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 1112516660705427468) (lf 106115691421873) (lf 106115691421873)) (node (lf 8523735143) (lf 1071941381092147226) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 13087637648) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 9297969746852769595420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 98418102501424) (lf 7449731143) (lf 7449731143)) (node (lf 8389566517) (lf 8781541981979301953572) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426501156891) (lf 1135014320159031342) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 516135) (lf 8486529186987256873000) (lf 516135) (lf 516135)) (node (lf 140202833862871) (lf 17181335680) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606975676) (lf 8781713137456840015942) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88521357631641) (lf 810733704497758236) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311901) (lf 9150539925943575281722) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108608413863) (lf 8191075021639542636556) (lf 128108608413863) (lf 128108608413863)) (lf 3178765))) (node (node (node (lf 1188963496369373188) (lf 3277145) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 31339370061833) (lf 7084252369413516525592) (lf 31339370061833) (lf 31339370061833)) (node (lf 7121298999747529801888) (lf 1112511164086730778) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449944145) (lf 8560027928508030550048) (lf 7449944145) (lf 7449944145))) (node (node (lf 14295474323) (lf 878300893584719896) (lf 14295474323) (lf 14295474323)) (node (lf 35737416622121) (lf 1135017067730141212) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376054855) (lf 16577429564) (lf 6376054855) (lf 6376054855)) (node (lf 974951) (lf 8781695104366632828964) (lf 974951) (lf 974951))) (node (node (lf 1279055281669775386) (lf 954870336271843392) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 9076653869361316282518) (lf 1008911881190768704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332689952801) (lf 9445363544462503018504) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204578824383) (lf 1153051255569743952) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123705863905425) (lf 1008893187614048286) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472885) (lf 1135030264822464608) (lf 139101174472885) (lf 139101174472885)) (node (lf 8121032805) (lf 8191147079233580695564) (lf 8121032805) (lf 8121032805)) (lf 3244321))) (node (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 9298167903037351002136) (lf 128105521160357) (lf 128105521160357)) (node (lf 1468229559387742214) (lf 135800424103968) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13577380159482921549872) (lf 8560181050895361425440) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 2080579607) (lf 963877533110681628) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 8264925058224903012382) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120967253) (lf 1071965570952183878) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 8560289146082511536176) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10551816850933027127318) (lf 963886881576763476) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12953526441) (lf 1144050656337707128) (lf 12953526441) (lf 12953526441)) (node (lf 15772442787) (lf 96766150443016) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590849) (lf 9445804950002544263272) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10773132748219717271556) (lf 116559776448596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4362592287) (lf 140754065293363) (lf 4362592287) (lf 4362592287)) (node (lf 1049465172316979368) (lf 1152998479011381260) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p35125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117c57d8b65081a1b743a581830fb322cc43487d8a207002c14e5101858205dc85650ff878a04fc7cf881ca173056485c40658eae019287ec87d0f7143ee01785891fa143e60908000a1ef156c87ac121036d1ede0cd90a480cb1e8c3cf838308be067c16c854f095e193a031c88f0f6e0006032800100c543ce1aa845e9fcf041c7f350f18f461e7c1c1845ea1df1ba408984eca1db227441850eb84760b6a874c3150749439e3e5889d0fb543961c4835ea1c7012c05a80ae8fc720943f150e1a1be12c2823c6e9208d437e30d86190d5d43760c89090a1b710ac0dc50c1a1820e443fc87cf027d4366845835f0dea1e9a86bc22b064e0d7a86ad0d31e4e130479050d3897612e479c50918ad64242868c7610a9d433e3ab864ea19b1e8c2a787a50e1e432e3638742a1931c441d250c788de1aba862c55b024206f285ec163217a027240fc89f103d41a683487f2a1870e0422f50c1893e42ba43ccfd510f142fe097835ea17b129c0a650bb825601fa410c87d104142e61c883c48f9320943e450b78ea6193a85ac87d0fc142ce2a8851921631ba427650af87220a6a856c0b1215702cc02580c6a153012c05a80aca14f012c05d80aca14b0334851c51d02994286013808ca13f1ba43728552a13b129c84dc6e90dca152a84cc34f0d56172284bc5bb0c99425613e80828de71bcc3575093804e01823e7c87d0f9d42463ab854ea11f1cbc39a86aea11b12a42dd864a85fb0a8417e508b8892116c1af5089894a421e18c83170045421612b81fea10741dc05950818aca3a3283fc13100fd201e4338806a0fb1d5c3cf45598ab241f42ab8f68a0fb3d342acc5590ac63d1283dc4b3014541e6144812f010541de0c5818f06bd41d611a8f82a0e70e140995071821e13aa807c6e50836403a3b3c6e50ecd41be1c38292a0db1c0c36e87710c861d321d1c315074541ae0f787e6a0d322743d9484f909e128a833d04b10a541960179063811a4186262905f8f92209442c43a388320e8a82ec41508c11bee37186fa9fc31b8c7f0505b811a1f0c0309059911e1eda817d02f11513ede3718fb6a023404418f505787123eda1ccc30d026e0e6282ac30d0731414e4139051915622a2827c35508cd41360eb8464a097227c41950499f3e1efa821c02f2086022a7f0c5f91fc1411e26484eca08b0234821c4730f92209441d482d905a20bc453480d912e203240dc8ab103541061e98ffea07f08fc2e5503d8b2e1aba81dd027063d402e3718387201540e637185f50df140de33d86710cca3d7281ac6e3201540ce352873e9027107c326481184c60d0440987ea8f631ec4408431f86160c7a818c6e50e161d8a817c8ab11211fc644287f0a05b20ac44ac897112940ae367873ea0531fc44428898a04f202c4495025836e1f0444f87dca0471b4c39f50218da61c2c39f501f8f6220b280ec41508cd406e7228e0302ae3a3a80cc5770b4921de4428876a02f1b8c3649013068e1be280ac6e30d9a0df437c50138aee172a808c82910172294405500f8e2e1d9a7d4cfa90641403641587ef912e1fba438c8ab10e1402e36386f89107221444150098d4e0d7a803c70b0d5d4016385873b05521cfa801c3150dca1c5c357433386260cca800c87111561faa3a2c1f304951d063a286930e813ffe18a871107513ff6374810b099213aa7fdc6e30d9229da7fcc31507453fde3718ff696671b443a145ad8dc62cca2d3c6e7048615f42e444698b4e1a542d6446588d20d142324ff7870e1b2c37e4ff5979e1e1c5f84ff3819a05327f8c6d50b493fbe3ca84150ecd3fb61c282929fd705b47f4c03901393f9e1c081c702653f9622c844706bd21ee15884b30076027a42dc87b106b223c41a46ff87061bfa40bc833113e216a401c2cb0682200c44b8816891711ac2454fe38dc63f861c386fe9fbf0dfc1c281e89fbb1a4c35284da96770a8c04f4b398dba102c3a882cb116220164428804966f0e1453ec10b026529ee18c810d1f390a5611f85cc851f0a3c1a3829494ef0e1c37e4a7594ea29dc53d84f314f92cd61c486fe96670e2437e4a7994f22cec59e84f3166d29e653c8b3909ea2cd253cc4f909fe2cca53aca7314f213d453a4a7389f213fc5394fdb8d921bda7ecc1130a92108427586a50ecd3f5e05680af010201fc089841d070a3e727eac89d0fe53f4e2c4802b08e93f4604687ad8f861eb441a84749f9f0ddc2314fcd8b2211d27e5c591006211d23fdc243048219323d7c7af0ff53f2630984b09f8f00c423a82031f8b20e43f4c8670fd13f0e28c86ae9f83227c3fa4fbf8a3a12c23f3c02d0fce02327dec03104ae3eee02280609f73183416282989f6f1b1c37d4fb5806209642c682009f670a1c0404fb1870a0a327d7c38108cd3eb64528888907b227441e4fab8fca227c3da4fa986822024409c8ab10253e9e13c80809f4b1fcc44e87be81c7108438580e29f47127c14c4fa182520d7a7cfc89d0f951f9e10087c3111e1f9a071c6e50a861e343b340d781ae038c0114f9d8dce08fc1af4f9b88361c5c1d34f998412086c0114f9787fe06bc21d4f95870207740994f938dca19247c8c2470b9d2d162e985e116893e3e11f85c89f1b174c2ba85949f17042c2754f89850a09cc1af4f8780b212327c2c363075e10d27c1c5750b693e0610282130045) (ReplayFast.packedGroup 6 0x1ff23e9c8250fa5211644f88448fcb227c3f2486d910a21ba433c8a51111218645288a290bf229443647ff91561ffa3ebc8ab0fad208e433882290bb21f442f400d911e0032426c88f10b9210644788408f5722743d547a9913a1ea2425c89d10c11a3e446868e9093222c34744a39096128a423c8490945211642384a2902b213425147ab908a128a1a0c815068100363d5800c8f531ea400650578dc6415a836c40b20d940fe373903ea0e3133c8385039870e40e280bc5e7202d404e37390129fdf1b947f74fd98dca3f6259ac6e316693f6e3718fda8dff1b8c37f4a778dc629da14ac6e705291236235848c890f11ac2434f8788d63e1a3b1c6e50ec50eae18a83aa87530c541d4476b8dca1daa3b2c6e50ec9134e23684d28dfb1b8c37e46f98dc61be237bc6e30ded1da637287688b971b9c2e54f918dce3e422e7c6e70b9d171e37385c69f1f1b9c7c745c98dce17222e6c6e70b99122623584888b0311bc2c041f9862e07e27c5c6e91f1513a637484e889e31ba427844eb8dd213aa277c6e909dd426635090989ff717d47fd51158b8a092a889c35f025a0c9c078510da0961ed2881c27b045143fe1668744a1ab0b341af50cd85aa19323e0c89f0f813d060958f40a18300f411450b3805e16447e847c18f820232800c04d200140de2d785fea003013c1af4f419e8203ca7efd09300be0dc44084fad913e1f040474f41802e01f2785d00104c5386e019809c8f7b13dc02f4087904a1ef2042c085001e021a57dc045212521a6022911c80cb01944348f0c91530d043478fad102921a625b86731e151f8613f835e845f0c6c15d8227845e004c11340fd80aa0b5c057406580ca03f43f08868912f1b3c3a1486981fa3c7a419c19506bd1f8625e8f448fb7002c0a047cb8fba227c41984708ce300bc7e84181a1aa12f425f8f5281fb12dc25c86731e6d01960c08065032203f47a084b7097e40dc3a090b301620b64056800f002e0b7450582bb217a3fe451488b30ce2444a07ec18100ca0644056805300aa02c407e88970ad644e425f8d1b1eba3474845866d1eb243342b5908b03d21d6c3aa835f21b23f7c1c487430d2a1b3c7c885fc81fb01940c084b7222a44e2032c8a903022bec0328155225a4542032cafb01fa05dc0cd80650aaa3a04215849d1c720e4409f87cb113a1f6c0dc406595f6452407e817703360b74032871f0fc210ac71c886921fd1f8624e91031c360b8c86040fd81fa452457d818105ba44642aa90a9221a10ac3f08f1ea21b42a48868e7aa23302b4007801701620b643ab80650a9e146c8658b3308be0e041bb80f69c6f05d44dd40fda2921d5c31d876d03020b7471b842b01f938de57d8e8096cb0a241af4afb896e450a07ec525057626ec0ba819b01620b6407e48198f5e1f42276c341105e20620c0c8a909da02dc0c881a30a4a0b743b6856b16ca2bec78f84bf1c6e1d5c84884af0a3a146c15d91211ff2432c0eb81dd15022acc52e8aa101fe101436e8180a1971e8c86587a49c6f12fc7a54b6589da15ac05b819105ba12dc33984c322724244257851d057644847fc8e3689db13b4454cf41096e3d243388f4c89db451425b84ed22a2066c5b244ed89da15548a288a9016a4432881d1031c35443625b8e8108561f823e6c89f0f9943f628e87f5819a054a3f0c4b71b1a1fd409082e1037a000487e87e08feb12dc24f8d8d008a04840de87dd0fc2227c43e87f50f724432454c2dd018e22a40cd80a902ea0aec54e82e1151a01e455248a989da451425b91490eae12fc3b6852505ba42b416c82bb11523a0421580fd15621e6c55148a985ba0aec3b685251d0210ac07e8a8115662a8c36e840d0ea21e7422f88a9155e0d841bf88ab0d662a3444885e50dd913b68a4875705ba0194276819d0152193c32884af0c361b9c88c854aa2a33a040ac8e3889db452416e80650eae153c2a884af0a32146c37491210e861b1c3d2845f069213b25b2cb651d01453e00e80f6a29b0dfc22f514b89fe2aba8a4d145097e12dc7a551478c0618042bb85ce96430b8459051459e3e450e3398f2ea2830b0412682e6a27f124c2ff5037a06e3d8289ec02f0f5a023a89dc037050208ba71bce3707222d627a0d13b1e4a19ec7a0513b8ce219cc7945139a2723c9425d8f3ea273196c3398f26a25b14740cd912ca26f37ac89ace7702ae38b2899c7b52263227c3e0512f99ba337c1af511f842a0a3a882c02722093e6e88f808a8fb30c547cd41818ea21f640c0512d829a44ae00b80aca25338040ad8e42a1db1c543b347f3a1da1fca893c34505b544960259123806a01f2890c75905b2193a1d3c31508320e9a88fc7c1113e1ed488ec12100bd446e88d815d02b236ca88dcdbd02b6387288cd1190e85194e351861b0b96194a88cc69709d9445e18a83a6a22b064444b50b3a1663d22889c3911c7942ce3908f4d112f02b4029856b0eae42cc86e4875912e21d257dcdf702aa056c57d5111864e0892887c4c90d5d443614c800500bd442e13e9109825e01f2883c6f50f4144161308fba911322243475103872243fe24e90fea14b440c0a0509f8072059c06680f896cb05540ac8afba14a38e2459c3911c8121a61c88e388e97006411443a58032089207ec175026a1474066909f0aa6054c18a83a50d4a1c0427680fd0692)) (q (ReplayFast.packedGroup 6 0x12a431c4fef8e1614fc7f752c78046421c120835ea58b403421d470d8e1a1c3c25852c3871204ca960c40b0e994afe007801904594af616c818f01614aee162829a913f123c028889ea5731e943d186c714ed4ade0d081c1256b015c05752b38e061d32958c3bd063d4abe1ff8436874f051c1d352ad8c2618d2904c70b0ecd3f363e19131106a3f349048474a55700b404652a98eae194230bc4d30c2d2cee01d8b3aa49307c411b8298a41301143da883f00be018423e83712411217e9248ff28b2b098c42f859483d302fc0c881e8a54f12bc31952a59f1a217e42f87eca547014c7f252a18db640b421a529f82ce3fca943c565250e447294ec6eb0bf94a460139290a53721a4943d28709894a660b081891fe54a5e37185fca52b06440565293858202c2948c08d251b44c4946928f90a61312946c0450f7e1f0c41e905900be13ec23d528b88ba0c1a944c0c51fd54a1e0438858a4f749ec23e528584ba1f9a100c1ef0401475625b80270f824752941c84110a94a0630982d501fa476431951d5808a1ed441f91d4a0bf417c046527f83223e1293ec1910a9d49ee2eb8fbaa12b04bc84a50e188d6438293cc5bf06bd49de0619182a4eb184c3275069a0d2000292dc6d724b53eae12e8faaa4e709f41368f8124e3032c1af526fa46a0ba40839124a4db11d4935c83910761fa4043820100120182934c0072239465e8cb8140a4cf02e48c151178e22445a7d5c0290b1647d47d582009f6b00c47da4fc59f8a08028eec4bf23b9499686a9263833a02b2930c6170c65497e2bb86aea4bb2104423525b843e0cca92cc6091089495e3ab864aa4ab42a420e90e2a4a7067c85452518c120a628fbc15123ee0532442c05109162214244524f86d21b6a926c35905b5492e3f98474a49310640a85247833642a2922c8610e49490e06192418556027a91fc7570aa53e0e05c8f82a47b13cc23d523b848615f40fc5235809602f486a888f246948e618d81fea46f0d7c91ac12f2249205e08984ee8a0f11cc40b850696cb09d45b252338a2613043d55223809602f49119142a1ab02b486a80aea463134c357522f882e43a2916c1ed1f7148ae16b82d906bd450e02580bd228548a627b81b6a44f0674912c19f06bd488e05680af025e049c86ac41d21a93e9e01b804b017a3e9a910c4cf2161487e1ca829ca2db21a402284bd09be45b290ec4b102a21c64874521b82ee02ca90cc0cf09c2134a90bc20f00454856064813ca4270d140d0521182f6144c09e520f8c1a0a62906c05300aa0d7a8a2c4bf2289482e0cc8832a41308d478586dea40f04bc8005205803208aa901c46b1f914806093835ea3ff016c1af51fd960a17945b851fb883243a28fcc6131f7d47de20c8824a3eb09747dd51f386f604ca1cbc03901450e561ca8397115145ce2599172a3e312cc158803b01453ed67da87e9107246328f7c4b3018a0aac05051d18d9a47428c0c037230147b607886d901e547ae38883a6a3d3064485351e7817603f483b90a6a3cb00bc2c68fd08c2f185c30a86aea3c703c407986d90665478626f847aa3bf160c23a51dd8c1a21128edc5c90d5213aa8ecd0130c99475e1268060a3ab11f42ed8afaa3a7184c84b51d186fa1bea8e7c01d045146c68d88afaa39b009c12b90a10f8e1f0c3f49059106a424c00084730012046426a80fb83fe0c6c07ac0fb002203d28e5c257239342848999092a38f00243f351c5804e09748c6910d2125470e28f86aea38344cc04651bf817e3e1416a80fd031e062c83b8f89237b115c18251bb8aea08d42da86c110e6217c2ca51b9830e45728dbc417104944168d89104a36b184c1528632a3673ef48d8d133214146be39986aea35b02447d28fb8a3571ea48c8447f89ee11fa8d4c64d234f16bc23e51a58f4e1e94385876aa34702bc0e080b2a07b167481e51a18b2a21b4424519f8f161cfa8cecfa50531466e056805306bd466626484eaa32f1f3c25151958c2618ca8c9c277060d3e860988fa0a3231efc045518f907a20c28c6c58d08e9462e2cf8632a3131f0c82c8fbaa30f1b4439f5185907a1eca8c1c03b0546026a8c0c28100f94246848875722c145fe3d78298a2fb1d5c2a5517b86be45e60868111004545de0f78298890f16ec243517581823faa8b9c0b71fd545c60288022a2df443423a516d8f6620f423d5169a2d20a628b5d00100f945a63fe884ea2cf0a8c8b2c27b060d458e0178090a2c312bc325459983ea16628afc5e100c145760b08ff2a2b71c6c058915985a243a28abc057058202ca8aac1f30045454e22e8304a2931d5c3d15113807a444a8a2c5b108f9450e01b827900f944e6013808aa25b015c88c51238256448a88cc0bf21a70b5405750c9805e11ca83ccf89060941d60c6835e9fbf00bc0464fd7824a04b41af45998b3216dc2c04f85817e3e0e16a80b094e7015c05948ab8b7a092a452c717083643a2451c01d01e1227e2dd848a913b18243d5488f84e20a0c1af488d80ae02b2445c009053122260138fde910b012c7eb46538d36194a43ec61b216d21be01a90788dbf1b7c83a474f8a0a29ca376c6df1f0516d636f85b48db71b6c37646dd8dba1d3a3a8c6dd0ea11d3636e874c863b0c2c18e432186160c82417c3fb1f09209618a90c88303060425b90d28fab20bc3ea47fd904a) (ReplayFast.packedGroup 6 0xc48c6540f805246328c5c2a523154fd625993f4a79f104c9e753c38ba64f0a9acc03526b14ece1b493b2a6b700dc9ad50bd816e42f29b1c0c526c54e9e20393a694eb1b2c53a46df8bae1b7a9d8c3df2761415e3cb90568b3318642cc50718dd241c281cc6c9207150361958226a817183414e54098c1a4ffaa03c60d280b02347d2829c98c3314432f8c60a0cf419c23a54038f8e18349b254018c1a1ebc9ff4203805e080a9ffc30d061e0a7263bc15702b631da101c08d0f8e1fa4101536f821613949b751ab86220c3c01791aa9027204c32553fd8aee17ac7c75361807a4d82101c30f061600b410141418282319a9dec7af27794216187830b21094fee187830b005a07fa9fcc30d0616057421583c2a5e7011497953f7896e4cfa9fac2b3013d4fce0b98e1a81b7082406d53f18c2619329f7c55b09be12f429b50bb806a42ea9f6c3890df54fae0c78b649e8300d47a053e989764c229f3c0d900454f967c48306a7c700ac7e8530389724c0a9f0c03f22394a160f7858d2509431e23690c6a7bf0ac431b53dd8172434a9edc6731e194f660b387b6936726cc27e8a46a52312dc94851598a4202c48ac93caa533147494c53d790aa4c229eac04523c14f4e05f93329f8b3f1423a53d1809602f48695189a31202329e7c1c726314f361eb91b6a04f4ecc813924ea32f0e443069196a79703340a5515588d6016c8aa51e1897a47829e4c769201e10541fa47278e0a1c9a9e3c6bb0e0a188439253c58d860c7a89bd11b226d4f0e11b86410dd94f0635a85e3277f0dcc36d53bd8f8e02329ddc81b10114ee6195822ca5430dac2f286b90f0e4a8231cc6cb0c714ede35985e50db54ed635f831e886f0dbc35983b30e0a10dc4168724a7671ae418e53b186ee4ebe3698332a75b1e641c18fb6a7571b1c37b53a9883e1da2957c4170c9d414e828874c9fab414c95747db9faa3e7c14d829709421f6a9d3c7070db94e8e36693a2a74b104c23152c586d64b1413153a386fa1bf29d0c37d0d9a0cca9cfc15b072202441e3939d90421f129cdc2c106094e663f78262908f20d4423539788d611b498b5395919e008a9c9c78b1f6d41761c1879320b942f60c3912b21794e4620e807f01024b64097823b06bd4e3e0aa8ff2a71b1b2c2d6475b8eb6064c2a7538b87c211929c4c037064609f4112538783de3ee29c2c5bf0e894e0e28c854aa703015c011537f82ce3fa29bec03b055a028a95dc60d2575425601b9094a6f707e4011537980a202029bbc39105394dd616a80b925694dce2568022a6e30b5495a515d819a457428f936fa3da136c079536d801e026a3a5c00f0e9547d601491f4a6d7014424553698aee171a7ddc0451f7646148a2536780960a0c138907701551f463e893658f5e0a729b1c171054e026a0c2c0d1030a05329b0c32b04494d7e0b487b6a6bb05bc22a83f8a6b709b40f98224a6b3032c09380f6a6af168c2cd86aea6ab07640e2888ca6a702cc0e680aea54f129c9535351861a1014276534f87c61d029a6c0570b82122a93dc02b10a6214442a904b107a416493d8474a697167c9a4c4b3102b0ac48ca44a38c120e4425188150f9e1ebc0a0800b25a14d1e25982b301414d160158472a687158c2625341a4921bb299fc04508f94cf612b8060a677044c27553398b3e18c299bc0d509a54cd605b933383222232824d04901154cc67c4835f265f112c17f532d8e6e18c2995c44b23254ca624f8299053a0b0417084030166200c0bb836b037547fe02c91fea64f041c2a65325803a004c07b514f807a453c1165323812e0aea990c07702654c7e8748150a63b11ac258531b80ae122298cc38108c54c5e08590b0a62b0d541a281329f0f17c48398b371f0d4c4e4e889c709ea2722988c00f24094c3e4e884ff13954c3617c8464a3f705448fd814ca61712dc984c56509894c1e01e80f7260b007411553038abe1312980c15501e9018e03187c2a5ff093400040eb891642c206dc0eb01b6008a97ec4eb0e9d2d560f984ab006e013c0114b4d96aa2d3454f83af15452d365aa83b1076a2d325f6cbed165e176459652fb854a4ab297ccb6d0bbe2dc297bc4b925eb155c262528f8b76015c5b1c4eb09192d565508b4b07762d525add28f1bb12d4e97a8b6316a60ebc5ad52f5a5ea2d541db8b4ca5eb0ecc1de8b4aa2df00ac8b792f2820b04240828022a5e700ac02f52f18bca27b2977c10f00454bb625785b70c994bae2e0848c9b9f04340114bdb9b9e16447084a718e064acc3938861115929b65368bdb14de13e45384bdb89fa13ec5ee4a6d97b229b42828bda97770f041da8bbaa5d3419c23852e7895e4b96253862ea49f1ae492752e38f62229a970c8951101411640d88a097db17942ed8be497d700bc8224be98dce1b943254be7807a03c253ac5ed0df91d3e53a874f17ce13ec27b8bea97cf2fa42808bec8e9f140c3a784fd17cd49c601e80f501e60c4c93852dfa002020a96ed2dd0bc217945f152dd965e177c595528f89be377a3e0c7c10abe4a3a3e0c02f0f814b6e20e82daa5b30444083807e9f6301fc040823b1f61490e0199242a5af114418141898a3a06242a652d589663fa2969c12f064a03c2968c60905394b3e017905ea59b011423d52cb8cb23b7a921c4b324854b2634986fa8c7317e453b46318c62))) (q (q (ReplayFast.packedGroup 6 0x2fee0258bf7817642ea071c0e31743160c3384b9f861a0c3c0179404969712bc31b40e381c64a9c318871f16962d8c186830b005e336c04687c710460f1c0ad91b918ad2d8e0178cdb198632049fc939d01192d2e68280e30c621cdc661867b1a792b3e3fe885894f7126c2454a67832202c2419c323044d038e18480e302224cc21d3c6d70665085e1f881650755080e83b919a82230b5430990cd21a6193c180830301620444210837f1f39038e05f8c810406299c10180e30c621c7c6734203842e080c1d385a30b36160c419913c874f29ec1d6821701c6080c0fd8b4b05ba0c349538631044e0e9c398873707d60f4c1ef901505a24e3c5658a8f0eca17945674a7b842e080c17883a70b46166c059803f235620cea11938f0a4250c21d3d2a7271e50ba10bc0e31a6e02a45a580e3014a50a41018217106606640ca8a7b05fe112c1d3830906be2fec5fe865f17ed29ee184827704d60bec10c940706be1cdc5ff483398c2319a10bc0a9040618c464986310e6e02a45a580e3014a50a410180bf04ee09ac17d900b042e10840cc819f18ce31446368c5d0ae215a43a48ff4842f18c439b8216866b1ba4089835e842f05dc18493bd17fe20ca071cb4b05aa184c866942d0c260b543278203066a038c17f8a670c62089c3c7940081c7184c16a864f084202948668309061a0c2c13b82fb1f3a29ec0ca81071ff2038c10c89411f31038e31891b501c61294103821700450cd630982d50c9e10845f48203066a0bfc2259297279218c42c18b63032a508c89e4b63861220161af83a783e64d8219ac61305aa193c2108177219a080c18482771f3a06549de4203817e2d2ca0c8203191230149428c6e84072d2ca0c8d47066a30641018cb30b0629cca0a8b9f181a343c12e8ca0840750645a583351832080c6a380bf100a0bfc22983a6900b2d2c6a38335014a50a4a0c8c19017e080c40286310b0631840ca819b049a0bec9fe94070dae16a43548b63173f00bca0a8c0d1a1e3eec67643a7805e0e9a402cc19005e1cdc1d3cd2728550cd66a380bf1696184c8669417066a02cc00b803f00aa015c8d5901302aa31dc0ae92a7029a313219ad4170c26351c32790cd0c762d2c16e8335067a0cec186830b014a1084a1282ff074e15dc2d486930d9e1b2436b90e9173e2e045d08b0b276e0b2c4028898874f0c341858631074e5072a12d41905f608fc1488379070a038c3188a678b06509489e40e388420c34185882501c62e6453381b31739505e30990cd1a8e2d2ca0b942d816600fc02a80572356404c953938ea82f184c6a3864f16961084a0b82ff08a64a5c9e487670c62507e34986a30b51505e3098d470c9e108486680bf1696506417d823f05220d241bc929703424f24a03c3f1028e0fe29e4c73724114a5e0bb819b2779351e5a59419005e0b0416a80a9183232cc2c1860d283d32ce01792a72859306660c8d47250a32ca5fcc6e7252d2d2e1848b4b17f24cc6a0c8311061e00bc04687c70f7e1ebc3d49417256a50249e44203805e080a63cc16f1fae07925ffcbf717fa198c5ff4bf985aa184c5f490d30c9e0c04058811108423e225a5d41906220c3c01780bf1696301404687c70f7e1ebc3d493ff281231e25a5cbf91696167c318871f2662339aa00c0bf01520bfc1bb93a499cf0c34185802f284a022c3e387af104650241e38ce6a663167c318827b044e1b4c16a86130c9e0bfc385878f0e7d2d2e5fc802f1696080e998815d011a080c3e3940119654cc6186830f005e501c6734d37805e509469b4b4b97f20b545a580b3007e50948d54b4b8c2643342de82d50c9e2fa4210817706120c3418593bd033606541af8f8905fe3f941bb900f1695324e11383df05fd2fe605f941906220c34187802f17f2301404687c70f7e1ebc3d49409053a31e60228c930c0a31e4806c5bb21992fe6806933117f250be8d5803f01654f2667e804518312fe6184938f28461484953851f17f240f2998d331201a02fc9e4873708a618c417f85f504e61e84372942ea79300bc6938d3781161f1c3d794091a6d349e0aa9423033634dc6828d3d1a4e4f242b885690e922df2998d00d0612184c8668be90c9e16f4a1780b3002e00fc02991ab26620554a11841b029550be184817708424ef40ca9330a77b0c44186802f2846022c3df8f9f0276315a806c0bf05820b5405493bc959f0cd419e833b061a2b3c5478ac104c61de48068434a77b4ef4a1784af1a6e00bca1653bd861a0c3c01793bd192550be017942f0c6618d42cb859d0e6234dca1594318612508c9c78bf9238550be01784a71a6e50b69c7942b811650043e3538fa71e508aa14c311061a00bc0ab808b0f7e509e7cf921b02752a7e180830306fe0a421d3c30b0c621c449d880b3284a0e9c54f542582ba336aa11c15718ad5086900916a9b9f012c44780731b9d507e186830f24960a7aa0ed3b11695506e0939124a83302f402580af282f0b04186830f005e02347d28296a82b0c3c185865f1f8e32b2101c02f01161f1c411830d0616080c1e385830e3e18c29dec60d277a0a7a9b7c0bd015d043e087936e9f8b00c47e2515d82c245729b3c0bb26cd4f2681893c8a5430b9495044378efe10daa09c02b223942160149084a04f0da4813475b8ad61d6a9dbc77b276d4b4e01a92d2a823) (ReplayFast.packedGroup 6 0x507404f4cd18066012ca2b908719aa33442569256a8b3137c428884b2829515e05a925324c62d92a2ac313062e08aaa1dc4b709723baa9f7c2ad27ad48fe18c831301ed379e92a81a1215126ce7488ef91bc62d6c9f7923f04ea0a24a1d8033016a012c85492551bce01ec2fc94370ade293c4679087066a26ca9f7cb5b27de514a9f9d3f3056d4fbe92a90a9009602d4019807d020e03f49f7510b806602d4025910b02ce42247f4543b9df248fca1d94538cce3dc2a1fc4bb096e3cfaa1dcde7016a498c9298033009650ec5b2807b0d5a1a6484390b109b6233445b84f7119550ee05a80fd24c6494c019804b00fa4fbe0978d3106bd4f5e0b9809aa47f12446f3c033016a012c9fd88c9210d377e41a93d69baf00d409380cb01e52d6e5ad8e049b9309f4136835e9b73160ca234b5b9bc619cc6ec8db916b637247e5883510aa4c2a6d7c2c128712d6e3048673287e36bc160943b0502378c3398dd9096e36e461382d705b21594262885310a23f04422883d0a1a51143378de7111611ec26e923f16b536bea1d82811bc619cc6ec84b71b72012c2b284c510a2216442587e30cde19646f38de5016650640bb8daf28a6128430293ef0c9e1d5c6ef4daf85020c9c09786f50716108c22781b91bae05540ac8be7019a36baa29cc27241636bc62692271bbd51460b48150a88b02a4a19910b2889513e26f9414a89b041c1af544b864e2f9aa23c22b04520cac15d543b8ce650ea7d1cc5110a13c1609380cb022d39c60bd94309bc7012c2358f051bc602d401990e3210e2214160848f288e512c7598f011ce200c42c685651f4611d2a25d0e3009611ac0199087016a2214247944728853e8e41c88350f5e215426281ef1f45511e339866b05823ac4a20cfcb10721ebca1cc60922ed3c166f194471df2511c235938f27f6123c05a8f0528724b6e33586591e053c1685490e3288e510405a846b271e4fec2479255006e012c2b781a106920d64089810d2836049c96d848d004649cc10380f70c92026c7ee8a7502e62ccc3cf866b0cde3c12a20c46b271e00dca2054498cce19e47bd54478ce611ac9c793fb091e510aa22d41b0341510e33c8f6aa88303348aa910aa87b044c0d054378abe420293cc48f10de49e42454de3a86e378ca1e943f8cb23792a1ed4371bc6227ca1dc66b1bc150e6a17846b271e223495a80fd286550de33994370cce385aa1bc673113e19e47085433806e012c0ce80a92865442e01b804b0152442c9055111806e09f4888515782ee455aa1ac01d044950ce885835ea863056486d542f833e50b616c8a72a85700c42c88609285544ae0cd912b02a550ae3d787e904020b848bb529f819a00ec25284a700464a7c0f9920aa8530b640cf80b2a84b482c0548744a8470ab49b047e184de1f82a0ec16b056d50662de8744a82f05641c892bb10321a22a0ac17b0a2614daa02c1590945500e066816701e55006066816917cd4ff62d086aea5b7223496d92b4a7f7012c05a803321524e4487153f982ce4f2a806c61320194ef621781b8a73b3a0478f88691b194e3e0258037210d4dbe16880b108260c0a90bc223242d473e00891cea6630c4c18b822ca5ff09dc1938226a52f00fc8eb874aa26b012c9b7511b8112446c89a4a5594aa176452b527b82ba3a02932c7f502e9498e0299262a41f3b0c63b8f4aa357066c059801702a5466e37286e90322154a8a2c32b02de426285dc46b092a232284cc45107f13fd625384af0c693eee02a90d49f670b440584f69817e015c446818b21a9373e37386e900ae12326a3c187029d34f678a815b1c9132ce152859f04f62fe41138313196534de0aa815d226a1edc7874d278992136a676c02f02b60e44a01809099cf02fc168818f0155336e25d84b91ecd32ce05f8cb3059a0b441018cc388ae0a141834cb3817e02bc058830100a6063c7c44ca782564492088c0bf05aa299c95e86130c9e044418186a708ba1d9a650c58d03de3f12649c073017a4ad416882cd111a11ac025803528364494843812f246a0cd4141c6e7091901ce05e92b505a222349e8804b050e0a0c64980730916122484c81131f39324e1418287017a4ad416882cd111a11ac9e8804b210e221419a848d0dce169c6e74c89809600d4640c491010131de0f7920e98df12fc9664c6d896e319e022927a98c30b5462ec613219d315e833930298a312e4626c5130f553036195914f044e2e7e08c92fe96c701148a2480184ee20ca346c04b017a4992344c51302f604fa1e3c04b017a00d47d9431186260c541fb430f86320c540a8430b821a041c5f341438abe15a47b44141815a065486a40e381c600bc1878311011a1efc3d4803f1f3e1f1c3d7830d173e0a5c25082c1016605dc0c3814318ad038e0a080e305ba2d8a071c0e302820abc017808d0f8e1ebc3f4830d061e329c14b82e127f505061858c4d198600bc1878311011a1efc3d4803f1f3e1f1c3d7830d017e44641e38c0d27fe50242508140878f00bc1878311011a1efc3d4803f067b061c056430b805e02343e38c4d06150cee0cd80ad05da02ca185c8230f5e1a3419e833b0d120c34187830b0c3a336c640815d078e0f0ca048297085e0b2c39188611001313607182a91985306613e807c981b336c0ad8c5697ff03340b4803d065603e25fec5212385)) (q (ReplayFast.packedGroup 6 0x138424485e9091939b601584730b423c3473687b50f723f0485a941d02ee29cc1608609215d39b601584750b423c34736911c9ceb00ac73a883b010e4e7273ac02b08e616847868065085605649ce8f1f0f661ee40908045107a42d491e81bc9cdb00240ac842b07224b443fc88210c420f12733c01d17cd377e0158fcb0b22095c9354c75865605cc01d80f501f2046400e8001049a508a2d0c47508e6160c2d04c71a7de4c0243bc05f00c20464126930690930e4c6fb450f858249421c9c5f118520e4c9bd850f0c8f196477d450f872639ac1c9937b0c8e143c43b88492606214c825908c9093377c757450f87264dec9be86470a1e015c01d884910ef12e477a4849a86e4c0426284dd10a62144825884b268a135477a94151c56059c53e450fa87639d47338e6d0c764bd43048c7118ea00ac42988511f82412c92c883d1fa611d42878511267e163c2c2884910ee4d0273ad43b0c763c2c984866b10a6412c7e58e751d513c2e31d81fb1e1645869818ef49e1750ec3358ee91ceb00ac429904b08ea215482c8851107a011499f92f300c21b7c11a811f1e15191e9be937b0726191c73a908d10721ebc335866f1d5a3bdc77e85bb0eae36bc328508d9f963ab273ad08d1cce395c25b8fcb106220d441e8855259a4cfc26e85af096e131433785551cea1d5c8b0508da11a3f2c41a88550aca50cc262508da5363aa2323d37b072650ac02b803b08d6421ca178dcf2602139c270866b0cde3bdc77e85bb0fc21d5c912908d0c96191c328542ba6fa0e4ca158e6aa86712dc774542ba5363ba28b0d16122f94fbe53e84c9021e13aa9bec3931afd377e6ef8fcaa6f70e4c77c5301891212342dd849aa537159401584b7253549262e2848ca37705648c0c3910d1131b602284b70056214c428885518da412c41e9059268a11d499f91bb00c10e4e33983929d7b214c825934510aa4164428883d096e4b3427b92f298e748f49a244c3819a06821c9ce9118e646041c986731d7a3b4c12b84c31076021c87c50e1858245da261d0e11da64c2424f84c304ae4d1426a802b03de379c3da87b90fca3f0485a81ff22ee0c6c16082e314e605dc0dd81b902324c02870d309096e3cba75ec85520b2379c7694a7da0e203e4079837b14f9379e12b90f89a5f4a7c75e45a189aa379a1c9c67328a600ec8c0867b0cf20e4c9819309096e3d94697806508d6015c843942f1ee63dac3ab85bb0ca2192c846848d05ae12bc27384e106be43843f085a09a5f3dcc7b58f2f0eae05cc846937c872700ac429885510b23f0482590590fc64d1423a84d50b061b046f38f1308564deca1b81212492447426b8001037634cc6978f6505820024020804304be0e4a9bdc1210aca06f40aa81590f6e391a1c9c17d06820a5c14c83930c1e219a94fc4b7008a4cfc030825110d549360ac81bca49321643f1885520b204842b2911d0376486e01f921aa48f16ec24651818ce6366a739c75d0e3911c62c184708c8f437c25785a1864e1bd42d086469bcf00ec15681730656335e07c8cd5803a08b2660c479009221aa64ed24910d530a66ee8a578ce638124dac86710e61b7a435cf8d0dda21c443545f18be226d46188d191982295c6f18ca494af30a401980b519823464025866d1a2a0a048c08be917f212b42548e1b013e083406b49b58be226d46398ccf006602d487182c114ae4fbca208c9c94af333c37286e30d361a441ab834b08be19bc52b8cd698e719cc69a4c2986b60d5c16d90e294af1d0c3d049b58be2310c3398c288be317c477785f118e639cc4da8a570cb6378c7654a57a49a26d48718a570cb63a2252bd19714ae379c05a804b23020a0452b924724a60b6c12094231e1a117c66a842b118e035a926c9b5221319b432d8f5899ab3c3422f842b22a2270a4dad42b2866495405a80fd215200cc0258cd5136a1294844929f249a2d94884529f80660d24086929f26f526d601989b499ab02d40258cd5024e4602a19c66d1e8d50ae8719255016a03f48548033285650cca258de31945512e854819d24aa02d407e803300960d7ca2b9108a86702d4871925501fa42a46839432a8570674025942b28660d7c097807d049a19b4763910b83de442aa15c66d1a2150762158159286214040da53fb825e512a912d22b016650649124e738be237da6f1cfcb285620e2639c5f11e912d6e7ae86611ead26ce1c889508be3378c5ad89b30be219cc739804b016a00cc9f98e57224e31cc87190a901fa49549fd807b28894fce7e588390f5e4fca739c6591ce54fce6d790e2a53f1aa434a84db26b2375c0b98332a49b00cc0d0835f02ce422470d4de7816a012c92a8de705b6059c1a7929f1c35465e1aa924c8c8f08ac01084b10c8e17f2893c07f23021242885c5911f89397e20983e108bd38862c885891cbd334628991968be319cc2f8865919a204bc0938cc51df602d485480fd2416379a66ac0b521c642a407e910b1bcd334632c85f10ce602d4929926321c604bc662835f05ae3bea52bc347224d29261de9026936b4fcc04f45f18ce600cc05a804b00fa01fc24891810be217dc2fc866f0cb2334466a80b52152044c0ca8e210b22295c52484fd13693886a1d8eaf1d5238842af94592605335602580b5006601fc03e8491230200cc05a804b24aa379c5b290891c36) (q (ReplayFast.packedGroup 6 0x424404480c7244a4ad41608d8d2453508c88e5225855a1364117802f011a1f0c82c939c999b1364666509189b23a023decc6f008a1ef2117c2ad0ce213641178f489e6f156ca274d2f89e648a2117c4d9045e1644761422f855a19c4156802f1a5e02343e387af0b0608bc01b84d901124424140944703da3ee47a54d2f855a00bc7e882ad09b208bc5ad82810b063d7401b802f011202343e387af245a511a117c2ad045e19c2411c157036d08be26c8e81055a00bc79b808d0f8e208c3df85890b0613640448beb09aa18847a382811a5e3c340ae822e9a5f00dc1409447062e227c1958bff1e3e342c71c8d2f0c1231347a24f3789b23d221e4c4af09a6437a117cf0d085608bc1e44d2f8502012c9839359025e489226cc67328a619cc26c4a4d8322424226cc2ad149a50ac26c802f0cf602343df87c3107a416441a847521921b0464e8f650ba2064479b91e91b3618ec0178d2f23663cba26cc2ad149a50ac26c86670ce63dc294fc50f10b91366339867b109200bc0468beb0f7e1f0c26c883d20b220d423a929f193a3d9294fc63b03f617440c88d9b253e3cdc79751ab87221f6a79bc5bb21223dca6f3c04b017617c48f34da18a3a46aa526c6731d220ab4017808d2262214c33387c320b22934a1580892606159483284b71ee250cc76d8f37113e379c6d054339e5e015c44f80c7260222342a082b9140529365268e90993b12e42ab9064949b0ab45f5802f285602343e1883508ea1b0489888530cce1f1c3d785652606419425b8f7103f602247b2849f0ba23cbc02b889f0b76031c980888d0a823274526542b8ce6510a9fec56526fb12dc832537b989a20c2261c0cb0985191e01e80890ce2191c8495239a17a19c2626c4bd1899412668c8d170176012c8f385f11d923ed60f78fb49bc7055c8248de2a42311bc0fa8022a17b16442c48ec68c17328c6528b648a23182c28887aa9f9b48e407b4de382ae4842433d02f0e99149e3358659005e19c40468beb20ca163c2c2861f0f7e1eac41e84c70a22149c433847b08f221cc02485b49b7312dc7e64c6d86ee0d7a336c4dd0ca2141e2d78478864b0c9407a433d867a42f2156d37d00724df4283942b0cda0ab4854937a855b141c77782ad0a0e3334a1542ad8a0e0ab49be80b70cda4af407e80ad002e014c6858d0718d919b62838eef0a0e50ac3368de31d8519b6156942b26fa141c6dc866d1ddd36e62838db9285519b605b80fd0316063c6858d07040619b47a385990fc205b47eb832701ea444c7ee801d019e4ff4115542b8a0e3d22a11c00924a14fbe06784daa6fb141c6fb537b9b1a3b0c6ef8eee9b733bbc666c65b1e9531d61c892ba985305b4078485d832202ca323c24d1b7114de32485fc8a0f0ab46148ccd10ba4dec323803926fa3bd425c8557217a02dc07e92bd00ba331c7158cc50a26080c283816d1fae4d040bb8c750a6d141e26e84df0a0e3ba29bec191016e03f495e8cc7198a080c0b68fd726814dee339885d90ba3be24dacfdd0755217601c9453016e03f495e863b26f612e4292805d1a6a34c42ab84c510a621748258f2f268a015c98084d520e205b44da537ba8a602dc7b2867b1ee63fac25390dc867b003c05b833c98db05b4889485d90aa21746365341815a005c078837703c9333e19380f4999b0ab46148ccd1e16333a935d0b10aa53c2e3398646999f33346674d818cce3602667d4531df133367858ccf199946061609440999f35fc05b92bd01fa00cc02590a90316331c662926b2301333605b80fd257a36046678ccd009600cc8548fa103161ee403e926b1d6609346508f009e1719cc78552f5a5064782935cfa116ca01f2785cd9b016e012c01990a903163c2c9354bf7809612445fb526b809603f495e8d351f420d7c3dc807d1da609341448ca11ed54966193838aa30319ac77b516d8dd21b942a85127858a439e30690af83de45a2841c32507153c2e8448fea9cdb122c44685bf031e062c5b28fa1010931d692c886298e3479c1448ca6908f182428988471f9526d67eb80f2913b04b47eb82d921051bce1af87e10de617f242ed0591f79216e1c88aa0909304ac3dc483788d64ad4446818f20ee4b1c123907109191ee602580bb0be200dc893807d08d6373c446826d271e063c10145f1806e04c460c45a184760a32298c41108c10e4e01b80bb0096329c095826d04fa449c83b888c855b17c41c98849055a3bba297c47510b6188a28bc49d0a2e26d423e42ad855a3a02285c83d27a910b62168e8a855b39b46c68f491bbe3b0c01c802b055a3c342158f450a161ed43dc904b216a11cc26a916d218a3c7c0aa80570cb629f49808f4a8a173d141568f0d007200ac285916d223a3c7c01f8e3902ce196c6388f4a8a1710ac0908f0a8a0f015c98042ad8ade048419582ad005616844188837216a20ec0438c7509aa3d1442e83ad1bbe0004130855b0a0e142c29781bb0866409c5a8452f8a5e14c444e4f0b82b23c2a846c4c91f1603c2738c1592302439c7384f0b82f6017c0da80070fba1f349084e6d9cda3a0273ac6d509b539b673693d91c7139b66c68f491bbe3b0c6c68f49005639d402b8e6d107220dc41d87af216a021c090911d000200241268f0b1e1a10ac0ac81b502ee143c5394f0b855a0cac63a9423044e1b540fa84db0b4a) (ReplayFast.packedGroup 6 0x346c05f82dd0ba220dc634827b22a636b2634c0bf106e4ad417e8d1b0c3a00bc8a28d4b08ba0c141268273050a276c055803f2092416c6bc49db89264ae241bc5d105fa346c05f82dd059a20dc0fd827b1b5a333472a9443005e0bf416082cd05a231a416e80bf1a3636b422e81a3092602344ed8a2d13d61f1c1ff92c50f5e07c49284c69830e062c634884919d633a483b4e55906e09ec05f82dd1a360bf42e88dad199a117416882cd058200bc9998dcf111a061c0c5944b040631a44248ce89b5b00bc6d68f610c1202345ad87bf1e864ccc4468f79030e314472a483785a2174417e8d1b017e0b74017914508ba352c8248ecb196e35e441b8f89031602345ad888d1d7d20de05f82fd1a3645146a582d1059a20dca219453040520de044861d017e117418382bd05a20b346e788371ed1352e8598cb4906f223499983430dea43640e490828d43117422b850b9a96353483b42fda8ae02fc8488a67256a0604285827b05fa454c05f8a671a363c5c350818701611a8632c8f55106e3902285c0bf21224ad4533850b08ba0c141398285092602c4126861d25721a8483b910b28654ae60c7818b20ee3e74348869d0dc616ac2fd4ee182b638e2285cd1b28563f2c32c88311b2a3d542858f288ed7469495c8a770d261daa3f9c7f31dc1424684894578caa19647a3544f9a2a344410154478a4612c2a1dc6710cb242f2916c65924594246a1d827b059a4244a2386592886513ca29c6e70dc6124c300544f85a20b3405f8d070405510e1a59442a88f346c32c8f4ca12350ec13d82d10582346c05f802f2666373c4468187288e424422e944b1ed21964786884918a5512e37a91a503924962848d0911e2d511e05f8ccca12300bc32c9090a1b33ac410183490dea43643d2872f0ed550ee16087f32875510e37a8493228d50ee32c8ec28fe73f2c3f98c76a8671964651542b8cb23b329ced4391dbd346e3378d1b017e4e7416a80fd257a48e43348d151a22080c22b827706094e7668d8fa78cde195c3348f58906f144c0ad84a28f733e9c3dc8491025220da400c2a110014a7e2c8852e9a371db405f8d1b04f64e7416a8f8527a24af47bb92b514ce0c140c581c70c36115c0e784ef0ece1944249929f0bce29b29cec66f0cae3d2a17ec45105f93dde05f82d514ce4af45f4942b0c9d346e05f861d005e022468d82d51f0a446400b800f273a16447e5883910761fa43d787c9012250cc7bb8646a3c7114422b91e2a8670554661830308a2478e0e391e2a85746fc3538766a73b19bc6528ca3237d346e05f94011a36195c9ce80bf005e4ad4175866f284741247654d1b8cae346c9ced39d1f9620e441887af107a50aca11866f1e4f364c9ea8f26a85702fc6d78a669a3702fc6e7866f1986346c7b454238cde3d4aa00c287194d4e763378ecaa73716442c48ee098d716442c48ede98d331a4635835ea6f30a8417f529f8bfe180c5fc85bd0df61a641af522d8caa195c7ad4c178d4a1cea60acc17182a0d7a912d1ff09ce12328c8c6e50ca1449e195912687a70f4c0a8515d803a004c07c5145a1663b8a893ce6726c142464248e40a09316447e588390fd21ebc323d4390c8e08027e8c32723fd3dde22882bc999b11446664eb58b063f42758c6e30dca1e92754c2a12819395e15091449bbf0ef44fb4db997fa054a6d1c825114a1e8a6b7c48f26f13336150830698e30b4c3ac865096b700bc6dc489d8a6e1e92424c39102b61f6c8c84647849a4e6a28bc245258d143e6d18fd31eed13661959400845f373c679406580ca08bc77c42ad8082010c994422f845e0ab485980651d5908be287822f055a191c032802f011a32743e387af0a2e136477a8057253d145e1568647005e02343e1905917d6227428092f30a2d143e323805d055a0224063802f011a1f1c3d7850f256a0b0426c92508a1f08bc44e85650a1d191e1568065045e191c42490b3193a35bc8f48eae909321248598d6e909342cc87d865910923ac444f8eb4909342cc72b93fd1d51191e0328647109235fa44ec2ad045e419425b85168c8f0ab4117865921f60194287856520ca12dc28b8efb1afe227c77b451780ca3ba2287c0651cd51366017808d0f86416432343938122160c3d6422f80ca3bba07dc00901f5019626c8f49072613641568065045e377c761422fa16635c2032c065199a0ab41c9822f007a145c8508beb0f8e13543d78b5b08d6015c6e79301210e41c48aa802303da2274079850f23452d6e156851721421efc41e806509b23c7c9ea8f448a2f0e4c26c8d8c80cb0ab45f584d7055a13641c98ccd17d613543388583045e0644044803d1b1a019423580571b9e50bc9808a7309ce421c16b922b1fae0c9c8a780f502de0aea032c609253200bc04687c320b21efc41e8beb09aa19c42c2858f0b0618ec78f8d091a0a38e457d80450a2e21dc3d5832b00c9191e00481ed0c8d0e4e11784d921220e4c7ab904916b50e4e26c822f2122346468b80bb072631c47ae4393a1221364117839323d23d442608ec91a32345c05d8035194e04ac144827520ee457471e8513224d0e4e68c8d17072520de05d804b0be200dc8f4846b1b9e4e3c41b5091845e0ab426c86710b222124761422f89b208bc7a4406384ae018c955422f855a00bc26c822f011a1f0c82c87c70f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x16142c790b311663d8c0bb88370c124ffc16e819b18c62042459c177054233846718f19033622cc7174c0582ee2042600c02f011a44c442989db260619b43e190590f7e3e7c3e387af05ba196487d8b5b17d613543388583252e02cc6068177007a4bfc9988c011e323cd46a088371722482c7264c0182ee066c600883718ca2f1471a4c019e1233945e2cb91244d143e017808d2262214c4ed93030cda1f0c41a90590f7e3e7c3e387af05ba196487d8b5b17d6135433885831e76143c539819b02ee394441b8f1d17570a8460649db8cda00bc04687c320b21efc7cf87c70f5e0b7432c90fb16b62fac26a86710b060bf473f8a7302ee276c1508e79106e387c0cd8c9d1d2d276e4ed8a729723015c13585c521fd276e0bb8c8d191600f497f8c0d1cf220dc70f80cd0fe7455490547b9855a00bc04687c320b21f1c3d790fb0cb20bf416082d524523a7a336c02f011a44c442982dd0cb243ec5ad86710b0a163c85982fd1dbe38846588cad1d764c0c76c860905aa29cc0bb819b11663892184c03d06563aa49b0801d03ea3fc407c42ad855a0c246c645098236017a184c2ad0a1219b4184802f011a1f0c82c884d0f721422184c6710b06174418487f31e1a05dc017808d0f8a42d43e190590f8e1ebc30493ff21661a8416e8d0d10210c263388583033605dc2e882dd0fe63c340ae802f011a1f1485a87c320b21f1c3d790b30242504c87c8309036a0024021836b084a098c3f587ff059650246768c5510210c2601783088cdb0ab433648b382ae00bc04687c5216a1f0c82c87c70f5e2fac090941321f2135c0da80090082010c1b5921e90230574090941321f206d4020804306d6109440846a182ba43da336d0b31d85149e8598e588a130ab417e8e80855b0ab43508509096e3622284c3bb055a1a8417e8d650a120b5417e8609096e301c602802f011a41943df866f0a4e155441e87ab1ada35a428687570cda45f2411cba11d51142615685088d430ab417e802f1b9e015c35090b310460b542dd90d301664c043288113084215247ec81a109d61ab47c48671011a160c89885fd10a61bd498194251ae9208e32c8d9c8a130bf432c8d6a855b19c42c190b3005e196416e85d1011a2d6c41188b31d7209ec15682d51d5219c42c1802f011a1f0c82c86590926180c284884da7c202ca284c6eb02ee00bc04687c5216a1f0c42690590f8e1ebc0908565282643e42849065036e002401f804100861b840ae8cd926510ab6017808d05ba174432c8b5b19fe33f4017808d0f8a42d43e190590f8e1ebc0908565282643e48328009007e0ab2459c823005e023416e85d10cb22d6c17e8e7c91170154a0c483782b620da411c6a110461ee453981770ce2160c17e87f3005e0234898885326061f1485a81210aca34dc0db4823805e023489888530d424c0c02b8dcf0f8a42d43e1884d0cb219c42c190b30f7229cc41185bb2602194426e81130842152465581210aca3e2494e8508904705dc76e819b024215944118e268f7300bc04687c320b21f1c3d782c124a20024a0946a180ae373c33885830cb242cc17e86a104f61ee49c28a73111616ec98086510bfa044c21085491fb2068427586f50d5a482a445c2fd0cb23a4a41bc39125a2002c09d47f384f63aa23dcc65905fa0b5474946a180ae398c16a85bb01664c043288c9d0a923972323c79723a1187e22982fe8a170e0c23143bb8aca4192184c671011a1f1c3e1861f0f5e4164445911c85fb02fc17e804b0776142c95a830904f200dc6404309817e0bf41dd93d1005e0c2422e943b0d4241243358ede861302fc17e850b07764f4468d8309245a353c9b38ca68a170eec17e87b905820eec17e93d11a36142c22e86470d430eec17e93d1017e00bca1d94228c8f0bf49e883bb058200bca1d8c6b08ea20e43d7866b2739142e017939b08ea20e43d786470caa1fca1ddc2fd017e5002184cd250cb23542181c18702a50bf618482fd223200fc7c2818b030e02fc16a8a67256a4af407e802f092a0eec22e9153060609342858277054208547fc86090d423c34a278589178a14bc1d98bb88d4300bc82d866b1829142e126802f0c12412428590bd1c463adc762937b08e9142e017905b0cd635da1ddc309017e0bf416a92b5092a3e140c392bd01fa346c1dd86a1060a0c0c13b82a1042a142c78b8ff90b1219ac4598bb88d4302fc22b86a10cd6348469282028777346c17e8309017e0b5495a84952232003c00b80fd1f0a068c16e861d005e11a49cd8475172220ec3e48091106e0c145e2829106f20e1c1fe836117562f8c21d86b90776404241bc15523c50c2617e9119007e02fc16a92b501fa3e1430e802f061211748a9824d04f60a144ed905b20923022184c2fd017e0b5453392b5257a346c7bb861b0ece194437391bf0612340c6908d43180212dc2934647a8723b8a17ec2fd017e20dc32392b514ce31a47ac8d931ea63f4c418883d1e4d31a617e8837017e191c95a8c69049a00bc3358da523123cea634c0bf0c8e20dc17e8d1b22a631a2323c647199a0a8441b80bf19d3126c4fe4ccd85fa20dc16080bf05ba3d2c017866b1b4a3c74424808d1ca22d6c0c3888d1e7531a67bf866b1ec1191e160883705fa346c05f802f18d6451423a845d10721fa43d7939d0c8e19ac765483785fa) (ReplayFast.packedGroup 6 0x4bca0d804b21a931069e88073186202f46e98c251c2e46046fe866b0cde384c70c8287060a114c3364c31984a01cc6188c411bf619546fc4c418cb230c4612807318ed30c603980bd050e506c6188659017a0a1c892812f28363094039804b1882310c86a486589be05eca0a851302b2218c43287cd108232ac09e4c778cbe3842612d135017a324c612888909223432612d13505a20b049218073017a0a1ca0d8d21184a345c63b858317f230d491a4d17a26a0b449e88c47188a48d2618d13505a230c46179234984b44d41688c25184648d263bc031249631da689cded02b23702687c6350c6218542d443c782ae3922039c073017a329c6498d13078d324634b9032991f506c91b4073992601cc89a82d1059a0f1c18480bd09220a1ca0d9125025e323c6488d171a320d7a648c07306124f44a1f83ba991f323c648835e80e744d468d8072992b45dc24f83ba80e701cc1e38c93092101ce89a82d1005e02f4143807305520c1c2258eb5192901ce039804b017a02b40cd9263050e44d416882cd005e022401a9125025e343c0ba911b11ea024484387c306be20d48ef8bf89a1f00d402580bd015a066c143913505a200bc0448beb011a13543e1883508ea160c5fc926f06320c4c0ba80f880e70f1c247828700e644d416882c1005e02f49e881811a1e0aa418383bb089632542c184751a4a20e2687c3c7091e01cc89a82c127a206040178d0f1e1a057404887c71a4b1ebc9074d1b84f23482039c3c71a3601cc6894d21854a00dc41b914305a20b3405e8889283604bc2cf8bf906bd346e68d80bd24c644d41688c83190a48d268dd135017a506c892812f05a2012c05e8d1b190632140a04d1b834202b2689c2870921343ea1b9064829b054c0a6816521d10f1e89a80bd078e343617489fc878f0f1c4444d039f4a31da67fc69b2011335e1958cd699fb359c0ab8d6299af00f466b413f827604fc00584a1053933ae789815b1c8d0f1621783c499c70f9c07b4ce184ee09ac1af45d79372175c4e74cd99e2605747484cd788ea11cc2c184d519ad333651f85df147532de2c68ed299630f3c0a94cad896e1312655c00723c13296963824506bd184630891a087a7089c8e792a707a5328e17f81e30601325e24e849f2149325601a8bf90c621ce49d893ad07ca17f41238c8b09b61ab4a104c8b806a375c07c831906bd32260f7937698ff07bc6764c6d89760eea0cbc19706bd31a625b928c98c728fc28189b098ab0b044244c1585524cb2606c583206d30263c18bc2980f214c9844c0582ae391a600c0cd02c203c24edd2a723ee18c2411c8250c611a862cf8ea88d3f1a7c26d452789c61532184c5270612046c17e802f27a2208c78686a102ba02443e1883508ea276c85e482382364f4429390fb216619644ed8ede810b00d40409207010914be41b8301060e10447f293188a4f046c2938037050e00bc41183090a5e3c340ae80910f8620d423a858328aa2fe49114baba3a21bec364822a904714bc08d852705fa31ec63f92228f730d7c16783050d1b1054327452f8236149c01b8287005e14bc04686710cb244c42c1885328aa4c0c8a18c93025e4c2c9e88f391a021a32297c11b0a4e0bf49e88659192e325491145278236012c05e93d1050e0c240178c932836449409785270a5e3c340ae80910f8620d47e587b88a5f42cc32c93fd1d7d149e17e8527023602f4184861d011214bc7e588390f5e36bc336c2bd060114be17e811b27a219647314393a74217f2167c2cf0cd90c2630e811b0a5e0e4c13c83088a5f0e4c29792388d433a1432a8e888a5f0e4c08d93d121f642cc965439382360e4c1438822872700bc1c98bab08ea20ec3e4809102ae0eb429786a097571644350c6a102360a1c02580bd2836449409787b99946329486a46a18726046c143802f2166023433886592262160c42993031d524f4465b8cb51dba1a341a4834524690e4e08d828705fa0e4c01b82a1106e1ee463f86a08f730bf408d8393054202f43dc93d10cb219bc753439382364f4417e90b31cc6196472c4309854200bc1848ea902aa0e4a297c47510721ebc3f494410c1207bc100852f1f8e4b4435f8365063e1c1420193bb20a92d6e37386e30c01276e13c888891670eac1f84889817a324c644483786260c5c1124811833602b23dcc45322c91a868a18279017a0caca0d812f26b60d7c16883008cdb0b4c1af460782a20354357458f9f120c022c2c25d0401143e01e94550032014c86b438f88960c12156cfe5060907c61898c6c82370ab4287811b21f6363a08dd0fb0a1e0ab408d8f5905aa00bc17e8e85216619c42c18ec7011a1f0c82c8beb09aa2eac78681f114e621a479141f18f8a42d43e1905905fa3a148598d0f1a260b74602411b805e0bf474290b30ce2160c763808d0f864164303811b05821f1485a87bf107a2fac26a8bab1e1a07c471d838f14e61ef4791438f82ee066c3508f4e83e302343e190590f7e3e7c3e387af106e21a40bb8a731e45046e04687c320b21f1c3d78ec71a1e344c16e829b053200240f8909300be093408d8ea911120e3c786450f855a143c87d8d988a1f0ab43dc850f21f60b7432c802f011a2d6c4ed8c010b0a29cc79645858c1219b4017808d2262214c98187c5216a1f0c82c87bf1f3e1f1c3d790fb0ce2)) (q (ReplayFast.packedGroup 6 0x222461580b713d529363568351216200ac1a1834f051602345f587bf0f8620f441a84750b0617fc2d793f7193e222465d806309ee2c9a23cc4790b5e2932614c313063200e46144c1b8c26306a6b2c6fb0bf934fe18b8313007a08aa694c317062600ec158822499f705c49a34cf586a24a3a641c317063211ac9c04c03806a009434c86ad0256300a060c0c109663faa627c07300c928665118a19076e29420b2c31506320592626ca1f142e0ebc51649ef8bb217944f74a25896e46a2444c889197505960b2814a804b009416e8a2500c9308615783f0944b009433d8d3f004a199c69c80250c2619e46958c83144a306c67893fd1869306e35683510b76495c9474c0b855e167c89d4a25981600cc01282dd069a0d0c18a8313144a012c05a908727ea2314461845f118e0ebc66e4c138856231a605c6990d5a359401c8c0389b648fa52fc6290b550c3e18a831902960c3c05284ab210d28ce17188c0944b00940d4c2dd00c906960d481ad034a2b4a0d4ca6b0352297a50aca15143a0edc51948899816095c64f463d806635d229cc4fb098900966418539004a18f466248638aca364231ecc350c7a01cc60883151a5234c468d8c5902ae44e43df9131107a214c43193e91a71218e63086131a7e43342d793f70cea33c48068d2a8c7b0c2461a4539804a33140398315017214e416a90d3256a003c31e8d6918264a6c67a463d823e22246088cdd1a6218f41c8929b189d18f63558699062a27e415185ab195216445124539862e0c6429c846b00ae00e40114539817234e40718039023e196467d4025998a0d341a885251aee068401280b91f06223469c80e319e100961a683510a4a06842af84b900e60c5c18c8c1b1842300c29c8dad0c7a11ac02b8025004514e60ab851302f6157c25c807305aa29cc6058c4d0c9e1d1c29c8fad10c531363028c4d0f7e023a610cc35004e378c0ab80071f35306e8328c208c7b157c60d863d180536b60398c1b01c6302a6d2c5af1b270b549f84d91a0c244e26bbccc51aee30d405c81671fd2129c1874d7780e630442af84b9004e418a6bac317063211ac8b84d4f88d601446a74d6d896635ae05a8fe89ad314748954ad78d321ab426d4ac195ae0edc5604d6586860d440994d5b826603c26a7c035210d352e079837b01f1350e154827b0b3e4ce41f582269a77196469d4d419f161232163c0571b9e09ac13b82c6873f03341cf94509a770c246fb42c7a44e0b1a68bc57b0b9132ae2ad8f4e98ef1b5c3574c6f884229ca5b1c17721ed16c6905835f05a202ca25fc4bf007202e408f80e30b623a42384c0731acd12fe03980e31ace038c25f92911b7916c632c84bf9d02038e25f80e30b6200e405c811f00e6195632c8d9a8b67059c93345b181c634ea25fc4bf01c601cc2d8865f1b3116c623b8073097e1254071863b1aaa16cc6c7803d0b6112fe0718d3b16c612fc0398c6f061235cc0398d9b005e4194046855f0e121f1c3e18d970f5e20d423a8583182a345c32a87b70a3a066c1c6926498df038c0398d5696c709ec01e84770c7601cc637830916c6366a637c07318de19646ad4c6f80e609ec01e863b16c70a942cf822903ea2d8a634c59f0c2a08a45b1c1f30b9e44fa2d8c3090b6236441528b6f052b0a549b485a70451228e0668174898f228c9b040e3898e038c43bc0b9023700e444440e3a536131c071807310ee046a350c27b0d4121de15080451bee21dc418883b107a021c5b190931e8e09343504877865600ac23a847319ae160c26a815510ee44cc8b1411b9bee046c7a444c7a53631a405c8039023e3c342638cab1e91038e0718ec2898f02e49338167054621ec25f8d0b1a0e3d2471c8c77280a3d1c2898f4524c6131c32b8f4c98d34a6c0228f0d1bee05748b187c320b2504a454c58318291c262b48d9e8b6701cc0718d70898f09ec8b28301059a3f92164cc6901190b1e05982f10159038e65580e3017200e47a4811f89664902071ccab1a76038c6fb4101a4ca1eda071cf491d02038c6848045006212fc31d860d03de2fac04687c70f7e1f0c3d7883d0f561ea482c8835241e195499f8c6f098e040402f847505920b1c38485b3023e164c4544d3b80e63632692c0b91a4312cc1558039013d346e0cd90fc995732ac7614d19819a514268bcd851ac634361c88654995712fc31d80731f9620e441887af107a36349078641267d324e92e93d4878b1c841e24c779fa6463c5b14c6b86e6098a628c3b71e2d311624686971f15310672783911e3530c6016905f25ed309632f86591d3918f6289817b02ae130404587bf1096314431e8538980f00b404840bd817a02325bac92703fa24c2583cb51160e07f45ba469d821613ba32ac1ef281502f68988c0680e7012c05e93d100e600d432a8c25186234ec34e4c31988a422459d4c258caa450c0978127009600d461280bd18622cec84490d51a6a1964685469da44619569e886550d3a3b52444c2a727ad1a76018869d0caa30949e88889049a31046358fcb10721fa41004c4199423dea34ec2870caa30949e88d390d3919566558c4118ee324c9f986551d8d32ae32c8c76992730941438c9319521a72649cc7727e6310263bcc251e9231dc612865f1ed531de1438c251a621a7663b86e70d221a7437185ab0bf931de05e8287224a) (ReplayFast.packedGroup 6 0x41849ca88cb272e13cc466507f86f60c4c1af823d0472418607493e68ec708f43b1505f8e0e414416292c09adb05b46b6505b8c3612c282ac4a71eed3c6e2ae90649807204c90446f78dee3f6c363862e939300cc05a809e935b084478d40db93a2036c81789cc8ec708e401140db93a2036c4dc8e55180617944e989bf0db61b4c82d40db93a222e43b189bf249e17442ec89c5139e08fc80985770902120c4e4931309fa1b544d680db0b511d8e36b82190ec6415436d905b8d6e271c07689ad09fa349c4e450558bb2273c2bb85a8a05f1ad42ef86da8ec7174436d86b5139a17dc4e247518c861dd420586db205e1d42389c7130ec5412630493649adb35b403250458d72493c92288929d7f40ec7568ebf1ae540ee81d8ef704ae366281dc25904ba35fa40cc391237607bc40c92d090cb12f4432503788d6125a730c57903f12ec65d883af179921e635486a30a45161601485848c4718240f7862310f20a72710ce211cc23a72819c031253d15fe01081f90d521a8c2bf9446a04b1aa434a84da9683176c5a04f399e721b6a59fc5e50bb2177c59f4e618b12163473050098bde40fa440c63f11013eb631d8f909f4b41c40118485022a13ba7cdc64311031d343418875910622c2343c683110221d444a85b50d0e1b6a7becf170722394a7bcc1fd1da10e5e0b983969eef3fe487480cd0a4248727b4c353068a0a2a732d34b1cc9328612e8ca09eb3061c8534f55a5aa01927a1c2d901650e5e25983969e734b84341482d8f060ecc21a882d278d3c9e38287251e3b411482a45e38bc607f43bf4f1b86f24eba395d39b1ef91ca639486850e5510f6189837906bd10e610893a0866f10f419b84389e33078c22f4f058d7240ec9274ee3886a40b49274edf868e0d640994ed980ae4ad442e80c69d8f095c75fc2611da1222e2c88ed081c7068c071426f84de222a75dc67322113ad633994489d2f19cc96d4e5f8386397a744c2a126553a166e78f68886f0fec21b4885990622126c8c59b1b21217e066885e9cff146490c404d809a3c12653c0bb194d398e3658d269cbb0a9499c4e5586e64eda2a0c1130a8131ee0128c7a872b0c341ca4c098e2612c25efcc0917bd3946066885f179d393e81291389c9b061c05f888c9a6303146984e3b8a563c3a713c4bd008a32a62ab8ca89c4b03f495e82029c23014493c4de3858220726e9c04b23ce02ec83f4daf989e02d443d4dad80524cf26c8c1f50b8218526bbc16d23e134e605c80649a6305b48c1458fa1a6014c16a936f0b1d34ae184806499ef434c02b928099e3434c07e92a299bb3ef43da87b320b2412c41e885508e6332696684f3098933161588632997710cc78b4b6989d612222a0c54123312d9e5b38b7109ea2da265cca2501ed1a7e34f8ad71b912fd63c38bf4996b1dd43bc877117a12fd63c18bf496c31dd43bc8b6097b72f6c2c4858d1ba10e7e290839e995f18746274ca9a5ea131264fc0bf097d325e28e931c872f0acc1cb4c59809620423e9c60d07221f4c4274c3d8336153a615c56b229130a628c851b095e1d5c95686330c961ccc92f4c2788d612444644c2388d6124260dc7372559304601993f4903b012c05943c387221f6c40e83c28afb090c2be85ca9807179492740718216120409992210b9601b4038824300452fc61c186c914931e7437d477f8efe29225e7c0cd27f61a7c56b8fdd006e40045e780ed024e0d7c6e481f30456008c36a90c6979f03347ee91ed09b2136c265931e8d3f1a4434f4ba197422f3c5e5877917e12f3e3bb878917a52e863c387850eea2f3a5cfc03d2771042608381090159290e2ac8a47149e13d452146158c2a1602597c78b0c952c9e057841d0159293601b92050105289636586fa8fa71f4c3fe90a4908b1f347e08c9710891eae20a840f0e391ab602b848a890f00e40b683ee81270d3c1a18d290126167c14943ef8d321ab4189831909b603e2002c0051f710c0e698848707de29340178025062a0c4c18c8b270d4e337404687bf107a32a45128d390976183463f87ab18b214341814a25804a184c806911905aa33c401f8a24964f2c9c6988487149a30440128d2b250a197c65486ab1a712c9e039848687df00940b783150626114415483ee949b30d4012888982da47ba355c2a502211a9e152827b0b3e089a243cd311806121c66286790d4e1aac2cf8c3501270c5c18980928d570d3c1a182931a5230f2353cc03182234c46018487174242845f587c309aa416401e8d3f173e48fa049c87b056247c4049822c890f3314608888906860d3c145867b0cce121c24d8d39005600943538699069a0d0c30991d30b76192c60d86fb0ece14dc2c1847510761f2404693351891121e33c86670cf6009435683510d56293465c8cb50c26121c2dd925709d52936333802b04ae29342c1926c949b17fc2dd8d388d571aac34c8343062a0c4c2d486fd195e095c5878b1913d62cac597859306d21b6c449880b278a0ebc1da8b2303ae2a4a444c343069e0a2c35586990d5a0d4424990b1111216a437e92dd199232bc67b8257096e3af45938b2f09f21312444c343069e0a2c0128a4d1112309c65d8c2b18524bca444ca4d06860d3c1458025111230ac7de92f3184630a608c8c28985700ac3da87b3209620f423a8c0d27ed22261a1834f0516))) (q (q (ReplayFast.packedGroup 6 0x1ee247ec37b0666418434a81f88d37104412281f08d231a6c54290d50722317a148c37b11fa0a42223c05b24910a462238b4506f60a44199869111fe07c42228073262923fe9e790908a5f1dec57544838cda27ba148c29101ca23fc8e88a490a5e120a524c447168a039414880ed138d14be14880e50a5e111c27f8a490a5e0a440728f951395292603b89ca8d372b1456584ff158d14be47f91d106f603b414880e506621a6c22381e117ca42f403b807b20c203a4076820b03e614bc374931291ff0dec47ec45d14a91a6e47e939711fe13d4279890314922402241c4470906145e0ee89d089070dec099807713a10a4624182910d3605542238a8b06f60c4c06c93cb02a2071c255851d0a3e2b9c039920b1f1619b402a848d0929120e241815501722b22148c69b090605541488517159207743b145178d36120c22382911a2611140ee80e901b204ac81b851719ca31940ad8c3e8a2f0dec0f8907f0a2e0c02564c0e90135291e0f982288f7330e466f815b18b51a6e5648155088e2a2c1bd87b90dae0e9c2f9859f148e0d5c34d86e515b61d0c3cf93cf26324f2c0ee918318720bf46754adb82aa0dec0f08be524ee2b9a523c37b1592111c578848306f60c4c1808411148d2b26241815515160dec18982fb04f60ccc074869101362fcc7c447b989060c4c5fc87b90bfa4e8486091d103e63f923dcc483088e41545a28300890705541bd82f905ea120c92d87b9088a111c1bd918306664e8409586911592125a3dcc37b24b60a442238483088a117417a812b23a21ee461c8e03159307c42fe85bf09251ee62418a8b05f211140e387b906f62b240ad8c5b1a992b26848912e8f7305549e5448382aa2a2c56484a7090603640a84483959212a425282f505f20554223829106f60c4c89b876323060e9c19993a117f21a542fe866d24761ee483084830b9d2b2617c815515160dec1898fe917e62b9c523cfbb03e1223e0ad8e448e57282c1dc89f8888f291c36b8adb01ca1b343698291088e077417d82f90c0618c455280b916da2f6c4458cd8888f291c3488447088a071c6a644479a2a2b6c07280e9148e1b5c36686d30d220a44545837b06261cac223888f02651cae9e7931927960d4c20a8db505ea180c7178fe9055612a43b187b915da31043958ac89c5f4c6420a8bf31c3f2bb47b74db581362fcc4e24d1583c2291c348837b062604cc0f0888f088e15ca447c88f01092b6e1988a4786f60ccc56d8445148e1ba49cb81f103e641841228d14948f0dec1998adb08ba47440768a47054a2d9a523c37b06662b6c0ee845d23a2291c22280d901d20a4468a82eb05de36d469681f09b6b07cc12282292422169268acadb08ba0dec19981dd23a2291c0e384450522387c6da86e703e219b468a84ad0c9d387e84889ee9b6b291c3288d159a2a353684881f09a2b35346a486631a29291e13d86030c02087c82a83008a67294c523853313bd344e70f8d131b69387e73c8e2f02ba387a73cc15b02ae39e27d3c59f0c052bb657587810ee22bb2575caf50f0a2baa1e4c3c90c9d1d8e78887631d1d31067be8fa7188142de70f885b1cf12b6e1bd8a5580e604ca3b1c1591c890a462e893a305210a5654988fb0bb619b456d42918ec6077452a8291052a0cc485b837b264142de2e892dd20322fb214ac76314aa0dec57892dd17da0a442cd80e90662036417985d101da0c4c14a8b5522aa17225aac5c50c2627bc32742958dce166c17982f903ba0a54809861306a64c648678f950d3a2d5426990b70d5d2bc60ee932095332bc42f285d915312bc654d85db15e1185e31a8ff50c2d43562a88a851e1d42f60368be4965b134c38e86ae93df1b9420a81f08ec727bc1488a5506021d8c10f92f11659429606c921120c211ac2e549ef965a29544f7905588221b9c12381f0965b2cb45044bf3882611149e5913697cb07840994b2d94aa1d8c14885d106f60c4c105821f13364b7459f86e70cda418424185cb0b9a18643dc4a55852209e48f9829104320bec3b1837b062611147ce8a548ec70a441bd83130ec609e459684451f3a2f8c2e8849a965b1d8c596829097c7174c2ef8be4965b09e48f94763965a1d8c5a2c0771f291d8e5968583052217443b1820b167e2d04830806d090612525a0c5830bbe2d023b1c291007a0a442c1822903e61d8c5a2931906ae14ba5a2c58306263f943738b3e965b160c96e47638b064b742e884978256126a148c37b06661a549d083a70ba2125c596837b06661a549d083a70ba20bec148876300f62d145f0cbe30bb22f825a2c5d314791d8e1bd829100d6172c2358762965b2cfc2e5846b25ba120c3b1d23b20c1125e07480e506f60e9c9d080d906264ec41998691092e1d8c59f866d84862cb224bc3530cda3e74447846b0ba2125c4ba85d312ed19b659f8247095a1294317866d05f22d042ef89309683247c2f0899a8cdb3fa43364b3f967e2d145a08bf2965b09248304b2b8d761884322886a95cb2b9459585db17c12cae5958ae58ba617845964a8b881e2b940728a8b06f6117c0398fe69fe70dcc3a84ae79872337c0ae8c8495cb071c0e98a8b881e2a2c7f98ff8951712ac82a4a87881e43a2542ca85150e2b942998aec950f14b42958ae6950b2a1c54285291515424602a82cd0155420e06c80e901da) (ReplayFast.packedGroup 6 0x1a442a889dd21623fa4352874309263e9c5f68f471c06199c69e469182564f2c52492d5092618045f68eb51e9d1726292869d0a5514ce46082e1117909161a9835b048a4e5496388cb080b13fc46a415f852a0dec148807106a6117c0e981c703ba2a2c076815f274241749e584050a6617240f9835b048a2b2a2e4c5c9077238b409b89d905c2275a2e4c9e705c2283a299c37b052201c41a9845f03e603b40ee835b15163b941dc8acb0d3609243288a2b141e190c77d440586f60a44038835308be2a2c0e381d3052a0774514853306f60a44038835308be057c9d081f303ba10144f945338bba04dc4f1440581b203a41bd829100e20d4c22f81dd06b6235c01182e10d3628420afc5c902be0dec148807106a6117c0ee8a8b144e0dec148807106a6117c0ee81e1151613fc511415f8b920dec148807106a6117c0f0829508c21db40e381dd0ede1af41dc8691114e1f540af4399880a0e620afc1a302be04dc29989de8edf0dec148807106a6117c0ee81e114a21724148837b00e20d4c22f81dd13c117769e58e2a8b930dec148807106a6117c0ee80ed148a0a541bd829100e20d4c22f81d3038e2a2c07685c916062efc09b83b9279638b22e4c29506f60a44038835308c21db422f81c7151603b435985c90ede177440e83b91dca09840958d84903b03b44aa866d17791dbe0ee876d0d664efc449886114421a461dc87268b932be458d8405026e0ee43828f1d0e4d0a5614a829100e20dec1a9845f03ba074c0f080ed103a272a28bc6430c822bca14ac29506f60a44038835308c2117c0e981dd04620d6c54580ed274241743cc81fb03e64e8c28b8acb0d3617245f189d3137a27544e68b2b139d17262ff925b1549145e0f9835b04922b2a14ac37b052201c41a9845f03a604ac2e893a3052a2a6481b866c80e3145c2e893a30a2e039406c89e5052201c42e8837b051a3fb4037806b00f6081c1e4c8fb004501c628b80e513ca23fc1bd80710dae17241d3407193ca039428b8a990ede17444f7829106f64b74038833310b61a5485e85cb08d623f2038c9e501ca145c96e8a990ede145c2e880d90d220d5c47f89ef05222a2c076837b10b6078485e833101d20dec1898acb242200842d380710791216e3cf849708c91dbe14889e501ca145c1bd93af11fe1b4c2e4876f01d217441038fed00d601ec8528ac68edf23fc34889e501ca145c369837b275e0a4447a85c925ba1dbc20989ef168a26dc4e845c98ba2086454c90130aee17245aa90188edf0dec9d7851701ca2794076885b0ede1adc57085e504322a523b7caef24b62aba28bc37b0ede1b4c28b87990df5145e148876f11ea03944f2869108260d5c47f83130a2e2a348458a8906f604cc553c06701652a260768a888157012c0554a9d8c864b02546c2910ede23d428b80e513ca03b423281dd1513272c27f89c691eb07843cd84648a2f2794072829115d223d43b6851708c923d64f28691082603944f788ff0ede2abc5448af70a5a26b455a485b8d6a1b04571481d95b6271a3b7c76f13de2074148885b02561e7c232485b81ca03b44f2869106f604cc7ca844915d51dbe1bd876f01ca2794348835713de2a2c07683130d9a4e8410586fb211604cc565806700da271240ec691082623fc0f0837b103a04ca3b7cac901ca279447f89ef05222a2c555876f11ea216a43ac62110ea19fa42dc85b1c5523d655580ed13ca039414889ef11fe2a9c54e837b11ea2abc27f8aa903c20b8454689bb155b01d4099476f9dca2ab45588ab315422a74557876f20be22849e34aad9dca23d69d081fb06f603b45588aa7156623d454e86bd05c22a34103906100d60a4c2f78aad0c7e08dc310886a955703944f2869101da2aac5538be103c2112455491d122952f861bd83a7041e2f825f1c5f327452f860768a8b13ca0394348835713de0dec0998acb00da2a925edd051274d2ce62f293be956b2bdc55a8a9b0c8608cc1708b38936f26f44ea89b7137227342ef8ff295d7271c8e8930e95b713fc4e84ac981ca2b224dbc9cb136e14b44ea4ac995161a4420993ca93cb1a442098a8b02aa4f2c4f24ac797c62f824f2c9e503c2055489b8ac9095a12a456380a3001e004c8304ac793ca0a440f08155159212a4256837b226e1a4492d8aeb1fd223f40f084650f3a42f40338f69158d2b261bd829113ca0784232879b226e2b245ed925b15b62f96259862e97b72f6c2598634959327940f091370c3a2b245edc15501d22bc669c809a95930a445648aeb86f6496c0768a8b052227bc4f281e108ca1e6c3ce869106ae082c1088ac7217a2b2a564c61d056d27960aa869108262a2c4f293cb159244da573c55721012b6e7898e9102b2391a565c33101b203a41899061242212ac256939716592b2656489e513de0a440aa846500ca47c49d0879e95930554148837b275e47c40324ac7a5ba180c3b14ac5a7b63c4a52cc15b1bb9292e6b18d5702b636124f2c8ff0d22104c0ee80b093c313fc52c49dd894e153a299c4ff13c114ae299852b13ca14a44ee4a49a2523c3a3dccf171e1e1574786452b8a5614b4525469186f60a4422f81f11516071c0e993cb03c207744f780ed0f7245b437186e90d2123fe4f78291151603b41bd841108be07c40f081dd038e074c37486e322da4f2c34887b99eaa)) (q (ReplayFast.packedGroup 6 0x2a9e1b393b4953307747d740ff81fe4d4254ac37707b61182546c6e7048e0d7a545c64b048e193a544c57d0b9611bc0114a7b8c26192a100c0310401222e2c4888a94e31cdc19582af26b9296611d86bc94ab0cac8ae8a2894a311546154a4983164faa312c6250c4e12c2522cce301e5290e1bb837f045528ae0f782e51f89289e25684a50566289a11eca21055e08f2514c2af173d289e510863494471cb439990c694431cc439c90c6943700ac9364a11816e33ea507c353068a0a4a503c58d0401151e2a3933a8ddb08cc1708c6a8c8b08dc32286ec93ff1db481349f599c20c124f9c6790cd63b949218f1293cb02e408f49e389364d324f0d1b9030e058405f91588ecb1e4c3b249df86fe08ec14549d989c212324ebcb270341016e02d85c509152756333886b27ed272e30985bb0c961c5444f80572602151626685450a4526f63e387af270d26de01691c123e90016002808c92ab4e4405648ff89364c6a47ec7310d5d23ee309856f219e15ca47ac0af00a60c049b78ce0914326e417289c290b71e2c904481d820e104c7f38d4f1c211be61c186f88fab0e0c3ce8a248efb1054876472788c64e94207814e8e2710748bd46bd883a513230bc6bf077a0c722e4c6cb27d915e6189806707b60d641ae8fd7218505fe0d580ff02fd15de0a383a2822b0454977452f90da203a1ecc3d9222d121e38990310c69120e05c8b3a888703cc07b832b02e90f761ee84078606341a1eecd0707ba07dc01282fd18690f762438024873f07bc2c886091f9640cc7e38839076e412214ac1871f0909c624c8a6c83ef32fc181815f8c3a0192075ccb517ea2f5206cc05714f5026e1818cee810b0da4782407194360ebc514406780ce3e540744067825601c4195806680d72b742f28a9280cf01c4035844303ee021404d86d707b60f2c1ef83ad06f60c4c07580d9009e019c80089ef0dd20a52075c46f095a145a06cc0d901d303b40fb8071010a1af206cc09b06f6036407480230af201ac36b872700ee16a40fb808500e20f7c3cf84830c0101ae038832b00d501be037852f15d101be3c2878115e901b638e90c680d701c41e583dd06f6026c06c831307be0f6c36b808503ee01ac07680e900e6119c1ab835308261054208839f279601bc20380eb00da01448098bed2036387a075c3530c2d01be1a9835700de01b42e4406f8c0215dc2d59275228e2a9c6b7406b81361b5c03883db07be0dec189821900de01d403d806b04e203b406c877d0faa17ac143846701d616ac31a8e6126e503ae20981f701da27bc04286a901d6057a3eacd0f08d11df6138806b00de129401186170af2119c14385a88c2f0d5c1cf85c99cc2008a138c35304e2119a0fbc1e103ee15ca28bc4a50c6a16aa203c39708d10cbe20882f308cd07de038832b01b203a43ca844303c203b4042809b0dae0f6c1e583df075a0dec099840700ee01d4033832f0c022fb469681f70b51101e2e488bf141227fc30b84f50dd228021cfd397080d0216038832b01b203a404d8be30dae1b8c1ed83dd07960dec1898085274647447fd812b0bce114c221879303ee0e7c3be881d0faa0b043288b0505c239ac7158efb02ae145a40ecddd0faa0b0416286511c0d1f56496861716911df61cb85aa8d3710543b3461788221a6c963440788de129430b85aa86b710543c98466813703b404d4245806e0d6a04dc07107b6026c5b680e900e20cac203824507b60f7457887739c0a16446e6476f980a3a42393c1dd1559101e20381dd06f6295420381dd048a02242eecc4f018d101e1bd872703c204cc04d80710e4e0784203837b062603a41958073009615cc22185dd1f6202ba393c4070d7a01c2203c09b080e02167ca8084880f1b3404d807106f64e8c37d808508861e4c03a8067065e17fa13ac4431b91021636686e300e20dec18993a30df61154221813303e209d4042409b80e20f6c1e583df075a0dec04d86cd0df64e8c5a2876d0f2617b45028a0b13f2283450386bb080e18fc53845b98dce2fe459f8d2c852b280450589f914061c9c14a8a0d114214a45ed409b81362d1403883db0b7207842b947278efa1dcc5bf409b968a01c41bd8455026601ec036809b0d7b0f6c2dc439f9a320e7c8e145b99406282427f89fe852b282c4fc8a090d661c9a04dc07107b60f741bd845501d2026c19580d9088609143ca85b9065e2cfc7688295095602bc9638d45216630fa14ac07107b616e41978b3f07ba03a404d83cb1a320a52197c071065e036407483cb07be0c4c37381f104861a449b9871d218e19b22dcc071065e036407483cb07be0c4c2fe8bf903e216e4121869126e62cb49cb866c8d2312ac01145dd8c063e742fd45c98b9227d420189f88b9327d45058a09141a190c359877114e107de237831303e240040fb802286b709b45234295a03626ea148c35b1f75091603883db07be18c211ec4a5095a18da11cc0550159071e4ee8b4b0a9d057e2a88a4280e30a441bd807106a6117c0f081dd02be08e411e908282bf0dec148807106a6117c0e981c703ba07842308a8b01da0c4c14a815f0da64ebc3c781f301d2036412285dd1dea14ac2e4939700b6008a2eecee513ba3fa452c85dc848b0d4c22f812b038e074c9e581f308c21e643c781dd03c20d6c1228533004647fc12486510b92) (q (ReplayFast.packedGroup 6 0x326e36884da993312b425285f50c5d312e33d8f0c989313f446d4c2792421dec48f4c1d8a7e13a24ccc9a10bbe2662513c6e50e16431a30bc3630c2d288636485a892a340e4112493d927a1dec49f493992f2179448b47ab895a12ac1c187ab08c523ce47989930ef62652479c7810f0a269a3d6c9730f0225ea2c4c5890ef21e1c4d4458992da1dd44b4423d847a25ac3bd8968847b1e1c3c189a680c323543bd88d680bf24e411e805f19f601842c4405f91e600bc02f84ad094a18cc2c187ad1fbe23ca2c4cf5f1b564a6c752423d847a0c244a8423d92a2017c11e8021002a28842c185890b2238548818dd4944308f449c8d5f005611d441d8087047a33ec49c8d5f005601844348dc692a3017c49c823d00c2031c45f493991e6017c00a801f125a22fc5f5807709aa237407b850323a224ca483c97909f225c247cc8e30a0a25e247bc46d08d6235428284f9116e4c5c466405f80be23ce11e8e0880bf33ec02f8fdf2262214c9858f4c80bf018447b805f11e6019247bc06100be326464d8fdf0f8620d401784ad094a28848ef862e91e70aa41848ea48a1317642ed891e885308fc2e741ad91a618fc46c405f80c23a5402f842900c208f478b846b02ba023c898885311e63bf4232842b118e23e406380650cf214240548907035a32b447b8f3c835b06b44ae807711c114262158509118d23de25684ab094a02a415a859f11ed23ce0398cfb2536367a214c061047a017c2358dc71bea10a4039929b1abd10a611e805f00c2371c78b8efd08ca10ac2b2857312c5017e030823d1bfe00bc78b8e8b02ba02443e19059106a017c2328efd0856231c0328429095a12ac25284750b0623cc05488f78c5e4f3493248f380c23a2c11e8dff005e057404887c320b220d402f8efd0856231c063850992ba01e448a82e11271017e11e8dff005e11ac7948061095a129400a801f00e612fc6ca8f61008a11cc23a830900be0b5426a85831ebe046407b862f24ea1b4c8024429847a37fc0178f1700c23a2c0ae80910f86416468f846b1e52348c45c930d11f210ac21484251dfa0bdc17688f311ee08cc0398c9f1b2a200c0228508847b08f47a6492992860edc4a8491b923617944cd423d802a08f477e89e5047a289c77e4927924e24a41db8934944f129400a801b017202b4057809f013a0bac57082a7118e231478b83b30e82235a4d9c96911c213f44b0492b894a005404f83e1013908f64d981a900c20b740128667047a289c2328f170cf2309c2158c1d1255309e7508e651d4d26ce03089b30352307474a4c1f91860ebc4624c1d80c20b740128667047a289c2328f170cf212b4255801f0856231c4ae809711f205647258f751ede05448fb88a517ca17a453d49b38cce08f416e8061004a019416e8061095a1294513863308ca160c515892a847b12b465f4061984e02dc66f8c27183a01942568efd1bfe19e470a8c1f0b3e12943178c49189608f400a802100c20934115846f20461c4438586d304523c5c00f866705ca386432780a905b236e454a89b31b6d018660e846b184e37d46ff80bb1abe011401584b700c21ed43d99059209620f442a8cc92689307e60e8c2708d602ec6af802b19be01946fa8c4b18923bf425684a51baa3ef43da904b1a1e11d260ec02f184e005400f846b19de337c77e8c1d1d824aac05d87c70f86362c3f4905917d6095c0318dad09aa04640048fcc983b337c77e8cef184e02ec032861d183a3b346758d7a983b309c05d8cdf00ca3bf46778089095a12948d98c1f183a19c4687c5830c6618bc51082b499df309c05f8f4d19de33ee2358f3299df019477e8c270176367c30e81fb19d719e47ef867117d646c43df8ce38d82094441e89d499bf02fc6134cd980e642ea613c4a5184e33647f58dfe99b312947f58c2718ca3364236846b19be383c274855709be15b44c34cdf984e31948f48d5e99b312942358df522ea362a632c46b00ba319265fcbe91aa1309e6138c6b88d6319624988c8984f309c00a801b119204ac03e88b70bf223542818bea98c719e43338f7e98bf3d6c3308f60930726044c18c5b88da11ac28284f911ca4c5c4bf4405880a4e52620c77112d530fe28d905a843b082c10e8022959b0d248274ac195820ebc1de8acc987b1d4c38e4c2b97c647ea432c55b10c9301607a93ef01e1131e01e832b055e05bc2634bf38b3e380a5f1c31901aa4d5a5f0c6751df92f6e54590130c952f5637386e317d92efe3cc86f8977b14649ab4b7f8a364d5a5b6cb6d13d52d565aa8b7d0eea2de251eca3d0bb627aa5b6c5e5147d28de6318a3696ab1ddc3c28b7e8b9b172c2e6857b16971d843274a4581ee29149d04a59870a296239ec70b0d8e1e2c39e4b498826070c22f4b4588220bcc5954b2d85ca098c19f843a965707748614b1b8e221d0a581d111003a4fea57cc51d18792bde1b9836916292bd608581070aa52bce1c084110d7a0d7c085855295e3104c20880b093bf0bbc4ef452f8a022faa18ec31d0a5e3e32575c80b06412b8e3c182e50869225e314889687b3051c20c83d8935b0fa44d64ae187aa15da56dc37f05ea1182565c1d321852b261bf82f508bd2ad61fe843495630ddc1ed845e93ff0e048618467075a27fa557c36f087640b48174a8583ae072c5424aada3fe1232555d20d0165) (ReplayFast.packedGroup 6 0x25ac15a45f984760dfc14689df0822129400a801b13160274495896b02aa117c03f88f30bf223da4c5c2b9117d261e4c38215117d262637186e50f41261e25684a50c5e255c0324983895a006c05690eb17d22962476c5d9131613f447648eb933623ac27e8988930326642e985d9133525fe383891590ce493a2fac5f5122910a6237846b085125b600d80ae91d31b9400d801f08d6124424988e916ca01ec2a1853f022d23a623587a70bf21242473c34906b20a4a27fc98309fe140c280899289ff23a427f88ee91cb25fc473896d11c925fe4bf896d09f626024bfc9870a0225fa4c6ca211322261c282898c944323a447784f911cd2696255846d08d613a485881130a9d267e236846b022613c24cbc6bf0d66252a4c8c4fd09f6264a4b6c4f709e623a24b5c4a5002a02744958aca92cf008400a801b003e259a4b2c021002a006c00f896492cf231c9ca81b3116d259647b939492c711b423590ee847b08f4030896a8caf018432b89aa922b12b4252846f122a1b2410a86350b4924c6498893492c319047bd495792ae33641438c6a92b31884468495785ba22f446b8959067f235472a85e51122414419f8c6504cd0cfe030876d08de11ac19f8233046a255c46088d311b23e4431d92b292b30b74664826598d6174445e80150036017404085f30bda234446986bb0c4209940fe88bf118625640fd93a092b30f6c1e888c7118a0dac1fd882c84cb4a94132495788de11ac119823511823e4c469495180c21db44bc8953128a0edc042426786e6099a4a0c3bd076625024a1c36b128620ac49e895112b2099e13390291ca924f61b5893c92a30dac19f823515c60ecc4ab4943912a1fbc72a8267046a268249ec3fb07662b8a43ac5d100c21db4237846b1f22179c31d897510ea1d32491c3fb076610d248ac46f1441102e2058f9a87330d441cc490f834634da036c41500d913fe27f8c5a8d8b1b1418f46ed8bca1bb20bfc3ff02fd16e637185b8921712cc9ef48e180e63612439c77917e9206e25e8f368f5b00bc23a40e983ba03a23d5c039280509be16b826e8ecb1b1c5df4547899a151a030c71f00c1182e65394448b930294a124511825a4d02287c4c119a111162538c28888301542874399869248921adc2810c150c765ad914685eb18746954269898214420edc07b1f0d074e237846b2011018602f877b03b6017c32b826905ea10540e9835b127a0e642328467068e0dfc220831d00ba019466f80610566031a220c46f08d6174428485cb13410e6613488d500be09a40ed82f916e90d6e13481db06b60bcc46a435b84d2076c02f865705ea10540e9846706ee252c1c088ef08ca0eb466f938b079a240c4ac8705154e202440d8399121602a4030431d84d2076c02f865705ea10540e9846706ee252c1c088ef06fe309c1b08465075a0b8411982670fda202c55342f58ef626a2134c1db07061b8c0e9865708de11ac13487ab08c60d341a98415081e33bc86391d1129e256c2e786b10d920edc4be8fe105e909a60ed838303a6195c25683ad04d2308c7f085ed0be6474437d86b10d260bd420a835b219a1d9217ac923134a267c4a7862106ca0bae0fe831c84d3195c4be88c903a6076c1c1835b03c30be449641db9a4608f40ed89430d7e017c4ae8c231fc217cc2e885ed122a25944b3836503fa08d431085750b2a199443541dba3a2348a0e9c23d03a6017c0ed878112c5076e0e9823d10e6344c32b896d183a25846a8895f09ee23820e9c87303a6076c689801f002a078407941d390e6195c255846d08d6074c1aa834d082a104c207806d0882265c4ad890f0a9e1b34278894f13220edc71d41d383a6017c3c0892e83a7074c439838308c20f8454a85c883a7017c00a801b08d60bac1348ceb018a0bd40e9807d09261eb2175c05f0cae3104222887307060bac964876485d721cc25684a508d62544175864d202e18bc439895105ea11445d582bc92a325445f84c418f02265a4a8c87323a225425f8c45110e60e0c9d08bf103a632e25f8c45110e64e842e4487390e61dec02f4901846e2302479c8f303b6078c45c48f38042005400d801f1202075c9ca4873847a25a402f8bf111e5195e02f865710e52fc60f188d486af140c478406d895a12ac1ab840f00d92bae0f1846690e71dd43b889a68caf017c32b8c411a262bac8e88d19129a1b1437f8bf110e625ea68cc77100bd21ce7f085ed10e52bae3b8898490e7017c3b8899d129a24844d1836503fa18fc36f8aeb10e531063b887771329195e11e8c4100bd08f6211805f047a346432b897b0be6308a32bcd1900be267468989850d8225ec6118fe10ba217b449091d113460dac1728235129a15d40fe82630b2a195c3f54d1388da344a6afc3d5114935460ef88c69a9b1b446a2c46d09b5348e11e805e92a3008400a89510459347e28188e0983b11b42358c1c9a331e0c02f4d158dae16aa32bc8710cae1b7a689c6cb09b5343e23786c90b55172602f8015003e03c407c81e10b9223ca5d5c021002a0e0c5d54cfb87be3f3a677c4ad0d1b10443464cb9802a007c65c49318c4224c2675c4a5002a027417c80a299bf24d45bac77b126509a6252801504d12d065ba891092372d0448d4cc9802a006c2358c81217509a605181d7013d0996134833904c932fe00a801f01ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e61f988d0887709ec13c90ba84cb11b407f89650d8e171c02f86e308de0b741ee908f14461e2c46c83d5118e1abc38084010e2223142a188c306fa0ccc0fd8021003e005400d939504ca1b7445a901f115e1fbc45e830506d617847cb843b04c622ec4b382310d790f66237846b153a1d3449b863b0c7e3e444a443379e1a0f6419b4543875e20bc78683d99e26209c32c905285770f5446383d50b8e017c758854301fe22fc1f682bb1dca0afe78686731e260c0c51142bb81fe150c45f83d50b8e017c75882bb03460afc2bc8a230db203fc1f688c50e220f6458d889711761b1c46883ff155e235236cc0ff118a4f345194579862a231215fc3d50b8e017c75880ff075e15e415f8a230626230a15fc0ff0a8622fc1f687430e16171c07f8543117e0fb415f81fb075e0aec0d18021002a006c00f939511b2099446193a701ca26b41f988af116a22dc45e88d10fde407c1b685e116591ad620083fb12b50aee15d85c78b8e233a15dc54301fe0aec1f688be85771ad415d88be8d6b0f540fb802518f6304c78642bb87aa017c75880ff14460aea2bcc0ff0da6230a2a1c0ff0af2150c36886c709fd150e35a83d50af2259c0f58c7b01fe12ac51388cf117223642a182652136321a2a1c46f08da423c2a186ae8d6b233c2e3805e8bf30f5446345d58d6a175436d45c787aa1e24463457981fe008400a801b003e4e549cb8d4d119a13cc46545438956007c3888151226d14ce3688a2687ab03fc1ea846d1936232a1f3c46f08da0f9c48d86e7080a1b3c803440588de11ac1a885c687ab03fc2378021002a11b400d801f07aa017c20286e50e1610542a193950a661e1435786c711a9150e07f84051fde233420a83d50e161b94237846d0a661abc36384f511a914ce07f834307ba0b7423083e3117d10161ea805f01fe23643ba93ad11a90f5607f8021002a006c00f879b0f321012132c26507a90cfe19f8ef11d763d5a19fceb51d2e3c0215cc5250a5a14a4486899f131d09962928529133e233207fc0ff067d05c6438863f0dbd03fe15c93a301fe05c413288d6867f03fc19f451788da1b6426d43f3843e15e21edce2b10ca3bd20b1c4ad094a18bc92d863481ff05c445e88d700c21db415c817105d60ddc4ab84ad094a005400d8533082222fc55883db24b618bc4ac88d102c63c4c35d88c507721c1445c8e5f159622ec03e88b706e2366c3918d3304a203fc4534163894a00547fc82bb02c6027215cc8d700c21db415c85170ba223544618085117e230c46b801b07e60edc4628ae101590cfe0b888bd067e235a28bc17119910fce46b88c3078222e21f3c509123a17944d042b982e20ae41f386c9002a006c040807d0be616b21f3c2b9217617cc46442b9857205c40108015045612b4252862f12ae0f9c1f98eb287cf05c421c42b982e2008400a822b095a129431782b9075a255c175838320ba195c3ce88bf0576027472f83e7087322f446181fd11a10f9e25684a50c5e0f9c1f9c95911ad0f9e255854f0036008400a801f1db623649ca83d58a5a22ea1a8c4ad002a006c00f846b15162a2432542eb917a0b9446342b982e2005400d846b18d6020424885f311ae17b445e88c311a2256446983650d7e0baa0b8c8d7057205c41a888be86b740fc4c04351842a25620b8c171057218744ab8351057e22fa1a8c171057218744ab84a5002a0adc04f41718572187446b846f02e21a642d5895882e305c44b689df0476255c1bf828d0822005400d83510bee260c03f435191ae256415c41718572235c0b885f512b105c61f382b90c3a235c030896d0476255c237846b0f421e9c7c9841f02e20c541a883430d320fcc146828b0b5617ec03d8c1d07aa00941ad859111d50f5600d81c5015905c621c834907aa0f9c1f8896d11ae01843d0841f0f4e0ae430e801b015a150c0b843d5857218744ab83d5117d10e64b6823b12ae0a3414588d700c2262415c896d002a006c4aa85f712b10f9e15c851708720f9c30e821112ae129400a89288af311bc68a4517895a11bc49882190dae145a21cc37906260ae430e896d0476255c25280150036084421c828b057e45d404e80e500fe15e42088ab08af3235c030896d0f421e9c20f88e90add0ae625684a511e618bc31a82b90af20de492d4579894a12b447988d700c215e431785f50f420ae445285f905723c344ab8ee511ae12b425288f30c5e17d42bc88ed12da01843d0841f0c6a160c4c4898708da006c15a80ad21d6260c4b18753207a447c4d989f314563b42476c313062a0c0c2fc8f0c857325b446b80610af212b425288f30c5e17d43d0841f08d611bc7c987a70c6a26244c3876d0476255c00d83ad015a43ac4b18753057224ac1f983151306235446188ed010924ae237846d062631da15cc5430566160c126801508da357c15c828d051617dc81e92d906060d6c8358c2e85730f9c4cb81c5075a01843b68349070a068409a89b3118a0fec793417192ae0f5415c83f302d605c40d048f3917e255c4c388f3094a005415c817301390f56252801507aa24a604e82b891e7261c4ab82b7117d17e64a089288af325b411d8957130e0dfc14685d113be104446b80610eda12b42528015003617e43178635193217dc46a807f0af2230c47983ad079a411438288c491e7104400a801b00fe) (ReplayFast.packedGroup 6 0xdcc1a8876d0f1a1e544bd895d0d660dbc36d889310160fcc1ad8379070a251447183bd154d0fce07f82f712590dce237846b0ba2176481f897686b705c4174897906a21e544ae80ff095a11bc235837300ea0d6c81f8fed12ee08ec2ec864d12760b8c3208f0286b705c407f837300ea0ba44bc83510f2a25741b7878d12f61acc3b6846f08da174436d889b203e0d6c1f9859f0b3a0a2c801823b12a624ec171892287e705c4174897906a21e344bd879512ba1acc1b7876d0ba21b6c449880b06b624b41f992b112890d6e4bc86b306de174436d889911060d6a1b9c2e912f205c41a8879512ba0dbc3c6897b0d661db41b9896f0816174436d8899110610e41adc9750c420d6a21cc2e912f205c41a8878d12f61acc3ca895d06de1db42e886db11262184237846d0daa400c4a9870507661c9430e892d07e62542205c97b0d6612b4252846f08d640fc4bb85d90db6224444c887110da102c4ba86d51fe216a410a8634881711ac237903f12ee18849e18f8d127607ec2d0437391c6140c4bc435b88de11ac2e885fb1f2610a449d863b05c619fa1a8c0ff00be1e1c4ae82fb03c60dfc80e42e986a225f43c8806105d225ea1a8c171070e0d444bd87971f6d0d460b881d312ee18fc38f80610ee21c0c2fa879d12ea257431086bb08024acc45688610e4505c62aa846b122e05c44bc835b12f601843b6879d0f2225744be836b05ca1c0c2008373080a0d444bb863f0bb608d444092b31e7632b445788b110a61fbc441904b04c63f2c33f437382e225e41ad897b00c21e744ae879112fa1004381891705ca0dac3b6837315c6209c828906d0e9a24ec31f887512ed0dce48b835b12f605c44bc80610f3a25743c8897d0e0610041b989450dea1744172876d0aaa03fc2568021002a006c00f846b075a0efc9d08163125a0f2410f809712ea17fc31088750c9e24ec321840b1c2e4df479f437386d61afc1de901115c50d6e0b88979002a007c82b8d130c8e03da0b8c91701fe008400a86eb0bca0d6c301897506e625ec0b8805f0f0e1dd44ae897d03c6105467d83d1928a08ac7bc41718eda1e349e0897d080a22440b8897686e725d42f284ad094a1c7c0308e550c4218bc44d901f06e61e544ae85e3127a2514496895307a222921b9c97d080a0d444bb863f1ef50d6e1ad80ff00be01843c3877512f625744be86cf03c61054513834307ba0b74233435b922e1db41ad895d0f361e544bd897d0d663954381889111264144430906d1276104407f82f312f60dcc0af872486e725ec07f81e3095a129401080150036007c1d68b2b1e32020c1bb80c7128a01941e08635012e0f221adc76d122e0dcc2f282e507ba0d6c4bd878d12fa10041ea889b203e10d421d8a23087225141f9892c887712b43738be916b6352431f897688730eb436783af12a624b43148b1a87ab1b6c35b8d4d12dd0d6e21183730dd611bc236871f1caa26243d088931136202c80f893d12a61c5c801892b0daa25144b783bd0d8909962368e74835b1744237846b0d321b3c1ad83e681ff06b402f83d501fe231c132878711aa0ba63638a2706864e4a132c1ad00be0f54463877911b106b613283d501fe12b4237846d0eda1e5c3c685f905d216bc325843906de10ec18986d30b8e142446c81ad08021a1421a83ad0d6a288c35787010e9a22bc44a88bf0baa15e235ac34b19a635249d7827b22ca087c2fe45098b5e11bc2e88509130208642d44685904e414441588950bf2100421c836f05d21db436d86850c7e1d322e3c43b01fe0f5435a443b84ca03fc3c688d908720ba42d785f904ca03fc3c6876d080210ec45f86d90e0e230c0d685d9122910ee21c82e90eda10ec46185c7115e22542ec924e8b8f17e4200843905d216bc13280ff0f1a1db40d688c50bb21d34927868b112221c445f85b5279a240221dc5f9080210e417485af04ca03fc3cb876d11860dbc23783af105e3b8c41585d11302203436785a903f64eca21cc26501fe1e5c46a42e984ca03fc3cb82e911a90fee18982eb8da61aba174c43b11a61b9c2e382e90bf2099407f878d0eda11bc23688d9118622f4200924f2542226460f87f1117e0c5438893cd0d5e230436784390dd90ba62e382eb0dce099407f878d095a11bc23684290c9e0f7484788bf0bf203fc9e682e9183e3b92175c5f904ca03fc3c6876d07aa0bac45f84290db22364461863b07f625fa35ac2eb135a22fa2e3c26501fe1e342fc86e70da611bc23683130d5e1c4435a87010eda11ac2e3889120a2236454e874d1f5a23022e3c0ff0dce1b4c237846d06261abc2fc836f0eda1b6c35b8fdd119510ee13280ff0f1a174420288d2857f1c2c363919e857726946a688e484cb099415d8021003e005400d939507aa231c252809f013a03fc3c4805f1d620afc46180e5135a01f463542bf87aa231c3c4805f01fe0054252809f013a0fb415f88f70d8e10ea15fc0ff002a129404f809d07da1b641d782be88770f5446380ff08de11b40fb8ee50d5e0ebc38888c485770f5446380ff002a1294132809f013a0fb416e8b3b023e25949d087410e7a1b1c461876d11b22c6c3a18401118a1c042a1426587aa03fc237846d05760b7446389650dc61b1c2e3805f0f1623641ee84010d5e288c84787010e2223142a188c306fa0ccc21d830704ca)) (q (ReplayFast.packedGroup 6 0x2141d6845e826f263c4d384fd11e101b609b806d00be05940b181e100c10596171801a826f01b402f80ff0f26018409b82f9126904de3c98061130a0e0c20a80ff026e2a640b2416382c6269a11bc41507061e4c23141e18f2a13fa0d9c23b0c9905964788501132901b6235801b092201b403a416386ae2612036c06d01fe017c00d82e303c612b42528015003e18bc31a859d05f2059455880f680db006c07f823700da13fa061c34921e501b602f8015003e03dc37180ff095a12ac00a801f06261b34863871d079603cc0eb838301fe008400a801f247e03dc36681632742030c036845f05f60be486040ed8be6006a061c46f0be6169203ac01b189e0ba202fc01b01fe11ac0f0805f01da0aea02fc01b002a007c1718d4d01e6017c19f8075062603fc04b80c306960c9c0d940c381fe0cfc03a809707d207640ba805f135a1b4c18984ab24b616e45118b1b24ca066c2b7405f867e006c32380751a9a0b8c07680ff002a007c02f80f303b20c7c2c44075803e01d400d82e3002a35340794075867e006c17180ef00ea1e6c3cb833700ea1e5c19f80ff03b20fac0aa801b08d6030c627849281870c4c00d80ff095a12942358a230c660d2c2c183a7227a167c10c849507ce32346728bf30856030c665433f80360b8c00a801f1a9a03da19bc95f1a3e25a218fc3e3261901d603a80fe85db0b8c07840ed81da2b5c29942e988d6124a171c0ff046f11ac0f040ed803603fc23580ed03c301dc24940ed8dca1c2c0768cbe83a7308c00d41b388de11b4511908f057906c635f8617035b4b8c3924171a2a23c320b2c34d00d904de07f8aeb047903b6237846d07f5028e1718ab480eb07642b9401b80ea2574076897301fe1e2402f80a30f4625f4200801b05ca0b8c48b893b125a0dd49e689ad12a62514054870706b60d8c484874d035e3f5200dc0ed12e601d44ae878900be028c3d187a50d8e25f42008eb108de008400a846d0036007c1ee8a23211e1abc380871112a6150c4a28137066e0ec41e480e5057504de01080150036007c0d881b30792039447140a380ea03b44b9895d0f12017c25684a508de11b4051897b0f4e04dc0b2861d0c5e17d4364891720060dac4a983b3124620a4430872882cb04dc03a80ed12e625743c4805f01461e9c4bd846f08da05942fa86c90b4a343c48b90030ba2179c0fd836b12a625dc4918235273220aa0b2c137014601d4076897312ba1e2402f87a712f611bc010801508da11ac4ba862102ca245c1b585e100ca05c44bb8f9312760ff4416895320061b3437783d082e325d448b85e101fe12b42d785ff125a0bb449d864d12c10596051897b0c4204dc03a80ed12e625743c4805f0f4e03fc0e989770ba60194178893b27861904438887f0cfd04de051807501da25cc4ae878900be1e9c25284ad05ba0b9448b85f50c5e0192051c13707ba0b74051413780ea257407689730f12017c3c589791d6211bc2368a271446423c36981ad128a0c7c927889b203e0ebc562882e814703b44b9807512ba1e2402f878b12f211bc2358313062a0d0c1a7869907ba25144a982e505c60ebc48b893b125a0dcc7c9902703f60a3452f85fa80eb03b44b980ff0042005400d801f00ea078405184150f1e017c0b8831506860f744a9846708c219ec0e581d702ca314c48481370791028e4be81e100ea03b44b980ff0eee017c3cc8979014608dc1a68b2b0a0a238a11bc07512fa03b44b9877700be1e644bc84ad05d20cfc49d864f0c860b8448b892d06e610a44d68977128a08dc927889110e241442da868b15390cfe03a81e101da25cc3bb805f01461e6419f40a381fe129400a83e507c61cdc22a80a30bb90ba603a897d01da25cc0f082e906a20dd6237846b0c7618fc7c8897686a31ddc02f8799095a11bc236833f211e2fa4669433f81fe2d1447c42e980ea25f407689730eee017c0f084ad1276193c3218cd3144601920b8c78f144e017c363878512f101d60f0817112f60184174846d08d601d43ab84e880eb25ec03080ed12e60ba4252817100ea24ec1a8879312f211ac2378f9312ee176420a86e5095a11b416d8359069e08ec27886010eaa0cfc357862f0c6a1b5c1e6435192f601843c9841506a203fa03ac97b00c20ba43c9841501da25cc07f807506a32cac47c407592f60184174879301da25cc22a88f902e225ec03082e90f2625e420a846b0232042c03a8067122e24e44a282e104663ba44ff81fd04ce01148b741e183c203fa18fc8a512a505c64bd806105d21e4c076817080eb03fc17d84ad094a01d40ee90c3018e0194159863485d303b425589a50a9625c4174897712fa25cc29480ff095a192c31f8f5309f6159447181dd1d350ba64be8973134a25c429484ab0a9625ec07f84ad094a05c420285e712ea18bc3108f5109f6159447181dd1d3105c6483897281db05c4174897906a20c7c1b7837506d22574471894501da019c4b7810b09ea25c218fc97912fa1dd402f837301fe0c7c4ae82fb03c61e6c1bf897b0d661b6c448905120da24ec208845f125a2ac41e6c3cd12a10c7e4bc897d0eea017c1b984230f420f54448889310e2202c18f835b12a61c441d6897d095a24b49e688970c9e24ec4ba84290c8a25da1adc3af128a26b4496431f925a26b44a286b9063d0d460b882e912f2) (ReplayFast.packedGroup 6 0x10ac86d81bd02ee04640559141224914e69c38f148a674a6c6ab45098a120782294c42b1975142628385090a2f4a6c6bf4509a616214c42a8fc120b23ef49c38d9c8a0f4a6c6b94505806602d40258fb121c513fe5f48fc3071d13ee3338d5289e300942788ef689f319ec7b744f19a5a00cc25980b5009642a44e48e1b05d24fd407e8b270aee39147888c8f085612c61c88ac9143912b63d5909f06f64eba255cd9d0cce35fa252cddd0cce381a241ced50cce3ab2237cee51f7a3612236cddd1b9a3ef46ab41e183c239f2235c2a10c3d10ee1548731255910e62ab9062843b193c05489dc802b005410e4429802a30fa206c0150c49102e00a9178880b00546524115802a0452082c01502090fee00a906087e7005433643e7802a3f221f1c0151f490f8600a8f7687b300548fc43d5802a485a1e8c015271d0f3600a90868797005438643c9802a49ca1e0c0151f7d0e9e00a8f98871f005425840d7802a035a1bac0151f01008e00a802286e726f495543698eae15ba1adc0470729019e1ac806726b50d5e28e8cb121450d461579338869b22a423a433f81a64d5a15cc32b1815078619f82b900ca07847358fdf0f7e20f45f5802f096e418c33d84b71d2a2b9c3ab84f30a0e29ea15cc07305710cfe0438dbc866f44dc71b431fa476184c3268a7b0ff602a44528e61254e054a145c5730a99021e043870905150b2633c8ed085170ae4019828b05924fd403242c983c20ae414582c900ca0ba600a90a909663f240a48e1a8593078415c828b1b5e0b2414582b921c636bc019804b09223ec2164c025056e12cc03242b7802a438c92a8033215203f44e482b70c262fa46478289244e15fc38942b9810e359a145c087016a359a130c4d126ad08f6142838e834b300c53d40879cfa021c0d28045096e3f2c2c8826083fb1b9c8c8409fa7ba003c05c858f013e12a45f441a5834a021c73e81fd1b8600a416441fd847a069473e828b1b2616bc9fb883f226242846de41a5834a021c01481fb1cfa0ae474e8e2103fa11d20d2c23d05163a441558025190a0692145ce7d051608f215ccd250479099e3c79208810f0ae4133823d1cfa021c174830923aa3a72174cdc30cd63702043c2b904ce08f473e84bf00563a4c6de8da5008a4fdc41f88432096021c3d6915f1d1d0ae613382b905d10bb69138aaa85d308f4171ce91061236f215cce5b047a39f40b9828b897e3a4a0b9c1731cb9099e11e82671cb60a2c1718c2505710b8e0128e910cd6323415dc2a305aa02e447a42b99d4619ac74f428b84ce0a2c32c8e90851708f472d8e93054609ec16a80b90601099e259823d0906396a132c03b09660aac8c5827b269631a2130d16f106220d441e88550a724b3211ec23d1d2219cc735423d9cfa187411e80451b7a39ac7ef91d527c646cc3df91c919c62faa125c25113a908f60f08e7d047a00a425b8cdd1cd508f611e82439cd619e4747423da696396a0fed10d23e9078674981d38cce39aa0d7c6970a45069e514816326c1069605c858e82e7184c35382d5054a09ec32782ff0e161a843c7902282cb05849e54163847e17ac8094137834a06bc0d581a714c103fe36a910e81e70edc1da89d281db3c5c6258ee4810b00541218249004501d62f3901280db00548768c090ecd018696e901317d9017e73581571c550086027824a803f3b1c77f826104ba3aba00ac05f094a12b400a862f00e9006e25b8cad250611f200ac46f002a1b54236801f2006074c2e8805f004208f4235801b05c6124c2fb85f30bd201743d38c1d00c202140368163123d021601089b280db0b944a1406180be04da00fc1d300be008411e80ed0f41005602f8021047a26240e9801b0be61e9c3d0806112561d5400d82e301fe005400f80f303b215ba030c01f00360b8c00a80f68043006c0368015003e145c17684a5095a017c03681fd0daa18bc042851702ca018400d81e10f3e105426a80ff02aa410c132893100420bec179861f1e2622944934021802a0084132822d01fe075c133844f02e637445a08933125e01e414585051dbe2372133c0ff08d62cac06190471319099607f82f907c24c8a0fecd4500d90786689806c82cb0214036805f095a12ac0108015132a05944d386cb0706006c5128a750c721e4c37e8517134624844d289ab0a96192c2f9894d04560ae431f899d03fa3b720b2c05f010a2654236846b03c2263c98b816483c3021402f84f91329059628288f0810b01b428b808482c7312448c408580be01b43ea801b08d603fc249807905c6058c03089970eda1e54042894f11be244c4a58703167213f4448894720a215041ec840d1209021602f806d0faa006c23580ff0922124c02e807902c601843ca85d1010a059416e82f305f2249449989110466099a042c0610eda265c1718085135223bc3818aa70f62229c392862104ca266a042c0610eda11ac24885d10109059602f806d0faa006c23580ff0922124c03c816300c21db44cb85d105c6078c1d683c10186411c0f0836902c9078607f805f095a1294481893304ca025c31785dc82cb1b6c449880b0642078427e816511b5078648c816583fa0994475416388d603fc248849300f2174417187d503c611b44d388f1129a2bdc27e86b9131e307485884e90cae26ac1a483550a4a1db43a8893f05e6))) (q (q (ReplayFast.packedGroup 6 0x11b6139828505d910e616a81fd237d0a261448439004a377221cc28908724a446bf4439887211dc9fe81e088730a2401791e908723bd2144c025051237341448479006211b43da9059209621542398cad004a355c27985c688db009423644798cce11dc144801b004a01947018673060600947038613017603f495e8be90b1e080a144c28908f235cc125cfdf0f8641643df883d17d619c4360867304962bea23cc4b708ee11e42e7c3bb03c111e61448667096e4aac33d8beb20ca1efc41e91b31b3a367c64e84f308f2365a144c667096e11dc83282890b9e2fac25b906508ee012c8f480bb015a205c24884f314710a2625b867320ca0194338830308ee173c2c184b720ca174c14491e90ab10a2630984b720ca155402580bb224203f40578be904060a2437a845b1139174e8f48c9d1ecd173e2b281e0887312dc21c45c7896e3ef48c292cc8b73147c0a845438b1a315a28bc2dd075a10ac2328b228a1310ac85c446981a637221c9c4b71951013e2688690804b009462780251b5e0e4c0448477096645d40a99243009d0e4e0448477096645d40a981e10b1a150a027c6791d590096044847708d2054c33585b9011211dc2348153004a07841c9804f096e366c69a8c670cbe19d49818cad1ee23dcc7b285550eae34e416a80fd023633c432990ca88d30e4c0278477092a145c2e38d31018a11a42848cb71475171e33c866b1df1145e1c9804f08ee3dac28b8d31018a142228bc04f0726145c7b545b9872601921d4cccf24e10e4e0278039072e45cc4f2808908ee054c0f0861d060612cc24a84b70726319c33c865f0cea4c0c77d8ee5198e3bd477e861307ce0f642148757088a38ac1d48bdb07220ac45dc858d1d590e4e33c8d7e816f35fc7da8d72809f022423b85d102a60e4c18180b7009e4a242548286816f022423b85d102a605b47aa808908ee174405b81528b5710a415b873f0b6e495a2d2c4a70ec2064c2a945a1a3ce163e1448ca68727013c04484770ba2054c0af928909520b741ee828797d246fa027c08908ee17440a9804f22ea12cc627404f809e16942d0858f1b51013e2d285a1011211dc2e8815302da00e42dc8d3123de031408d8d9b02560a1c8918f41002e013c81291ed01e2173c2d583928b73022423b85d102a635b42d285a10b1e36022d2c15f011211dc2e88153018a046c69886590c3a16846278d79073e361a2d0c08908ee17440a985a10b4a34c4062811b0b6b196476a839f1e29169678585a18b1e022423b85d102a605b42d0833d016e0194933811b1e263b4c02284b71c8e343475e87f7195a20d44208c728b433dc42c7c08908ee17448b981528b1311942948a2c88df0abca064265884249d20a9c01b04ca11bc0f0858900e6377452b8e03096e2fcc2b284c500e6377415c8deb085609bc2cc858f10b21f8c4298fc100e63774025803718720094066802303da164c85682c10cf60a5c704838d1b72054c39992e68b2703340bb920b037205549fd458f90b21f8c4288ddd1bd636cc89b8391286244043ed458980360994237853303c111be237861d004a162469682bb00c9162623780250b12057a237c02508de07822c4c2a3013d11be2c484b30562272423745899ed634d40328d390546163a237d34b08dd15e6157932c895700ac62b43e982ee378a132c01b04ca381c25f84a484cb0fa4132815f097e01cc6ce426583c236bc132846fa5363662132cdaf03c24a6c2378265095511be627846f00c9152e2af8e708a8700c4833930a8a5314a477e842f1dc90fa694d81e08037006c1f4453996ca323a1f4cc4f07d1145e3398ef68a13222c23484951475141e16a81fc89e310ac926446f897e36a21f4c1e10a0e4c2c429904b25363f2c6cd435b90aa4164022802b23ae0fa200dc01b00e60d6a1f4c85310a2412c41e8475181a11f21adc01b03c234946e68d57005221a43d9883d27ee16bc25f8d931c0d0ade1e584fe849f12cc15580b9013e33da0dec2c125d902ae70986671bc1006e055861303c2009415b85331b9a30e4018930b0aca214c42c904b0fc611d4239858309aa00d402581bd003603340b480231bae4b4c3fd922b241642b200dcdb326162144425881b1c02380c299856510b21f8c6e6803110a6412c23a858308e6135430981bd009600d46ee8c39004a11bc1f4862d0036108c2198e0922421d5c3d08a8b14f6441c2f685ef064a48ec06b92de80371594018930b10a6412c23a81ef10a2212c40d8e010c2611cc26b85870b26215c4038fc1186e0c7c3ab90cf14f60b042d782e7052e006c12a824f06b50fa6309862f08521ce41f483ed09fe45742db861488df4cb418fc67b1c1106f66ee8deb085600d402581bd019a008c30987fb056a07e491d8631063e1a543518a7b13f6280c3ca873e837b37746f5842b02ea44dc6d990db037a05dc08c90ad01ea0b0418d83c2856f078415b929b09e2366215bc3970c260784012930b2536214c42a881f20964164284803108ea11cc2c184d517ca0adc38f846f0a2e10ac25690b91ac514260128d73056f12cc05a82e9056d120e3338ef6815702ac1cb84a4864b375c1af812f064902ae28481e1094a02ac77d8ead1dca159465688531f8212cc05a937f1a1a38aa055c4832616214c42c87e310ae201c7e08565096602d470d81550a72) (ReplayFast.packedGroup 6 0x137c2ad8534801b07bc03592ab0f8620d43df8f9f0f8e1ebc0fd801b005e00d40258d091a16341c3098e3900920b04161864d24ea02cc05785bd0b6e48ec0bb840b084202ec011813f03420d7c06480cf0eba0d84006813d0d5e011c28a86b108ea161c1ca4049a5561efc7cf87c70f5e07ec01a804b0c2645dc25080490c9a02cc91d8177242a008a024c01b005e212478692ab0f8e1ebc8bb860f0942127c3df87db03de1f1485a883d1f3e201c0fd80350096342c68382d905ae01243d480c90272008c0fc9025064a2fac23d816f1a5e3a02024c01b1a12001c0248047027a05dc8538e8117d644f436084d7072a095421882e6834f10a427f415f816a0ba2035c15f003617cc6c680451e8e01ac8e28ec280d711dc2f1801b1dde364c2be815f1e8e0a940d381111e1a49ec035415f8c3a057a2f9c01b0bc6130e0398eee80d7178c1ee847700e6125401e82a50c260b546c9811117d249d42be806b045a18c411483310e161cfc89084c300a633822f4c57d034d178e00d8f470c3a057c2f4801b0bc517a630e815f003617cc025861317d211dc248861d02be0b7400d803707a2374c74086710b0642542f491210af2130c22f8f0d245610ac09380cb16ba0dd404145f3a3ca3b0a2f4c01b0cee3d32261d1210c9a433c05984c30ae9179e157832b229d178e8828d8c8b53507c2d4404f8a4615fc02745a990f2148c34b85a88a0b033c0668522896f05d4220c0cd004510b63c6920887c307a487643bf97ca06be1e581af0e7d057e00d8f49096e057a17ac42d1e19057e00d84410bc6141412c828f072e3c3425983e722e600e43098477092a057c4f58097152605c4066852105ea44841f093f9014a02a42ba864c85eb11941df91870959096617a82591b1d0efe5918b31077e2a4a282c50508ee12422f1c4410036376c6e5801b1f6a37e2220c61308ee00f42ea84b3072e21ec15883e7016a092c24a8be90c664ab42d1859b17b60f2c35782bf099613345b3442d8a5210b473441f583ea00f4220921104560fec06e80e10751177601e80f711460ea22e1d12117d200f422085dd04160c9c00a83fb01ba033c06580e107521abc91585c30e89177611585d30afa2cba2eac01b1bed174e115857d167d173e54b85df153514364f685df13e1096617a8d7d04b235c20afc28f160a0bd40af8d8f1f6a35c2279c3d90ece06647a18017029512de00d82dd07ba093c6fb406b807a15f40b1901305fe0894042823701ba01aa17acec71de20974755424b86860d3c1498836846b0f9c2148bbc83d30d4c809881282bf3bcc6be8ddb09662722055c50d2371009615791948037057c16e8025003607ec184823502be0094967801b015600941848d9b054a32b40f48cb30222366432f8d9c83d311dc0f084bf0abe15a40f48d9c82bf009417a815f004a006c0fd824b046b42848ea82348497009400d81fb0cf2092a0afc15f004a02ac00d84b71fbe2fac83286710f7e20f436081fb096e35fc3338679247a13cc66045339afe19ec6cf448381a60f52055ccaf01550c76195816f17cd02ae039831d00360a0423b80ab0a650c7618e865f09050c76039831c8b2b05bc514832b0256399a299cca703c10c76032831d004a11dc05585d303c113ee140846e863b006c18e82810b3e2fe418184770156379c0f044a58cf22f8218ec4770156078418e8f6d072719e477d431d86060194309801b02a72fa46f340aba7fa009605580250a6602ac01284770346054c039858e81570c7427d84a5015618ec23b81e1004a19ac93f85951c150c7605584a508ee078418e839289f71294055847703c2006c35584a505ba0f7400d80ab08ee07840128c43017e0b5488c8f8501fa4af4029907719c246f2252c15f004a02ac23b81e1003612dc18180650c2613ec2cc859f094a01141c98e011d7a4d0c70490dd094e171e9738733056d13ee01284fa894b0094055847703c2006c61c8c35094913ee2c78e02894b379c6ab4471865605bc5f380f5003a13542388a288157009470380ab0cb20094702437180224c12144c83f267d02ae00d847703c202ac6598025094902ae055847703c20094701861d0606006c0128e270cbe311c70682890cea02fc152936f1c32498c670928a851300941b840ab88ee0784144801b09f6171c03980250155171e1408ca689f7006c0128d591aba32cc27d4289804a173c039837080370094144801b1b9915d60428a888037006c2ba91f50f6a412ca0745758b8e0a242ba45cf804a197c6ae45c780e60a2400d80250b1f19e46ee43718cbe19e46f2435b80e63572144c01b23aa0d6c144858e86b70a24756867900350c7601f91188513479400d41e99b3e31846cb405d88423d0a00dc0250b8e380c1b884770b8e006c14485d500ba00942e7405d8c76017416e83dd096e11dc249835b017e0644533823924c632b4168855522da080c7c48457063a0e240f445d586e2171c0128e271c01173e16e83dd187246fc703459585ba0f7461d91bf1c190dc62e383710aeb00946ab437180e60a2211ac4b70f7e1f0c41e9059106a4cfc57d92f321921eb411a83710aea1b042ca45c7896e11dc2e7828900e611dc24980bf1fbe12dc23b87bf0f8644c441e883510a6432465684f30a0248f451c89b1007e4a5434e458f80e635ca23cc2a925ad)) (q (ReplayFast.packedGroup 6 0x3475c80310566318433a8ed684ab19e4772415f8062057c12a828723ca0a5c64e8d96852f36642dd8a7b0eae4034299428784aa30c4650803102be09541618287052e155412a815f00623b6416090a117d61f1c40382c90ac63bf42808062863f13e477b42c9805a1d5c53d8af90b76391481d8ef710920b9c78884230e6e1e8a14bcef50a5e018a143c2c3052e0a1c7b142c3a50a0ace16a900d14e649d41218f62850f0a1c8e94297850e3b62146c54909190a1e16081f9805a07bc850906303f21f1a12ac15f00ae095425c82871c06474c2dd82c114f612342ab84c50e8e137442988511f82212c8bb84a10a690a1e2e8825502be163c29280572232150c6de42559c02057c12a8e03201a16ec6ee8a7b0eae0c7a12ac58f1c02318433a8e088487152447f41f9893e45fa0afc031001a17d40168d8902be3ba412b92ab0f8e1efc3e187e920b220d423980632392135408c8009007e07fc18d80f503f243e40f041f982aa468c0b781610582090a0afc22f0c3a0c0c30982d51b26193c0fc8f2b24fe31843b081e11e6619d42b48f2d0b7a11b4176815f1e0e0b0c4878c071c6641943e3849f0f5e32220fcc02d0c3a0c0c30984b9214241943e1855f106a07848c682871e59057e154932e806300c4761815f0062130c44f8fb51e8d057e018806b801a3c7a018c03100d6057c44f82c882bf00340188eb880d701cc75640318c3a0c0c0258073001a01ac259815f006635ac4e490a921c6495405a83e705660b5c5708feb04aa00c414b8dcf191e11f42a38a59051a0e1c2d092eb0a7a07e401180df0e9d0a5e05a80871f6a13fa018c0731dee00c4039941110721fa47748dcf191e09345034255a1c60b5c05a92550066057c259804b0c262fa4647829724c6095227fc07319f23c2471a8c8f08560e44146837f1439090e78391ab1c6501ae121806b0a7213fc016889f00e617dc95587c70f8644c43d7883510a6463430083bb0cf6127c2fc8f6e8c034c0c7b145f78bee163477b45f78346017c89e44ff8a7200b4035889f09fe47a495587c3106a463474744ff8a7200b403592ab0f8620d48c684fe8b43275c05644ff913e13fa29cc06b113e01cc307406b801a01ac0f085f50b4217dc95587c70f5e14e424f867b1e6617e68708c5c8bef01cc77445a180d617dc0f0406b8c3a0c0c006861323d217e42d0867900d6327479a45a180e632f42d08bf68bf3003430e830300e630b46ec85a11f6a37ca121c073001a3d6412185f9033642b41608603113e1804307ce031f6a3772301c2c11be2180695587c70f5e32522fcc2430bf2227c3008f631c0612e41dd46018062463441a88550cf201cc8b045f9848617de0068f2b097214e22fac00d1be1090e7ac807303c2227c12145f3a04a07e22a1cdcd1c06380401885428bd700d422045e3a47612322eac51d13ba229408041ab8356297229cc3bb1be1013e309931d0b5218bc396804f0a4613342234515888e0d7a27fcc9d1ec5136e3098be90732063427385c10c92154c2538ff50e72069a258cefd0cf23cf223fd1ab1c7111f60258b2706920424146916a88f7376c23b8e28888b184c222838e842f085c84c4477805e2122218c6130c9a49d42be875908163e721f4c40b06bd0e5680080d300450c9622a856c863b1cdc52842f7855e20ca174c62d0796408a14bc04b006a0a5a035c0350096429c5f483cd1492329a006c06b001a024e16e83dd049d01ae006809302e601aa049c01b1bee0034049806b05520b741ee82d51b2601cc0fe92750b7a0ba43b0846d265e0bb2049c5d50126003403982c305d33f7c3df883d05d10b0e16a819b05850ba6006801b1e8a363425e8045234e364a161c51d24ea22943fa413f8ac24ef2049c01b001a024c6d88e23005a01ac95587c320b204fc70e807310d2358209fc13f0019024e1618175003637dc00d8f0d22a2003403585d10c3a18ec16a92750fb2006c7ef87c70f7e1ebc04942c3801a01ac09fc2dd07ba184c14340939f3e0b741c891ab027e270455084090d020bdc43f8a8f0ffe08cc1654069807621ec694809300d20f3214bc3cd0a710956309838f009e1c3c38a862f0bd6192a128c78515a908063be864e8273167c064c2af063a00745cf4049830e0592023c19321a1003600d8eef001a37dc00d83971e1a45cc740842b008e363400d806b26963b0c12b8045085612cc3098fbd0f6a1eec3d987e5103e201c41e820105ce160c1608be50c9a1c7c2d790b908fa38e425e83d91e89011e1cb91731e1a12cc6858d0702be438c05a9255139238e47fc82d70962323a006c01b1dde00346c6804500d6174430e863b23663f7c8d893e317d61efc3e182510d8220f482c886b08fe4bca006c01b1a0a34246858d071dde01ac2e8861d009600d401785a11d020034761859f050209bc237808d1e1a1f1c3e2927b08562fac89e87af216a1b0426b80471c72033401181ed00920a6414e82c1071a02cc6d085930ab63d12024c60f0c21011e04687c5216a21241f4941c801b01ac00d81fb1a0e342c2d08e81006a012c309800d02aa49ec0ab8f0d1c720334011923b0ff607e440986a90d2a136c192400d83de006c77792ab0f7e212c3e387af03f600d40258613001a03347ac80231d0248ec53d864d0e8e0b048bb8297093e12841c68d1b1e8a) (q (ReplayFast.packedGroup 6 0x1e9c04b8ee486c71b44803430b95822af455c8abf086e2ada147c01f0c3a0c0c3098be9007a0a3c56480db00a23724087c0cb021e049c185811681b7007c01e802d03f6187406380db226e033407891551fd9036e4df89cd13861b0c1b18321101e202c43688931f1a273c2e2906f13a21e1c06d428f8c3a0c0c3098be9003e00f40169311045600740f9915d1fba02dc0de93cb179e054424d8547091106f601e9137098606f414744c386160d7c0ded3fb018e06f224bcee11bed0ed624b83b4895b1aac00f44a1a27a37da132c2d304ca29ca23ec2d505fd11b67ee80ff81fe109a222cd27022d10ce731842687b3189c1dfc3cb20550ed602d8fd686db1d5c2b587a486cf2b443c38adc86831b44693433585a649d43ac9020861f173c2f285e115dd0a1e01e8cd5050d0bd632584810aa50b9e01e8017003a032c6708225064e0d7c1679114856b00f48aa828f86be47fc0878489009a126a143c03d17ce4afc11380f904f23ff421342679a4e122212cc0cd007a01ac6158fdd01f103ae65a80eb10e61dec5e9424f84ee47fc1d34243a64a4d6485f41f795ce2fa426a8fdd016e36e40bb8243037306e425c92e9098906e60fb87cb0371090e2118b5283ef44f46df41e7819a00f472880f8837b126c4e2415f9fa20f520a1c335012747fc244406b819a0cc41938bfd10be47dc8ff83d50c6100b600f82a500e6044416a8a7324ea1084016828705aa49d453980730485013e16a8a7324ea007c152811100e6090c01e8421054a0684205830b041e081c318826705fd00c60a18e94805b007c5c8861317d20b741ee82d514e6482c152827705fe116493a842102224c640ca89ef03361d9c7ee85dc803f007c035802d072e00b401884b32406272c25992030a3a147c67a815e806300b41cb801f1d8600b400f809303ce00c412c828f22e6013c1a082f508ca126c591404f837a00b401c804e83cf07dc7da8d10837b00b42599203006200e415a937f02ce0c3a049c0930059007e0168397003d00a639c8636803f007c00680291d71025638d90e880531874181802d02be007c768802d0c3a0c0c0148095068212920afc4b32406015c0f383be803f00b41cb801e812b12cc309838f08520aac5f4836c803f003404a80311b1200b4259801f001a025430e83030c26057c12b8a1b1f6a160c7968be50b561ccc33d8f3282bf003401680950c3a0c0c1278ee8812f19ec78b401f803e003404a861d060600b41278ee91e0e38cc795854b22e60782043c4931899007e00680950062362404a802d067a021c25983e70a3e1484006861d0606093c309801f17d240f45f28f071dd2095c2158f2b260619ec42b8f33100e1ccc17381bd17f9007e04a802d067a021c25983e70a42003430e8303049e00c4309828f092a3c1c00f82570856145c58289eb1646448404b8ab1150e2a4c58783b51631007e776858d003d0256018802d02be0d9c01484b324060f6402b83bf012902de45292af21d1025605b8d98805318741818029012907fe309912121e1025601684b32406015c1df8dcf006216a424d805b26361ab42bf84cd0a8e0f8c291888d0d26025493041e78966480c28f85211b9e184c8e985bb207a0b649538be514f643a40f384f30966480c0f386130c521ccc0ff42b582ce0ad20c9c1930ec215421b6c44506d9109e24d848886cf00b425992030052015c1b383bf8b7629ec24687150a890d9e016803922e600a40af84b32406187418180310c26013ca1784291ff20d041b6836719421d8a1b6c63320563fd21b3c28f1d7e11941b3858314350d9e5f2873f0d8e0db404b89e913ce14341b389f086db173c5478a9115360d9e3c38f7c868300b425992030062184c3ab8a7b0b82069c3998be50d921e7c29d88fe809f015c25992030c2616a402783be863f00e40b3907a856b373c02b82b50a3e148428e8505007247b4348923b1a8100a63098be9005a12cc901851f0a4218741818031005218cc7fa903d0d9e0ad64f18bfc805300b425992030c3a0c0c30981e7005218a40ff86d109590ace252831e83ff2fa4290873f17fa44842e08581104a193400e8013029602a404e4029805a12cc901861317d21874181803117ca11b401441e7812e0524446402993c62ff436b86d5213d007e0148a1b1d8e097400f8c571cdd057e30e8303049e00b60af8ec302be01ac0af8df7056a0acc2dd8a7b23a60b042e8815f0062187431d8057201a12341d6802d1b1a02343e387c3100e1fa482c8eef04ae36b4031908505ce0024020804306da1f9c0ff93c5101e202c441867d0eda109c2198fd9068231f41d6802d1b1a02343e387c3100e1fa482c90930002002408c87e703fe0d9c77782e708464f140b7880f03ce220c29f867d0eda15b2236c61317d216742cb862b05932ff490142c3858627da15ac15f056600c48068d8d056a095c77742b5856616ec53d91d3114a403415a815f1e1a00b4160803125561f1c3df87c30fd241646c6909300121f9c0ff8583063618c415f853713be2d340aa82c3018e058423f42c393f20ebc4fd42b382be00c41598d55194237e2159c2b30062057c8f28d8e8567057c9428f46852f471c8e442878342044c47f415f82be0a1c64e8dcc850f057c0068eb91d9e0a1c75686791da216ec53d87570cf63b5a143c15f1d9e) (ReplayFast.packedGroup 6 0x1ac3098be9007a364406d831306620c9c06e8411104a041c01e81750fe636e216fc03d17d2041a06dc01f007a184c5f480df01b6041e6418de681b7007c01e80df00a201ac0aa861317d200b40ba80cd0bd6353c8aa824309aa039c0838577029211dc90186cb1fee1bf403e8227070602a4316819b11f6036c12a84ff15ce3bbc280850305be0ebc5c682e116490b7e5d38b1505be2e12281cb211711140628083b707662e942f08b0c8a0314041de8bb50bc22c5a280cb9916160b7c5c044ff89fe2ec45e044ff89fe0ef41db8bb289ff2e741d98ba2820f05d46a780cd0c262fa46c88fdd016e041a23bc06b01be05d46a7861317d2007c066803d22aa01442f5824301ce13540aa802d0aee11dc03e827d07922d2427cc0db0586095223bc06b02ea0524901801f007a15dc0bb80df1a9e184c5f480cd22aa01442f5824301ce13540aa802d0152065468d920b1b920e2c11388fb084618b406d825508ee3bbc27c82e109fe177c58e8b43076e2c4227fcb47163e0edc58944f989f2177c2f28b0889f32e0c5c383b7172d11de57381b9074317842ef8b3c84ab095478640df8c260ad406f436394621dd451a4341893628da0e0c28f17d236e41d080b6820f36e493286d125c9037e00f802d06c601ac3098be91b22070406f8331064e037407780e523fe041c0ba80ad27460d02208c0150c610d063098be9003e36440ec91a3084e005491584e50c62139c357849b0e5a15645ee8bd70a0629ba083c3311b72005441140df803e00b41b1861317d200f408383b509ba037c8378411260d037e309801f005a00f41b1806b020e05845f483b5038211dc06f8341111913761a381f3036608aa261cf0d1dca125e33c80da8683007c3098be9005a075c0ec80572346008c16080d90c921e941a08205092d0d0606c86490582015c1c5922b088a126c36892dd01d60d0478b44978f4a125c7868b55086d125e3d28497174212941a0449796aa3c5a23bc01f007a01ac0838161005a0d8c3098be9076a070407b9307002e02b4309802d03660dfc0ec91a3058211dc3d284971e1a2e8421b449783b21e9415944778c92036221bce4108ee37fa1a0ce531b4e38540158848838300b403583410381107607e82028683007c1b1861317d20c9c06e803d22aa0d020e0c01f005a0d8c3098be9020e0ed40e04363869e10720e0c02d003e10dc0e08e63088e10420e0c10703220702187c07101d90706035843701be007c0168107038607140e081611ff205543098be91b22125c47392b700ae0dd43188363061e0b0c786430f8f4a135418743638c920d8c264848c892f007c01e861317d208ac1c581f30681122e04b8f0c886f007c0358107007a03dc06580cf03824ccc27588fe80e3285403883b3077a284a185c7a70ea646ba083c02d018e223400f802d00d605d4066803d22aa031c0fd814924060c2c7f690c3020e089c24d81330c5a0e2496e8a17147e28b43bf8a40883b0d0c1498d3e882341bc98884328683126c0a1430f894a036a185c61317d2007c0358175019a00f48aa85dd028e00b406380571ad2065421b406b8c2601ac15ac28f28590386701888f1e21036e8218e0280d7036c189801f0c262fa40708de700d508b624b8f0c80d7007c06d831301c20c9c3098be900d60074065835f245637242e2802080d7007c06d83270626184c5f480e123fe00f46c88023002a455415a82070c6201ac30591eb244e44dc47d93a3061e42dc5548ae7195507ae1af849b00b5038606d8313003e0c9c07081bd8c262fa400f81bd01960d7c91585c50c9906f601e915520ee0ad2070c613005a036c189801f064e06cc06380e08367239c0d9829281c3007c06d83270626184c5f48d9103f6187431d81bd01960334070835f226e271c11885c5139a273c36085d710d506f6193831323fe00f4011820b00d60cda06dc0db0c260a3c00f802d037a10740f540f3937e03cc4e041eb807a283c0f540db805a007c3098be90682036c20888e7034606f4786803d1b2218741f783b518022f9c07a8497002e007406784331ff208b4261830b0c5a1b441e586ae8823184c5f4801f007a515411583b51ccd0d06078826d04fa322c34f810f80a200f408740f1807a5154115801d03e603c49fd920081b706f400f8341005a453406d4341807a07ae988822b22ba126c26a843325ba2fac6fc41bd8c26007c01e802d037a0d1414781eb091604ac5f3801d04560d0403c81e5089214c420a9274868304ac07a8c0100a2068c30988130c3a12247318fdd06820f8c05b862f0ec2129c327875b082203ac78b815b0615122e1a2835305264c447a141eb8c2606f4147834506a60d5400f802d03d610760288f42836326fc4e089d313862b0438281b086cf0a3c3b082f4851f108420e864e83d700f4149822b003a356a0dec01f005a1874181861317d200f40f5822d003a07cc07889db1fae06f20f5c28f003e1874181861317d200f41da8c0117ce03d47fc8017003a032c067822b1b9210cc26181eb14e6137424d848b091219241a0836701d613ce0ad8f1686cf0d9c5618abb18a22b7a26ec36d086f466421341eb886610dc0f58541084d130e5f48adb08b6422c0d9cf9d036510de30e83030c262fa4016801f1b22072c0e680a924ea0d8c3d382b282b738240ad8e4a812f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4073824282bf00dc10a820d224612da0a2c145017601ba0a3c037019e06c407b4145803e01bc0a2935b01de05540288283006e01ac2d1802d1b22184c0ba85eb01fe0f4415a82430c4e13547ee80b716a6130a0a2c0ef00de014400f803700d6083422080bb02e903be00f806b00de014401b85a3005a03bc0a28fdb180a04ac2b9814707b2007c3098ff503ce140c5a6848a828f184c10a820d0c5211042818364828b007c30e814726b62c0c0a2831506062d347864145803e043c02882830c2605120a3c0510506007c01b85a3041a18ac602807726d64c6c1e8823507c503be00f806f006e01ac2d18d9101de30142d6812b01e618a431380ff226e26ea079c7a706d21e82077c01f00d601bc0878051050600dc2d18d910c261874077935b160603cc31380ff0a062d347868303028b0ad41af40ff80a20a0c6ba82c881e70a0c956908906be1d6437e87a081df007c01b85a30c5230142d6812b00ee1e9c3d088fb0c924daa070c01101bf00f407c849b17ce016c7f682250032099a06dc4e5022d01be00f806f01b6184c01680df007a092c12c80dd0d1a2fa4035815f003e01bc06d8613005a037c01e824b04b203743468acb17d201ac6c880e081bb037400840e1844a03dc00c846c81bf037c037801f01c20c9c07280ef003e01ac2d186fd0681038606d802d003e00f412580df0c262fa403585a31b22038431382c90a060b0c03580e10c4e036c016801f007a092c06f806f0b463644309840d056e0f2c282801f1b2201ac2d1861317d2189c1648175007a0554016840d056e0f2c0d78f0f09864d5c26a84cd01ee06fc0ea83b50eb214aa070c0db00de184c0798b5301c2058428140e181b603cc5a980df00de03840ba40f381b63fd4016801f007a092c06f806f0c2603b404b850301c3051c446409782aa184c5f4801f00d600b404b84c309aa03cc01e915501ee07540928516812f007c786803d02aa184c5f4806b0b4600b49328175051e05148aa8d1b098615bc26a80970b5a177206fc05700de01ac00f80df01ba0f5206fc613003e00b403780c702c2140c06d803d0496015c0e8806b01c22d4c06f40e1803e00f43098be90b463644313840d056e0f2c28280ff01ed037e7868613003e00b403780c701b600f412582b503a2076406f9325044a06cc1c3809681bf00b4037815509aa130a06dc06f0c262fa400f806b0b46160c6c8861d0c5614c4164817501b6075c0e1888c81b7184c00f8d9100d6168c5f4861d0b0614c431582c90a0618a410f80df00e2037c309801f1b2201ac2d18be90c3a160c298862b0592140c314821f005a069c7728f0d0cf2036a06fc06f003e364403585a30c262fa430e85830a6218ac16481750c52088410f820d042a07640e8805723460ad41f3823500460b5c28280cb19fe1c541c587a30ded0046008943480df037c037802d003e00f412581ad01c20c9c309868d08be2fa471240f3819e30f49ab40e1803e01ac0d6821900de00b401e824b01e6037c187904101c226ec4fc83b113f50c3e035801f035a0864037802d007a092c07980df0c26140c070872b1382270c1d989d281c33c3477280e1114106b6037802d003e00f4125861317d201ac6c881ad04b2089400c846d22b90966507837f036506b600f806b00de00b401e824b0c262fa40d68627037a0f2c9ab41bd819e03e40d8c4cb081906b6037802d01be06b429280ec835b00b403780df003e01ac01e824b01e6184c0fd861d0eda140c5a681b081e7184c5f485a31b222ff412c40df8c2600b415a801f018e2fa403585a3007a0fbc0de83b5064e3012037c057035a007c03585a3061e1be40168215043e18a46c8861317d218ac30e85830a620b24281806f0866480c0d382010efa0b0405681cf01da03cc06f8aec861f06b40378613003e364403585a317d218ac30e85830a620b242818629043e00b4187443388ca0d9689b8436835b01bc309801f1b2201ac2d18be90c5618742c185310592140c3148221043e08540fd876d035a0d9422483b518090d9630e801f03f600b4035821f0c5236442d1861317d218ac2c185310592140c037876d00e206c60d88f0d1dca038633c80e0835b44dc4df89d3137227041b286bf06420edc38281ac80df00b4309806b0c560f9c00f820d0442015c01184d11b22168c5f4861d0b0614c416482350a461c5432782c10c962a2c15a80c70a0618a410f8215037a0ed41d484d508660e2c0f1845b01da0ee424084f300de037e06f80e089e7078c2798a852086383a298c303185e4f8c607452f806e09f41bd807c86c70d8c3c3877914b514964fd8ddf141510de45084371dc913e626a84f88287016c0a1451ba2422caa28bc7a30f4e1d6487244778c262fa4399872d17fa02dc303431996c22aca175c1871a8e052c28f870f06320bac1b843b988ee2eec5cd83b9175914363c2878917a1140e45292af1ff11406309856f11f61d5c05482f4890b053c0a881951b920dc223dc47b17de1e1c5e6447b8f061e043bd8bca88ef2b7c56183b7157510de5608ab7157e0ecc55c43c1890a29b2198cb7b16a20edc5ac415b8a3639ca079cf1702b603ca170c1991e850a0e3748282820f17541e040df894a11ec33b843681b701c47868f0f193a37b2035c0df0c2601ac028828f1e8501ae06f8051003e) (ReplayFast.packedGroup 6 0x65e3098be9003e14fc27081970c9e4d5c20b815a81c3189c259803b003e00b41578323042e031c07094071119038600f802d055e0c8c01d83470c4e085c12780f320de004424d85a30b5a038498d424f842e15cc086424b935e282427e8a00842f00b4313801f055e0c8c0b783f8821b007c01682af0c260434319801f005a043401d802903d708540e1c01f0383184c5f48234837b14645bf418986fe0bda086c03b003e00b4157810d042a00a484e84a71b22184c31887390e621abc270854d051e06240d9846e831300a484e801f005a00ec10a810d055e18c439c8d910e621abc2708188832f139c0f54193a02a3f8c113418986464afc213410d896600ec08680c7003e00b41578ce882870c8c107822307d1043600f802d00760854014909d094e03743b0875d26ae1384223854d031a0d7c226802d003e00a401d821501ba1d8484e875d26ae138422384a70a9a06341af83230312189c15788b281bf1e0428640dd894e49f201dc029003e364430982dd07ba037c00f802905ba0f7401d861317d200b41578d9101ba15e431888010e721cc435784e10ae61694049c49b01250376014803b005a189c06e810d08a615ca086c2650c262fa416e83dd003e0abc17381c281bb0b741ee801f055e126c08692751946086406e410d88a2184c5f482af05a604340ec83f909b60c8c167410d860e3a2410d8209028500ee014861305ba0f7400f8d910076037e8da85a3034d00ee00f802d00520b741ee82650c262fa41578d91007618c440087390e6247fc35784e1084d00ee00f802d00520b741ee82650c262fa41578d910b46043422581930076037c3ae86af17c613841278aad0c920c0206fcbe91516065c4ee403b803e00a401682dd07ba00ec24d80de83270b741ee82f3178a29ca086c01f05ba0f7413284a70c262fa403481c304360824670810d022a153201dc4a70c262fa41578d91007618c440087390e621abc27084470a9a064c83a403b8c4e395a014c02d007600a202cc2af255900ee02c801f005a00ec6c8861305ba10ec8da92fb07ba2fa42d1803d07ca0f7c0de86ae80b307040168029807600a410b824b0e620164291403180623d32125c01f005a0abc01d92ac842f00ec9014029803e00b41578d910c26480c6e7851f0a4208545fe935700510856157831706860d3c149936083ef158474041d18ad2157474641c1803e184c5f482dd07ba00ec8da802d08764d5c06781c2837f07040df41c38c262fa416e83dd003e0994127806883831e2412841bf95d21e1c56941b1892e3d320d7c7530eb24d5c8ff802301a6133c28a41ad9cd6157c77a4147945e1de452940dd88a20fc420d871701b9050e16982cf23fe0454244410b8f0a1ddc52d40dd88a2085a027c9b507e100ee016804f02de007c195803d055e36443098be900761ce4398862708de4cc495f86af084e132459b85e68077126c00f802d055e18c43098be9009e05bc01d832b007a016c06f824b01ba1a3412c9361003212240a193250702042c1af4143803e00b415786130076013c0b7863101be00f412580dd04b24d8400c84890b46349a06ec02d009e05bc00f803b055e18c406f805b06560fc406e88e720de3fb40a18017019e2da20a1c01f0c260e9c2b787a7201e0f0432540dd805a007c15784b3009e05bc01d863101be031c06e936100321224070810b0b4103862d1803d0966349c22140df80b6007c2d1861317d200f425982af05ba09941ee82e7049e4d8400c848900d2112c0a1835f02161114221406985aa4de2027c01f005a01a401d804e80d300b400f832b055e1ce43138b9f050e007406f404f8c2600b400f832b055e0c4431883f90b46013c12c80e0807713645ff849b1ffa4c6a016c02d0076007c43d863d09660ac49a492ad00a20a0c90183cb012e4d5c1078147099a01dc244403b803e06b4016803b00d212cc00f8dcf24060ac4309863507964d5c02cc4cd11fd00ee00f81ad0b4600b42598d910c260b7497d83dd17d20f2c357902b019e00ec19383d5066a47fa01dc01f0b4612cc97d83cb05ba0f746c8861317d21abc90184cd084e184c5f4803b056221ec00c8059044a3384178875924e906b601684b3102a007a0afcb5d169e0ebc5ab41458b5a01447fd807c812f014414180371aea008c130920280df2b9c786406b80a20a0c01b80830912082408a8dc8805b01bc0358097003e00b402886130d1a0b7c077c03708be430c60c406b812e01bc00f802d00d60c9c309868d0176117a035c09700de0144141801f006e01ac2d18583005a3644309868d1656039c0aa904d03ae117c0ba8343068e42541c185eb019a03fc5fe85010bba0834313879f09aa1d5c26181f70941039e01b8c04812f01ac00f806f00a2025c3098037041e110428180e70c4e0efc00f806b00de014404b861305060c4c01b820f0882140c073872d26ae033c01140e7864e087c18982830c263fd41ea80cf01964d5c0ad871d20e21d7c28a409780d6025c31383bf003e01bc02880ef0c26364403585a3028a057c9ad80e702ea00b489180971ffe189c7fd812b02aa0db439681ad0a0a480a0d6c03709f203da04bc14500de01440778613003e364403585a302be4d6c0738037005a4ab47fa90890a062d4c04b80ec81cf014414180370bd603346ba82090382)) (q (ReplayFast.packedGroup 6 0x14600f86130dc600743258a8b0c9e172c837804d85b207d2023c6130c62192c54582af0b961a8c05b403b87e22d4c783402d89623ca2014c073003e0a9400e86130c622f6c0f487670d4a12542b68fdb1fba15642748bd717ba13d45ec401d803e187400e8029080e16ec53d870b0c26204c5f4859f1b2200b41cc87570fc217f48e886c726222764357402d8c2616ec4098a7b17d2167c8e98d91241210b442d878f0a6e0c2c13f87e109ca2ab2014c61d080e0074309801f0b3e16ec53d881317d2364401483990eae1d743f085fd23a20dc4988848d09c200ec3794029803a184c00f859f267216ec53d881317d236440148753005900ee01e9154805b16ec02b826f091a41c41ba85fd0dea1bbc1af84e50d5d00a62dd88130ece1a9434985bb00ae1234947907106920dd46b2401d803e184c01682af005200742bc8047009a064c01d818908de09e402d403b803e15e42b98037055e4cc402882831b2201ac3b0803b00f61abc270938280f70abc196873907e210640e3406b80d6007c03e827d006e0abc998824500a20a0c1af84e7091201ec125406b803e01f413e8037055e4cc41228051050601ac03c835f09ce122203ec46f003d0136023801f005a00742bc82af0ae200c45018613003e00b400e804d00fe06242bc804700520cbc237827900fa104c855407fa3e20f94485404d809a01ae30982b4809b013400f802d003a15e40238571005200dc157933100a20a0c6c8806b04f2372403e8c1100fe122403d86310e721cc49e486af01a6036c2058207254e134c26a8ba101ce3bf40aa81b080ff014408980ac80fb007c01b82af266201441418dc91b2201e424484e501c101ae00f802d003a11ba026c01f005a0abc00e85790325011e00f8029005a00742ca403b8c261cc41ce815a803b00a400e803b003e0f440e0403b8076007c014801d005a0abc60d8613008e013413c827d00b71a34233404d808e184c346804c806300c40e881f71e89013600f802d055e00a401b8837003a306c2d180470df200ec2b880510506043456684670702480c026935700b31334027c4cb0e9d01363528fdd25f9011e016801d0052011c00f8209009a016400f4047803e00b4157801d183600a43098fdb056a007c01b804f055e20dc02882830c26011c39893c926ae2a2c1af80d307ce0f542659358808f011c00f404f8646016a026c731012d011e01b8d910b4603fc19582af07e20eac38d92028077007c01682af003a00a430986350e6200ec1048096807700b400f80930051007600f85a3005201441418037005a184c25386272112007401d804711f615cc3ab8a8b009a1bf4079868d15e601ac91382f4809b0074014803b003e00b42538627006e014484480470ae6168c1a2844f01e605141c4850100d5011e2d18051050600dc1578d910c260c747ed8047009a1a3406481e3039e01fc03e82f5074e37243ae833e809b01441418037009a08641d383f107f207540e281d900fe0bd41b38469200501360288283006e0134040807d06ce07247d082f50a7e111a026c051050600dc0ec81df039a0fe41fa808305ea0f5480183670a7e034c28a404784fa0c8c2268131071500ee014801d0c4e007c2d1802d0c2600ec02386fd009a1a34086907d08cd013600f803700a2422431384a705060abc309804d009e08641d383f1019e032c9ab839d1b91013e0288283006e020403e8367100a139c993404d894e007c309821d0eba4d5c2708447244e1532023c01f005a00a400e803700a242243138283055e184c1a3834504fa4e241918011008e112c227838100fa013410e875d07560fdc0aa84b30b060acc250404d83360d5a023c3f107f2090c0b489b4807700dc0289089094e0a0c18e804701ba3f6c3ae935709c2111c2a68fa1028606346e4835f089a0e2a00ec02d00760074192856e803b007c2d1804f00521bf4309803b0d1a108c01b80512112189c25984a70b060a0c074810d08ce1e7c0d78753003a07cc107935706be139426984d5021e01340aa817702522b9c250412983721282086c073005103a600f802d0052184c01d868d006e01448448283055e11542ac80c9098e01ac03c8a02819304a4074935b1f41013e01d84b3003e00a401682af04fa4e24191844b0706113c22683810ae2449c992815509aa3f7434d8b5503623bf201dc01f005a00ec2b68a710add00ee00f85a3007600b401486fd006e0144844862705060abc30987a7009e08641d383f1201e193c065922a809f007c2d1803b005a00a437e86270f4e00dc028908905060abc309804f0656049c9ad83f106be403c957404f803e00b41578613056a0cac26c9361009e4c92049c12b098d00ee313802900a2007c01682af06460fe401d856f03b217c201dc01f005200b431382af06460fc41a28347069200dc0289089050600ec00f8029005a0c8c13e8fdb00b704bc1c5403b8f46145c38b84d9075500a6049801f005a00a401d849b00b60322070c61317d218c439c88fc81930a4c2374093803e00b40148579021a15cc00f802d005200ec1a382f71fda0322014c03b0052007c01681eb003e043401d8029005a184c313821517d203843468217032e024a10bc02d021a1134227857281c3184c5f4801f005a00ec10a8627094e043401480e1032e024c14787610aa5) (q (ReplayFast.packedGroup 6 0x7c028807500fb012c8f4942900f711940c4846680a3007c01080110032007403f862b0dca1d843ae9357021201448f484670702024a028c0730043184c010862f0042070c00c4021803e014403a801d0932004437f800d004200ea03ac2a50c610146259801d0932004437f800d00a201d401680c714821dec51f407580a2007c00c801d00fe1d743729357002200843b084a709321bfc0068075068e018403540758322389455581e30a4e48aa028c01f003a0064008807f0ec218ac0888d9320260d1c2f484628043184c12c82a505de09ac8ec86308023006400e801f0c2600443ab87a117b62a2c32593a30b961a5481285ad14ee4c1a008c01f0c260084008801917d218c402594290792007401080110922007c31882a5003a003406e803ba5ba01aa010c01d09220064008804b2852007c2d1859b006e0074006861317d22f6c0d3875d0c564d5c0848083007607cc9ad82d707e6008201dcfdb00c23cb2008c01d09320042014c1e11cf5004600f86130022242c00c801d001a18bc31884a7054a0abc01d806b0052093450788e7042206cc10984dd070e2b1c2e586a90d4643a4038864910ba00fc03a8051094a13fc06f8f2880eb360c8e48de880e306449354029801a007400f8631054a01ac309890b00764b7480a931100524a52023c0db1dd900a6006801d003e184c4858631054a00ec0c8862f094e4c4405980290c9201ea014c01f055e0a94309890b003a003493e804700f9004600f85a30b36006400e800d0c262fa40d38bdb03d206f4259862b0eba4d5c014803b0322004410c81630c9a01c494a8017029a0eac6108b5301d901c605380cf074d00ee01680c7145a1e0c52040118c26007c2cd80190b46069c315802917d200745ed875d26ae06f40f4800d0322004401d83271c4900ee00e861303d22fa400f832701fe2aaa008c011029a0eac6108b5300b500a600e8d9302c611f200cc01d092204340148613003e0064038868d17d200ec01b807504fa08146e490010196008a03ac01f055e0a9403a8ab121862932086c01d0922007c01d80290032184c890804b17d20f2401d8029003e0324079803b0096007c01b80830032043410583fa821b00ec025801f006e020c9c680290c2601c45f49121045607cc1214105a42248c207bc27d20020f22038c01f007600dc00c801d0c26166c2d1820d0c56012c1f3802317d201c45ed4075803a003403a8bd519f101d622d8449003e00dc00e861320024b7c28d8c8080e31c545fe84d10a4500ee00f8019055e0a941588029003a0034309803b141e084412c81b300b60e1c3d087a7114a014602880c700e1014600e849507720764038403b803e007400c82af054a0ac4014800d0c2600ec028868d092a016c03a80c721862ac45209311142e025c05683b715c2287a03ac6130d1a2fa4973845b083a075c0e58aab014e48ac033c1851ff20ee4065841080a300ec00f801d003200a400686130b36168c110862b092a0f9c5f48bdb1e5a1c545fe852309a21e4c5f6808500c100ee00f801d00320a94158800d0076125402880c700cd0146006801d0052006401d849500a24e8c034d2dd1e590146006801d003e0a94157861300b644849888051015a061c7fc807080a3007c00e8495055e0a94158800d00a21e843d388a500f9014600f9311001a007415282af00b6125402888a50772468c3248ae51e59014600f82a500a1019e51d8a2d13d617841728eec8077007400f8495003218ac110820d00522624006861317b61d4c9ab83e709a200ec79686910f220154030403b803e00a44c4801d0c262f6c3a993570032088410f820d09961344348805300aa145c07b40198052007400f86130c624ab47fa84b300fe2fa40f4875326ae01a401d80370212019c03a8de708be0d1c1bb9013002208943268019150e03bc054926527f501d600f80290c62184c5f4801d03d201fc3a993570076042403a801f0c262fa46f3803a80cf007c01486310c262fa400e81e900fe1d4c9ab803b021200340828793089e124401b92df1e5a019c0304109806e09f410483951b91041600e810900eb124400f803b006e00a4318804b010603cc00f85a30b5900ee034801d005218c403f8613001a1254796803b0f2609648fe403b821a003400e8069005218c4309801f1e5a12545f492ad00fe1d4c9ab84b30076086408280c700ea2db2082c10d001a007401486310c26007c796849517d201fc3a9935700ea1e9c0308bed049219249a940758c262fa4318801f003a00ec111837d020a033c326808500e900ee00e800d114a00ea086c01d092a01a495684b30212031c4fe4109805229c400f41058c9228f407fc0a7090648aa074c37d019e40041ea4069803e00a43098be90c620074956807f0ea64d5c0f484b31fea12b403488a501d211f422c82d51b2633c45559013014a0d640d08be3007a15d2074c01f0436082467082190816034c082926517cd01a6318801f003a114c03481631b25039e02580ad164e00dc1a4835d0212102c102916a8053003400e80290101037680a84911fc62cd452640db8cee19ec79140c98c26054a04bc37117cd02060168f2d0cee0202049c491006e4b7c04183770749020677384a51dd901fe3098bda80fb031c0ec83b900b501ee572806b85663c8a02dc2551e11) (ReplayFast.packedGroup 6 0x1e5c2f785ed005a2dac5ae8b0516e602a41728afd0a5a3baa00cc0670022007430e800d0136184c5f4801f02e609bc9a5859f003200dc140804d006200a42b880db24ea0b6415c852916be18b417483cb0456461c121401980ce004400f801d001a05cc9a5859f003201c46488f3300ea036c3859209114a408c02e92bf0c5a0f9c024852280eb007400680110c3a026c3098be900ce007c0b985992696167c93a836317420b6406380a903b2209403a862d07ce0f2c29182eb029603443f04075803e019c008927505b220941b1934b003a00340b980c717420764054859f254e0c640a78ee90cf608b2038c01f003a0abc24985590ada2daa00cc0670022006400e800d0d8e17b403882bf0e7e0f2c799862d16e61de45ae40718022019c00f859f055e0082033c01f00221664309801d0c3a003404d8be904de4d2c2cf93390c5e0d4425380712242019c02580c9050203cc2b786f50dde1e8c6d1835f0ea6039c35780d3002a049c52685ed0c9a02a493280f080cf0044038801f06a2007400680750f4e124c7838fa704fe019a03ac0110c2601c4890801f26720d442cc801d0c3a003404d8be902e609bc9a5859f0dea1bbc2498f0706be014c03387a31b461d4c35780d3002a0dd462683b90bfe031c32491a280cf007430e800d013600443098be900e2448400f826f06be014c2cf862f094e0d442b78e2503b2019a038c01f00220d4403a801d0c3a003404d817300e2012c0648031005215c4294805d0ece1a943498fdd1e6613a45e38bc908f61bec1c484f714d501c600e800d1e66124c0384075803a003403a80eb1e6501d60088a7b0bda00740068f3300e315642b68bde80d3042c5298775149d01862498fa680b712bc10040518112292a012c59f004900ee1a7803a809b0f446f340478bb21a1a01dc359052100b600f801126720afc53d85ed13f900868e88fb704fe089a00cc6130349004600c861d001a007404d801100421e3c0168737003e184c8908be917b6192c2be803b006e379c521845e8077007400c861d001a026c00880210f1e184c545864b0b96007c5ed8be9224200b412c81f48043007c30e800d003a026c02380190c262fa4010803b224201342488f2d01ee4be2026c03b0c3a003400e809b002200643998a76808f00ec309802d141e1874006801d013600640d9837900221cdc00f8021014e1cb405b8047092a01341b680c7189a016a026c01d092a00ec309802d141e1874006809b003206cc1c2837900221cdc00f8021014e1cb405b804700ea18b410983e71e5a1254563903f10f212546668c01018d011e50788e70f160e1c8378f9d0476194201dc0210076011c00f80190c261874006801d0136004439687331e5a00dc59f857d0b8608a2023c00d003a008401d849500d100ee010861d001a007404d80110032007c30986e30f164484545864b03ea172a010c613003a006430e800d01360044314801f005a1cb439b8021043244845f4882500a2125403a4021803a1244006801d0c3a026c0088019003e3cb401e872d0042003400e861d0136004400c801f005a1cdc796872d19e64d5c01d8629008e0d4c8098b050bb62dba023c6290c3a026c074882500e900ee309801d0032007c30e800d0136004401e872d092a3cb4010878b17b500b600f82a50c3a003400e809b00220064309802d0f1e00ec32592750afa0bbc860403b803200b430e800d003a026c008878f00fd00b600f82a50c3a003400e809b0032184c5f4912105aa11f413b8aab007a10c2010cbd500c22fb49ab80cf0109006600c861d001a007404d8011003e00ec010802d00fa007c30e800d003a026c0088021005a011a010c01f0c3a003400e809b0022006401d8021009a01ae309868d17d2379c03d404d803a1874006809b0022008400f8047803200ec3b28613092a01ac12c92dc8077184c152811105aa1a345f48cfb11ea193c17d9209044e00b6309859b0b46189c0d34019803e00640419348803300ec041861d001a007404d8011003e013400c8037010200b4023807104da09f40259429010200dc3098be91b92489c176926300f22b1c2be903f0c92045434a86a30aa61cfc15792a680e32cfc2e9857d04520abc1744019809a003400e849500d6007c30e800d003a026c0088083007602043098be925ba2b1c4738a0f047e40fc21e86a90d2a1a8c39f82af254e4afc03880c7003228b2038c85d0c9201c2040d015206a402c36382f7044e1cfc3168428803328fc6668018809b00ec3098be9003e0a9430e800d003a026c16a8d9308fa08fc2e6827705d900ee006801d0102007401d801f054a09e424a81110ae200c45b5403b8126020c30e800d003a026c008801f0c26029c01d8be901b62a2c93a864b009a172a06dd2090842107c85640a78966331201dc09301061874006801d0136007c30980a717d2379c24a803a814f1874006801d01364eac0084093803e0a9423e40838c3a003400e809b0022007c309859b0b46189c0d3861d001a007404d80110043189c010407582be016a028c10926ad008630983e707c22f6a00cc7871e79004600e801f0c26006400880210eae2fa43468bdb1516192c97385790c62172c86e8ac903e9008630980510c5e007c02892fb0042004400c804b23d208d4a14834b08cd014601080110032)))) (q (q (ReplayFast.packedGroup 6 0x3d2a026c021003a3a02016cdcf1a01007633d80210eda15c400e800d0cc63bec331802d009a15743b68e07096602e4155848700d24dbc2858146809b01341cb835a809b0aa42ae876d0956160c31890311c0e02e49a383e5028d00b66928dc4804300847a28021001a00963318f66804300843328025005a45cc6fb402d804a013c02680211dde3c3401684c100e632cc78f8d8d1d8607bc63f8e39015618348b491dd0c820a22027c3dd004a00840168eef017e0aa423c8cc3059a0b446858202809b0134010865d07ba0094027805900ba45cc6ed405d817e3a1466182ab1bed01668b98df8809f0094777802f01123c3405f8e4d256a08b404882c108fe1efa026c02500420f740168eef006f02fc74282a9198500b632e8f46804b198c010c00d1e96003400e801fa2e6381a00ec4b91e35006625c9064802302541c7400d8c3a184c00f801d002200342cf934b0b32026c00a804f00321d5c2bc8021004a209439982b70c5a00dc10e879b005900de6b48336805b009400f80110b32184c00e861d001a026c00a80190e660adc31684a7009e167c2bc8825004200a40b9934b0eae433c06380a9043a0a0493287971f4e11dc03b9137154606ac5404025801a0074008801f0b3e166430e809b002a00640108173269615e43ab8a7b0c26433c0278be904de4ce497381ff004a430c061879d20aa2b249888fa7092603bc0548553208e1772012c75704de441c3d0835f0bde17b49318af5018e00dc96f40218eae184c2b5819121ba27742e34019802a004400e861d001a026c309801f02e616649a58019004200a423285290ae600940268175226e00b456985651e5101360cd8106805b184c0ba9137154606fc31686c7034d009600c8011003e007430e800d013605cc01084650c2600540278be904de4d2c012926306be1f84016804b18b214bc7fc817506c900b601484930b1100963098011003e167c317801d0c3a003404d8be9004215cc0b98019005214a4232934b002a013c13780c7043a0a0401285371f4e0bb403b9258804b0a0410e804f17d209bc2cc91d1004a01dc1c485ff1f260bb2012c21d114a0a042538a4d0bda193405485d524ca44dc09b8a828043004400f801d0c3a003404d8613002a013c2cc8be923d20084012862d034e1b1c249802d1f4d009601080150c260044027801f003a1874006809b17d20094016c05d01961f82012c01d003e0044309801523d2167c31784a709263e9c2ff91d12622217494a864924fa077c0ec8096804300548f48011003e007400681730032184c027859f267200842498fa716e209fc2308b5d0f0e3cca00cc61300220054027801d0c3a003404d8be9003e09bc2cc859f004a0abc0708019005a129c026404f85b22d2a026c19d09c60a2a016c59f06be1f8417b4019803e004401284a70b3e166400e861d001a026c15780e106a200543098be904de47a40c8849300423e9c2fd827f00321d8432482ec803349d42a982d909c62a3200ac011003a1874006809b0c262fa400f81730b32167c00a868d003215e401687330e5a1e6c3cc86af009a117c861837f06ee089c316805907cd013600e861d001a026c00c802d0e5a00443098be9003e166439986af002a1a34137845b2116389483b805301a6075c0ee811709920ea2016c011003e007430e800d013605cc9a5859f003215e430980150d1a108c5f4826f26724b9c016845f0052030c5648ab107064c442b781ff114a14dc05780b3018e06842428155009a1f742c98ae70ab63c82026d131011e37c2016c6130022007c2cf801925ce007430e800d013605cc2bc80150d1a2fa4137804d08b6422c712907700a6075c0f180b3030a3fe4016905d0c92124c2fd402d80a6004400f859f25ce007430e800d013615e42cc861317d21e7c38e84931e0e1bbc1dc86af01a6104200cc0110c260054346801f003a1874006809b02e6167c035801908c20dfc1c180608033007430e800d0136004400f859f002a05cc309868d17d206242338e2503ba04e200ac011003a1874006809b0c262fa400f85990b3e019c00c87330e5a15e4357801500960a04026856f005a0afc29b8fa7015e02cc03b881700de18b402783e680df004400e861d001a026c3098be9003e4d2c033859f003215e42cc801500960a0401682bf0a6e02cc40b87330e5a1abc95391cf09a613545f58df0805b004400e861d001a026c3098be9003e00541408019009a15bc01b912114f649d43d286f50bda4b7c0938a8c802b007430e800d0136019c00c87330022184c5f4801f0b321cb4357859f0af244840b9934b002a0afc016862d07ce1344038402d885a00b401480c7140627ec037842b1dd100b615f826f0b3200b413f87e120ee014c05984931f2617ea016c2bf04de473c3a585370166468c0c59112802b006400e861d001a026c03387330022184c5f4801f0b321cb4357859f0af202dc8908173269629ec93a802d0c5a0f9c26884cd002a01c6030805d8fc2014c1ba40158dea3c1c5468053002a021c06380a9024a045a016c011003e007400681732696167c00c85790c26019c39680b70eda18ec01687a500ba031c50489fb141a27e4502836f205e1004383886680bb124c78389fd16ba2d5c0ec83b1154900b60089275003229ec00f801d001a05cc2cf857900ce) (ReplayFast.packedGroup 6 0x1e605c811b0172015c408801b00d234847b88e911c8e3b4c05d8f1280d302e499a92951e5e003c08f4061800e0f74030807926ea3e0c00d8f2b00d218240c7819903c238cc7d1930280f33e0c00d819f00d34f7402980b901fa0b549ba822f06be0aec75c80af073e08f47834061800e0184034407580ae00e40b380cd1a9617cc220406b80ae22342d081130bc6102a034c0b9023602e42da9267054605540b38cdb003601a2030c0070172046c05c93d90b6a0a8c00d86591c923cc40308f1480d301a403586591c9101ae289865909463c52034ce431e563c3c030c391111a0e8c4fc402581724a540078a6705a20644944816d094e14448cd8024803b22247974007800e007400d800d06123cbc896806900c212e47b240698612003400d8f2f225a3a4416a8a7303361dbc040401d800e0f7400e801b05aa003401580ad187238146de8df11c024dc402b8a7318ae19ac2c187731c0609ec2dd80690b92425c2fe865105c2186c37a8766803b006c16a800d1c0a37c402b8a7300fa02aa003c0c107ba007400340218c1a021a00ec01b00d6007403a8f311d2600847b680790b06163476a8095054a015c05e4079a27a12ac0aa81571ece1edc72440219d26006c79880790042025666d87c11ecd008672e871f0d4e0c6c152859f04f6473c01580211c924e7c3508f1480f33b5404a8cdb00f1025600d8f311d2615940fc82c114e605dc0cd8085878e02da03ac01d00ea31b40f0407580ea007404a40218336428c31883eb004101d625d801d00ea01e6573906480eb00ac03c859f012e021403a8020810b12ec3508084812f397438f86a70636167c35080211cee4e7c70e40798976183403c819b14e60b0404383bb1cb5021e0f7919d1fbd01e66368078810b44dc4314079897600ac72d8e1d18fe41947ef8e770ac61f0c74a88350699007600d802b017e00747988e4d256a392416088491e2a00dc03c8f6d250a3b5200ec01b003a021c04d401da7a602a472693d3097632cc01b801d20ca3f7c2aa87c7014e1ebc76b8e4b1a1a1ee2035c01b096a3dc479784bb00d60214030c06120c9021674880b30336325c87e8719010901ae00d8f2f1ee200ac05f93d31c9a4ad47b28e4705821834424809724663c4c41882a100d5001e06083dd1c0e381432f8006817b0b1c06c91cf0b4e00f401140079c0e001c6de801b1be212ec61c802b1c0602f498482a517e609ec3538e5d10a64a9c8e786d3209611cc26a86a1007a4bfc52380c30e5a1c2c7048573003a489c2a740c380ae00f490886af020a39fc2728a7d0b6205d205ecdcd1c0e001c6de84bb003637c46198c37005615949848121250e214c428885510b2010c0208fc1209641643f1847308ea000436084d70b06161c12d86631c1230546f580bd00423804134868f09da05f421281ba8043015c0cd833b004229cc8db8630817b37ac6868db2800f12ec00d8df103464f4c30680bd10a2001c26240c18612196470340bd9b7a4f4c7268e01246636ca041c513010502ee25d8d0d159e4c22040c565004e020489c40b78242159472740b38ede218a057c66b1e5902b60068e05087202ae3358e028153126c05440838abe05ec0ac808281533a14356931b06920d1c8ed40a788ba015c9e98e8519ce1bd48d240678a26019a04dc65f1e59021e306801b017e32cc75c81ef21421f1c3d78299058211e47838d0d1c66061c04340979ee23b4c68190a0812b025425d80270179025632f8e8e80c301847b240078aae3802001c003000e4a1a049c03914e64fe420b919700ae373c16d8347048e123483884048093061c8dc915b0091024642c87e321e9004687487190021023e0c88a6704720b4463c40878c1a4a4c8bb40858336346c9af922f14e5020e09081b70fba1f7c3e6905924d204f2040c7c30f8a416485a8121223a486c0db407f818a046a03ec5bb051a194203dc39b1fad01e615280bf1d0a115c8c940778882169c06c40759a860a8472e859f04f60f4a038c32b055e2ffc0b48071179e40945fe839b0e720fda038c32b03cd01be02584b3016a494c8718d6b05b643ac892824101ad008628e8100802b019400a91e90041017632f8ef6802b47a403280c100ba377402e806500ea01c400a861d060604ac05d91250cce012c05d8c4700dd01d602e8df680e30174032801500e2376c6f0865f1bc901c603a807100c901d602e8065002a37f43308df880df2924056405d80de019402e861d060601dc64e807480ef012c05d848f1b9e39b203ac01b1e5501760378065002a01c402e8efc80e3005402e8c6280df3bbc037804b017600d40959125079a01c46858a4880e3012c056406f80ca01bc00a805d809602ec01a812b17f644941e684911b9e4ad44468b270476062c21e908b0ed64d5407a805d204a3e3c246406f802a317a035c16f19ad01a602b85bb14e6123432884212879019e25e8c9280c3157c748405da0e2423407c4059823203ea027c033091e02d4442404d8fd21eec00040258472080a00ec00d003a00947a2401d803a0034026805d1e950136692804d003a013c786842f1bee05740398d8d22c61f1485a90c4809f0074027805900bb1994777404f80421db42b8804d003a00340278059097e15843b6800d1e3e01743b493a918dd01761548b7c80b300347a5404f8e92)) (q (ReplayFast.packedGroup 6 0x20f482c87bd007e31d47dc8057003e017a019c079006645cc048403380421834019809281e3017c01085910722188a077cd31012503b6390808081d73f4c04140e98d2e305a073c1ef1f5503862ad807e81bf162c2c240dd873e008206dc5e5175d03662b3808080df490c037403b868e00ea06bc51f266d034e63a80c081a3196c0444003800608b2067c00302e1011e0018046819b000c79c40c98006483a063c00324f503160018f5c8187000c68540c180063c3205ec0031bf502ee0018d08816f000c68240b3800636ea057c0031bfd02b60018d1c8157000c34140a980063d5a053c0031d9102860018f248137000c7a8409780063d7a04ac0031d0d024e0018eee8123000c6fb408980063d22042c0031a0d020e0018f468103000c7a6407f80063d1203ec0031d0501ee0018f5280f3000c7a5407580063a02035c0031c7901a60018e3e80bf000c71c405d800638c202cc0031e4101460018eb6809f000c7914049800637ba01fc0031e3d00b60018d8c8057000c762402580063962010c0031d8500760018dca8037000c76540199bf2000e01f802b0042187400e8021001a00ac00c800300960094247886f0d5a16fc98d803f005e012400d802d0c3a0c0c27392271c2229cc046841705820eec33887c70f7e346c24f85830f5e39248bb815723563b5427d8f148093000c0398015005600840068e92807f00ac00c8021001a000c012804f1c0d0096012802b805631b40018073002a074a019c2c5010d00ae01586670042000c01980b527ea01cc7728019009e003403784b326fe000c00a81e107b63ba2015c667000601cc6ee4019803200ac010800d1ed900ae00c8021001a000c03983928033199c00c805c804b006c0158021989e000a00fc1ed088100660398002800f09342374003800606a4003801910ee0082001c01f001a000a00fc667003e0e5c00c401f801a007c001c0031b39007e33380208007007c01f8002803f00940068049003e0e5c703401f801a007c0248e931e2a0094703800302421594028849d093e336c02c93d91c9101660ac84f1072221143ee40518aca048421582dd0c3a0c0c006930910b21f8c27881bb1c9205dc9ec8092803f0124012800d003d00960018025007f199c00d802b801a3cc2012c049004a187401f90a0804b015c044800305ba003401280c7111a20440bb8667010a3a4a012c04900060094015800d27c642845f585830f8e13543f4816f14aa3b5412b806300b2472a024c66700050096024808900060b7401280c7111a05dc02b800d102244dc89c90430f8a42d433380031c923c54a0e8e92804b0094024c0030cce187400ecc9d003900fe898885325ee0072012c08900060b7476c9299058200343338d3d22721efc78a91ab1c91008600180070032008401280491aae00bc0068d671b3a198c6cb8d9f1152315a012c0030042001c00c804926be009467e8d56804b00346ce8d570cc644f44548d9e8043000c0108024806f01ec0b2402580363622010c019000e01fc003912d000e000c0108019000e0f749e980370151006600c800700060f74012803f0036362405c8057102216cc034403f8032001c0018d5700a2003401f40519aae359c6368d9c804b001c00180250036362405c93751a4219546ce40258032001c0018025001a01266ab803f8612366a012c025003636146b18d571b123674017916300ae0e4467688490f7e002c1609426804b36146b381591ac50066003800311c200fc00c80070006009419e80c51b2e358c6cd84b90a260e4430484a3109e05543fe9183053a07bc6b9402587ba001c012803f8006001c00c80219aae0bf46cd4019800e22240038019000601246ab8021001a01446c28d9d1b2e358c66d85130fa500866ab802f1b0a358c62a8a66803302fc003cd7f0007001c03280210032001c015800d1cd63bec25d8003035a1314429904b08e6135400d8ee900ae3bd401c83971dca020c715831f0f56427c22082b106f648ec62283328007001c0108e6b00320e5c772801b1dd2003477d84bb00564f6471581590c1a0e4400192872612002442987cd1f8201ac09d4021800e01948b98019800e37740038021007e06b400c8ef4807f001c01080c71bba01d477d84bb1cd600ac9439309007e214c408913100be458a010c00700423bf403c866f1df101e600380211dfa00343318efa80eb00340324021800e00846ee8c9d1de900860038ddd00ea01e400d800d000e3ba477d8ed9058229c40108eac80f3001c00d8ddd1dd23b6494c82c11dca00ac4248e2a80eb001c032406ba2ae0a7a030c0bf14cd00767b3800d1ec9001e003801b00c2007400693751e5d0076030800707ba0072034c0b9256a0b3402b8dcf007201ac03a8140803b006c05c8079003a01a405c808100fa499c43d8f651d224c0c30688512466059c72340819a423dc203ec0b9256a0b341608057164e223400e8069003608bc03e81952416020425982ab014205241c780911a2e0362048d3e508b200c42b88a0281033d947488ed3260618344298fc122ed01f605c803900d5007600d8d31003a01f44448f7080fb02e495a82c100d2336c19e91731eca391c769860d0a2642ba034c0b9003601a403ccd211e5d01a600d8069017222340bb807924ce21ec0aa8f711d2212ec2b280912611) (q (ReplayFast.packedGroup 6 0x2ccc44b8743167e4b743588329090229e412980db064220243ff803d0596100c1fe8bb2807b0e845c9402f90fa16ec37a85fd112e1e9a00ec00105aa07f416e83dd005e07ec009804d00c6010c024800d0c7615bc3b684ef003a174443e827b04de3f948658759114a01841b086f50f4e2ccc3a18a790d620ca401e80cd172900f611982630fd61fb43ff880b05960c842018b9c803b030416a81fd0c760b741ee8073007a12646708b8f16522f64370801d08b23e5417c8a6d27461bf43648226803b08cc01182dd1b462f0c5db83fd06d60c341d883af10062b645d4811d01ca29ba009c2dd07ba000416a81fd0092114c0098a73003a4de413d803d19c1007600082d5002629cc027801d007e1744020403f80020b54009804d05ba0f740fe804914e613bc22983ad00c6010c31d856f0eda04d402a8bc91716040c20480ab10fe1f5c0c184df007d015603982dd07fe019c055887f110e1f5c80f817f086a0154532406787fe0b74022405586c204ca00ec01308a60eb402680630086000416a863b0ade1db416e8b0115fe0ff400e8045815621fc44387ff203e0b2c19c80a2803b000416a801314e6114c031804f001a174402a80448027008c031804f0026020c0cc800105ba0f7416a81fd0092003402a861f19c2007202ac02305420072009c0130e6a1cbc0cc82dd07ba000416a81fd00923e2430f805507ae0fb406a85b88027066422982dd07ba000416a81fd0092018c026856f01e61e8c3a9806720f23e2430f80a508d6000416a81fd05ba0f7402481991f121bd41af88ab00261bbc02a80d500c601cc099804d009e01a49239199148901a640b80d709aa2fac048406780c6114c00080f3009e003401193a3280e0a84012c083003b009400e404381c201d200ec0bd0166007406f812100850096013808d0f8e1f0c3f4905900ce009406f809480cf43e412e8020809f0b741ee800105aa07f40248063009a15bc03980b927ba4dd47c180fd009e205c0cc80611f1241cc1c3827080c7061c7c2800080ab1abc86f85b72199013e02a80a5055901261a48355032a2aaa020c00d0046012403180230082008412e8082809302f405480a1136e029a022c2d5001a008c17f824d01120104024804500cd010601190a10f86416457d804f00820142033d1c900c7012400c80e7003901869058aaa807b0d4c890803d18e1017e03c84bf007d016611784bf0a0e02b2026c00103363e0c006809100970c24044404384ba0132020c58b052d00f630c85ca806f1b1c39d4035881e0f3c0084033833e3eca016c08901da03c2011c023005900be16a90d3016233c4029819913e9008e000800d189d007e03484bf00b9002607e82d525524dc467880b1219e15ec1829227050a172a001c00d0003000416e80790006002401f84bf01de008405c811b22e603041cf80888013000c00480158172046c01c81670182047c933800b81ba0222004c00300be02e495a82c10076223403c860d00e600b406182dd07ba046c01c80c1023e0e44044829b0fee1fe441a87cf1042002403a80cf0d120f1403f8081033a3f94075916701b9002605c8039023e022408d80c11a620372001c0c300f20b741ee8009007e12fc64f8003030e42444f0816108a200dc0f24003807e017c64f84bf00e600b406182dd07ba1834001845100ce023c03f400380be01cc0168091004e0304001884919da0b0400580610a1e01fa004c09100f2005469d808900e600b472680750242015c03c800901820aa49af856f01c2183400f8021007a1a8403b401f80e600b40618087250a0b040418a6316d629cc40e81db05fd0026039802d1c9a01d406391630f8e1f0c3e287af20b242d4a0980090c1a0a7414c838d0582346c5398b6300fd005603c805f00e600b404880270612022400a80750242055c045913d0f86160c82c941321f20024126801f01820aa460a8ea90ae603640108aa914c60394583401f80be33b4048401580e600b401382dd07ba02fc74293d3256a04b403f82c10a261304306884921ce48cc0608021106211c2003c0c5097e0282002c07d00f6038c02c4001802a0014000809300f2034405a807500f20e5c259806f01824dfc03f941700bd0006049802d000a01e4068809300ea0e5c0908079058a00040b391f10042032412b906880030b1403a80c10856048405b80bb00be033c63a87f70ff20f0c82c90b51042504c00081b50a12010c020825f04ae05e435f8fa8800b024c07a8005003e01e4049809101860214003807106e60082003c091005e012c2f581ed0126030406391ac800b024c03c80d100ea00b4090809100f2001c0aa815d000a030200fc0f7003e01d4048805f02ae024c03c8033004619940404023a2c61f1c3d780350096030c03c80850e6e0b147dc92bb019207b41c682af0656008c6109361019609d2019c09100ea017c0ab809322c61f1c3d780d2803f01d4048805f02ae024c03c802d024203d40168093000f02448b1913d00c61f0c2c1802120b2007c00080070181005601980150122284403240158126005407ac0f5011100560b7801501260016016802700f2473401082af19ae20e441d87af0f920012019c03300c903de044809301eb196c03c4033806635dc048801500f2024c01680c1003f00f401390a117d61f1c3df87c30f5e) (ReplayFast.packedGroup 5 0x6019400180890612000c04880011a62000c048800100724d8c00580c08003000402c82dd07ba001415d805e800b0014004805901720b741ee800d0022001c0358095014e3e0c9ee80fd03de003c029835f26de0a3c153860501820e443e891ba802300140048013030200544238010802b006c25f805080270014004805901720b741ee800d00460b547c193dd01fa003c029835f26de10841538651018216bc00984bd267e20fc8258fcb0041004e014805d10320142002c00900b202e416e83dd001a026c00080051f064f7415d80fd001e014c015835f26de0a9c1cf80c080034dd4000400980120002008c00d003d002605c803b00b20b741ee803324c60d7c16a82bb00220304004800d0059004605c8073047a0a9c54f400f8692484a006c013002a003c00a80110182004c01180270002003414a82e302ba022c3e290b5002e05dc0cd8309012e04fc04d401780220304000800d052a0054171815d0046009c04587c320b20b5442640118002004405c93dd02d60a9c9b640118022004c007c0af001e0064000800d0cd202f2008c001001a012a007c2dd07ba003c21c8000801f0134000800f003a004c018857105ba0f7400682d503fa012402d80170ca2193c2de84a9005e0d142258377004a1d040608011261a2862017c01305ba0f74905835f087e103c9328726804b004c1a2844b06ee1d0406080110661005e0068013082a12d4036400f803a004c16e83dd000602e400082d503fa4f7404f80fd00922bc402d8017001e0a9c9a781f101820094807806d01320542012c0310ae2193c254809d006a286200ec013006215c42e882dd07ba01cc000863b001a0b540fe8049003a474401780372586009201bc023024201d2012ca6514d629a40128a7e805f00dc385803e804b0ff41de87830089007616e83dd00020b540fe8049001a004c018857100e6007423d8ba101d2482438584eb262a1cec368874e803b0204009c2dd07ba1db40268063000215bc31d800d05aa07f4024804f0086004c00e887d004a174401e8fe521961d647c4806105fe0d8437a802f0f4e13bc599874314f21ac40668bcb172a0ff411980ab05961ffc43f403d85aa003431d807300460b7411882731dbe16f415e865105fe298c5bb82370246011c5bc4025800200740278063001a0094011401d80260304026806300860b741ee800105aa07f4024800d0ade007402b8a7317220b849058fe519c2368c17f802f010600f49d186f109fe1d0c42d803f8c36193a01ec2d505fe0d840fd863b00460b743d387a50ea6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35125 : (runProg 6 (evenMask 217) (s35125,get4 s35125 0) p35125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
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
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h36 h38 h44 h46 h56 h71 h74 h85 h98 h103 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u22 22),(R (R Z4805 u8 8) u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u27 Z1560 27),Z5951,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2698 u120 120),(R (R Z7022 u46 46) u110 110),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z190,Z3828,Z190,Z190⟩,⟨Z1031,(R Z5058 u22 22),Z1031,Z1031⟩,⟨Z1799,(R (R Z6325 u46 46) u110 110),Z1799,Z1799⟩,⟨(R u56 Z2882 56),(R (R (R Z7462 u46 46) u104 104) u110 110),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u27 Z528 27),Z4164,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1250 u120 120),Z5261,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u44 Z2236 44),Z6596,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3105,Z7682,Z3105,Z3105⟩⟩,⟨⟨(R Z749 u7 7),Z4596,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u91 Z1426 91),Z5509,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2537,Z6826,Z2537,Z2537⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R Z4840 u8 8),Z928,Z928⟩,⟨(R u91 Z1598 91),Z6038,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2764 56),Z7308,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z297 u69 69),Z3873,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1132,(R Z5090 u22 22),Z1132,Z1132⟩,⟨(R u37 Z1885 37),(R Z6369 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2938 121),Z7485,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4308,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1331 u10 10),Z5361,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2322 101),(R Z6626 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,(R Z7771 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z773,Z4700,Z773,Z773⟩,⟨Z1489,Z5596,Z1489,Z1489⟩,⟨Z2582,Z6875,Z2582,Z2582⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z973 91),(R (R Z4866 u8 8) u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1635,Z6090,Z1635,Z1635⟩,⟨(R u56 Z2813 56),(R Z7376 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z390,(R Z3996 u8 8),Z390,Z390⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R Z6464 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2954 57),Z7538,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4424,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1377 27),Z5405,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,Z6676,Z2415,Z2415⟩,⟨(R Z3208 u110 110),Z7795,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z805,(R Z4756 u8 8),Z805,Z805⟩,⟨Z1519,Z5691,Z1519,Z1519⟩,⟨Z2632,Z6942,Z2632,Z2632⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1008,Z4914,Z1008,Z1008⟩,⟨Z1654,Z6277,Z1654,Z1654⟩,⟨(R u56 Z2866 56),Z7408,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z495 74),Z4080,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u56 Z1208 56),Z5159,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2207,Z6517,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7563,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4524,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1394,(R Z5461 u22 22),Z1394,Z1394⟩,⟨Z2445,(R Z6771 u104 104),Z2445,Z2445⟩,⟨Z3257,(R Z7817 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z822,(R Z4781 u8 8),Z822,Z822⟩,⟨Z1540,(R Z5774 u36 36),Z1540,Z1540⟩,⟨(R u56 Z2660 56),Z6978,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,(R (R Z4810 u8 8) u22 22),Z913,Z913⟩,⟨(R u27 Z1570 27),Z5974,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7026 u46 46) u110 110),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z1035,Z5070,Z1035,Z1035⟩,⟨(R Z1813 u103 103),Z6333,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2918 57),(R Z7466 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4216 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,Z5334,Z1254,Z1254⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R Z6607 u46 46) u104 104) u110 110),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z3124 57),Z7701,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z754,Z4628,Z754,Z754⟩,⟨(R u91 Z1430 91),Z5530,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u34 Z2553 34),(R (R Z6850 u46 46) u110 110),(R u34 Z2553 34),(R u34 Z2553 34)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z4847 u8 8),Z932,Z932⟩,⟨Z1618,Z6056,Z1618,Z1618⟩,⟨Z2797,(R Z7335 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u71 Z334 71),Z3880,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1136,(R Z5095 u22 22),Z1136,Z1136⟩,⟨(R u101 Z1892 101),(R (R Z6378 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2942 121),Z7503,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,(R Z4324 u22 22),Z596,Z596⟩,⟨Z1348,(R Z5375 u36 36),Z1348,Z1348⟩,⟨Z2388,(R (R Z6654 u46 46) u110 110),Z2388,Z2388⟩,⟨(R Z3182 u46 46),(R Z7775 u104 104),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z781,Z4728,Z781,Z781⟩,⟨(R Z1498 u85 85),(R Z5610 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2591 u98 98),Z6881,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z982 91),(R Z4877 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1642,Z6098,Z1642,Z1642⟩,⟨Z2850,(R (R Z7386 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨Z406,(R (R Z4012 u8 8) u36 36),Z406,Z406⟩,⟨(R u21 Z1163 21),Z5132,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u121 Z2093 121),Z6478,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),(R Z7543 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z648,Z4452,Z648,Z648⟩,⟨(R u91 Z1381 91),(R (R Z5421 u22 22) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,Z6696,Z2427,Z2427⟩,⟨Z3219,(R (R (R Z7805 u46 46) u104 104) u110 110),Z3219,Z3219⟩⟩,⟨⟨Z810,(R Z4760 u8 8),Z810,Z810⟩,⟨(R Z1526 u22 22),Z5725,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2642,Z6947,Z2642,Z2642⟩,Z3380⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨Z1015,Z4984,Z1015,Z1015⟩,⟨Z1658,Z6286,Z1658,Z1658⟩,⟨(R u56 Z2870 56),(R Z7426 u104 104),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u74 Z499 74),Z4096,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1228,Z5175,Z1228,Z1228⟩,⟨(R Z2217 u108 108),Z6526,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7654 u46 46) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4544,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1398 27),(R (R Z5465 u22 22) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2455,Z6788,Z2455,Z2455⟩,⟨Z3262,(R (R Z7836 u46 46) u110 110),Z3262,Z3262⟩⟩,⟨⟨Z828,(R Z4788 u8 8),Z828,Z828⟩,⟨Z1544,Z5793,Z1544,Z1544⟩,⟨Z2676,Z6983,Z2676,Z2676⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,(R Z4824 u8 8),Z920,Z920⟩,⟨(R u91 Z1584 91),(R (R Z6006 u46 46) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7031,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3858,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1039,Z5077,Z1039,Z1039⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6340,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z7476 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4256 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5346,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6614 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),(R (R Z7719 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u71 Z759 71),Z4648,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u21 Z1455 21),(R Z5545 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u34 Z2560 34),(R Z6860 u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3296⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3632,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z936,(R Z4856 u8 8),Z936,Z936⟩,⟨Z1623,(R Z6072 u104 104),Z1623,Z1623⟩,⟨(R Z2801 u120 120),(R Z7362 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3884,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨Z1140,(R Z5100 u22 22),Z1140,Z1140⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z6387,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2946,Z7508,Z2946,Z2946⟩⟩,⟨⟨Z608,(R Z4348 u22 22),Z608,Z608⟩,⟨(R u74 Z1353 74),(R Z5380 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2400,(R (R Z6662 u46 46) u110 110),Z2400,Z2400⟩,⟨Z3193,(R (R Z7785 u46 46) u110 110),Z3193,Z3193⟩⟩,⟨⟨Z793,(R (R Z4741 u8 8) u36 36),Z793,Z793⟩,⟨Z1503,Z5636,Z1503,Z1503⟩,⟨Z2600,(R Z6924 u104 104),Z2600,Z2600⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,(R Z4887 u8 8),Z995,Z995⟩,⟨Z1646,(R Z6261 u104 104),Z1646,Z1646⟩,⟨(R (R Z2857 u103 103) u120 120),Z7393,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4028 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u71 Z1182 71),(R Z5138 u36 36),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2109 121),Z6486,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2978 121),(R (R Z7553 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4472,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1385 91),(R Z5436 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2433 u103 103),Z6712,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3236,(R Z7809 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z814,(R Z4765 u8 8),Z814,Z814⟩,⟨Z1531,Z5750,Z1531,Z1531⟩,⟨Z2647,Z6956,Z2647,Z2647⟩,Z3447⟩⟩,⟨⟨⟨Z182,Z3784,Z182,Z182⟩,⟨Z1021,(R Z5018 u36 36),Z1021,Z1021⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6301,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2874 56),Z7431,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u74 Z506 74),Z4116,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1233,Z5184,Z1233,Z1233⟩,⟨Z2222,(R (R Z6578 u46 46) u110 110),Z2222,Z2222⟩,⟨Z3091,(R Z7663 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z711,(R Z4560 u36 36),Z711,Z711⟩,⟨(R u27 Z1402 27),(R (R Z5470 u22 22) u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z6798 u104 104),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨(R u56 Z3266 56),(R (R Z7840 u46 46) u110 110),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4796 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1548,Z5851,Z1548,Z1548⟩,⟨Z2683,(R (R Z7003 u46 46) u110 110),Z2683,Z2683⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R Z4831 u8 8),Z924,Z924⟩,⟨(R u91 Z1591 91),Z6021,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2738 101),Z7036,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z293,Z3862,Z293,Z293⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5083,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6346,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2934 121),Z7480,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,Z4284,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5353 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6620 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),Z7723,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4676,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1470,Z5587,Z1470,Z1470⟩,⟨Z2571,(R (R Z6870 u46 46) u110 110),Z2571,Z2571⟩,Z3303⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3639,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z964 91),(R (R Z4860 u8 8) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1630,(R (R Z6080 u46 46) u110 110),Z1630,Z1630⟩,⟨(R Z2805 u120 120),(R (R (R Z7371 u46 46) u104 104) u110 110),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u71 Z382 71),(R Z3980 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R Z1144 u85 85),Z5116,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1960 37),Z6398,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2950 57),(R (R Z7533 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z630,Z4380,Z630,Z630⟩,⟨(R u27 Z1364 27),Z5390,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2406,(R (R Z6666 u46 46) u110 110),Z2406,Z2406⟩,⟨Z3202,Z7789,Z3202,Z3202⟩⟩,⟨⟨(R Z801 u8 8),(R Z4752 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1510,(R Z5666 u36 36),Z1510,Z1510⟩,⟨Z2624,Z6934,Z2624,Z2624⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1002,(R Z4901 u8 8),Z1002,Z1002⟩,⟨Z1650,(R (R Z6270 u46 46) u110 110),Z1650,Z1650⟩,⟨(R u56 Z2862 56),(R Z7403 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4048 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u71 Z1194 71),(R Z5150 u36 36),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6497,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2982 121),Z7557,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z674,Z4504,Z674,Z674⟩,⟨(R u91 Z1390 91),(R Z5447 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2441 44),Z6727,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3246,(R Z7813 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z818,(R Z4770 u8 8),Z818,Z818⟩,⟨Z1536,(R Z5761 u36 36),Z1536,Z1536⟩,⟨(R u56 Z2652 56),Z6973,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3465⟩⟩,⟨⟨⟨Z186,Z3810,Z186,Z186⟩,⟨Z1027,Z5029,Z1027,Z1027⟩,⟨(R (R Z1786 u33 33) u36 36),Z6313,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u56 Z2878 56),Z7440,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u74 Z510 74),Z4148,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1241,Z5199,Z1241,Z1241⟩,⟨(R u44 Z2229 44),Z6588,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3100,(R (R Z7675 u46 46) u110 110),Z3100,Z3100⟩⟩,⟨⟨Z727,(R Z4580 u36 36),Z727,Z727⟩,⟨(R u91 Z1422 91),(R Z5491 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),Z6804,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3273 56),Z7848,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4801 u8 8) u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1552,(R (R Z5930 u46 46) u110 110),Z1552,Z1552⟩,⟨Z2693,(R Z7012 u104 104),Z2693,Z2693⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z908 u22 22),(R (R Z4806 u8 8) u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u27 Z1564 27),Z5954,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2699 u120 120),(R (R Z7023 u46 46) u110 110),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z191,Z3829,Z191,Z191⟩,⟨Z1032,Z5062,Z1032,Z1032⟩,⟨Z1801,(R (R Z6326 u46 46) u110 110),Z1801,Z1801⟩,⟨(R u56 Z2884 56),(R Z7463 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4180,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1251 u120 120),Z5282,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u44 Z2239 44),Z6598,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3106 57),Z7683,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z750 u7 7),Z4612,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u91 Z1427 91),Z5518,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,Z6830,Z2541,Z2541⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3603,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,(R Z4842 u8 8),Z929,Z929⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7312 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1133,(R Z5091 u22 22),Z1133,Z1133⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z6370 u104 104),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u121 Z2939 121),Z7486,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4312,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1344,(R Z5363 u36 36),Z1344,Z1344⟩,⟨(R Z2325 u110 110),(R Z6627 u104 104),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R Z3179 u46 46),(R Z7772 u104 104),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z777,Z4704,Z777,Z777⟩,⟨(R Z1494 u85 85),Z5601,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2585,Z6876,Z2585,Z2585⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z977 91),(R Z4869 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1636,Z6092,Z1636,Z1636⟩,⟨(R u56 Z2815 56),(R (R Z7383 u46 46) u110 110),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z391,(R Z4000 u8 8),Z391,Z391⟩,⟨(R u21 Z1149 21),(R Z5128 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u56 Z2019 56),(R (R Z6469 u46 46) u110 110),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u57 Z2955 57),(R (R (R Z7540 u46 46) u104 104) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4428,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1378 91),Z5406,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,Z6686,Z2418,Z2418⟩,⟨(R Z3209 u110 110),Z7796,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z806,(R Z4757 u8 8),Z806,Z806⟩,⟨(R Z1521 u22 22),(R Z5710 u36 36),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2633,Z6943,Z2633,Z2633⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3752,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1011,(R Z4959 u22 22),Z1011,Z1011⟩,⟨Z1655,Z6279,Z1655,Z1655⟩,⟨(R u56 Z2867 56),Z7409,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4084 u36 36),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u56 Z1210 56),Z5162,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2209,Z6519,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7566,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z699,Z4528,Z699,Z699⟩,⟨(R u27 Z1395 27),(R Z5462 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2452 44),(R (R Z6773 u46 46) u110 110),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3258,(R (R Z7833 u46 46) u110 110),Z3258,Z3258⟩⟩,⟨⟨Z823,(R Z4782 u8 8),Z823,Z823⟩,⟨Z1541,(R Z5776 u36 36),Z1541,Z1541⟩,⟨Z2662,Z6979,Z2662,Z2662⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R (R Z4811 u8 8) u22 22),Z914,Z914⟩,⟨(R u27 Z1571 27),Z5994,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2714 37),Z7027,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3839,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1036,Z5072,Z1036,Z1036⟩,⟨(R Z1814 u103 103),Z6334,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2923 57),(R Z7467 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4244,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5340,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z6608 u46 46) u104 104) u110 110),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3132 121),Z7702,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4632,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1446,Z5535,Z1446,Z1446⟩,⟨Z2554,Z6855,Z2554,Z2554⟩,Z3291⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3616,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z933,(R Z4848 u8 8),Z933,Z933⟩,⟨Z1620,Z6066,Z1620,Z1620⟩,⟨Z2798,(R (R Z7337 u46 46) u110 110),Z2798,Z2798⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3881,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1137,(R Z5096 u22 22),Z1137,Z1137⟩,⟨(R u101 Z1898 101),Z6382,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2943 121),(R Z7504 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4328 u22 22),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1350 74),(R Z5376 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2389,(R (R Z6658 u46 46) u110 110),Z2389,Z2389⟩,⟨(R Z3184 u46 46),(R (R Z7782 u46 46) u110 110),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z783,Z4732,Z783,Z783⟩,⟨(R Z1499 u85 85),(R Z5611 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2592 u98 98),Z6882,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,(R Z4882 u8 8),Z985,Z985⟩,⟨Z1643,Z6100,Z1643,Z1643⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7387 u46 46) u110 110),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4016 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1173 u7 7),Z5135,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2096 121),Z6480,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2975 121),(R Z7544 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4460,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1382 91),(R Z5431 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2429 u103 103),Z6698,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3232,(R (R (R Z7806 u46 46) u104 104) u110 110),Z3232,Z3232⟩⟩,⟨⟨Z811,(R Z4761 u8 8),Z811,Z811⟩,⟨Z1527,Z5735,Z1527,Z1527⟩,⟨Z2644,(R Z6951 u104 104),Z2644,Z2644⟩,Z3441⟩⟩,⟨⟨⟨Z175,Z3775,Z175,Z175⟩,⟨Z1016,Z5005,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6288,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2871 56),(R (R Z7428 u46 46) u110 110),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u74 Z500 74),Z4100,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1229,Z5176,Z1229,Z1229⟩,⟨(R Z2219 u108 108),Z6528,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3052,Z7655,Z3052,Z3052⟩⟩,⟨⟨Z705,Z4548,Z705,Z705⟩,⟨(R u27 Z1399 27),(R (R Z5466 u22 22) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2471,Z6791,Z2471,Z2471⟩,⟨Z3263,(R (R Z7837 u46 46) u110 110),Z3263,Z3263⟩⟩,⟨⟨Z829,(R (R Z4789 u8 8) u36 36),Z829,Z829⟩,⟨Z1545,Z5799,Z1545,Z1545⟩,⟨Z2677,(R (R Z6986 u46 46) u110 110),Z2677,Z2677⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R Z4826 u8 8),Z921,Z921⟩,⟨(R u91 Z1585 91),Z6010,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2729 101),Z7032,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z284,Z3859,Z284,Z284⟩,⟨Z1040,(R Z5078 u36 36),Z1040,Z1040⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6341,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7477 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4264,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5349,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6615 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),(R (R Z7720 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z760,Z4664,Z760,Z760⟩,⟨(R u21 Z1456 21),Z5566,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u34 Z2561 34),(R Z6861 u104 104),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),(R Z4857 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,(R (R Z6077 u46 46) u110 110),Z1626,Z1626⟩,⟨(R Z2802 u120 120),(R (R Z7364 u46 46) u110 110),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3885,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1141,(R Z5101 u22 22),Z1141,Z1141⟩,⟨(R u101 Z1941 101),Z6393,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2947 57),Z7509,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4360 u22 22),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1355,Z5382,Z1355,Z1355⟩,⟨Z2401,(R (R Z6663 u46 46) u110 110),Z2401,Z2401⟩,⟨Z3195,(R (R Z7786 u46 46) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z796,(R Z4744 u8 8),Z796,Z796⟩,⟨Z1504,Z5656,Z1504,Z1504⟩,⟨Z2606,(R (R Z6926 u46 46) u110 110),Z2606,Z2606⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,(R Z4888 u8 8),Z999,Z999⟩,⟨Z1647,(R Z6262 u104 104),Z1647,Z1647⟩,⟨(R Z2858 u103 103),Z7394,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4032 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1183,Z5141,Z1183,Z1183⟩,⟨Z2112,Z6488,Z2112,Z2112⟩,⟨(R u121 Z2979 121),(R (R Z7554 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4476 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),(R Z5441 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2434 u103 103),Z6719,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3239,(R Z7810 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z815,(R Z4766 u8 8),Z815,Z815⟩,⟨Z1533,Z5751,Z1533,Z1533⟩,⟨(R u56 Z2648 56),Z6957,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3449⟩⟩,⟨⟨⟨Z183,Z3786,Z183,Z183⟩,⟨Z1022,Z5021,Z1022,Z1022⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6302,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2875 56),Z7432,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u74 Z507 74),Z4128,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1235,Z5186,Z1235,Z1235⟩,⟨(R u44 Z2224 44),(R (R Z6580 u46 46) u110 110),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3093,(R Z7664 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u74 Z714 74),(R Z4564 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1403 27),(R (R Z5472 u22 22) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R Z6800 u46 46) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,⟨Z3267,(R (R Z7841 u46 46) u110 110),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z859 65),(R Z4797 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z5854,Z1549,Z1549⟩,⟨Z2687,Z7005,Z2687,Z2687⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,(R Z4836 u8 8),Z925,Z925⟩,⟨(R u91 Z1592 91),Z6022,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2740 101),(R Z7299 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3864,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5085,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6348,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2935 121),Z7481,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z570,Z4292,Z570,Z570⟩,⟨Z1307,Z5354,Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R Z6622 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),Z7727,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4684,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1476,(R Z5588 u36 36),Z1476,Z1476⟩,⟨Z2574,(R (R Z6871 u46 46) u110 110),Z2574,Z2574⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R (R Z4862 u8 8) u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1631,Z6084,Z1631,Z1631⟩,⟨Z2806,(R Z7373 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u71 Z384 71),(R Z3984 u8 8),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R Z1145 u85 85),(R Z5117 u36 36),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),Z6458,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2951 57),Z7535,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4384 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1367 27),Z5394,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2409,(R (R Z6668 u46 46) u110 110),Z2409,Z2409⟩,⟨(R Z3205 u110 110),Z7792,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4753 u8 8) u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1512,(R Z5670 u36 36),Z1512,Z1512⟩,⟨Z2626,(R Z6938 u104 104),Z2626,Z2626⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,(R Z4902 u8 8),Z1003,Z1003⟩,⟨Z1651,(R (R Z6272 u46 46) u110 110),Z1651,Z1651⟩,⟨(R u56 Z2863 56),(R (R Z7405 u46 46) u110 110),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u74 Z489 74),Z4060,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1196 u85 85),(R Z5152 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6509 u46 46) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7558,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z679,Z4512,Z679,Z679⟩,⟨(R u91 Z1391 91),(R Z5452 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2442 44),Z6728,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3247,(R Z7814 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z819,(R (R Z4774 u8 8) u36 36),Z819,Z819⟩,⟨Z1537,(R Z5765 u36 36),Z1537,Z1537⟩,⟨(R u56 Z2654 56),(R Z6974 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3469⟩⟩,⟨⟨⟨Z187,Z3813,Z187,Z187⟩,⟨Z1028,Z5033,Z1028,Z1028⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6318 u104 104),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u56 Z2879 56),(R Z7453 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4152 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1244,(R Z5211 u22 22),Z1244,Z1244⟩,⟨(R u44 Z2230 44),Z6590,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3101 u108 108),(R (R Z7676 u46 46) u110 110),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z728,(R Z4584 u36 36),Z728,Z728⟩,⟨(R u91 Z1423 91),(R Z5492 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2525 121),Z6805,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3275 56),Z7849,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z883,(R (R Z4802 u8 8) u22 22),Z883,Z883⟩,⟨(R u27 Z1554 27),Z5938,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2694 u120 120),(R Z7013 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,(R (R Z4807 u8 8) u22 22),Z910,Z910⟩,⟨(R u27 Z1565 27),Z5969,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2700,(R (R Z7024 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨Z192,Z3830,Z192,Z192⟩,⟨Z1033,Z5065,Z1033,Z1033⟩,⟨Z1811,(R (R Z6328 u46 46) u110 110),Z1811,Z1811⟩,⟨(R u57 Z2915 57),(R Z7464 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4204,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1252 u120 120),(R (R Z5317 u22 22) u36 36),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u44 Z2242 44),(R (R (R Z6605 u46 46) u104 104) u110 110),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3112 57),Z7684,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z751,Z4616,Z751,Z751⟩,⟨(R u91 Z1428 91),Z5519,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u34 Z2547 34),(R (R Z6833 u46 46) u110 110),(R u34 Z2547 34),(R u34 Z2547 34)⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z930,(R Z4843 u8 8),Z930,Z930⟩,⟨Z1609,Z6048,Z1609,Z1609⟩,⟨Z2784,Z7316,Z2784,Z2784⟩⟩,⟨⟨(R u71 Z331 71),Z3875,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1134,(R (R Z5092 u22 22) u36 36),Z1134,Z1134⟩,⟨(R u101 Z1890 101),(R Z6372 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2940 121),Z7487,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4316 u22 22),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u74 Z1345 74),Z5371,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2382,(R Z6628 u104 104),Z2382,Z2382⟩,⟨Z3180,(R Z7773 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z778,Z4708,Z778,Z778⟩,⟨(R Z1495 u85 85),Z5602,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2588 u98 98),Z6879,(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),(R Z4874 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1640,Z6094,Z1640,Z1640⟩,⟨Z2824,(R (R Z7384 u46 46) u110 110),Z2824,Z2824⟩⟩,⟨⟨Z393,(R Z4004 u8 8),Z393,Z393⟩,⟨(R u21 Z1152 21),Z5129,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6470 u46 46) u110 110),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2956 57),(R Z7541 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z645,(R Z4432 u36 36),Z645,Z645⟩,⟨(R u91 Z1379 91),Z5409,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2420,Z6692,Z2420,Z2420⟩,⟨(R Z3210 u110 110),(R (R (R Z7803 u46 46) u104 104) u110 110),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z807,(R (R Z4758 u8 8) u36 36),Z807,Z807⟩,⟨(R Z1524 u22 22),(R Z5711 u36 36),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2639,Z6944,Z2639,Z2639⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3753,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1012,Z4972,Z1012,Z1012⟩,⟨Z1656,Z6280,Z1656,Z1656⟩,⟨(R u56 Z2868 56),Z7410,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z497 74),Z4088,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u56 Z1219 56),Z5165,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2211,Z6520,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7637 u46 46) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z700,Z4532,Z700,Z700⟩,⟨(R u27 Z1396 27),(R Z5463 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2453 44),Z6784,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3259,(R (R Z7834 u46 46) u110 110),Z3259,Z3259⟩⟩,⟨⟨Z824,(R Z4783 u8 8),Z824,Z824⟩,⟨Z1542,(R Z5780 u36 36),Z1542,Z1542⟩,⟨(R u56 Z2665 56),Z6980,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3566,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z916,(R (R Z4812 u8 8) u22 22),Z916,Z916⟩,⟨(R u27 Z1572 27),(R Z5997 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7029,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3841,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1037,(R Z5073 u22 22),Z1037,Z1037⟩,⟨(R Z1817 u103 103),Z6336,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2925 57),(R (R Z7474 u46 46) u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4248,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5341,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,(R Z6611 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3136 121),(R (R (R Z7706 u46 46) u104 104) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z757,Z4640,Z757,Z757⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨(R u34 Z2557 34),(R (R (R Z6857 u46 46) u104 104) u110 110),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R (R Z4849 u8 8) u36 36),Z934,Z934⟩,⟨Z1621,Z6068,Z1621,Z1621⟩,⟨Z2799,(R (R Z7347 u46 46) u110 110),Z2799,Z2799⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3882,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z1138,(R Z5097 u22 22),Z1138,Z1138⟩,⟨(R u101 Z1899 101),Z6385,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2944 121),(R (R Z7506 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4332 u22 22) u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1351,(R Z5377 u36 36),Z1351,Z1351⟩,⟨Z2392,(R (R Z6660 u46 46) u110 110),Z2392,Z2392⟩,⟨Z3186,(R (R Z7783 u46 46) u110 110),Z3186,Z3186⟩⟩,⟨⟨Z784,(R Z4733 u8 8),Z784,Z784⟩,⟨Z1500,(R Z5615 u36 36),Z1500,Z1500⟩,⟨(R Z2593 u98 98),Z6883,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R Z4884 u8 8),Z989,Z989⟩,⟨Z1644,Z6249,Z1644,Z1644⟩,⟨(R (R Z2855 u103 103) u120 120),Z7388,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4020 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u71 Z1180 71),Z5136,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2102 121),Z6482,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2976 121),(R Z7545 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4464,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1383 91),(R Z5432 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2430 u103 103),Z6700,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3233,(R (R (R Z7807 u46 46) u104 104) u110 110),Z3233,Z3233⟩⟩,⟨⟨Z812,(R Z4762 u8 8),Z812,Z812⟩,⟨Z1528,Z5736,Z1528,Z1528⟩,⟨Z2645,(R (R Z6953 u46 46) u110 110),Z2645,Z2645⟩,Z3443⟩⟩,⟨⟨⟨Z176,Z3776,Z176,Z176⟩,⟨Z1018,(R Z5013 u36 36),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6289,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2872 56),Z7429,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u74 Z501 74),Z4104,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1230,Z5177,Z1230,Z1230⟩,⟨(R Z2220 u108 108),(R Z6569 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3074,Z7656,Z3074,Z3074⟩⟩,⟨⟨(R u74 Z708 74),Z4552,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1400 27),(R (R Z5467 u22 22) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),Z6792,(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3264,(R (R Z7838 u46 46) u110 110),Z3264,Z3264⟩⟩,⟨⟨Z830,(R Z4793 u8 8),Z830,Z830⟩,⟨Z1546,Z5820,Z1546,Z1546⟩,⟨Z2681,Z6988,Z2681,Z2681⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z4827 u8 8),Z922,Z922⟩,⟨(R u91 Z1586 91),Z6014,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2732 101),Z7033,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨Z1041,Z5079,Z1041,Z1041⟩,⟨(R (R Z1867 u98 98) u104 104),Z6342,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u121 Z2932 121),(R (R Z7478 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4272,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5350,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2294 37),(R Z6616 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3143 121),(R (R Z7721 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4668,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u21 Z1461 21),Z5569,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2563,(R Z6862 u104 104),Z2563,Z2563⟩,Z3300⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3635,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z945 27),(R Z4858 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1628,(R (R Z6078 u46 46) u110 110),Z1628,Z1628⟩,⟨(R Z2803 u120 120),Z7366,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u71 Z380 71),Z3886,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R Z1142 u85 85),Z5112,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z1957 u98 98) u104 104) u110 110),Z6394,(R (R (R Z1957 u98 98) u104 104) u110 110),(R (R (R Z1957 u98 98) u104 104) u110 110)⟩,⟨(R u57 Z2948 57),Z7510,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,(R Z4364 u22 22),Z618,Z618⟩,⟨(R u27 Z1362 27),Z5383,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2403,(R (R Z6664 u46 46) u110 110),Z2403,Z2403⟩,⟨Z3197,Z7787,Z3197,Z3197⟩⟩,⟨⟨(R Z798 u8 8),(R Z4745 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1506,Z5657,Z1506,Z1506⟩,⟨Z2616,Z6928,Z2616,Z2616⟩,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,(R Z4889 u8 8),Z1000,Z1000⟩,⟨Z1648,(R Z6263 u104 104),Z1648,Z1648⟩,⟨(R u56 Z2860 56),Z7397,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4040 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u71 Z1184 71),Z5145,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2117,Z6490,Z2117,Z2117⟩,⟨(R u121 Z2980 121),(R (R Z7555 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,Z4480,Z671,Z671⟩,⟨(R u91 Z1388 91),(R Z5443 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R Z6723 u104 104),Z2435,Z2435⟩,⟨Z3240,(R Z7811 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z816,(R Z4767 u8 8),Z816,Z816⟩,⟨Z1534,Z5752,Z1534,Z1534⟩,⟨Z2649,Z6958,Z2649,Z2649⟩,Z3458⟩⟩,⟨⟨⟨Z184,Z3787,Z184,Z184⟩,⟨Z1025,Z5022,Z1025,Z1025⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6303,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2876 56),Z7433,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4132 u22 22),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1238,Z5190,Z1238,Z1238⟩,⟨(R u44 Z2226 44),Z6582,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3096,(R (R Z7673 u46 46) u110 110),Z3096,Z3096⟩⟩,⟨⟨(R Z721 u110 110),(R Z4568 u36 36),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1404 27),(R Z5488 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),Z6801,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3269 56),(R (R Z7842 u46 46) u110 110),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4799 u8 8) u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,Z5872,Z1550,Z1550⟩,⟨Z2688,Z7008,Z2688,Z2688⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R Z4838 u8 8),Z926,Z926⟩,⟨(R u91 Z1596 91),Z6026,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,(R (R Z7301 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5088 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1879 37),Z6356,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2936 121),Z7483,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4296,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1329,Z5357,Z1329,Z1329⟩,⟨(R u101 Z2317 101),(R Z6624 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,Z7728,Z3155,Z3155⟩⟩,⟨⟨(R u71 Z768 71),Z4688,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1477,Z5591,Z1477,Z1477⟩,⟨Z2578,(R (R Z6872 u46 46) u110 110),Z2578,Z2578⟩,Z3309⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3642,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z970 91),(R (R Z4863 u8 8) u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1632,Z6086,Z1632,Z1632⟩,⟨(R u56 Z2808 56),(R Z7374 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u71 Z385 71),(R Z3988 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R Z1146 u85 85),Z5124,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1969 37),Z6460,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2952 57),Z7536,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4412,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1368 27),Z5400,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2412,(R (R Z6669 u46 46) u110 110),Z2412,Z2412⟩,⟨Z3206,Z7793,Z3206,Z3206⟩⟩,⟨⟨(R Z803 u8 8),(R Z4754 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1513,Z5675,Z1513,Z1513⟩,⟨Z2627,(R (R Z6940 u46 46) u110 110),Z2627,Z2627⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3727,Z141,Z141⟩,⟨Z1005,(R Z4906 u22 22),Z1005,Z1005⟩,⟨Z1652,Z6273,Z1652,Z1652⟩,⟨(R u56 Z2864 56),Z7406,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4064 u22 22),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1201,(R Z5154 u36 36),Z1201,Z1201⟩,⟨Z2170,(R (R Z6510 u46 46) u110 110),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7559,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z685,(R Z4516 u36 36),Z685,Z685⟩,⟨(R u91 Z1392 91),(R (R Z5454 u22 22) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,Z6729,Z2443,Z2443⟩,⟨Z3251,(R Z7815 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z820,(R Z4776 u8 8),Z820,Z820⟩,⟨Z1538,(R Z5771 u36 36),Z1538,Z1538⟩,⟨Z2656,(R (R Z6976 u46 46) u110 110),Z2656,Z2656⟩,Z3470⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,⟨Z1029,Z5039,Z1029,Z1029⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6319 u104 104),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u56 Z2880 56),(R (R Z7455 u46 46) u110 110),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨Z1248,(R (R Z5212 u22 22) u36 36),Z1248,Z1248⟩,⟨(R u44 Z2233 44),Z6593,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3102 u108 108),(R (R Z7677 u46 46) u110 110),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z734,(R Z4588 u36 36),Z734,Z734⟩,⟨(R u91 Z1424 91),(R Z5493 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2529 121),(R Z6821 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,Z7850,Z3276,Z3276⟩⟩,⟨⟨Z898,(R (R (R Z4803 u8 8) u22 22) u36 36),Z898,Z898⟩,⟨(R u27 Z1558 27),Z5946,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2695 u120 120),(R Z7014 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,(R (R Z4808 u8 8) u22 22),Z911,Z911⟩,⟨(R u27 Z1566 27),Z5971,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2703 37),(R (R Z7025 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z193,Z3832,Z193,Z193⟩,⟨Z1034,Z5066,Z1034,Z1034⟩,⟨(R Z1812 u103 103),Z6332,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u57 Z2916 57),(R Z7465 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4212,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u120 120),(R Z5320 u22 22),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z6606 u46 46) u104 104) u110 110),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z3118 57),(R (R Z7699 u46 46) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u71 Z752 71),Z4624,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1429 91),Z5529,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u34 Z2551 34),Z6837,(R u34 Z2551 34),(R u34 Z2551 34)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z931,(R Z4846 u8 8),Z931,Z931⟩,⟨Z1615,Z6054,Z1615,Z1615⟩,⟨Z2796,Z7318,Z2796,Z2796⟩⟩,⟨⟨(R u71 Z332 71),Z3879,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1135,(R Z5093 u22 22),Z1135,Z1135⟩,⟨(R u101 Z1891 101),(R (R Z6377 u46 46) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2941 121),Z7488,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4320 u22 22),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1347 74),(R Z5374 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2383,(R (R Z6653 u46 46) u110 110),Z2383,Z2383⟩,⟨(R Z3181 u46 46),(R Z7774 u104 104),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z780,Z4724,Z780,Z780⟩,⟨Z1496,Z5606,Z1496,Z1496⟩,⟨(R Z2590 u98 98),Z6880,(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z980 91),(R Z4876 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,Z6096,Z1641,Z1641⟩,⟨Z2845,(R (R Z7385 u46 46) u110 110),Z2845,Z2845⟩⟩,⟨⟨(R Z405 u104 104),(R Z4008 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u21 Z1161 21),Z5131,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u57 Z2070 57),(R (R Z6472 u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2973 121),(R Z7542 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,Z4440,Z647,Z647⟩,⟨(R u91 Z1380 91),Z5415,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2421,Z6693,Z2421,Z2421⟩,⟨Z3211,(R (R (R Z7804 u46 46) u104 104) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z809,(R Z4759 u8 8),Z809,Z809⟩,⟨(R Z1525 u22 22),Z5718,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2641,Z6945,Z2641,Z2641⟩,Z3378⟩⟩,⟨⟨⟨Z172,Z3756,Z172,Z172⟩,⟨Z1014,Z4979,Z1014,Z1014⟩,⟨Z1657,Z6285,Z1657,Z1657⟩,⟨(R u56 Z2869 56),Z7425,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z498 74),Z4092,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5171,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2214,Z6525,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7652 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4536,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1397 27),(R (R Z5464 u22 22) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2454 44),(R (R Z6787 u46 46) u110 110),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3260,(R (R Z7835 u46 46) u110 110),Z3260,Z3260⟩⟩,⟨⟨Z826,(R Z4787 u8 8),Z826,Z826⟩,⟨Z1543,Z5789,Z1543,Z1543⟩,⟨Z2675,Z6981,Z2675,Z2675⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z918,(R Z4814 u8 8),Z918,Z918⟩,⟨(R u91 Z1580 91),(R Z5998 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7030,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3854,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1038,Z5076,Z1038,Z1038⟩,⟨Z1854,Z6338,Z1854,Z1854⟩,⟨(R u57 Z2929 57),(R (R Z7475 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4252,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5342 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2287 37),(R Z6613 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3137 121),(R (R Z7718 u46 46) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4644,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u21 Z1449 21),(R Z5544 u36 36),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u34 Z2558 34),(R Z6859 u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3294⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3620,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z935,(R Z4852 u8 8),Z935,Z935⟩,⟨Z1622,(R Z6070 u104 104),Z1622,Z1622⟩,⟨(R Z2800 u120 120),Z7349,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3883,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨Z1139,(R Z5099 u22 22),Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z6386,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),Z7507,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4344 u22 22),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1352 74),(R Z5379 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2395,(R (R Z6661 u46 46) u110 110),Z2395,Z2395⟩,⟨Z3188,(R (R Z7784 u46 46) u110 110),Z3188,Z3188⟩⟩,⟨⟨Z787,(R (R Z4736 u8 8) u22 22),Z787,Z787⟩,⟨Z1501,Z5635,Z1501,Z1501⟩,⟨Z2594,Z6920,Z2594,Z2594⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R Z4886 u8 8),Z990,Z990⟩,⟨Z1645,Z6258,Z1645,Z1645⟩,⟨(R (R Z2856 u103 103) u120 120),Z7392,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4024 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1181,Z5137,Z1181,Z1181⟩,⟨(R u121 Z2106 121),Z6484,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2977 121),(R (R Z7552 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4468,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1384 91),(R (R Z5433 u22 22) u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2432 u103 103),Z6710,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3234,(R Z7808 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z813,(R Z4763 u8 8),Z813,Z813⟩,⟨Z1529,Z5737,Z1529,Z1529⟩,⟨Z2646,Z6955,Z2646,Z2646⟩,Z3446⟩⟩,⟨⟨⟨Z181,Z3780,Z181,Z181⟩,⟨Z1019,(R Z5014 u36 36),Z1019,Z1019⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6293,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2873 56),Z7430,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u74 Z504 74),Z4112,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1232,Z5180,Z1232,Z1232⟩,⟨(R Z2221 u108 108),(R Z6570 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3089,(R (R (R Z7661 u46 46) u104 104) u110 110),Z3089,Z3089⟩⟩,⟨⟨(R u74 Z709 74),(R Z4556 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1401 27),(R (R Z5468 u22 22) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z6794,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,⟨Z3265,(R (R Z7839 u46 46) u110 110),Z3265,Z3265⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4794 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1547,Z5850,Z1547,Z1547⟩,⟨Z2682,(R Z7001 u104 104),Z2682,Z2682⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,(R (R Z4828 u8 8) u36 36),Z923,Z923⟩,⟨(R u91 Z1590 91),Z6016,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2734 101),Z7034,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5082,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6344,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),Z7479,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z560,(R Z4276 u36 36),Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5352,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2296 37),(R Z6618 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3144 121),(R (R Z7722 u46 46) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z763,Z4672,Z763,Z763⟩,⟨(R u21 Z1467 21),Z5584,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2568,(R (R Z6869 u46 46) u110 110),Z2568,Z2568⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),(R (R Z4859 u8 8) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1629,(R (R Z6079 u46 46) u110 110),Z1629,Z1629⟩,⟨Z2804,Z7367,Z2804,Z2804⟩⟩,⟨⟨(R u71 Z381 71),(R Z3976 u8 8),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R Z1143 u85 85),Z5115,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1959 37),Z6396,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2949 57),(R Z7531 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,Z4372,Z621,Z621⟩,⟨(R u27 Z1363 27),Z5387,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2404,(R (R Z6665 u46 46) u110 110),Z2404,Z2404⟩,⟨Z3199,Z7788,Z3199,Z3199⟩⟩,⟨⟨(R Z799 u8 8),(R Z4751 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1507,(R Z5665 u36 36),Z1507,Z1507⟩,⟨Z2621,Z6931,Z2621,Z2621⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,(R Z4891 u8 8),Z1001,Z1001⟩,⟨Z1649,(R (R Z6269 u46 46) u110 110),Z1649,Z1649⟩,⟨(R u56 Z2861 56),Z7399,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4044 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u71 Z1193 71),Z5146,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6492,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2981 121),(R (R Z7556 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z673,Z4496,Z673,Z673⟩,⟨(R u91 Z1389 91),(R (R Z5444 u22 22) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2440 44),(R (R Z6725 u46 46) u110 110),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3245,(R Z7812 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z817,(R Z4768 u8 8),Z817,Z817⟩,⟨Z1535,(R Z5754 u36 36),Z1535,Z1535⟩,⟨Z2651,Z6971,Z2651,Z2651⟩,Z3460⟩⟩,⟨⟨⟨Z185,Z3789,Z185,Z185⟩,⟨Z1026,Z5026,Z1026,Z1026⟩,⟨Z1765,Z6305,Z1765,Z1765⟩,⟨(R u56 Z2877 56),(R (R Z7438 u46 46) u110 110),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u74 Z509 74),Z4136,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1239,Z5191,Z1239,Z1239⟩,⟨(R u44 Z2227 44),Z6586,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3099 u108 108),(R (R Z7674 u46 46) u110 110),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z724,(R Z4572 u36 36),Z724,Z724⟩,⟨(R u91 Z1421 91),(R Z5489 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),Z6802,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3272 56),Z7844,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4800 u8 8) u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1551,(R Z5922 u104 104),Z1551,Z1551⟩,⟨Z2689,(R (R (R Z7010 u46 46) u104 104) u110 110),Z2689,Z2689⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R (R Z4839 u8 8) u36 36),Z927,Z927⟩,⟨(R u91 Z1597 91),Z6028,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2754 56),Z7303,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5089 u22 22),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z6366,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2937 121),Z7484,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z582,Z4304,Z582,Z582⟩,⟨(R Z1330 u10 10),Z5360,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2320 101),(R Z6625 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R (R (R Z7770 u46 46) u104 104) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u71 Z770 71),Z4692,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1483,Z5595,Z1483,Z1483⟩,⟨Z2580,(R (R Z6873 u46 46) u110 110),Z2580,Z2580⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R u91 Z971 91),(R (R Z4865 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,Z6088,Z1634,Z1634⟩,⟨(R u56 Z2811 56),(R Z7375 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u71 Z387 71),(R (R Z3992 u8 8) u22 22),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1147,Z5125,Z1147,Z1147⟩,⟨(R u37 Z1970 37),(R Z6462 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2953 57),Z7537,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4416,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1371 27),Z5403,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2414,(R (R Z6670 u46 46) u110 110),Z2414,Z2414⟩,⟨(R Z3207 u110 110),Z7794,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z804,(R Z4755 u8 8),Z804,Z804⟩,⟨Z1516,Z5677,Z1516,Z1516⟩,⟨Z2630,Z6941,Z2630,Z2630⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3729,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1006,Z4910,Z1006,Z1006⟩,⟨Z1653,Z6276,Z1653,Z1653⟩,⟨(R u56 Z2865 56),Z7407,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z492 74),Z4072,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1206,(R Z5155 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2175 44),(R (R Z6512 u46 46) u110 110),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7562,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4520,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u91 Z1393 91),(R Z5457 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2444,Z6730,Z2444,Z2444⟩,⟨Z3252,(R Z7816 u104 104),Z3252,Z3252⟩⟩,⟨⟨Z821,(R Z4777 u8 8),Z821,Z821⟩,⟨Z1539,(R Z5772 u36 36),Z1539,Z1539⟩,⟨(R u56 Z2658 56),Z6977,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3471⟩⟩,⟨⟨⟨Z189,Z3826,Z189,Z189⟩,⟨Z1030,Z5040,Z1030,Z1030⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6320 u104 104),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u56 Z2881 56),Z7457,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4160,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1249 u120 120),Z5228,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2235 44),Z6595,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3103 u108 108),Z7678,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z745 u7 7),Z4592,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u91 Z1425 91),(R Z5507 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2532 121),(R (R Z6823 u46 46) u110 110),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3277,Z7851,Z3277,Z3277⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4804 u8 8) u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u27 Z1559 27),Z5950,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2696 u120 120),(R Z7015 u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35125 ok35125)
