import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 999920069864292400) (lf 57349)) (node (lf 1342104577880981538) (lf 1144050657881211000) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8120967193) (lf 8486313014205142695976) (lf 8120967193) (lf 8120967193)) (node (lf 1728691) (lf 135802839941188) (lf 1728691) (lf 1728691))) (node (node (lf 88520417976457) (lf 1116999920173121560) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825639465) (lf 1116998270368809024) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 9371954890327439704108) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 130851279847436) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18143888236557) (lf 878307491996762156) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325151) (lf 9150422813661565763608) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 131954818678848) (lf 61029942616135) (lf 61029942616135)) (node (lf 9482770506747171700960) (lf 130852219371546) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 106113677893785) (lf 1144019867797536832) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794187) (lf 1080966175619760156) (lf 1794187) (lf 1794187)) (node (lf 1639378441399468076) (lf 1112473779482869768) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3195205) (lf 8781370839695903424538) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 92368641548328) (lf 8560280149878373056580) (lf 1335443)) (node (lf 15839109260) (lf 1026906486611935260) (lf 15839109260) (lf 15839109260)) (node (lf 14967070931) (lf 8265105207707556298792) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 140749501890640) (lf 16712114357) (lf 16712114357))) (node (node (lf 14295474329) (lf 1008913529384468508) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 1008923973939626070) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 1080969475362652206) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634616894) (lf 8117288045344570212364) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805813389) (lf 878307492130979886) (lf 10805813389) (lf 10805813389)) (node (lf 140750441873568) (lf 9298185917435860516888) (lf 140750441873568) (lf 140750441873568)) (node (lf 132506789404901) (lf 9298276011418640646208) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244301) (lf 14898937904) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 1008922877850550356) (lf 319523) (lf 319523)) (node (lf 7449862223) (lf 1144024266984898588) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368015970476) (lf 1112518859728715788) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178833) (lf 1153006175592693786) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188963496369373188) (lf 117657408987222) (lf 1062970465587003462) (lf 1188963496369373188)) (node (lf 1369121227842879528) (lf 109962438246440) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12839492374438441811996) (lf 7084360466799689891884) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2039929) (lf 127552476479496) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1008893187278503966) (lf 14429642899) (lf 14429642899)) (node (lf 8389091357) (lf 5829873772398985314328) (lf 8389091357) (lf 8389091357)) (node (lf 123709958095008) (lf 1080969475765305396) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023841401) (lf 8707745985290935238668) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606218076311) (lf 131954483036212) (lf 122606218076311) (lf 122606218076311)) (node (lf 1026937276696404162) (lf 1080956280014962716) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136905372803273) (lf 136355549610104) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408169) (lf 15570108486) (lf 3408169) (lf 3408169))) (node (node (lf 125356406538402) (lf 1026943873429831776) (lf 125356406538402) (lf 125356406538402)) (node (lf 8043744303020015894674) (lf 1080989265364287516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452495) (lf 974928) (lf 140203773452495) (lf 140203773452495)) (node (lf 3318163) (lf 8560172043696106668064) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294115631238) (lf 702645114081869848) (lf 1153043558988234832) (lf 900812294115631238)) (node (lf 1515699) (lf 837768496401563700) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 1035937877001551916) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 1071931485487415304) (lf 17114833147) (lf 17114833147))) (node (node (lf 101715631349897) (lf 954870334661230632) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362592315) (lf 7822194189957278826520) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418583777348) (lf 1117002671233892410) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 141304358969585) (lf 9445723834631716569100) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10625612834976808796184) (lf 1144021520219095098) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 745539) (lf 1080959578549895196) (lf 745539) (lf 745539)) (node (lf 876643) (lf 1080990369439334496) (lf 876643) (lf 876643)) (node (lf 3473717) (lf 129757271130206) (lf 3473717) (lf 3473717))) (node (node (lf 26940786663433) (lf 1135032459752079460) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151175) (lf 6862999530218191224862) (lf 5839151175) (lf 5839151175)) (node (lf 140753663525096) (lf 98416625844250) (lf 140753663525096) (lf 140753663525096)) (node (lf 3342701) (lf 990899676335603760) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 286727) (lf 3383707) (lf 1071978764487606320) (lf 286727)) (node (lf 1417261) (lf 109961364504600) (lf 1417261) (lf 1417261)) (node (lf 6376104027) (lf 9150422822457658785832) (lf 6376104027) (lf 6376104027)) (node (lf 8121131109) (lf 990899678147739716) (lf 8121131109) (lf 8121131109))) (node (node (lf 10738606216) (lf 878294296783290396) (lf 10738606216) (lf 10738606216)) (node (lf 8120705081) (lf 117661167124566) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 1135039059036438572) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224653533) (lf 7231817308207136849932) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237069837) (lf 963877534184423468) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362477601) (lf 1008916277895102488) (lf 4362477601) (lf 4362477601)) (node (lf 1108016365787996386) (lf 1080981571198697536) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 9482770504547611443392) (lf 10737991712) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 123708011454621) (lf 123158725681248) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906480325) (lf 7896071240443822080028) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823949) (lf 135798813409288) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342661) (lf 990876586591256602) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 95667176431662) (lf 8781650085962545086532) (lf 872488965)) (node (lf 7449485359) (lf 1144000076923781148) (lf 7449485359) (lf 7449485359)) (node (lf 16846119067) (lf 9150593959243499175976) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 630578719320277000) (lf 16443547861) (lf 16443547861))) (node (node (lf 116558702772370) (lf 131954482839580) (lf 116558702772370) (lf 116558702772370)) (node (lf 137451705688242) (lf 131956428898400) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510321697) (lf 1144024268192858158) (lf 6510321697) (lf 6510321697)) (node (lf 141304358887647) (lf 9445453618654073847820) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990879889489084556) (lf 1026916381881040942) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 8264852999531353325596) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1008923977697722454) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162395) (lf 17180917808) (lf 3162395) (lf 3162395))) (node (node (lf 11611218083) (lf 131955624009812) (lf 11611218083) (lf 11611218083)) (node (lf 184724396580942) (lf 8265105201110486532124) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324327) (lf 12013797408) (lf 69826438324327) (lf 69826438324327)) (node (lf 3293521) (lf 1071941381092147226) (lf 3293521) (lf 3293521)))) (node (node (node (lf 84122371432583) (lf 125353990381668) (lf 1062971565098647622) (lf 84122371432583)) (node (lf 483379) (lf 837764098355052588) (lf 483379) (lf 483379)) (node (lf 139103322218709) (lf 7084387488397454164012) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 7231817306008113594376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7895918115861830975622) (lf 1116979578335592478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362444829) (lf 8264843990133075312664) (lf 4362444829) (lf 4362444829)) (node (lf 6913040483) (lf 1080981570393391156) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 999876089399001100) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 999903581619609754) (lf 864793392365174842) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12027736546106338197510) (lf 7084324429206577840156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063176) (lf 1144052857240010876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162411) (lf 14764703824) (lf 3162411) (lf 3162411))) (node (node (lf 6912548903) (lf 131956429316192) (lf 6912548903) (lf 6912548903)) (node (lf 6241820741) (lf 1080990364875931676) (lf 6241820741) (lf 6241820741)) (node (lf 8855513644349823500462) (lf 14764925020) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457381) (lf 1153009474127577120) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1269899) (lf 878297595049787416) (lf 8560289170271767347292) (lf 1269899)) (node (lf 2023609) (lf 131953476108340) (lf 2023609) (lf 2023609)) (node (lf 69825364418591) (lf 1144024268058640428) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 8191345235418162102280) (lf 17114816747) (lf 17114816747))) (node (node (lf 50031738724379) (lf 1026927928699289640) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 9297933715856727310360) (lf 4228243487) (lf 4228243487)) (node (lf 15369789637) (lf 8486511182484352008250) (lf 15369789637) (lf 15369789637)) (node (lf 141304358904001) (lf 9445777877827245113356) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10625756967207516225560) (lf 963877535526600768) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1695949) (lf 7084360458003596869660) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 9298276029010826690656) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 130857453863016) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999369) (lf 1117019164512288870) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553951382) (lf 8264979101420431556638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 1112510064575086618) (lf 2023669) (lf 2023669)) (node (lf 3309935) (lf 1071964470836232240) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 3277185) (lf 1044942872669372484) (lf 548899)) (node (lf 368653) (lf 756690508969213980) (lf 368653) (lf 368653)) (node (lf 8255168603) (lf 9371810772940340330536) (lf 8255168603) (lf 8255168603)) (node (lf 8389566549) (lf 1071964475467087940) (lf 8389566549) (lf 8389566549))) (node (node (lf 1728659) (lf 878304192388087836) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 16107765904) (lf 12416622745) (lf 12416622745)) (node (lf 6510338141) (lf 9372080991117006307372) (lf 6510338141) (lf 6510338141)) (node (lf 1153060609606975708) (lf 8191048000041778364428) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6241394717) (lf 1035935128222482476) (lf 6241394717) (lf 6241394717)) (node (lf 96718788228421268019740704) (lf 8265096191712208519192) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108016365720846502) (lf 1080987068756918336) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 127554087092256) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454609) (lf 16107765899) (lf 123708011454609) (lf 123708011454609)) (node (lf 15906480269) (lf 9298023790048298139676) (lf 15906480269) (lf 15906480269)) (node (lf 132507057627309) (lf 9395658764) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260743) (lf 882790194729222170) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543577607) (lf 102264246198330) (lf 9445804930211334963268) (lf 1543577607)) (node (lf 130854635823270) (lf 954849992085504030) (lf 130854635823270) (lf 130854635823270)) (node (lf 68725987057749) (lf 1080990365681238056) (lf 68725987057749) (lf 68725987057749)) (node (lf 991351) (lf 84671522357256) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 1237015) (lf 1237015)) (node (lf 4362559533) (lf 131956697333860) (lf 4362559533) (lf 4362559533)) (node (lf 8657838161) (lf 1144046258425413678) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824383) (lf 990868890009862156) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52228882915351) (lf 1135014320159031342) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459221260487139394) (lf 9371657643955939688476) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835915945) (lf 1117015866312949856) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326235) (lf 122058944790596) (lf 3326235) (lf 3326235))) (node (node (lf 15369347235) (lf 1008923977362178134) (lf 15369347235) (lf 15369347235)) (node (lf 22549364817) (lf 9371909845535072895004) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538181550126) (lf 974896) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3195229) (lf 9445723842328297963546) (lf 3195229) (lf 3195229)))) (node (node (node (lf 110511187370119) (lf 16107307147) (lf 1153051255569743942) (lf 110511187370119)) (node (lf 1466531) (lf 1008900884195442732) (lf 1466531) (lf 1466531)) (node (lf 139103053717661) (lf 8265006130714777223212) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 882780298453483528) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825475609) (lf 774711504212951080) (lf 3825475609) (lf 3825475609)) (node (lf 8389042221) (lf 9150287705672744402968) (lf 8389042221) (lf 8389042221)) (node (lf 8634112179769926238370) (lf 1117024661063794740) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889394241) (lf 1152998479011299340) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 35736342749213) (lf 1026922978950807610) (lf 35736342749213) (lf 35736342749213)) (node (lf 13490487432) (lf 8412490002516081475612) (lf 13490487432) (lf 13490487432)) (node (lf 9150666052578913616040) (lf 9150593983432754987092) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326251) (lf 15972810832) (lf 3326251) (lf 3326251))) (node (node (lf 11342766215) (lf 1135030264486920288) (lf 11342766215) (lf 11342766215)) (node (lf 14832804051) (lf 1135039057962696732) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107241) (lf 15838576691) (lf 132507192107241) (lf 132507192107241)) (node (lf 3457383) (lf 8191345248612301635616) (lf 3457383) (lf 3457383)))) (node (node (node (lf 147337511141389) (lf 954870333587488792) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564839) (lf 954865385248292922) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 1080981569856520236) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 9395634188) (lf 16846119099) (lf 16846119099))) (node (node (lf 10404369013426501156891) (lf 1135014319756378152) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953575599) (lf 8264952076524132401176) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 9150620990736868098106) (lf 16443580645) (lf 16443580645)) (node (lf 141304224751809) (lf 10335158298) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 123705863954589) (lf 1026927930309902400) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679499) (lf 8486313007608072929308) (lf 1679499) (lf 1679499)) (node (lf 68726792478821) (lf 1117024664285020260) (lf 68726792478821) (lf 68726792478821)) (node (lf 3195197) (lf 140753461313646) (lf 3195197) (lf 3195197))) (node (node (lf 10920940896786848227336) (lf 136355549569144) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 8120885333) (lf 8265105202209998159902) (lf 8120885333) (lf 8120885333)) (node (lf 2007219) (lf 107764152565808) (lf 2007219) (lf 2007219)) (node (lf 3473779) (lf 127550328717360) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1597575) (lf 85771571781660) (lf 990899676335702084) (lf 1597575)) (node (lf 7315267629) (lf 864776900026302492) (lf 7315267629) (lf 7315267629)) (node (lf 14967087323) (lf 1117002670025932840) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 135804450734150) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147957907) (lf 954848892238331932) (lf 12147957907) (lf 12147957907)) (node (lf 16711688377) (lf 1008922874427998292) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 8264979110216524578862) (lf 6510338129) (lf 6510338129)) (node (lf 2089087) (lf 9445426597056309575692) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682651) (lf 1135014320024813612) (lf 121506840682651) (lf 121506840682651)) (node (lf 140750441922744) (lf 9150548914451132366872) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500754985) (lf 1080989267780206656) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227913) (lf 13153894448) (lf 3227913) (lf 3227913))) (node (node (lf 8265006124671624773776) (lf 138551888011388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6376005711) (lf 1035937875927810076) (lf 6376005711) (lf 6376005711)) (node (lf 139104127393965) (lf 135799081664524) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244363) (lf 8781532969282489057306) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 13422952587) (lf 130849266335814) (lf 10134560903)) (node (lf 26941189365801) (lf 1144001176435408926) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441861204) (lf 9372080988917983051816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2040055) (lf 9127378952) (lf 2040055) (lf 2040055))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 3959857181) (lf 139654084034686) (lf 3959857181) (lf 3959857181)) (node (lf 123710025212065) (lf 1080966177230372916) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099733975230) (lf 882782498147827724) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014166282395) (lf 109964250480692) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907840344261) (lf 900812294920142876) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 131956697792612) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211553) (lf 140750642741316) (lf 3211553) (lf 3211553))) (node (node (lf 15369412777) (lf 1117010368419266646) (lf 15369412777) (lf 15369412777)) (node (lf 14430150867) (lf 9150593952646429409308) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 1466438) (lf 132507192058031) (lf 132507192058031)) (node (lf 3162463) (lf 999887084515098656) (lf 3162463) (lf 3162463)))) (node (node (node (lf 110512261177481) (lf 138548129915004) (lf 1071977664975962192) (lf 110512261177481)) (node (lf 1515701) (lf 1144008873016803372) (lf 1515701) (lf 1515701)) (node (lf 9298167940976811278492) (lf 9298023798844391161900) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 74772159971336) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520954929289) (lf 878304193193394216) (lf 88520954929289) (lf 88520954929289)) (node (lf 11658900736126495391788) (lf 6641584554839210524696) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 64328745918533) (lf 1080969476167958586) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304359002361) (lf 1071933684510752780) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 53330676293663) (lf 131954483085370) (lf 53330676293663) (lf 53330676293663)) (node (lf 127556839309448) (lf 6862972507520915324956) (lf 127556839309448) (lf 127556839309448)) (node (lf 893035) (lf 9150593984532266614870) (lf 893035) (lf 893035)) (node (lf 3309873) (lf 129757136912476) (lf 3309873) (lf 3309873))) (node (node (lf 15503581351) (lf 131956697292900) (lf 15503581351) (lf 15503581351)) (node (lf 16443482325) (lf 9372080982320913285148) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011731837160) (lf 15973376110) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3195245) (lf 9445732852826087604256) (lf 3195245) (lf 3195245)))) (node (node (node (lf 774704907479523466) (lf 1026904287253135384) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 2023591) (lf 1135009370343440442) (lf 2023591) (lf 2023591)) (node (lf 123710025097375) (lf 8486511174787770613804) (lf 123710025097375) (lf 123710025097375)) (node (lf 8658067565) (lf 120955675049996) (lf 8658067565) (lf 8658067565))) (node (node (lf 8043618172539944263818) (lf 878300894926897196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 7896044216647034552344) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 963880284305670208) (lf 15906676933) (lf 15906676933)) (node (lf 141303956250849) (lf 120956614574106) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 106113677910161) (lf 1116998270033264704) (lf 106113677910161) (lf 106113677910161)) (node (lf 1695883) (lf 900822190524940316) (lf 1695883) (lf 1695883)) (node (lf 1639378441399517284) (lf 1144052859924365436) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440961) (lf 8117288053041151606810) (lf 3440961) (lf 3440961))) (node (node (lf 15637881001) (lf 139654084452478) (lf 15637881001) (lf 15637881001)) (node (lf 8120885273) (lf 8264916056523206393896) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 16576544816) (lf 2056403) (lf 2056403)) (node (lf 3424633) (lf 122052099571760) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1071977664975962160) (lf 155653)) (node (lf 1342130966160048162) (lf 1144052853146370172) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1549304248956272724) (lf 1080962877890134056) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9224480056518695862450) (lf 107764152664132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87970662154376) (lf 1135014318682636312) (lf 87970662154376) (lf 87970662154376)) (node (lf 3825639449) (lf 1135012668878323776) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 8486529189186280128556) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768221) (lf 140746884644876) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 2214830107) (lf 109962706640940) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 9297996766251510611992) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 1117002671636545600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770506747171700928) (lf 140747824168986) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 123705863938201) (lf 1144021520621748288) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925259) (lf 9150422815860589019164) (lf 1925259) (lf 1925259)) (node (lf 130307900350637) (lf 98415417884680) (lf 130307900350637) (lf 130307900350637)) (node (lf 3227973) (lf 882790193923751962) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 107213659177000) (lf 8707854102468317904964) (lf 1597587)) (node (lf 1433647) (lf 131951865495580) (lf 1433647) (lf 1433647)) (node (lf 16846151899) (lf 9150548923247225389096) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 1112511168515915868) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295670937) (lf 1026906486276390940) (lf 14295670937) (lf 14295670937)) (node (lf 483355) (lf 131955757809750) (lf 483355) (lf 483355)) (node (lf 70925010329633) (lf 1008916279371497518) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457101795695841518534718) (lf 8191075021639542636556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14832378013) (lf 109964250431534) (lf 14832378013) (lf 14832378013)) (node (lf 1597507) (lf 1117024659184746520) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 9372062987713613070400) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260685) (lf 15570108464) (lf 3260685) (lf 3260685))) (node (node (lf 811043) (lf 1026937272601968724) (lf 811043) (lf 811043)) (node (lf 16040845519) (lf 8412670146501176623132) (lf 16040845519) (lf 16040845519)) (node (lf 9298226494919463764140) (lf 1071955127001006092) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211601) (lf 990876586591518746) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188972292462395396) (lf 117660831580246) (lf 1071977664975962182) (lf 1188972292462395396)) (node (lf 1369129474381430828) (lf 131952670801960) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709890978005) (lf 900818893063749676) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034805) (lf 129751499767816) (lf 8658034805) (lf 8658034805))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 4362510381) (lf 6198808653873847435288) (lf 4362510381) (lf 4362510381)) (node (lf 1153045214564941984) (lf 9298023803242437673012) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841377) (lf 9445615748240659480588) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122608365592731) (lf 1116999922052169780) (lf 122608365592731) (lf 122608365592731)) (node (lf 1026937276964839618) (lf 9150341751067296202780) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136905372803241) (lf 138554572865660) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424553) (lf 15838576710) (lf 3424553) (lf 3424553))) (node (node (lf 125356406571170) (lf 1035951072684589152) (lf 125356406571170) (lf 125356406571170)) (node (lf 1744981) (lf 9150611967044938924060) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 2023504) (lf 140203773452463) (lf 140203773452463)) (node (lf 3514795) (lf 9445615759235775758368) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502150) (lf 878287699444989976) (lf 1153049056546455632) (lf 900812294652502150)) (node (lf 1564857) (lf 864790094165835828) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 131954818514988) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 1152996279988043784) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302635278472) (lf 963877533915988008) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523358271) (lf 8264916047727113371672) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 1135017069743407162) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358969569) (lf 8560289126291302236172) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10625756950164884652056) (lf 109964048818240) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 876611) (lf 9150368772665060474908) (lf 876611) (lf 876611)) (node (lf 1007723) (lf 1117024664016584800) (lf 1007723) (lf 1007723)) (node (lf 3522869) (lf 130856782774366) (lf 3522869) (lf 3522869))) (node (node (lf 57727649128487) (lf 1135032463510175844) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376054855) (lf 8264952079822667284510) (lf 6376054855) (lf 6376054855)) (node (lf 958563) (lf 135800021188634) (lf 958563) (lf 958563)) (node (lf 3211631) (lf 999906875724562480) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 107757508804676) (lf 548871)) (node (lf 401453) (lf 1008889889079164952) (lf 401453) (lf 401453)) (node (lf 8255152219) (lf 8265006128515753967656) (lf 8255152219) (lf 8255152219)) (node (lf 8121131093) (lf 1112511166905303108) (lf 8121131093) (lf 8121131093))) (node (node (lf 87970662154376) (lf 774704907143184412) (lf 87970662154376) (lf 87970662154376)) (node (lf 8120639529) (lf 123158725263456) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 1144046258291195948) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527069) (lf 693631313126834188) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6241361947) (lf 1008913530458210348) (lf 6241361947) (lf 6241361947)) (node (lf 8657575985) (lf 1117002668952191000) (lf 8657575985) (lf 8657575985)) (node (lf 9076870068535266394278) (lf 9150548936441364922432) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482761497348356702400) (lf 10738073632) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 106113677861009) (lf 125357748478052) (lf 106113677861009) (lf 106113677861009)) (node (lf 13758931085) (lf 8265006121918684200988) (lf 13758931085) (lf 13758931085)) (node (lf 132507057823917) (lf 98415418146824) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162439) (lf 999883785980215322) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 107214061830190) (lf 8707908145663846449220) (lf 4630585349)) (node (lf 61026184060967) (lf 774706006990356510) (lf 61026184060967) (lf 61026184060967)) (node (lf 9224371956933029675162) (lf 9298167911833444024360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 630578719991365640) (lf 16443547829) (lf 16443547829))) (node (node (lf 116560313385106) (lf 1116978478823964700) (lf 116560313385106) (lf 116560313385106)) (node (lf 1126004372998078618) (lf 1117015862554853472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313297) (lf 8486511175887282241582) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887615) (lf 882782497342357516) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 1035935128356700206) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 8412426952121298173980) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 131955758268502) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195163) (lf 13153910852) (lf 3195163) (lf 3195163))) (node (node (lf 12148088995) (lf 1117009268907638868) (lf 12148088995) (lf 12148088995)) (node (lf 22549241934) (lf 8412679153700431380508) (lf 22549241934) (lf 22549241934)) (node (lf 69826438291503) (lf 16577200160) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342673) (lf 1153006175592775706) (lf 3342673) (lf 3342673)))) (node (node (node (lf 92918464454791) (lf 125357412974692) (lf 1071978764487606342) (lf 92918464454791)) (node (lf 417827) (lf 864785696119324716) (lf 417827) (lf 417827)) (node (lf 123709890928797) (lf 900822191598682156) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 693629114103578632) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 1116999920575774750) (lf 1253401) (lf 1253401)) (node (lf 8389140525) (lf 8412417942723020161048) (lf 8389140525) (lf 8389140525)) (node (lf 7181475939) (lf 1080987067951611956) (lf 7181475939) (lf 7181475939)) (node (lf 70927023611969) (lf 1044912086343794700) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581619609750) (lf 878307492936286266) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12027736550504384708614) (lf 900814493943431196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063144) (lf 8265105231896812109908) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195179) (lf 14898937936) (lf 3195179) (lf 3195179))) (node (node (lf 6912598055) (lf 1117015862219309152) (lf 6912598055) (lf 6912598055)) (node (lf 7852499029) (lf 9150620974244193681436) (lf 7852499029) (lf 7852499029)) (node (lf 9372026984762365821102) (lf 16577691740) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3539301) (lf 990879885126402080) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155085) (lf 878304192119652376) (lf 9445732885811436437596) (lf 1155085)) (node (lf 1564851) (lf 1135006071808557108) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 1080980470344876076) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816731) (lf 8707854069482969071624) (lf 17114816731) (lf 17114816731))) (node (node (lf 50031738740763) (lf 1035935127954047016) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 6862972505321892069400) (lf 8523341871) (lf 8523341871)) (node (lf 134706081112293) (lf 1080987068354265146) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358772929) (lf 9445795892225754628108) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10625756967207516209176) (lf 1008911878976176192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1679555) (lf 900818891990007836) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 9372063005305799114848) (lf 16040943843) (lf 16040943843)) (node (lf 3473719) (lf 140753058660456) (lf 3473719) (lf 3473719))) (node (node (lf 10920940896786848227366) (lf 1135033563021803622) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 135254360342678) (lf 8412553054010376405022) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056437) (lf 1112511164086730778) (lf 2056437) (lf 2056437)) (node (lf 3482023) (lf 5369282608) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3309953) (lf 1062957271447289924) (lf 1138823)) (node (lf 892973) (lf 774704907478728732) (lf 892973) (lf 892973)) (node (lf 6376087579) (lf 1026930677478359080) (lf 6376087579) (lf 6376087579)) (node (lf 8389566517) (lf 1112519962998456388) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 878307490923020316) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 136352864796792) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 900818893197967406) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153060609606910172) (lf 8559982881516640485388) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6241361933) (lf 131954482970668) (lf 6241361933) (lf 6241361933)) (node (lf 141300197744801) (lf 9150539907251877609496) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 9150593972437638709312) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 129753110380576) (lf 3383707) (lf 3383707))) (node (node (lf 7084274890716363292816) (lf 16107765955) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1062970472097415308) (lf 9371810766343270563868) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590605) (lf 12013633548) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293511) (lf 8117450182627737239578) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 107214867136570) (lf 120952453726278) (lf 2617319431)) (node (lf 15973343398) (lf 963857191340261406) (lf 15973343398) (lf 15973343398)) (node (lf 53332555767837) (lf 9150620980841263448104) (lf 53332555767837) (lf 53332555767837)) (node (lf 1040503) (lf 87970057289736) (lf 1040503) (lf 1040503))) (node (node (lf 2080579607) (lf 1144000076588236828) (lf 2080579607) (lf 2080579607)) (node (lf 4362559517) (lf 131956831551590) (lf 4362559517) (lf 4362559517)) (node (lf 6510223393) (lf 7084387492795500675124) (lf 6510223393) (lf 6510223393)) (node (lf 140203773386943) (lf 999876089398820876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86441664369572614550798358) (lf 1144021519413788718) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463387459588) (lf 6641584557038233780252) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608430249) (lf 1135030264822464608) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440927) (lf 127556503011396) (lf 3440927) (lf 3440927))) (node (node (lf 15369412771) (lf 1026938372113596502) (lf 15369412771) (lf 15369412771)) (node (lf 5839167571) (lf 8412724189696705167388) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 2023472) (lf 140203907735787) (lf 140203907735787)) (node (lf 3277149) (lf 9445777885523826507802) (lf 3277149) (lf 3277149)))) (node (node (node (lf 110512261111943) (lf 16107724944) (lf 999920069864292432) (lf 110512261111943)) (node (lf 1466515) (lf 131952939237420) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811344076) (lf 8486367059599694495788) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1121531563521933496) (lf 8117450172732132589576) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410057) (lf 878296496611885096) (lf 3825410057) (lf 3825410057)) (node (lf 8389042205) (lf 6641539518842936737816) (lf 8389042205) (lf 8389042205)) (node (lf 1876069) (lf 1135039059573309492) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 990868890010124300) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 53328528793629) (lf 1026927929907249210) (lf 53328528793629) (lf 53328528793629)) (node (lf 127556839309448) (lf 1080958479038251036) (lf 127556839309448) (lf 127556839309448)) (node (lf 1925227) (lf 1117024663211278420) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 17180917840) (lf 3440943) (lf 3440943))) (node (node (lf 15503532199) (lf 1144037459983581280) (lf 15503532199) (lf 15503532199)) (node (lf 14295916741) (lf 1144046257217454108) (lf 14295916741) (lf 14295916741)) (node (lf 141303419363565) (lf 15839158380) (lf 141303419363565) (lf 141303419363565)) (node (lf 3539303) (lf 8560280130087163756576) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1206988891270258692) (lf 963877532842246168) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564823) (lf 1008908580776837178) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 9150548925446248644652) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 107761535320076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404369013426366930962) (lf 1144021519011135528) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575583) (lf 8412526029114077249560) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1117024661466447930) (lf 15638241477) (lf 15638241477)) (node (lf 141304224686305) (lf 107762474844186) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88521357598865) (lf 1035935129564659776) (lf 88521357598865) (lf 88521357598865)) (node (lf 1695939) (lf 9150395794262824747036) (lf 1695939) (lf 1695939)) (node (lf 59930565189677) (lf 1117024664419237990) (lf 59930565189677) (lf 59930565189677)) (node (lf 3277117) (lf 720660605996105754) (lf 3277117) (lf 3277117))) (node (node (lf 11342766217) (lf 138554572365948) (lf 11342766217) (lf 11342766217)) (node (lf 5839167513) (lf 8486511167091189219358) (lf 5839167513) (lf 5839167513)) (node (lf 2056439) (lf 135802839924784) (lf 2056439) (lf 2056439)) (node (lf 3252619) (lf 129749620408368) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 107212853870620) (lf 1044942872669454404) (lf 1204363)) (node (lf 59926672416781) (lf 109961632940060) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832853203) (lf 7896161319033439420456) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 135804584968262) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147990675) (lf 954870333855924252) (lf 12147990675) (lf 12147990675)) (node (lf 12416524441) (lf 131955623592020) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 9150422825756193669166) (lf 8657838175) (lf 8657838175)) (node (lf 70927023824991) (lf 720652909414711308) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 10537361549) (lf 1144021519279570988) (lf 10537361549) (lf 10537361549)) (node (lf 1153027620231119008) (lf 1080987066072563736) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500738601) (lf 1117024661869101120) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 573488) (lf 3326217) (lf 3326217))) (node (node (lf 8265006124671624741008) (lf 138551888470140) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449747535) (lf 131954818383900) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167116) (lf 135799081844748) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260747) (lf 9445615755937240875034) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 13423370384) (lf 140746078945350) (lf 11208302727)) (node (lf 35737416622125) (lf 810740301567524904) (lf 35737416622125) (lf 35737416622125)) (node (lf 12839366271999406669852) (lf 8264925065921484406828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089207) (lf 9127460872) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 109964250300446) (lf 10268893319) (lf 10268893319)) (node (lf 8389091381) (lf 1135043455203901560) (lf 8389091381) (lf 8389091381)) (node (lf 141302345490593) (lf 9150422829054728552500) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881518900173848766) (lf 8117450174931155845132) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606352326811) (lf 1008913530995081268) (lf 122606352326811) (lf 122606352326811)) (node (lf 125908377215173) (lf 8264898035527627112476) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 1117018065336205412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277089) (lf 655430) (lf 3277089) (lf 3277089))) (node (node (lf 15369412781) (lf 1135024766928781398) (lf 15369412781) (lf 15369412781)) (node (lf 14698586323) (lf 9298167905236374257692) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 2023494) (lf 140203907735759) (lf 140203907735759)) (node (lf 3211615) (lf 882793492593016864) (lf 3211615) (lf 3211615)))) (node (node (node (lf 110512261243017) (lf 138551552508028) (lf 1153042459476590672) (lf 110512261243017)) (node (lf 2007221) (lf 109962840899630) (lf 2007221) (lf 2007221)) (node (lf 9298154428528259072156) (lf 9371810775139363586092) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615723) (lf 990866690986786824) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805780617) (lf 864783496760524840) (lf 10805780617) (lf 10805780617)) (node (lf 11658900736126495326236) (lf 6862945483724127797272) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 13134604257418583777378) (lf 9298023806540972556346) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304359002353) (lf 1152998479011381260) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 35736342732825) (lf 1116999922454822970) (lf 35736342732825) (lf 35736342732825)) (node (lf 647235) (lf 7084333436405832597532) (lf 647235) (lf 647235)) (node (lf 7449960547) (lf 1080989269256601686) (lf 7449960547) (lf 7449960547)) (node (lf 3326257) (lf 130856648556636) (lf 3326257) (lf 3326257))) (node (node (lf 15503515783) (lf 131956697751652) (lf 15503515783) (lf 15503515783)) (node (lf 16443416773) (lf 7895981169550786134046) (lf 16443416773) (lf 16443416773)) (node (lf 132507124990184) (lf 17180917811) (lf 132507124990184) (lf 132507124990184)) (node (lf 3244397) (lf 8781713116566119088160) (lf 3244397) (lf 3244397)))) (node (node (node (lf 918820095555379338) (lf 1035935126880305176) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2023575) (lf 109964048859200) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 1080987067414741036) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067549) (lf 122055186694156) (lf 8658067549) (lf 8658067549))) (node (node (lf 8043618171440365453450) (lf 837764098019508268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 8264979098121896673304) (lf 17114325179) (lf 17114325179)) (node (lf 16443547845) (lf 1008916280579457088) (lf 16443547845) (lf 16443547845)) (node (lf 141303956250817) (lf 122056126218266) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 123705863954577) (lf 1116999922857476160) (lf 123705863954577) (lf 123705863954577)) (node (lf 1794243) (lf 7822257242551085383708) (lf 1794243) (lf 1794243)) (node (lf 1639370194860933164) (lf 806221308240166920) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3522881) (lf 8191075029336124031002) (lf 3522881) (lf 3522881))) (node (node (lf 15637749897) (lf 1135043454868357240) (lf 15637749897) (lf 15637749897)) (node (lf 8120967253) (lf 8412490009113151242280) (lf 8120967253) (lf 8120967253)) (node (lf 2056371) (lf 120958292295728) (lf 2056371) (lf 2056371)) (node (lf 3449251) (lf 127550328799280) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 1044957166320730160) (lf 286725)) (node (lf 1342130966965370924) (lf 1144052856904466556) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1549304248956272664) (lf 9150395800859894513704) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2007157) (lf 135802840023108) (lf 2007157) (lf 2007157))) (node (node (lf 9731932296) (lf 711654512359882780) (lf 9731932296) (lf 9731932296)) (node (lf 8120639541) (lf 1144019868133081152) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 9150611975841031946284) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180253) (lf 5903651734897633214476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129505521691) (lf 109964250415148) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592305) (lf 8265006119719660945432) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777123) (lf 1135017070146060352) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482770506747171569856) (lf 10737811488) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 106113677893777) (lf 116561655914580) (lf 106113677893777) (lf 106113677893777)) (node (lf 8634058124478226382986) (lf 9297996768450533867548) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127639725) (lf 882803942382665736) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260741) (lf 84667093352474) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 94567664803884) (lf 8781641078763290329156) (lf 1597603)) (node (lf 3288719399) (lf 1116978479159509020) (lf 3288719399) (lf 3288719399)) (node (lf 14967070875) (lf 8486511172588747358248) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 1071977669606621276) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295670941) (lf 1035913685531148316) (lf 14295670941) (lf 14295670941)) (node (lf 138001528610971) (lf 1117010364996714582) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510321745) (lf 131954818531374) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985967) (lf 8707583855704349605900) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 121506840682637) (lf 963877534318641198) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 1135039057694261272) (lf 565315) (lf 565315)) (node (lf 128108608659657) (lf 9372081002112122585152) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293453) (lf 15838576688) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 1035944475614822484) (lf 1368227) (lf 1368227)) (node (lf 15973728463) (lf 1080980469271134236) (lf 15973728463) (lf 15973728463)) (node (lf 9298240007367613317292) (lf 1153019920293822476) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3244369) (lf 999883785980477466) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188972293469052934) (lf 123154967126112) (lf 1153042459476590662) (lf 1188972293469052934)) (node (lf 1369129474381414440) (lf 1134999474738790440) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 139103322218715) (lf 8264952087519248678956) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034793) (lf 130851011411976) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429708439) (lf 1035935127282958366) (lf 14429708439) (lf 14429708439)) (node (lf 4362510365) (lf 6862891440528599253016) (lf 4362510365) (lf 4362510365)) (node (lf 140752589668512) (lf 1135017069340753972) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023841345) (lf 76971183226892) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 855771900802187414) (lf 1135014320561684532) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12027736550504854511682) (lf 6420241642551826022428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789159081) (lf 139654084493438) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457321) (lf 15972810822) (lf 3457321) (lf 3457321))) (node (node (lf 125356406571176) (lf 131956428857440) (lf 125356406571176) (lf 125356406571176)) (node (lf 5704933445) (lf 9298185919634883772444) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762366017742) (lf 14764703795) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3375461) (lf 990879885126320160) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900812294652559497) (lf 878294296514854936) (lf 1153051255569743952) (lf 900812294652559497)) (node (lf 1515687) (lf 109963243552820) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 1117002670294368300) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 990866690986868744) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 1008913530189774888) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1080958478769815576) (lf 4228341807) (lf 4228341807)) (node (lf 15638241507) (lf 1144024268998164538) (lf 15638241507) (lf 15638241507)) (node (lf 141304358969537) (lf 8707863078881247084556) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 87046201075363972919820312) (lf 109964250579008) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 876635) (lf 9297942725255005323292) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 1135039062526099552) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 140752387571806) (lf 3359031) (lf 3359031))) (node (node (lf 31339370061833) (lf 1144039662764933220) (lf 31339370061833) (lf 31339370061833)) (node (lf 122609976631447) (lf 8486313008707584557086) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007715) (lf 1112496870435356698) (lf 1007715) (lf 1007715)) (node (lf 3244399) (lf 1044942872669356080) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 990899676335620164) (lf 286739)) (node (lf 3288702989) (lf 131951597060120) (lf 3288702989) (lf 3288702989)) (node (lf 6241869851) (lf 1080969474959999016) (lf 6241869851) (lf 6241869851)) (node (lf 8121131061) (lf 1044942877702815812) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237139) (lf 878300893853155356) (lf 1237139) (lf 1237139)) (node (lf 8120639513) (lf 125357748519012) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 9298276000423524368428) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131228) (lf 693631313797922828) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214830093) (lf 1026915282369413164) (lf 2214830093) (lf 2214830093)) (node (lf 8657575969) (lf 1144024266716463128) (lf 8657575969) (lf 8657575969)) (node (lf 1108013067185963174) (lf 8412724209487914467392) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3252619) (lf 120957017227296) (lf 3252619) (lf 3252619))) (node (node (lf 123705863905425) (lf 125357748936804) (lf 123705863905425) (lf 123705863905425)) (node (lf 15906611405) (lf 1080969474154692636) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091597) (lf 990890333439754248) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 1044919782925008922) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 98965711314996) (lf 8781695121958818873412) (lf 4630618117)) (node (lf 11142328850567662002214) (lf 837756401773658142) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1810525) (lf 9371954888128416448552) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 8117197971152999383048) (lf 16443416757) (lf 16443416757))) (node (node (lf 116560313417874) (lf 1116999920441557020) (lf 116560313417874) (lf 116560313417874)) (node (lf 137451504287898) (lf 1135030261064368224) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332555735073) (lf 1080987067548958766) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358756543) (lf 76970511958028) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 52229017165851) (lf 131954482987054) (lf 52229017165851) (lf 52229017165851)) (node (lf 1859779) (lf 1080950782456741916) (lf 1859779) (lf 1859779)) (node (lf 132506789404841) (lf 1117010368754810966) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277083) (lf 13153992772) (lf 3277083) (lf 3277083))) (node (node (lf 15369314467) (lf 1135023667417153620) (lf 15369314467) (lf 15369314467)) (node (lf 184724396580942) (lf 1080981568782778396) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 417840) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3227993) (lf 8191345245313766752282) (lf 3227993) (lf 3227993)))) (node (node (node (lf 110510650499207) (lf 126453502009446) (lf 1153043558988234822) (lf 110510650499207)) (node (lf 1482931) (lf 109962706681900) (lf 1482931) (lf 1482931)) (node (lf 139103322218701) (lf 9297996777246626889772) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284712) (lf 8117261021547782684680) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910025) (lf 1134993976845107230) (lf 1677910025) (lf 1677910025)) (node (lf 8389140509) (lf 8486204919017992585240) (lf 8389140509) (lf 8389140509)) (node (lf 15504023779) (lf 9298167918430513791028) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 1062926485121712140) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1318945) (lf 109964250529850) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 7822194192156302082076) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 1080981572540874836) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244331) (lf 15570108496) (lf 3244331) (lf 3244331))) (node (node (lf 11342766243) (lf 1117015865977405536) (lf 11342766243) (lf 11342766243)) (node (lf 7852433477) (lf 9298194926834138529820) (lf 7852433477) (lf 7852433477)) (node (lf 9372026984762097385646) (lf 14899634270) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3359079) (lf 999887084515360800) (lf 3359079) (lf 3359079)))) (node (node (node (lf 147336437276676) (lf 878307490654584856) (lf 8707908159957497610334) (lf 147336437276676)) (node (lf 1466535) (lf 864793392700719162) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 9150539918246993887276) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816699) (lf 84671790792716) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404224882845128286226) (lf 131954482937896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523341855) (lf 6862999526919656341528) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132933) (lf 9298167921729048674362) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224751857) (lf 9445804899425009385484) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 88521357631633) (lf 1008913531800387648) (lf 88521357631633) (lf 88521357631633)) (node (lf 1794253) (lf 7896017197248293535772) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 9372081019704308629600) (lf 16846282987) (lf 16846282987)) (node (lf 3506487) (lf 130857722298476) (lf 3506487) (lf 3506487))) (node (node (lf 10920940892388331929608) (lf 1144040762276560998) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 135254830145686) (lf 9150422816960100646942) (lf 135254830145686) (lf 135254830145686)) (node (lf 2007267) (lf 1112516661644951578) (lf 2007267) (lf 2007267)) (node (lf 3359091) (lf 120952453644336) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204359) (lf 83572548526104) (lf 1071964470836248644) (lf 1204359)) (node (lf 7315234829) (lf 783712106733486108) (lf 7315234829) (lf 7315234829)) (node (lf 6107586587) (lf 1035937876733116456) (lf 6107586587) (lf 6107586587)) (node (lf 7852564565) (lf 12013142086) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161207443) (lf 109961632899100) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 138551888052348) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 8486313017503677579310) (lf 70925010329693) (lf 70925010329693)) (node (lf 1139548161054703836) (lf 8707556834106585333772) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805813403) (lf 1116999921515298860) (lf 10805813403) (lf 10805813403)) (node (lf 141300197695649) (lf 8265105198911463276568) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 9298167925027583557696) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178761) (lf 130852622024736) (lf 3178761) (lf 3178761))) (node (node (lf 8264866511433774596240) (lf 136352864755832) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1695823) (lf 963880281889751068) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 9396215820) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162443) (lf 8560172040397571784730) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 105562781081664) (lf 122052099571782) (lf 4764803079)) (node (lf 15973466287) (lf 1008893187614048286) (lf 15973466287) (lf 15973466287)) (node (lf 68725987057693) (lf 1117024660258488360) (lf 68725987057693) (lf 68725987057693)) (node (lf 974951) (lf 9127198728) (lf 974951) (lf 974951))) (node (node (lf 5838725143) (lf 1144021518205829148) (lf 5838725143) (lf 5838725143)) (node (lf 8389140539) (lf 136355549151352) (lf 8389140539) (lf 8389140539)) (node (lf 70925010214945) (lf 900822192135553076) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099734106334) (lf 1062926485121531916) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399830) (lf 878304193998700596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1459221259480481796) (lf 6862945485923151052828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803301) (lf 1144037464077221984) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 129755526299716) (lf 3490079) (lf 3490079))) (node (node (lf 12148121769) (lf 1035945575126450262) (lf 12148121769) (lf 12148121769)) (node (lf 6107603027) (lf 8486511165991677591580) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 13154803780) (lf 140203907735783) (lf 140203907735783)) (node (lf 3293533) (lf 882793492458635296) (lf 3293533) (lf 3293533)))) (node (node (node (lf 92919001391241) (lf 136349106659448) (lf 1044956066809086032) (lf 92919001391241)) (node (lf 1482805) (lf 1116987275252531244) (lf 1482805) (lf 1482805)) (node (lf 8265136760400524181660) (lf 1080969475228434476) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315186360) (lf 8781532959386884407304) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805780631) (lf 783718703467708456) (lf 10805780631) (lf 10805780631)) (node (lf 8388976669) (lf 6862900447727854010392) (lf 8388976669) (lf 8388976669)) (node (lf 59930162520133) (lf 9298276004821570879540) (lf 59930162520133) (lf 59930162520133)) (node (lf 14167680482238421270592) (lf 999876089399083020) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 35736342749209) (lf 1035935129162006586) (lf 35736342749209) (lf 35736342749209)) (node (lf 127556839309448) (lf 9150359765465805717532) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449976939) (lf 8412724221582542372950) (lf 7449976939) (lf 7449976939)) (node (lf 3211569) (lf 122060555403356) (lf 3211569) (lf 3211569))) (node (node (lf 11745419427) (lf 1144037463741677664) (lf 11745419427) (lf 11745419427)) (node (lf 134705007206597) (lf 9298275991627431346204) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 15838666860) (lf 141303419363561) (lf 141303419363561)) (node (lf 3309929) (lf 9445723845626832846880) (lf 3309929) (lf 3309929)))) (node (node (node (lf 95118293082253) (lf 1008889888743620632) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023615) (lf 131953878761530) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 9371909854331165917228) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 9395814412) (lf 2072701) (lf 2072701))) (node (node (lf 6862900449933387776138) (lf 783720902490964012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 8486313005409049673752) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079493) (lf 1135039059975962682) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224686273) (lf 10335338522) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 106113677910169) (lf 131954281373760) (lf 106113677910169) (lf 106113677910169)) (node (lf 1794255) (lf 9297969746852769595420) (lf 1794255) (lf 1794255)) (node (lf 68726792478765) (lf 1135043461646352504) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309885) (lf 7231844337501482516506) (lf 3309885) (lf 3309885))) (node (node (lf 15637749927) (lf 138554572824700) (lf 15637749927) (lf 15637749927)) (node (lf 8120967255) (lf 9150620975343705309214) (lf 8120967255) (lf 8120967255)) (node (lf 2023635) (lf 16576462896) (lf 2023635) (lf 2023635)) (node (lf 3375481) (lf 130849266253872) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335435) (lf 86871083409438) (lf 1071964470836330564) (lf 1335435)) (node (lf 7315234829) (lf 954848892573876252) (lf 7315234829) (lf 7315234829)) (node (lf 16846135515) (lf 8265096200508301541416) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 135805256138822) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295670931) (lf 963877533110681628) (lf 14295670931) (lf 14295670931)) (node (lf 16711622825) (lf 1135023663994601556) (lf 16711622825) (lf 16711622825)) (node (lf 6510338081) (lf 900825490267832366) (lf 6510338081) (lf 6510338081)) (node (lf 70927023726687) (lf 7231844329804901122060) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14832345243) (lf 878304193596047406) (lf 14832345243) (lf 14832345243)) (node (lf 140750441922720) (lf 9150593950447406153752) (lf 140750441922720) (lf 140750441922720)) (node (lf 1621361843598311524) (lf 1135039060378615872) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178765) (lf 655408) (lf 3178765) (lf 3178765))) (node (node (lf 8265006124671490523280) (lf 139651400097918) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6375989319) (lf 1117002669220626460) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167084) (lf 990890333708189708) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293515) (lf 84667764621338) (lf 3293515) (lf 3293515)))) (node (node (node (lf 91269532549255) (lf 116557897359444) (lf 999920069864292422) (lf 91269532549255)) (node (lf 35737416622121) (lf 837761899331797032) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441861148) (lf 1080959579623637036) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023655) (lf 120955406614536) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 963857191004717086) (lf 14429659287) (lf 14429659287)) (node (lf 3959791645) (lf 1144050654458658936) (lf 3959791645) (lf 3959791645)) (node (lf 141302345474209) (lf 9297996781644673400884) (lf 141302345474209) (lf 141302345474209)) (node (lf 9408965512754617893054) (lf 8191237151226128269324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606352326807) (lf 1026919680415924276) (lf 122606352326807) (lf 122606352326807)) (node (lf 954875284611965122) (lf 8412471988117571960860) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136904835899561) (lf 131956832010342) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326241) (lf 14764703814) (lf 3326241) (lf 3326241))) (node (node (lf 98967590600866) (lf 1144031962425442390) (lf 98967590600866) (lf 98967590600866)) (node (lf 14698602707) (lf 9371954881531346681884) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735727) (lf 655411) (lf 140203907735727) (lf 140203907735727)) (node (lf 3244383) (lf 882793493264105504) (lf 3244383) (lf 3244383)))) (node (node (node (lf 756688309946753158) (lf 139647641542782) (lf 1044957166320730192) (lf 756688309946753158)) (node (lf 466983) (lf 1008901983707070510) (lf 466983) (lf 466983)) (node (lf 9298167940976408625308) (lf 1008916279237279788) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615707) (lf 1044909887320539144) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416458905) (lf 878307491728326696) (lf 12416458905) (lf 12416458905)) (node (lf 11658900736126092673052) (lf 8486258962213521129496) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 13134568226422340206660) (lf 1008916280176803898) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 141304359002337) (lf 8191345237617185357836) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 53330676293661) (lf 1135009370007896122) (lf 53330676293661) (lf 53330676293661)) (node (lf 745551) (lf 900815593455075356) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 1117024663345496150) (lf 8255299691) (lf 8255299691)) (node (lf 3375413) (lf 140752253354076) (lf 3375413) (lf 3375413))) (node (node (lf 8486285992611741450374) (lf 1117018061242564708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269653364932) (lf 8264916051025648255006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753663541484) (lf 17181335680) (lf 140753663541484) (lf 140753663541484)) (node (lf 3260781) (lf 107756837699632) (lf 3260781) (lf 3260781)))) (node (node (node (lf 918828891648401546) (lf 131951597019160) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361316282518) (lf 1008911879311720512) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 9150593961442522431532) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727329366109) (lf 127552744914956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618172539877081226) (lf 878304193461829676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 8412553050711841521688) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229124) (lf 1026930679088971840) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141303956119745) (lf 127553684439066) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 123708011454623) (lf 1135012668542779456) (lf 123708011454623) (lf 123708011454623)) (node (lf 1925315) (lf 8264979100320919928860) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517228) (lf 12013600776) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3547567) (lf 8560009910810986151962) (lf 3547567) (lf 3547567))) (node (node (lf 1044936279962468488) (lf 1135043458626453624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510256153) (lf 6641611585233067819048) (lf 6510256153) (lf 6510256153)) (node (lf 1859795) (lf 135805256138800) (lf 1859795) (lf 1859795)) (node (lf 3473785) (lf 129749620490288) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 1062971565098647600) (lf 155655)) (node (lf 1342130966965354530) (lf 702645114417414168) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794139) (lf 8264979106917989695528) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 990899676335603763) (lf 8389599349) (lf 8389599349))) (node (node (lf 10738606220) (lf 756690508633669660) (lf 10738606220) (lf 10738606220)) (node (lf 4362543145) (lf 116561655496788) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 1117024660526923820) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719085) (lf 693631311650439180) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378253) (lf 954870334929666092) (lf 1946378253) (lf 1946378253)) (node (lf 4362543153) (lf 963880281621315608) (lf 4362543153) (lf 4362543153)) (node (lf 131407277777063) (lf 1144024269400817728) (lf 131407277777063) (lf 131407277777063)) (node (lf 9482770506746634698944) (lf 107762877497376) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 123705863938193) (lf 117661167542358) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832738501) (lf 900825489059872796) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091621) (lf 98415418064904) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 84667764441114) (lf 3293509) (lf 3293509)))) (node (node (node (lf 873787397950750854) (lf 107213927612460) (lf 8560289157077627813956) (lf 873787397950750854)) (node (lf 4228259887) (lf 1134992877669023772) (lf 4228259887) (lf 4228259887)) (node (lf 14698569883) (lf 1080987067146305576) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 76974940848136) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966516727954) (lf 1035935127148740636) (lf 98966516727954) (lf 98966516727954)) (node (lf 104466155454618) (lf 1144031962760986710) (lf 104466155454618) (lf 104466155454618)) (node (lf 8657838173) (lf 1117002670428586030) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985951) (lf 8781370831999322030092) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14832345229) (lf 1008913530592428078) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 7895918118056491204636) (lf 581699) (lf 581699)) (node (lf 128108608659625) (lf 1144030867007455316) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326221) (lf 15972810800) (lf 3326221) (lf 3326221))) (node (node (lf 1859747) (lf 131955623551060) (lf 1859747) (lf 1859747)) (node (lf 184724396580942) (lf 9298113862040845713436) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 12013748250) (lf 1957999) (lf 1957999)) (node (lf 3260753) (lf 1062934181703188506) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1188972293469052932) (lf 123158389719136) (lf 1044957166320730182) (lf 1188972293469052932)) (node (lf 434227) (lf 810742500590780460) (lf 434227) (lf 434227)) (node (lf 139103053766869) (lf 9297969755648862617644) (lf 139103053766869) (lf 139103053766869)) (node (lf 113643749955258445950943288) (lf 140746616209416) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 131954482855966) (lf 14429642887) (lf 14429642887)) (node (lf 8389140533) (lf 7895909108658213191704) (lf 8389140533) (lf 8389140533)) (node (lf 140752589652128) (lf 1144024268595511348) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023808609) (lf 990868890010042380) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 999887088878043286) (lf 1144021519816441908) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12027664488512300269574) (lf 6862963500321660567580) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835670185) (lf 1144050658216755320) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522857) (lf 17180917830) (lf 3522857) (lf 3522857))) (node (node (lf 3154452519) (lf 131956428505155) (lf 3154452519) (lf 3154452519)) (node (lf 51132995625029) (lf 9371972895929856196636) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762366017710) (lf 14765416540) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3391845) (lf 1071944679626948640) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155211) (lf 878296495538143256) (lf 1153052355081388112) (lf 1155211)) (node (lf 1515671) (lf 1008905282241953844) (lf 1515671) (lf 1515671)) (node (lf 69825364451415) (lf 1135017068803883052) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980598971) (lf 1152996279988125704) (lf 16980598971) (lf 16980598971))) (node (node (lf 32437673631771) (lf 1026913083346157608) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9150359763266782461976) (lf 4228341791) (lf 4228341791)) (node (lf 15906676963) (lf 8412724206189379584058) (lf 15906676963) (lf 15906676963)) (node (lf 141304358904033) (lf 8781650055176219508748) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10625756967207516225564) (lf 954870336271843392) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1486246157188972610) (lf 6862999529118679597084) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906726115) (lf 1144046261780856928) (lf 15906726115) (lf 15906726115)) (node (lf 3408183) (lf 129757942218856) (lf 3408183) (lf 3408183))) (node (node (lf 57727649128457) (lf 131956831969382) (lf 57727649128457) (lf 57727649128457)) (node (lf 135254830145746) (lf 9150395795362336374814) (lf 135254830145746) (lf 135254830145746)) (node (lf 111830139851395718072385586) (lf 135800021450778) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3285391) (lf 1062957271447273520) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3211649) (lf 999906875724578884) (lf 548883)) (node (lf 7315267629) (lf 711654512695427100) (lf 7315267629) (lf 7315267629)) (node (lf 6376087635) (lf 9150449844055423057960) (lf 6376087635) (lf 6376087635)) (node (lf 8389566565) (lf 1112516664463523908) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269907) (lf 837755301926486044) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 126457260146790) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 9372062976718496792620) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 8117261023746805940236) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129505521677) (lf 1026927928967725100) (lf 51129505521677) (lf 51129505521677)) (node (lf 70922862469153) (lf 7896161310237346398232) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108016365787996326) (lf 8486511185782886891584) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3318163) (lf 122056528871456) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454617) (lf 126457260564582) (lf 123708011454617) (lf 123708011454617)) (node (lf 14832738445) (lf 9150449837458353291292) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091565) (lf 1112510063367127048) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227975) (lf 882790194058133530) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 107214464483380) (lf 9445795923012080205892) (lf 1105927)) (node (lf 12752117926) (lf 109961767157790) (lf 12752117926) (lf 12752117926)) (node (lf 68725718605909) (lf 1080989266169593896) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298276040562678857908) (lf 9445363544462503018504) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 116560313417880) (lf 1134992877333479452) (lf 116560313417880) (lf 116560313417880)) (node (lf 4362559541) (lf 1144037460319125600) (lf 4362559541) (lf 4362559541)) (node (lf 70925010313249) (lf 1117024660661141550) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 76971183046668) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52229017165847) (lf 1116999921649516590) (lf 52229017165847) (lf 52229017165847)) (node (lf 1613893) (lf 9150296715071022415900) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 131956429357152) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293467) (lf 120959433146436) (lf 3293467) (lf 3293467))) (node (node (lf 12148121763) (lf 1008923973604081750) (lf 12148121763) (lf 12148121763)) (node (lf 184724396580942) (lf 9298122869240100470812) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538449985582) (lf 1466416) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3178845) (lf 8560280126788628873242) (lf 3178845) (lf 3178845)))) (node (node (node (lf 92919001325703) (lf 126456924602470) (lf 1153049056546455622) (lf 92919001325703)) (node (lf 1532083) (lf 963864887921655852) (lf 1532083) (lf 1532083)) (node (lf 139103322218653) (lf 900825490133614636) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 1062924286098276360) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214797321) (lf 1144001176099864606) (lf 2214797321) (lf 2214797321)) (node (lf 3557138461) (lf 1080949682676662296) (lf 3557138461) (lf 3557138461)) (node (lf 15504007331) (lf 9150620987438333214772) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590849) (lf 1071933684510670860) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18144022470681) (lf 1008908580441292858) (lf 18144022470681) (lf 18144022470681)) (node (lf 15570903236) (lf 8264916049926136627228) (lf 15570903236) (lf 15570903236)) (node (lf 9150634525732254580904) (lf 9150548947436481200212) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309867) (lf 15838576720) (lf 3309867) (lf 3309867))) (node (node (lf 11745435815) (lf 1135030260728823904) (lf 11745435815) (lf 11745435815)) (node (lf 121510330785989) (lf 1117024659453181980) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372022478413690945710) (lf 15570722920) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3408231) (lf 1153009474127659040) (lf 3408231) (lf 3408231)))) (node (node (node (lf 147337511018500) (lf 109964250251288) (lf 9445804944504986124382) (lf 147337511018500)) (node (lf 1466519) (lf 109963646206010) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 8265105209906579554348) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846250171) (lf 87970325725196) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404368998033204142098) (lf 1116999921246863400) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953575611) (lf 7896017195049270280216) (lf 12953575611) (lf 12953575611)) (node (lf 15906709733) (lf 9150611983537613340730) (lf 15906709733) (lf 15906709733)) (node (lf 141304224751841) (lf 87971265249306) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 106113677910173) (lf 1026926277485690944) (lf 106113677910173) (lf 106113677910173)) (node (lf 1925325) (lf 8264952078723155656732) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 1080990369707769956) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 140753327095916) (lf 3522871) (lf 3522871))) (node (node (lf 10920940896786378440712) (lf 136355549110392) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6510272597) (lf 1080969474288910366) (lf 6510272597) (lf 6510272597)) (node (lf 2007251) (lf 1112516662047604768) (lf 2007251) (lf 2007251)) (node (lf 3391859) (lf 122052099489840) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335431) (lf 107212585435160) (lf 1153029265336877124) (lf 1335431)) (node (lf 3288702989) (lf 837755302262030364) (lf 3288702989) (lf 3288702989)) (node (lf 8255135771) (lf 131954818482216) (lf 8255135771) (lf 8255135771)) (node (lf 7852564533) (lf 16576544838) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 109964250284060) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 139651399680126) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 900822191732899886) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609204256988) (lf 8781343810401557757964) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88521223397517) (lf 1135001673426501676) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272032) (lf 1080981568514342936) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731273498665) (lf 9371954901322555981888) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 140748226822176) (lf 3211529) (lf 3211529))) (node (node (lf 8265006124671624773784) (lf 136352865214584) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5436465223) (lf 1026930676673052700) (lf 5436465223) (lf 5436465223)) (node (lf 130307497500845) (lf 16577036300) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195211) (lf 8707745992987516633114) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 107215269789760) (lf 127550328799302) (lf 4765048839)) (node (lf 130854635823270) (lf 1116979578671136798) (lf 130854635823270) (lf 130854635823270)) (node (lf 68725718556701) (lf 9298275998224501112872) (lf 68725718556701) (lf 68725718556701)) (node (lf 974935) (lf 107761266884616) (lf 974935) (lf 974935))) (node (node (lf 10268893331) (lf 864777999202385950) (lf 10268893331) (lf 10268893331)) (node (lf 3959857197) (lf 138554572406908) (lf 3959857197) (lf 3959857197)) (node (lf 141302345490653) (lf 8264979113515059462196) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106302) (lf 882782497476739084) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357615255) (lf 878307492533633076) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953940565910645915652) (lf 7084306414808068325404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388489) (lf 1035953272043389028) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178785) (lf 130855037943876) (lf 3178785) (lf 3178785))) (node (node (lf 15369347241) (lf 131955758227542) (lf 15369347241) (lf 15369347241)) (node (lf 6107619411) (lf 1080987066340999196) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058063) (lf 16577495108) (lf 132507192058063) (lf 132507192058063)) (node (lf 3342685) (lf 87966299324448) (lf 3342685) (lf 3342685)))) (node (node (node (lf 110511187435657) (lf 136352529252472) (lf 1062970465587003472) (lf 110511187435657)) (node (lf 1387172460663054386) (lf 1135001673762045996) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9298167940976811344028) (lf 9150449846254446313516) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056315) (lf 9445615746041636225032) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 878297596123529256) (lf 10268893321) (lf 10268893321)) (node (lf 11658630516849915559964) (lf 8486213926217247342616) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 59930430971973) (lf 8265006138411358617658) (lf 59930430971973) (lf 59930430971973)) (node (lf 14167680481138641207360) (lf 1044912086343876620) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 53328528793625) (lf 131953878720570) (lf 53328528793625) (lf 53328528793625)) (node (lf 15570903176) (lf 9297933718055750565916) (lf 15570903176) (lf 15570903176)) (node (lf 8255283307) (lf 1080987070233313366) (lf 8255283307) (lf 8255283307)) (node (lf 3260721) (lf 127558113624156) (lf 3260721) (lf 3260721))) (node (node (lf 15503515811) (lf 1035953271707844708) (lf 15503515811) (lf 15503515811)) (node (lf 14832804037) (lf 9372062967922403770396) (lf 14832804037) (lf 14832804037)) (node (lf 141303419347177) (lf 16577822828) (lf 141303419347177) (lf 141303419347177)) (node (lf 3178861) (lf 8781650066171335786528) (lf 3178861) (lf 3178861)))) (node (node (node (lf 112711552868493) (lf 1008913529116033048) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368215) (lf 1116994971833925690) (lf 1368215) (lf 1368215)) (node (lf 140202833862863) (lf 8412724198492798189612) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889492573) (lf 9395896332) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043492070650799079562) (lf 878297596391964716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 9297969744653746339864) (lf 12819325103) (lf 12819325103)) (node (lf 16443613413) (lf 9298276008120105762874) (lf 16443613413) (lf 16443613413)) (node (lf 141304224555201) (lf 10335420442) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 123705863954585) (lf 131954483134528) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925327) (lf 7084387479601361141788) (lf 1925327) (lf 1925327)) (node (lf 68726792429613) (lf 1144050660901109880) (lf 68726792429613) (lf 68726792429613)) (node (lf 3350935) (lf 720660608143589402) (lf 3350935) (lf 3350935))) (node (node (lf 12416524425) (lf 139654083993726) (lf 12416524425) (lf 12416524425)) (node (lf 6510272537) (lf 7084324435803647606824) (lf 6510272537) (lf 6510272537)) (node (lf 2056419) (lf 12013142064) (lf 2056419) (lf 2056419)) (node (lf 3408249) (lf 120952453726256) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597579) (lf 107212988088350) (lf 1153029265336959044) (lf 1597579)) (node (lf 15906218125) (lf 1008892088102420508) (lf 15906218125) (lf 15906218125)) (node (lf 14832853147) (lf 9150539916047970631720) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 129754385449040) (lf 16712114389) (lf 16712114389))) (node (node (lf 12147990681) (lf 1008892087766876188) (lf 12147990681) (lf 12147990681)) (node (lf 16711622809) (lf 1144030863249358932) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 8265006131814288850990) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634747966) (lf 720652911562194956) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121506572230797) (lf 864786795295408174) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 9298167903037351002136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621361843598295080) (lf 1144046259633373248) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3195149) (lf 14764703792) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 963886881576763476) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 1135017067730141212) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 1112511163147206668) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342667) (lf 999883785980395546) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 116561319952468) (lf 1044956066809086022) (lf 1122313)) (node (lf 35737416605737) (lf 864783497096069160) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492372788973043740) (lf 6862999537914772619308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023639) (lf 122054918258696) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 963877533244899358) (lf 10671546515) (lf 10671546515)) (node (lf 8389091373) (lf 1144052853481914492) (lf 8389091373) (lf 8389091373)) (node (lf 140752589668572) (lf 8265006135112823734324) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105473) (lf 8560172032700990390284) (lf 2105473) (lf 2105473))) (node (node (lf 122608365609119) (lf 1035935128759353396) (lf 122608365609119) (lf 122608365609119)) (node (lf 1026932878649893058) (lf 8486258964412544385052) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108474212521) (lf 1117019164847833190) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375401) (lf 14898937926) (lf 3375401) (lf 3375401))) (node (node (lf 125355869667490) (lf 1026943869671735392) (lf 125355869667490) (lf 125355869667490)) (node (lf 14430134419) (lf 8486529180390187106332) (lf 14430134419) (lf 14430134419)) (node (lf 132507191861423) (lf 1466448) (lf 132507191861423) (lf 132507191861423)) (node (lf 3277151) (lf 8191237162221244547104) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900803498022609030) (lf 139651064135806) (lf 1071978764487606352) (lf 900803498022609030)) (node (lf 93696104730989123072213014) (lf 131953073455150) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 1026930677746794540) (lf 1826911) (lf 1826911)) (node (lf 8523833435) (lf 1062924286098456584) (lf 8523833435) (lf 8523833435))) (node (node (lf 12416393353) (lf 109964250382376) (lf 12416393353) (lf 12416393353)) (node (lf 1564735) (lf 6862963498122637312024) (lf 1564735) (lf 1564735)) (node (lf 13134604255219359170628) (lf 131954818629690) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304359002305) (lf 8560280119092047478796) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53330676293657) (lf 1135014320964337722) (lf 53330676293657) (lf 53330676293657)) (node (lf 876623) (lf 8264925057125391384604) (lf 876623) (lf 876623)) (node (lf 909419) (lf 1135039061855010902) (lf 909419) (lf 909419)) (node (lf 3391797) (lf 127558247841886) (lf 3391797) (lf 3391797))) (node (node (lf 1384489) (lf 1117018065000661092) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 9371720695450234617886) (lf 1761367) (lf 1761367)) (node (lf 140753663541480) (lf 17181892736) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309933) (lf 107757508788272) (lf 3309933) (lf 3309933)))) (node (node (node (lf 918828892453707914) (lf 131954482806808) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515577) (lf 131954281414720) (lf 1515577) (lf 1515577)) (node (lf 140202699579599) (lf 9298167914032467279916) (lf 140202699579599) (lf 140202699579599)) (node (lf 8389501021) (lf 129751768203276) (lf 8389501021) (lf 8389501021))) (node (node (lf 1286173) (lf 864785695783780396) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 8486340027006813945880) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 1035937878343729216) (lf 1892455) (lf 1892455)) (node (lf 141303419248833) (lf 129752707727386) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88521223381137) (lf 1135014321366990912) (lf 88521223381137) (lf 88521223381137)) (node (lf 1925339) (lf 8412553052910864777244) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845590572) (lf 806229004821676040) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178821) (lf 8707583863400931000346) (lf 3178821) (lf 3178821))) (node (node (lf 3959808045) (lf 1144050654123114616) (lf 3959808045) (lf 3959808045)) (node (lf 8120868889) (lf 8264925063722461151272) (lf 8120868889) (lf 8120868889)) (node (lf 1859763) (lf 130853897093168) (lf 1859763) (lf 1859763)) (node (lf 3539321) (lf 130849266335792) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p33263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2334589885c919b05343648b130c7e44a442a914f10b123260a688cf119a1b244648639229e441245bc1511e5212041c083790912454446088b70d96233a0a8c48107020de40a88489108105460a6806900ce021c4208151096e04a2882c067010e44a2240c157029a019c2409105010e216436e9124890305340338087090144960a68067010e4494263514f853e425289ec06905e603140a2483d913e1b0c4594481890220d20acc2f50dd20c7a0abd14f029a019c043884502b220f40ab8814907b458c050883c90830534034814722a5055e033814d010e01a40ab913d05e6051406283f71081458e033814d010e453c33a838106e2206422c8808907b453c033814d010e211433a838106e2114c41e843109663fda0acd14f00ce05340438845106a05648aec15f02ba20548a1d1431031453e0a68067229e45648ae814d063945860438818a2bf0fe4420510785e2441a8aed14f029a019c8ae9158901301a403388091d0e043c7c4515d8dfe0534033915b810e21428acc0871069455e034915584ce098c0a2513b80d244ea8a7d155229e05340348067010e44f48ab881502b604a440c515780d2053405c814505f20ad441848098202041475848079012201a8aad14f0606053403480670256021c0948150a29f0534033914f22aa12dc0438f2922521b14367885110ba215431d8c1d0a8220e28aad14f22a7454489ec14d00ce44f28a8cf2100d204b4778514f829a01a40339105028e12dc0438f290d8a21724bcc14912f1453631c829d0c9d452e0c4831ca293061418e5147a25601ba8a2c06d000603ba8a1c0690172027c0a2882d05f20bcc41882af10691e064018780a28342e419a513f80ce021289ec087103944ee179831f04ce051289cd0870e3944de192912d805a44b40364c238a8e308a89ac401102944ce062913187720faa897c32500de44b6199912b8e4e1ddc3c44b1380ce021a240c14d00d2007c00e801306f205640a3848106020514589884502be20520acc81d02b22112894c81d02aa2052893c2fd045d449622781519032054440e452d8a5a447a891c6270159448641a88550d92217288fc1d30a1944761789116a237138c30150d98c720a7486c51198c7214f432747338c724362146c24905ce039c318828d01661cca88bc1cf045d44562fc8690a2270bfc2e45111938a27bc369897492d7188c4b5510f852a27de17a83188ed3271436389f68e6704cc12f87690e65440e44f86cd115d1d8e17d91028e231c443b1510d8c76198435a415182a220d2885c44f031201a4033812893e727cc3678974a213216436788348e8b1fac3a25107863e0994117510580d211ec0a3510380d20aae12782aaa1e3019c110801d21e11fee2c786928ff31fec3fc5101803a004c2da85bd03b943fe3118690a1fb14dc2f050fb8b7a08ca87cc06921cb093c87250f78cc21a3a87ac7450fd61ff2879c595038143c62c581c0939f163c347496b8b0e1a3a3fbc75f0fed05260a489cf0d9e25aa0a4c6cd0da625f20a3c14704e60522877c71f21db200c39c50eb8c46161c27e85f70d193dee1518f7aa1d3189c348477b8e221dea873c4cd09f9439617782a68fa31fac3e850e38c72187487082650c9d1fb631c86210526193a389c7130fda179a870c4cd0a191d7e402875ea1bf19b435c50dda11a095a3b2c7130eca097a3bcc7790e871fec3a147cd90121f3286dc1d90b72143a86cc61b0c9d435e2fd827ca1ab1984301507f849e41fa4ffc24f0c7619b430149fb93f627fc362897895cf1b444fd42358cc21ada119c23304e208d2570cae707f62b82869c1a503b9434620f80f68d2f04e409b80fb049e0aa42f9827c8d271a5c2f58692a19f093c33382aca19b18e430e8b18a197093c1534c1b8c72432a608c63918350c8631e81d7099e142a18ec32104c60c72607cc1118161b1c60750cb853a187c32950c99a3635d43628d76a18f048c1eb845480f7049403d50c58c5213f2861cc510d923202860c6eb05ea1ae214dc29b03f942fe09087d580ce01ea387c70f0fa942f6033821f072201f285dd0a5214e42e63ed90b78fe61e0a85ac29503fa42ce1388318a1630e3c093807a8ea70a6432a422d845a097c3a987698ff61da2857c639184530a6033838b00f9308e14e8654984318fc2d98385077a11f433583e904e61ae260fc5eb0bf20f7258ec1d30a1d2c6614e8652962702e405b84850702009a588cb1116262c641f78b1c983b0a7c32a4c1b853e194a58acb15184630a41f78c1e962b2c5461083f118392c561fa83fb18352c465878b1507e22c42587c3f507f62c3a856c61d0c9942ae38f88030ea942a64008748a14f0c9426b802b06691c3603787210e1a1e0c19a50a589ae15ea18dc28f0635428e39190a18fce1eca3a7c70f0e9d427e06d80a6a13b1084301474b90061d2a84dc4250709426601a8042a12f157c1148202a12b186c3285093852e0c7a848c8010f15423e2ac857aa11b097c3ae88090ec9422e3a488010e3942260fd8060a1070c04330908281b3036413e508790021ca2842c7df0f821c92841c63b08f61b7435c50818c7a074c13e507f85f60aae33682aaa0fb06b4013507b87160cfa83cc2970316038a2e1c63b0b8641de0ec85109ae735cc28b8c34a0eb02f41f450738992140a838c1a9004d) (ReplayFast.packedGroup 6 0xe1c8a28f3b22fe0b6433a83991d9241248078679005a01bc82687270eee1e2425e835b06660f0c0918456a28b475c79d8f4323d20e6c1c3836d22fe0b641ca835f06ba19e473a8f451e8e3cac8ab812b02763bd40839145214a3d042ea8123144547a67a1839b097245b41b682d90cea0e5433c8f451e8e455c354816d027a120c8988456a3af475c8f051e7851e0c5a8ebcf3b1e860e6c20c91d705b219d41ca91e58cf236ec7a28f47096e478e8c786a908a644cc24151d7a3ae478679d91df87323cfa8ebcf3b23be475c7a151df9e12043473a51d785b219e41cd838706de45fc1ca835f1e1239d47958f451e8e0c2403886a90e4a1f043ef8759214a090c7a0822323ad47760ef81c0a3b7096413e5039a3b240e41d09034a3b30e6c1cc904aa3af17542e551d5841e15f28e9c12308a94746033838f00f5473e06580a8a2af12ec8ab51cd8d6612228e5c6a90b95472625c90c7870e431a8e3c66705514716196860285b30b6479d477190061dc28e1c297062d470624a843ca37f0a5418c51bda1521f5a8ddc0df04f946e60f38e289f3f3b240838f9ea36f088c1818242a36b088452951b38fba0b6c8d8c7e70ee545fe10c82171d99457615182da8f071ddc39342d986be082c8bf8f430afa1f7c3e087250fb61fcc3c187d710021ca41cc8f3f06b60b64784813b1dea466473a806722ba03fc0858f3d097210641c790b1218e11540408f2b078638e40158332a2bb0e6479f813b1dea04ac1ae915ca34f036c0545199820e01c216cc7df0f821c943ee87e70f661dcc3ec88030e7236ec1cc8f3f07363d1409583950612466479e841922f639d403391a701fe040c77a8141011e46a407d8f47054212d40b4c2d902d2095406580a6a34f0c243ec88030e7204ac8d351a98d5210641c78127096e11548d48482a35f175435285ca8e771f9c39d515fa2be15f28d6c7550485457e8af87d6a357200c3d851a987a20faa8d3c4b302cd45fe1cd820b07320e541af835d22fe3d147a18f3f1e8e463c354857d1e7a1f743f387b323323c2425d8489084a3bd48d2c10b094a10f28ccc35d2331468e31f83eaa3430a8c53c519f824206628cec7a3233712cc1d85199895a461a8cbc7dd214210f28cac35f04460a8c1025193883212228c7c4190d52463a8c8c419231f12dc244518b8972462a8c6c4b50761462e1c781250832122422a84590d5e4626312868ea30f044421e518586520e2c279833ea30701a48c0c08f21a145fe1af8f430afa1f6440187a322fb12c41d8517b821a01c28bcc08f084a03da8bbc7270eee1eac1d85175805201ba8b9c3b1048a45c686f87a8a2df0d7c8a1516d86da0da48b5c63f0c76120a8b4c1f700c5459e01480428e5b1f9c3965165856a08128b1c0710e3a457e400872922bb0a8c07851578d5212228a9c22f0b9d454614f805ca28b1f5c3ef88010f821ca43929144a2874424037513d8cfe0874089913b8afa421403851358afa44a650187b4a24b0c4c18a827ca217094c1288026a21342142be5105894a12cc7e851038cea15f286fc7c10eb142563d587b707520d7421d4f8d9f1a425424c84a520d542567c6905b092241827c6c49b0962129c8294c23870e0f5c19e4b13839241ca573c4ad0761280e3e087de89170e2c03f448789160dd424345b38b7616cc1c249fb81820fa24f9c63b05f6437a35cc63b0d71272e333868e854f093c15381af1303023c013497d93f6272c4be86c11301272e36486cf140525e64f989ee829325e40a48ae7139523368848854916712e422c488f80de221639387770f560eaa3cfc79f06cd2186192802d07520ccc420c7810f4520f6016806f102b0ea4404c7270eee1eaa0abc293014d054e1c0837100ce054c0ab8191030a116440488150216041c758481580d2019c40a4809a1f2054c0ab8179031606140c8889f10c2223c4048f29107a1b9420088aa907b221444f838100d20de424488b308ca0a8c7c54809915e1afc420883d053227da328c6390ca1055e0a98859101221640ab8f29108a222c361829913ee2172464c63918451c663f987189117215436688449083440c45546558c720a642a08654905b191442a481d8c72195240ace8702263e220b7c16f111e0afc445416f85820b5447d415782a643e41c1837100ce2164418815702de207415d82bf105a209411081bb0b361bec42a88411029055e0ab88589083202442290f91062039c40c81812269205642c838306e201a403382bb057e20b44128221036a06ec410859b1092175c28d8f8c901343e4418818902af0b0440c41539e0a05160ab881510b205140a6831d02a605140a686df090221020a9c81502ae21640a98815028a053437b913b1039054e40a8145029a454446688c902a6202442284b7063923368a88815028a055c466814d0902216436f831c919b20540a2815722162162464c819102b0534589448187020de4244913d0905054640187d8828b05340a8814500ce021c0a6884522ba20d20a2c14d00ce021c0ab8859028a0544034814d028e11d48ab848111923ca4377885522be2052464c6bf224222de31c9094828b12040a8814d00d202e40a2815710b209d40a388b71e5212dc4049142916f1afc8a7912082a312040ab8151116e2324892897c91933ca40ab814d07020de44649151091a)) (q (ReplayFast.packedGroup 6 0xca419e46bb8c761aea286c63d0a1941de31e90768a2318f428845098c7a1422285c63d0a15143e31e850e89a30cb4268434186520d0203ec06700f941d631f907487cf18fc1f343e98c7e0fa21f6c63f07d90d0e19483428a7b14f4866507b865241ea3dfc7e70f7d484e13e80dd24230964053520f8f021c5a1a1c38707aa13ec1a15181883a4602906c41307c60d9c1a3879710061e32905c36906ea11523f4c7c10fd148261c3833f86520d5c19f52078246036c0ce51eb81b647aa901c0392405481604091d0a40700ec13e51eba3d602a228ec5010a39480610a8072a3ff085403851eb802a01728f1d0b90af5467e016919ea35300a48cf4c238652308a38dc7770e3501ee1c3806700f5467e442806ca32f19fc21e5195806a459a8c5c0351d09460620d8602a2f30034079470d805a1c3281cd039073a0e7c82f4f778252284a74fce9f021a480274fce9f020e3dda8b1c74f0e5d1dbe12f877d0edd1cae401872aa2bb457408581111eed45767e581031f4543b601080aa8f6343b43d8513b83ce0112858c7170e3f200c38f4fad86560e127bcc329067d1ce601487389dbb25b44c186c712f51ece3d987e70f093a861fe843e9d233a8476e810b1d213a8608381131f593a3e33586b8987319fc2be4c37986e30ac3638c3899130884644474985e61d240a54e85819e01025c4cb89021a040c0888e8e97132e24089810b1d092e2675081071ef11fbe4698901047a23da3ecc35f06ba19fc3ec478b8bee15b428685ce87d718fc2f783ea8ee72a1453e86c715011d26133831686b7180c8a2832d07090b66184824282cb059416c839f073a0e5c1ca8dc31e963d447a7835b027604f477b874901fe041c0858e771e9246a41c784b90832115422c862507a21a3c1f586af09051d261cb839d1e9604ec77b812b04320d7c1ae874922763d223a4c397073a3d2c1cf8f510e92019c09e82191b860e541af838f024a12e48f286750afa1f743f38773235242c47a98179061647aa3a4c13b1dee04ac10c8b891ced0d6e16c839f072e3d441ce8f4b02ca0e541ad80ff0e9239dc033915f1e92042c8bc8ef68e9303fc08381131dee460c7a4435b85b20e5c7a78219073e3d441ce8f4b02ca0e541af835d0fde39dc8af8f490cfe15f43eb87dd10021f9c3a4878b0ee61ecc21e848f22c63bdc1ad919f060645728b1c067022e109407c915705423d4c18582da86b70e5c77b835b1ea60c2c8ae435b872e020471d8035073e3d441ce8f4b072a0d6c3549157090e0dfc1ef91630b9e13fc1a55163a32a3bda8afd18f23151fbe10c835f0fde44f47a447ef872a0d7c8c787ef1ea544ee33f915e97130d748b1475b8eee1d6a3f7c67922751f668cb857c8e73079c84c47358fde179a0b2c2d9072e05947a742dda40a03ca0b2c73502ca0b641cb835f06ba086439c83091e9219fc088857d0fba1f9c3b987b305ba0b6c21f825507861f64407c11b011e02b23ecc39724111f0e00b81be8eb3005c0de4739a40e0b6239ac16505b20e5c1af8e771e9244f47a741698f861cd20b2c7592406131416c83971e9e0b643ac91e324060c7490383090832019c247839706be08647a986790afa1f643ee88030fce1ce440787730dae4604095847502ca03fc0818ef7011e03ec150816882cb4604095848f05b6059490583f91711460603391ff01fe040c8c08ef6a3ff019c8ff82daa417047c904c2a31ded481e1cb8f0aa40b0034103520385b21d641ce8397096e3d2a8f1c39723c612dc18e8e771e9e3c2c0438f53021a0c2450c8679089e2a0a900c1031d19478e1ce83971e951d6616c839d072e0d7c3ac831d23c6019c1c78f4b1e9e3c2c7a9841904320c2433c857d0fba1f9c3b991eb01fe040c22c84551dee1894047868f0cce03ea8f5c39d072e3d2c20c839f1ea236fc6e1838f00ce0e5416d82a1054647ac77b51ff85420a8c77b811f01f147ae08f8b91112603ec22a8385012e18948a251e3872e0d7c73b8f4f1e163d4c10d8679221245ea8dbc10322b91f7e194834d18451d6616c83971e9e0b641cf839d072e0e543ac8dc31e963d4420c86a9231e120c06291a88eb30d7c10c87590afa1f7c3e0872505b20e5c73b917b1e151d6616c839f073a0e5c1ca86750eb20e3c8db47598cea0b641cf839d072e0e543ac91b79b863d2c7a8841923c5412619491ea8eb319d410c839f073a0e5c1ca836f070e3d2c73b8f511e163cb4354810d00e241243928f4d0f8217543ac91b6a3fb00b426b870ca3f712a421d51f9819e01128fbc101025a12740678162a3eb10ec8f9d1ab0f4547c63ec88030f4546de38391b70b9547be0168047a2ee01ba022c047000201128f6c0672161450685284d7228147ae1eb8342a3d30ca41a151338e461cec0b5504986be00b4852908500e51cde31f91328e5318fc06283ea8553093c15442d985b23cea393c72910021cda16cc2d90e4e41228f2c41911651c9e1cc87271e7d1cf63bb873c8e4f1c9c1c7839b05b219d41ca841923ca3d0a898c63f2261475e8658672a28b15b42b58602a25b19ec820472785b21c9c824cf430cfe3cf27cfc30902cd1c9e16c91d70e4e47a479d867506b60e6476490490cf2413425e9145083e3e7c091845d07860f5c896900ea28b19d48a251e98cea106425c914582461162393d1d706da) (ReplayFast.packedGroup 6 0x12dc2415341824e01fa99fc3db243d4cf6212933b8236471a99bc4b3266e3a1299cc029021e01b28c5c3970966462c99bc71b0751120e1d18482a39b1d2c38f8559042a1e5c0378407000a473407d533586ce4cce8508438a663045409d91c6a65f18e42a552938b4a167c3319292a65b1a2425e845906fe166a995c5690ace0f54994c3cf0c054c9e25683a8a64b1e841d3471b8e361eaa8b4d16906914c8e3448452a41313e490453218f1e1e9298fd1f308814c762bd931ba3e2204a98cca03262f1ea41d5531580524c4e409880900dd4c462068796a2d3145c84c40df81be45a2987c4b708b145061929140a61b0054031530b884a052a984c1bb015d48860159220a60f15942e552ff84124bfa982c03f25ef308c97b9048a60707dc0f990712603023413e5215a42a1e5297fd10308b54bf61ab907aa5f70aa43378384a5b7083c96d52f9802a02aa97bc4f306ad4bd620691fa8f331e3c3cc51cf8056473a407c80f0376122a979c5590f2d4a1e1a69286a5e31aa42e252ef98460f5c09392df23d94bb62ac820f04054bae2ac8202a5d303ec95780f6a5cf0a1432342fb8cda0bec35b52e585f203ea971c4f303814b861f18d2aa3f70f248fd52438e420f0c92152df80ae02a296ec0c507d9484606f9210a5b7156485252d988264b5e1d0876ca5ab0f0430152d3a52e01ca968c3d125294b3e004909682c70fcc0b152cd877e468a928c3c3092e4942965c11d2593023c07d52c7870a03ec33782a8a58b0f941e052c389e64122960c1b3004d4afe096841301dd47661cf91d8a57b037c90152bb802e070295cd145213514862e585210b9d455e08e9156a56f01a41c685650ba20e8c84d832d24e94ad62aa857aa567159484dc06921354ac622d80fb255f0be43f352ada52e01b2955c21505194aa624a8438a54f0e4410f807ea54b1a2445b52838c424a0a951c0fb02f64a8622c81390fcd4a6e1f1929aa53f029c31680a8a53b12f422c529b873e14041a2529980de4a5e8958334a52b15a4949c5670c054a461f18346a51f08342af9175251b1e0c3cf51678ba215942779166a51713b4824528986520e241c251cf866601041e191cea50f0e242768f78a50b145c1a4526187124982941c2930ca14a0604883c0a4d700840df5195a4d646528b3c4e524e942c68ba90b122cd49fe38f927d841a01ba93dc6850c0549e62138602a4ef1f3c3e084daa4eb0e342cd8fad8d161a148c08fad0c0549ce0df8021015149c617b87e6a4df157c3b64739a4d61ce2936c20d22e949ae8589174a4d313e482447e583ee01723f1c5ad0fc61f943a5878f212e00241a452678d0e180a932c38d24c71a242cd526189f23de2845d08b212d497e38e807286970fcc1a5525d89f247a235ec2fb0cda1af288dc4eb22351f1e266850a8bcf136c3e385e6a4b71b64348525986d20ddc2cf52578fa21daa92ac0a50389494e2b285d10b3d4946204843a81b3038406c5235881248d2927c78300d949368488348a49713bc2cf52498f7e1e4227ac38909ea168c31291e8a48f18943484715a1221c52922c1fb00b9490e85b833289071aa42415241817e030c013523f871642fa91ec50309b2489a91dc6770b0148e600a805ea46f020485f5235892210ea84dc3a3213548ce33b857ca2bf0e8c8af5231a45a080a917d20300b948b63a8879ea4570e2c3ea5229821201c2272c1a709c9489e39a87cea44b04548e35223805a48861e48332a43f0f4c301521d8afa486e1b2843ca43304548ab44e989d213ec3014805884a201290bc6a90e0d48563f485aca3fb421c20680f3001e1db28ecc501069147361508206a38f023c07b51af81b60172824c387209146a60168332a31f086c8ba40dd81aa037413e44e589ca14142684c3d845230f28abc08f0151453e1eb8387218e0d0c8f4841b083a13a4301511f8cda0bec15450738442284a81cc4b908320e8c2444c21870e3de234bc0690d2d2c4e2dd8c208f1717cc3c54b0f872e46a2409c39707550a3619291fc829f053c14648118ada46ba402c3a322ad200e1d191cc900318d458947f388022c3a3f8c63520e5140e31a850286670c941994337864a0cda198c32506610cd619283348c8f18c432346a18c661a82351c6330d451a7e319869e868b0c9c1a2434b864e0d2a1a4c32706911fae28a8d4084af091c12b4347864e0d1a3f3c24f238d1f2681c877d872e47623bbc3a3231d1d1e3be87468ea31ddc3a847318eee1cc23cbc8030f2d1f1e3f587c88e6b201439a47c1900a1f1a3dcc7c110251dd63e087748f5b1f9c408479d8fe61eb23c7c7f30f1d1db6400876c8f3720043dc45e78fe2179a1b3c79b06cd1e663cc83668f2f1e5c1b347958f3a0d9a3b6c79506cd097e3b6825e8ed71dac12f47678ece097a88cc639229d122e033848a8cab1bec32a510f8c7a447a296c63d0a5927ee1df89fa846b18ec11a50e3853a446286dc63d21b5148e29190e2a1c318f487050d18dd2443a860c63b2181433603490d0983b18e460e50ad8c7242b23a9c6390ea52c6631c8b18963b18f458e40f980d203e207ac06901e903ee03480fa81fb01a407e46b58c761ad2156c24f05591af631d86bc8d6f18ec35b40f780d203da1e0c32b078101fe033807e80f3019c03c46538c72194a327c6390c9d193631c864c867b))) (q (q (ReplayFast.packedGroup 6 0x23c07e496f87720f9a4a8c40925ad173626990488b8f17341bb85c6927b023c07a4929873a4a42240c38106f212040ba8488921b182428d88e78516191a424c8491315228e45b859a90f3150c0e04849921a2124473896f063a452487c81910316228c4a889bf10f20ae449e92831345239e48689d9127a4a0c0da89dd1252239a4ecc2af22f124a6033822113b2163c4f082b50d9e25447949439047a24a289fc2f7045d26ce30f85a4934710044ee490d921a262e00e81bf131644fc424498b909201644c5490d921a019c110490d93b2212403385d3010e08cc49489a313ba26cc4a8890d12de06440c589bf080221e2486c2b513c2163c48649b393ba2124034876321f2432c15690cf0e0a09cc2fc818d097621e41f483f91365268e4248067010a175c37c801d134650b458c81c0934726fc00e862113460702a21c543215d51063788299116d50fe22784c6a2f30b1c4a8917913c124360ff890ca87b0a8c77749a39316016c43c840107fa277460d89a2a877186c326543980d250aaa1bc2ff0d7550d632c86a0a8670bdc2e55431803a4a0c85781c0a2f301a486742058c3a3042100d0a9210e0814100836522f1229628c88a48ed31da44f7542f8c4250b23bcc2870ef207aaa16c2930ca546c68d88722a8570bdc86554298ab2442245ec46108ca22f2a13c32b276d50964238845004d508e0639130a8431b6445b541f85321b944fb50ab848a42ac038541d8c3e3042a0dc6ad027e1222a0ccc1d215e0192a0bc40d05464fbc8b18d3aa82b46ac21e5413a78601c2a08d1710485503e08780709d83085c760540d81b6018aa05c11f00fd502610b811300e1501e02f854500b95016409927fa4fe1e8aa01c029280301bc38f87a326ad3f9e7f380a6a7ff046c3ea53fd8e7a05aa9fdc37d0b9d1cbe185872e9a77157c69d53f98e3247e238dc0350e36204a8fec2a30abe47f29a8c67b26a24fde8f9843ca7eb0f8c55053f3983a2a4a213c08f244a109c86693f1a53e0f7405450998d96340a266c4cd0a113f9e06580448e371c6c0214715806a426438a91d88e5f19ec16d436384163f9a1b0c361001e0d8c9f782a30e5e1d3c10353ef8546042c0794137812604dc07b53ed82223e7a9f5c1f3034a06f29f4c08d01ae02aa9f3d0a300e14f9627b84e70c050ebe24983aea7c70e6c1cc9028a7c30a1412b53df84920b9c3b753dd834a484a8b4c02b0f461e843d2878121221c648b48334a7b70e6c1d653d9a17a061c95353998ab242ea2aec5550aba179a973c565071a4d6c74783848f2b4b9c9cc472d89de0e4410f925286cf156410982a306ce1e54396874f01e600349ba53d7861209129eac111092e10248cb53d3841e15641d693d1a3e215ea9e7c02b06653de61a68f78a79b132426b8557244e1fc29a4d3490fe14f2e01a8348a793086c037516f843645ba3d9c3330f6610e29e3c4ef0b39493e21e924f0f6d44e689c806ca647106425b9322a7174e2c03853c587160cf29e1c80910254f0610691eea77f01d411047618ec2095a9dec2a901f545de25a917726d94eee40a806ca77304049b653b7817a468a9dac27304c6038a3fbcd510fee095a9d9ca2507f6287a9d8c34926420eaa9d7c397275b12cc1d453ab81564ea601081c0a74f12841d452f9a5f201729d2c2b114c54e8e1c391e8989b11ec18086ba9893016c2a283568fe70fa43f94c3f94d229fc1578a74817702ec62c8c47055e313205dc0bb18920aec62040bb856a0b1c61f40b7817602dc01353a182460f5c056539f805601029cec02d00dd4e6e01a8db8a733135c19a53978ba64d7a956c4e32301483e853920f213134a601692ac961703040134a4f94a2293c1fa8a54960f2c1c6948b0907ea2c2a694c3f907ee34c2583cd29160e10046964ce385a60ae4671531789320ebe1cc83aea5cf21041d5512f86fe0db42e9859a9aa318349734bc98a322f226a7c02d225d352e31e863b0b892c46121816521be4c5a3f9cb110fe6352c1fb83f31aa1352e6a783fd1ab11fce1ff87f307f2352a980c0af015209349805395a406018a9c9cc171a72146c6a053918aaa0e6c3b6538f8aaa44f29c6c21b0af94e2e851843aa7131e8c1d5538787324e1622e87a32705117620483990f2d115e22b836d08b94e0e25283a8a703040410d8070a6ff42842205109a21201ca9bec11921994dee151879f0ea208129bcc3330f6610ea9bbc3910fa94dd62ac8206a6e700d41a35371894a0f241d4936f90820cca9b6c02d00d94dae8f983aca6d3072428b81eea6cf06f40df85350fd94d9635d86b504c617ac32845a58a8e2c622cec59d06de1692860c66108e643029b1c42501f10756013910b03aa09f23bcc7790621198e331866507090bae175869e9a7f14543f84d3b8452081269bc329070e0e12386c38f024a115236ec3250e191a3633086dd0d19306632c869e982b1b6c17f85bd0469304e69b8c19182a14546094d379a76146c28c8d369a7734fc28b8d3aa6c3429c85d90b706be1e941d5535f8aca16829aec6610d71470620491c0a6b710641d18384a6b30d7c2bd535787360eaa9aad1d926a74c84409535189560e9a9a7c5530cea16829a6c45508ba101c33a934b8eda1f5c2be53498342072c10147618e8a1d82972d2e5238d4d1e08c841f08a94d161bf8454a687) (ReplayFast.packedGroup 6 0x2e40cc557f86b22a42abec1131c7955ee93c80fcaaf30f0c9b7d36f075555de6a783c91eb5497ea418f4882cf0a8c083820124bd0406080812d02cd55d6016845308b20f0c07f912aa96b0474a5a54e5a9ca20f2ab9c02d262555c633a956caadf0f0cab6c4b92ab955ae24e94d682c70fbc0b15445892e5112ab4c2a30401559e25893c0aacb0e6424c820d1079558e1cc84991079467638f919caac3155485254af823252baaafc2ef0fcd55760918456a57f0e74a45471583ce1c5289cc10122724afaaadc32d034e009a5e0c51b17814afe08092be8f2b0e6ca42455d805a1e522adc55b0ab949fe93f9356aab30a3c13e555781220f72aaac4b90832200aaa9c2a31a75554609080a6a4630034918554fa2521602aa6c259015d552e8d1848ca9db1294a76932587364c92aa4d317264224a2aa3d1f1074d551631f863b090d54de10c9536aa8706d40575541aa2e0eaaa9fc67f021610f2a9ec41325e5540e1e484a5064a4c5c3d1950308b954ee98b944f8826513a3f2c7a5262d038607087e4aa730bc418c55378cfe15642bf5535866a42e42bf553386163f3a3d8c67f0f61522609594588e4f040ca44872729a554c639592beaa5f15541cf876caa5b15541cf8796aa571bfc18e5529a1be53da9a5c2190cfe4d2aa93ca7f1572549617a86baa5ff0e3c08f841f25fe01faa91c5552205548620492f2a94f0024a53537fa6fe1e12a8fc66f055911be096841308dd54760d78026a9130a8ca44551b8792129442055199026545e3d18781279e1e9438c87a121220e5c9b983f3273d5426a8487a32a2b1e04910551386a2153a881d34129f60824881551184324f5a8e7c035239d543e39a822489a3069c268550da17247562ac91d4aa17040c0b543b7876e489aa84c4a5076146ce18591b2a61f10649875507843219fca82c5550af9487610c867f02224872a81c3650f0246aca80c3310ae210e2a7fc8110c0553f63578672a9f70e3c093845aa9f30c24a7bc2290416090aa7ac51724ed4b2608d92c8a4ef132493b8502a9e72434a78c7d10ff953be39a87cf1001462e015918aa9831a5438141618612040ca6083fd02c153b62069390a9d70f7405554e98452297a049c093004d43d687a81eea9cf093412881c0a9cb0e5c1cc8feea9c7094c12680aaa2e30eac8b88240a9c30d3c54854df849a09442f885ff09fa0702046c0d7011a02a2a6ec5012959536e1a780628ecf07dc0f9827c844b08941138766a9b3134c84754d787c611b2a6ac23f04762ffa16cc21905b1476684891d8a6334c6496d54d3825a5302a68c3b7244e4d228dec4d70ab2083c8de800523c5533e3d487e9295953360a8908ea99710341b3c10b06cd46f696d91bd25d953262509104a98f0f0c19854c585ee08c2a56c55f2959530e5518057162d53060818f9ea97f086461c54bd8cf215f2847c20f211d52e620694b88f6305ac3d88440a97708a42d7534b8aaa4d2a8d9c2190cf246cc2be53d5a7aa1602a5cc1050875433605c80932199502e1c7940a82cf0c3c2518166a96f4e443d054b5883e116a869c50721a5458e1058103054634ec8b1948888db04b4209846ca7ab52d41225135a7aa19fc89a54b582a21d52a59c10306cd52c6047811b015152be20f80f8931710944c554ad845216b2a55c2f3062d52a608d893ca94f0a8c9ba53d1a7a24e9aa52c111092e4f543d88f9ea94704340b352cb883e4b2aa50c4af061a059aa4fc24d04a2070aa4ec98b0251526e0168109292e52668518072a92f1034084843c87730ee41ee512b80e644ac199549587360e5c730549387360e5c7e34fd9892612ac7ec5491869e018255fc369157d523e1cb9169806a45a2a46c3992917104c3b652d78812157c96b5489882604b4078548784a6093c07d40bf817e02e4053506b894212d48355485805a223aa41c3c91a9d46c603991b105ad49e6214927890830ccc42083b0a9030dfc2d1545187365142a3fc1a5037d51f601281bc86ef0da41bb85a2a65f18f4997519f821a467aa3dc33510820eba213c115084d47f608591fca82f082ca0b5479872e4c9a996c38d2659203e4079472a8ef00ac74253ef881a4fbaa18d0ad2861506e25d941a86c300441b05399841e4e628ccc21d23314f8630693e0900b04ec40248018a2e20028f1d1e306694d061c79340a8eb1bbc88c5473871647a22b5c0bd226113962b584e493f718fc4fd50e38c3a438a55fc3770b41092e124824b0abe081a542cabd150a1b3c55f54718756210419a546f883e046422c546d841a353aa35c2f1046d51a619a884126ad519e2178578a8cb1dfc9115463822a04e449e82ef032d518631584fca8bf036c90c5113a226171202fd20300bd517625c8454a8b713cc1a05459823a460a9cfc035273d4f2e1cb93caa8af12741f1839d08d9515627781bea8a70a7c328480984364c9c404940ea8a300b49b8544fa5e61e8aa26c099004d512e2228384a893082494954478786353a9d3c399274d5116204843c851b086c146542d870a471619591c4a7f3079c9fc8720a5630e3c093808f083e4ac499d53d380564dc2998c11b011e473a948c21f0b45497626993d29417282c1fc8aa0a2f3187c32650f9864e10241ce876c93c3109499849dd871247a24ecc035125126fe21d839926d5268e1c4925c9317)) (q (ReplayFast.packedGroup 6 0xbc417e819aac774324b1d8d798d9235e2b1dc6c11a3935e63678d78ac731b0c68956378d821b1c68a5635852a54e2b19c3d72561488e39090b72445515e26585e6a49324a49249456a53b1a2494e49bf892610244df563189a651ca8e4c7a302a21734847476d88324722036c02d064a10343b6871d00d94df609d937ca42f12ec90b562f86520d3c41d562d82a24752b15c4ad264e48763d191ab02a2487232dc4c7151515c626585710cb6179ab14c39b27054c8e1c69322899f075c267850ca437486c2bf562782425896040922aac471bec29a864ea9df0a6430e86fd0ca10a0e1418256a77b18d426494ee8beb023c90880690bd2180460f92030bea028c06b827d0ece06940e080270c5247122fac08f183e4a7c1ee83bb277917a62f485f48c0318042f883dcac432b2457d82b915e1587e3608a82ac3b5694557561b83fe29ba39bc6772285120e20c84830e6e1ddab0cc329070e4d6ab0bd2bb00c511de23b84710709585627c81beac270e3434493968ea30484044406d821201b2398c61f0ca10b76398875105b94d4e9a993caac1b0dbc1b682f505de19caadbd1ed02425842858c24d04a6036cadb4d8784da0984b0690b109de07f22ffcd870bfe36d2b08c5f10c02093412983dd015955469ab87a3111e1d2c989c005212d42c6128824d043e070a6e9c24d04a655426c3d0b11ba6361cb0884ef1b9d361e128824d29ce070c0ef8209043e584c6bd802d2626361ab09c02b0e3636e2b08c26d04c2144c0fe94e704da098428981fd04a2093c126960d037a02142c585952c1f29a453a82bb156d5836128824d043e06f2afdc4070e194fd608c95f2a2b315941c6935aa16317fc07a85f10c02093412980db014e538c09183dc9b4f02041c890be94cf29cc53382bb155926ce1c581170fa9215603880ff213d21365378a65055e29ea2ffcdd3216235f49438dcf250e17fc13684f9134649846d3805900a626cc28693f510aa213428a8848a16342c4afe8d92a21712c46ee50b1a736442c85881df1b4d442e10495fa9b4f094412684f9038103d68858d9322b236bc6d48dd3043658343d1871f00e24e0407f80f51b4d58368cd8da8ac1708a46ec56098a1a173ab03c3c9297157de1c484ed0b3545666d78da90612442c8ac826b04c20c5c04395ff0b1e29fa8accdaf221636a4b03826b04c20c5c18491591496240404595f7189d581e1058daea3bb25041578958a21736a48ee83911b5e09ac8858261062e087c10583092c0d47766d78db904a209341cb8dd307561e8c3d4815121be423ca8884d323b9581e033807d189e2404afb56058a6e244ab01c3091201442e136826f00ce580c01e910aac0709ac13083170112093c1268833105e0abc41b560180561c6aaffc24f049a298e5318a6d05762a0a65cc2c7056a32e2afec21f2bf5521e1b2843ea61700a444740f584d609bc127825301ea4c2ca4355fb84a2093427c81c2a5c7094412692e2abf3047caf94b7797220aec5bb55f7809a442aafac04901c557ce20f9486abe301d404355df81520a440565293871a4a4c345859ca10b421495a400b80164e42ae5c4d307860d028fed0870426572c8fe528d8222577a89cc41322720e84036800f251957be33a9142abdb13043835061a0b6125c8304c2189e63082ad0d31b2a095586269931ca98f4f9c22052ad89a6531a8ecd5a12ac200048ec87d69dcf04347738070963b13ac95640f1963a1334078531d8aaa4c72af5c7a526ad57a61ba845aabcf1b5c3d687a6a5fb134c97e55e586ae49823c7c78f13b1578e15080fc8f230e7c1f189d90d3a1e443df846a8f331e644ec55e1851607aaaefc67f0881473607f808f239957760008928abb7046c91553f58652442a3f2c4c127e91e3e3c787e4abb300049aa55d78bf21a3aae7c0bd07d94eb62628d669dcf1c7c9d647bda3e24ad2236c3e3025a11b420981030f761ef4395878f2b9e03ba642c55f25b1320e1cd83991dcd2fee6418bfb0a323212a16c6850d161614a1651158bde4452aeac419071a12dc3449574a0d712b48355053895e414a5c5cb8b17761b145de50d78be6435a861d0c318f9574e089810d1e19474e1e880910151305e6a08d3d0a32305a190c38d23a503c619081be81db03b4078800d06ca081a7bfc107021a3dfaae8c9e11dfd573e0038928ab9b158c2f355cb8546570aae4c2c716d5571e047811501f5571601090ed02fe02b2ae1c35d06be0b72a4cc49f1079517620c812328b947060168113293219ec8e055c1825a3bdaadfc3510aa156f66dc8dbb0c0556ee1bf845aa75b1e8c9d646978d2e471aadcc08f2b6f045405355b58d02180a2fac5f507b94af603092bd00c956ce94186510c3a0702ad8c2f50b9556be1268251037956b606b922eab57025c30154b5916e194430f845aa55f516496592af296955661269558ab53353c1fe883cab4f12cc41e55a58d321dcc36486cb155553062f485f30c765302ad1d2d90f413e8e08981071f4556862aa9140ab270454ac9548fa91e204aacfc7a926ad56761f380c8ab371fb40e055998c76171aacbc409087152dea5b9356ab2b0d9421c5593811e484aac8d2830381563e33c802d228556361cb83a6ab171b04681558987864862ac3c4b123dd4a662699298ab0b18e431d8708ab0708548ba5581833a) (q (ReplayFast.packedGroup 6 0x51341e0825b034e180a553c0ff0146115c033893d035e2a7c02480510faa2a2c51895cf08c644148ae4a9f84b60264126944d2ab60dec1be94272cc9293e07f806703a2293c1b58089007a28b403c4a4f81fe02243ea4a3980ce03fc0518a3923da4d0422a81af289a012483c4a3981fe074418e86f50de22ec444f82f3127a28e452780550111293e44f82f303a22ec407f893d063a1bc437a8a3900ce0264527807f06d62a64960804901112a6651a80570111293e0e8831d0dea1bc45d8889f05e603fc49e81bb1d4a28d251cc0ff0522019c3ea807906d606ec0da81af2cda28d69c98551173128ce72681071c5928ae089810b1d0d07465d8963b113e09d4179818b0626074494180db014628ac2408487146628d451c90e90bf2468a51cca9d146f0fec55d4a35858229c41fd8a76946728c424394270132028c01e92c123d20d445454a3186d20db42444a2b81fe24f45158e9126ee1a4c7c68a309457118c83a85ef0bf21a445158a3194e60b045564a2b9456119455e83fb153d28ae51883fb146d118e51a84631472118451941d1a50603fc051824d23da115c9058627232628ac0d781a723020c840e84a2b81fe028c905919308ae189c8f6928301b62a64190822103a31a3c51585f92b7641d423181d1149d118e2318465154d2a6607f80a308aa0e0401e944c913f0a4418b955901b62ec40ba8181127a063c0c583192c76028c44f95450c7218fc6cc8deb1b02378c1058bdb037606d458a81e71bda4cbc37a8de708ae2a646f44d99aa8a041c0858d9f1b9618fc8f684570d1236846cc822104322f6a6cfcd9f23da388a44fd5450c7218fc44f4f7f85e208ba0b3c21102cd227e44f8b27054637aa44cc89911553b7e15f8b4e97b31b1c5ec4bbd97722eec3608bbc96f71b345e8489f96f62e0c1fd8b7c913322641fd889e96ab0afc5aa4e939d26042c76f4f75821a041c7ba445586d60dec22a4e959efe3a52b37c32906a159b6a26805101c528b60d7944c945728ac15e8a2cab77294415e8a729f5f041c0898fae86df0dbcadd4b4d969a2dec15f8ba6946b2abc5508469146959aea2086fd08ad59a631c863b0e01408e0ff8b4a9fa713bc2a84f7d8cf619e48114b9997323df40858fd297930a8c1088b46973304440818fae92bb2e7c5bc82bf169522be5e78bc9168105be0b7891712ba0af44574b39967214645cc55b580a256d2b33c45b098d59961e086730c0558ee31d82f52ab1586604c8ab3aab614321c9c51915650ce62c48339072556d60c780e29a7b014401e47eb8fd634f2752c05720f135c66b889f09d2b3a540818ea4a38f2ce428d8b9ca00f036c1ac4d739156146c4434bc59796145c5a14b51978a2dfc15f8b509ae3146c4764c2f985e35cc6b84437886e10d44d04bb185220bbc5d8831699030fc44214bb182ea06041778bb1238e432a5d8c37506f63202598c2ef05512c9e5938b31175211a45de4b3188ca118c5d84b2796522c9c2308b30953312945548a1f15321bd421b9006aa630fbc4215007944e2a742198aac9dcb2a6c55183f115693b0610c8ec083a3074410b821d200d074675982191dc907360e881cca5f350bc857917925f1535e2069389064a4bca118c5bd04613a862068ea1292d1ef63de935699030db46405391843e06fa94bc02b252e45d296ec64d215a186c2cd5133a672043c89941cd839a009a1ded2dd13f60f9c1de80fca68b19a435a532582363bc2623c38d08321a2499184590786311a96bc32525ad138e2eb84e288834dac220531f895a4c7c9935085a10a01c2356c6ad05fa122297dc36f2689138e27192950d0e13ac2ce44e38b3e168427584e32b6911b61ce846ca4931274209812d073a535c92487bb000e54c290dc3db28e544de66682af1a2911d623a92dc885717f42fb842aa19346ac0a8921a9adf0a8c7ba4c318bfa17b41ee4c2f9ade30bc28a8c309adf146c28c8d6e9f6727ec01380c707d932ce1518fb29903432c154808f08524b1a63ac2dd0fc131be16e87b68287109499d92c902864bea623c0ff226d310609e813f0ecd2f7e9c8932497bb0bcc18c49d38f7a4f6a4ded1452c3126be08d92a6859f26bc4de82d5059e330a4dec9af18b20b4c62049af85920b341628c46919f071c11c81ea91830b4415f8cb2917b22f44e989af08d2230245ec8bd137a118c4674bdb97b631bc5ee846919012f6e63a8bdb08c22f7a63ac46308ca31d265ec2b105960b0c65e4d79ac7643246bc8d1eacb742f49538125011158ee34c963aac6f1b24b1b529d871a4a7295fc327257d434e0fa90d2a9930534a644fd9895a3f62407c11b101d588e25c965aaaab0a64b1149b3810226ca972c08f25c90a0e30c8282a59b04fcaaa40c181824b3270fc5ff1c3d598e2b78b10a79b13649e652c780d24b1ab30c6690709597e04792e50be9597635285c4a433447c2434177883e0f5ca2c90c702ee4862b2dc4190e191e4624d84130f2148e60329239036a029aa97c3272a5d596609f819288774dac21d51f5875a0f0c8fa56578a02533c4095655841a223ab29c34d230959461c884f90e5a0cfab27c21f2681593609092a680db157c036564b843e167ab24d113045d4e362aa938ca543516495092caac8f4a0c0535645879251b2b21c5bd05fe1adab20c01700c158fe1f68b06ac7b) (ReplayFast.packedGroup 6 0xdf42d1409986ee28c4a40848880930a4402480a30132189c138831701b605d418c86f50de21b7c0c5818f025e121c51891a328ba17e434a89a306a22a42097d5cf1dc9038e1fd885681330264148804904e20c5c0c583191762038c37d812f058229d2097c291009209c407183190df60a440248271062e062c55b40e381c604bc148804904e20c5c0c58bb114ee0a440248271062e062c0c78bb107f629ca097c09905820a440248271062e062c0c78aad01c60a440248271062e062c51b40e38522012413883170316028c54e80990522012413883171762028c0c582c114e1026604c8049052209c418b818b0302063c051812f143d0266148804904e20c6418b818103161bec511404f88421222024c0490a2650bc0248455013e02640e8804f01c60dc41b5813125822262098c1d10132027c024804f026234f451a41318522028c5d881d10132115404f80490262013c07181bb12ba56d422b833913b9013e289829b009e016c0d58895912a225c01340e38092115404f81d101c6226651a8b970903015c2404887910e2f145e14887910e2cf428a8b3e910f146428d8bbe81c7027c09880490a26074444f82752c762ec407190e1110e34f40d980a3153d221e45588a5110d1f1e1b993fa8903062c04540e38c5606ec2408a3902620124289809f03a2028c19e8b3921ce1f1c9cb831d01b6038a240c049013e07444ee81d1013e012450e9393115e028c8f481310092144c44f82752c762ec40518291090256d444c4a1d9ae6212244cc4cf153d12063809007063904c605181d1013e0124240813113ba2874289829b009e016c3f588992c3128760e8809f009204c44ee93931d4a288a4eec5130372438445741318092144c04f81d10dea0c7409885870bc104c605185130522036c0fe8a3506b227742f040498522012431381310de21942098c0490902115404f81d1113e09d41268131145a449404380a314392c9e277854a945b01242408131013e0744051831d0316287650f83fb143912060c786f7063904c60e8809f1772074404f8049014604bc0c5831d0dea2f3a097cb5d143901260988bb12c76227c0e88455168a04bc07180db00920c72071c09f0146074444f829101c641e41898ba680931c040d7809f0146115c0dd82f305be01242438b9d0902175c1104481a0d23b8c80296450cfe409c4ee906c809309d405195cf0902012454f42df88be573c593413185222d1422a809f03a2227c13a963b1762028c1268621035e194489280e30092458454f40498092014450d412f968a28b404f81d1113e0bcc7bf963b1762063c51c831d0d7e1bf45b080a305be06ec5e8813116fe2cac5e38ba317862e5409781b5167904c616f8bd10c1e2f3c5c08b2d17a604bc0da8b40825f092431881c70516239c3fa88070eca50d460c812f026208a47b94b45945a115404f81d11efe2ec45a884d3168a2d3c5a68a390b3a2d545a9857704223ad25a6c0a3169a2d1422b8b9916aa10c47588bc91f112d565c281ff16ad2d3e10580a31762074404f8b4d174a2d541fd8b4f14722d4a5d7ca2714521b045124ba596a6284c37d818b06392d4604f81d1113e2ec40518b51169a2e940c7831317324a0c1fd8b54974b06cc0518bb103a2027c0b7889f04ea58ec14880e3153e01444ae4b5597062d545ea4b4596b22d9415f8b44972b182c3088bd488ab027c22a4a158516071c0f74455942a11540c591ec88ab2854051831d172a59ac22a4b958dea28e422b4455852228540e8838f063a4d040dd91ed08aa028c5db84b70dee038c752845b00aa4e4c2a8841b1ebe41d47a083e31729115650a806701460a44247845523da4d040c581af2bea513250ac1d10146285404f92a70d261bdc37a8bb7174a285404f92a70d261bd437881d107f62f3a50ac1d10146285418e818f031606045d3ca1d25064eca5aec3fb1449293e36686c317ad285604f8ba71efe07445278a1500ae2d72527c1d1013e2e9c04c8baf0faa0dac04f8a4f14352ebeb1d81d1113e09d404f8ba717622ebc0338057009230f4a2681af204530f603380a3004a2a7a5d7cbaf00f2015c5bc4baf8146019c0d78a9f0092285a5d3c291049a227c13a912501c52e765ea8baf07e22e9a5cccb7d1dbe2eea59ccb3917392e5e5108a250a362842527c06700a2015c5278026962b082c75a4a2d813e28b254cc5130a1a304a51cc18f2a55283e50f8a0f08ca28a251ad1c7172d28b65d8889f05e624f20e8c89f05e62ec407f893d03a11fae3f58d3883a3028cb1d8f7f03a2063c18e86ff0dee28e404c86fd145a4d0407f806700fe01e41b5808900aa01249608a98945b028cb1d8f7f03a2063c18e86ff0dee28e444f8a2d052206ec0518bb12c763dfc0e8818f063a1bfc37b8a3900ce1bf444f8275035e06d451a95b5153d28b605180ff00ce0e3c22d93b506f61f540248a2c947303fc5c4836f1472172c58a926503760e342d04a3986d257a20e8c0ff113e0bcc7bf963b1762028c0e8831d127a28e45c4845725f6482c34486f50b962c561108e9504262c545cc8c3d1d0e04347b94b999d2e04347c04b158426040c0838e9b187a3a9a553c4992209293e0d78078947303fc51c8bb1113e0bcc0e882752c76293c553806701320bcc13a80a3049a01fc03c836b06da28c4b0680492b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x36a45e493971e2a3c2caec9468909703c45eb80f1178a39bc60c8f0506523c1c7898c3706163c5c61e8889047a23644258853188e20aa46cc30b1e2e0ca47838f1300ea3c2c0b28bb9237a0eac78a8f110f4617540a888a9059a4752444c37b0046208c03a8889059a0acc47888d925d2433a623c23309ae17547884c3d86523c1c78481df1e1630f4b008e32987b0ca478381fb1e22135c4c68059109530de1948f0706d6009403e890f037e135c78881fb011130665eb8f13041e3c12607c35313252f5e5e28e6f06d60df46d58da925222f245e3cf1706163c125e2cbc5041a3c125e2c3291e0e3c24ab98f0a81e303c47898bc71e0a0ca47838f09065a25944bb8bc512e214dc78884fd036e187446e897b25b62e7428c87d7000205949264bc581e23c4c4b2897706523c1c78484d71e2215042a2852b178a25ec46e89730b4e0a2c0e487f11e161f4c3a3951903dd2f4e1be832d06560dcc27885252cba180a078c0f1178f24041058f0481e32f1c0788bc4978f0dec1b583290656007c1b98dab1b5250b47868bc712ce18941ee4bc786520f2478340f181e239bc10483291e0e0dec1b5801f06e636ac6d48bc7285a520c7864bc98d021a1c8e24bc786523c1c1be836b12fe01ec2e9859b09a606ec49b82d31a5103c6078807a978b3c1478a823304522482078cf0906d60cac6d58da9043e138c9cb8f1101e23c54280897280f72f145e3807b1e2e3c14185831d0576252c12a86791e26009488f89830d8225dc4bd858b038223244b2407b9e2e2f1433d8f0d1e0a0c2c18e807b12964b2ca1e407b9e2e3c14185831d126e2f1c1048bc50cf63c3433c8f1306523c1c1bd836b065a0cac150821f1cde00b48d880ff08b60f6494189ff00f52f1e78b8f0506160c745e2867b1e1a240410693411cdd01ee03d897a86370bbc18d4bc59e2e3c1418e830b12fd15e61b28578977f102433b92a8977308a41cd820f07561e8c3d481510e96437c8ea8d3b056a090a5d8c39101124ffa5d3c66323112e96138826303f92e8e1049298973b156410791409733071c11e81ea972f46ac3cb934f08792e5621280f697031c7ca074b7f823a107ca2c92e502952dee25b8c468ae3183c2b84b61894a10ea5aec67f24420f249bf4b55a6661f725a9c559042630e25a8c20d262649f22bac40d0212129419383a90f461c7c8d5879700e215d4a4b4b4f805a04242069378969b19fc9274047841a00a40234b458aca13042638b3f8746174c8e5444d889a512a11ac2ff0cc24d7411a869122b21a3a59ec2990c9d2ce614c86fd0e612cb617a8e8e9657187ca2941cd839a018a585c6df0631031e0638b0a953f1bc418c40b7816e01223b0c6170ec207ba538d345221a16823dfc20b1a751e9e953838f09f2268c9958451252116a61e1963088d70f8c1b2835f09321e9c3df846b0b524c5c99083448f4f1e9c98b4a4587363a0251fc5ff1c050cde2698336947b112c1ee4a3b88920f723cfc55f073e1e7a38ac1851a39010e38a8e1f0426010a38ac56f165917c62ff8e148af717c4a824539981e30dc36286cf0da235aa128c0290e2901ee3608982808736fc12881df00f617fc2b785db0a7215140fd85ff0ade35f40218db5230a0884a4f404380564e6c02187192bd6376226fc7cf0f82137a129c30b048509466df825100f603d42ff856f0bb615ec09180f500f617fc2b782510bb615ec136826b049e093412993a11476374c8f6818b046e539c29b960b192632741578c96947701ec07a8855049a094c05683c3147635ec6a78d849477364c6a794031c2121561268253213d15ee07a857b147617fc7128da30ab244f22bdc5ff01ea215451d8d9d0af603fc54f9084947704842bd48558bfe1c5e2aa94bf0be3280cacf425180f637fc6fb85ff0aaa094450187a926ae37da2bdd2e32c21094654f857a80f721545958d871c3e29c46e7826104da2cac53881fd10aa094403d8d8b01ea17ec2f8824f29be47449158d8d0d2a045c33f91a11afd01ee42a8b2b14e2094403d85e104c209b40fe824f049a079c51d8a3d055e0aec51f86f5148901ee2fd85f1049e360c6fb80f526c237c4915807b022e37ec34a8de10cfe4682128cdaf04c209b40fe8251049a539c0de84d300ea35f40f38b39299a1c5a59cc24d04a63f9a595c8551b7e03d40408a7890ab2cac6c98dbf1b7203d4126825310261e8c38f88549657364c5958b2d8bfe36fa595cdbf14e236bc130826d03fa35f48c780290e4a223c54f8a0326b12a7e26994e6953b4c6c8474a79a47e56da538c5d10baa29c453c8e1f1b7e2a7c07a85fb0be237742ac8a9d0956371c1c781250d1e479254fcdcd1bba127c2ac8a9d87621e8c0a894bc94f336fc6c98d7d22ea1c7c3d1910b076129c62e885d514e207ec9718dbf1b7236d4ab98d9294e307ec97185fb0be21a3c538808101ea36fa538c26104d60c64adb80f51bee29c47104a6b94d60abc53c4a71861657fa51bc4b11e511d9617480b30ec928d65558aad0d822aba1c9c393156928c610782151d550cde0169147066d28b65db8b7b179d287e33991c4943b0bc418f49dd85ea1ae2455c2f50dca0c7a452c66b2139227e1b6836905e60bd4246489987020dec013445583e651fa1c1c7c300c10ce63668a2483a300b4a8d413186e20e0c2d1412f86d6) (ReplayFast.packedGroup 6 0x2df41698cec846318d411b8b67170a2b1459a82470c1a1b340e485190c8e1fd43b2823116b108de200875f15d9053e65d8b8305a633da03bc2e702661984334866b05ea1ba464890d1229243c418e818b02f20c6413f8191283e053c11b95250b7601dc1c284591f1a273211bc6610d5e18d42ee85df0ade162c289823716862cbc5e18b7315a20724264861710d61f2c26d423785820ae466a414f85ce0bd437490d1192243c418c8265026619ac33085f922920c740c5817904ce0644317952508be1adc23f8237029e1dbc16082b915ed1dbe56383f51591053e0a784010edd21ae05993de8edf0fe45d4414f8ede053c20083f917e11dbe0e481cb08022ffa35bd1a3090918be334866b0b7601dc1c28023014d0b9e17a86e921a23244878831904ca04cc2fb866b0cd218bc18e818b0322507c17385bb00ee1adc1c242e785ea1ba4648941f21a2452418e8191031605e418c911f04ca04cc2fb862f15fe1984a92845f046e0b9c5f28af518011ade4f489c3080221ea317c5b50a2104ce17a86e9192243448a4831d031605e488f8191283e04cc56642e785720aec5e6413385ea1ba464890d1229243c418e818b02f2447cb2186b700ee1ae418c827f0322507c09982e70b1625ac87e8ce1196a18bc562875f85a62c0a317c40119b911f65f68be908022b52173c5a705ce11f45f08bed17d620043e7875f27c111f60e486350b4e11f46778cbb1602326c4008247016618ba23ec47d196e1004576447d839218d42d3824708fa02cc2008ce719322004317c2e924ad11f60e486350b4e2bf4575886b10020ba42d987d308fa1dbc05a8af885cf2b6c6038401181104ce17a86e9192243448a490f1063a062c0bc96430d6e01dc2d386b908be0c6413f826703220534a0f863b00862b045618ad90b1e162c17391c50b6611f409942e78d721adc2c7858b029a2b0422f862f0b4e44c4099c1c915a60b9c124863515ae2b2c059825f02d204cc0738bab07ee2eca56cc6e905ea3244a0f90d122920c740a6819103160c6413f96430d6e1ae422f90f102f2169c5608ac300ee18ec021822122be178434984e515b216cc01291c509e21d3256cc1c905ce092431a845f0c7611f44528ad30c0a13c456b8acb01664372565cb2105a62b2a56bcaf305ce092431a80b304be05a409980e716da0fdc5b74ad3839218d440087d327be02cc05a8ad315dd01de03b859104412b4e40087cf0ebe185c12b4ac395a62b0c15c8b4295870ae4561840116752b4e5998ad9180a2ff40e5814e95832b045698be708022f8a560c2b916522cbc2008ac0959b1adc2da86b908be590c57f8acd17ea2b5c2008bf2959b2b346128c3308022b72566caf5159a0ae45e54acd96e20ae45664b7196e210045da4b71829e071c2008caa95eb32546678b7115ea071c0a74aff95fe33c42008ce899230a3c18c40d581aa0122647c537069d32368aa94aa83b317140ec85ca988f0e2427c859e987b34046a182b519bd1e262b285d10b890d6e1e883d906b5178e2eb86810b351386184810d2155137626e85e309c115fe3c4857e986f12acaa3923a983300b491193c897af1074331845a978f358c6b286cf1a21247694e85d712392ee60c6806297472ab455586cf14f9205624c8814963b16d438249538732127c40a494d8436223a491d0ad22f24e8a40ac8152791247658e932c866f0f0c19b48899ad635b43678d16909746041e791451a6d2046133826302951e263c48c590d82315a3c4c6c90d8a32322bfcc9118b61b3c64740fd883212dc241845280f701ec7898f05043203c418e857f06fa0dec196832b06e6008c6d58da910220c5c13882ef05e60bc407e8789287a3c54114891c90233c142bf807b1e2603c41948f071e120df4196832b06e636ac6d4826504c608bc3c48f1523b208a4788892d0a6e248a3c4c7890a1a172437485ce8f1313c4a7f457f804a03c43a6857f062d1d361478295038115fe2bf80f106f6008c17782f312a603f4a1e457f80f63c4c07883291e0e0dec012802309ae3c442bf874d03820a3c782831705de0bcc17880fd287a247411489590baa3c523a6c3291e0e01ec78984d71e2203c41be837b06e6008c14a8f05062e0bbc17982f505e203f4a1e891d129a08a42a285cb1e2915fe18e80f080f70ca4783807b1cde00b47848f0b072e1d34269857f025e0824447457f81e236ac6d4857e8e9b0ca4783878900f7087c0788dab1b5201ec2bfcbc9063901ee1b5832b1b5636a403d812f09c6134c4448f1081e303c44258bb90afe39bc1948f07005a2e8a2bfc20909a60ca4783821f1e2615648f18209043e3c4c782830b1e2e15fc0dd81b706523c1c0118dab1b521d348e284f10c523c4405691bd00ea08f4411474d86523c1c0028f1309a60dec19683730bd613f4408874d216e0cc41e183c929f63c32408d09725d63c5411188108aff0ca4783855909a60dec196832b1b5636a433a86232a6a15fc30180030fae199c341908725923c349f78eee9773212c26983291e0e03c45dc87899cde00b419a87890f0649f47824bb986d601f45dc8bc71e263c14107960512092f1e78983291e0e3c241968f1109fa4314315947d03be2f1c719802b241d2f1e0118bc580aa02aa5dcc4d309de3c444448bc691b300aca38488986523c1c784836b1b56)) (q (ReplayFast.packedGroup 6 0x14342da826504e2279418c86c912e10566289832d03ba208c5658159109e14242da807b17fb0ca41a78c8a909f0ca44f4851b13ae323c4c741599596208c0ee851300f62ff44f48bed13d623ac36086cd052a27b44e181590322213a5fec32d0a120cb488785b511de23c436088f29597144c1968acb0a1a099440e4acb8a26208c0128acb0b1e161c86c81be9597144c0ee807b13d62b2c4f686c50ea625ca565c1dd13d6208c289837d06d62b2c4b9847d0b4601dc4274acb80f60cac36889c3183a45e443d89a507e626d44c6c47307cd208e28981dd065a279c286826517fa208a487cbff13e107760ee851306fa0dac96e81dd104727c4322807a83bb144c03d8025008607744118acb025e070c86c8627121e30144c685150d922794612c63b0cc24712602c97b0a2a25c2487c1dd1596208c289812f21b2243c27f8ac518492b2e41181dd09fe144c03d858f131a14544f186cf0bbe2b144b8498d90460774289898d180a325c42b4ac5ac6a43443e3490f922a14544874a1d95960a5450e85ce931b510c411c1dd0a260ca44118517069e2632411c51306520d3c46f41dd8b1631b460488230a2607742ef46b180ae02aa0eec4f70b1613fc6368c0917ea161c021807b065a00941958019158a1f1c0ee863b13fe4f943588bcd110a14640ff895a8d631ac4357832b28fa0064011828f2c7604cc0ac81792b3910c621888a099333f745f9c20d1d6d2b16636858b28fa30242c3807b0b7a2b145e6851913fa2fcc5004c6d8b0e01ec8718c6d1932144c64b90d117c531b627b8c6d21c6161c2c584ff065a0cac64d87c713fe209c64ec82b03fe20ca64dc07b0b7a217c42d86c110ad3266289807b1916325e1948c9580b20d4a649c85b10ae1b3c41b4c8b932e266c360899c98db144c2ef4c33865238042808e12910b22144904c2584162fc61948fe90a023f725e6cbf111e1208e5e68822981300949b34c0786523cca602c98d0a2a265a600c9f113ce2ffe28c88ec97fb0df41b587330c9e18742cd4bed97da27aa5fac915122214644694bf38d8a25ea5f8c8dd0d9e23ba5f6c9e90d9e25ca5f1c965132e1b3c4cd4be193ea27c4367897696ef2ddc4e44b7d90b6061c4e84b7793ea1b344f84b7393f21b244f84b5993f21b144fa4ae18a76264a03dc32900f62ddc7618b7316b23f0c0868ae1203d2dde5be8b7717c62f8403d837d06d63bac9258b7300f62d645bb8be1004a022c41d85450a6e06fa5bbcb7300f62ddc7178ee917da523c76d4be397e23ca4107807b16b22f8c7544bf19e52086c5f08b7300f62d645f84bed96b23f2403d8bed1da12fc6045882696e72dcc7a34bed95ba2f8e7948be116b22fb25b9cf5317c62dcc5f083971e52083448288272b52015c4334bed863a580a5f5c99717d30fd44c34be790de10044cb4be58656215c20083f5102e4edc4214be380f63a0a5f0c07b1d063d1c1048b73273a1c7c3d188131ea52f3628c88569797189c0e04bc3847e264c29f88ec976b24dc480c2bb129501ee03d8f2891f323e448082b7126d23e615882af11f12ece04f882e80f72d6403d8f16975318f413a82790c76454a03dcba900f617842ee85a716b20c2418e896521fa1514295854112e223744b9897b175753cc4004ba996b20c741848837254e01d45d0c20b120101ee5ac807b16b20c741848976970b0df41b584ef2c952d665c28b5917420204194835113252e165ac8ba116e63d1c7948f530102391ca478f6b00560e5c6ed83230e360eac9a9936f28e2077c3d187a10c2a05448488b8526e63dbc2ee83b325e647542d3865d27792e865be8e82970b009427793909707084498a4b7d96e62dde0168f291ea650147a34b7386523ce25b8c3e3136d2d665ac8b6f86522db61a8883a96b358bc00c80db24892d0e194834e967725fc4a282af12bd2cd64c3942710dd26ae4d089ab16670cac20083f510e24edc4cf40e381c65092597c3f107fe21ca594c3290656008c06d93f09643224c4a582c112fd2c3e01c91a2961b2ddc15782c717092c0e2f795d6960304ec9b1446d893a11b257fc453014a116257ec0af2aae029a57cc4ef1cf92bde871936695eb00aca3d4af383b243842e24aef8c7a18e460b4aed8de22cf2575c42327c92b867618e57161e405a56ec2171e512b6e6438c8b0d8e31ea56cc30b18a92b5e138850d22252b560ed850c95a74f1483d83c309a6553c21f4ad182a246ac25586772b2a48ca566c6610c361b643474acb852a0562563c6f5158b0a3ca9c4ac38316470a560c6670d29273e57083fd080231b2442c9310d9e24ba148c1f700ca590414881bc812701a401c809290d71dd416d40bd817a02e4246476f869a14323afc2ef06311ade0918ff68cd30ff46a7417182e2021a317c5f91a0e351c3178d490cd22e8415982c519ca331c33386271a8a1bcc4e746699a8e341c2fc862f1a92113c6a286f30ff518be16682c71742331c04f862f161917e66a38669198e34d42fc8d3507f6028c69346699a8e34d468382c5174210041fd8b0d0142349a317c0a507fe349a2fcc401161911fe0c091c288fb1874aaa42e7910a01c211bc61f167908c63a98b06829f434c13e41338316424a03bc2f50dd2324418e8319283e43448a48191031605e4132827f223e04cc33082e700ee053c23e8231196e) (q (ReplayFast.packedGroup 6 0x1484097807b0652231c0c4836b06f6116c59c892193e227e436089f481cf039c290812f00f60ca434988c79efa27d2073c31d02461484429831d0a4204bc03d837b0652008c0bc818b244a029c94f824d21ca27244548959118e039c7cb8de5238a19e44fa8661250627e436389f08f8f00943118bca8bb30bc4ad84521863a17640978521053214a4a0f95390f8e1772413c18b00c51486290807d025e0ca40ee8915104e062c0c888670802242a03ec36b00f9148609785dd0bb224843498927126205e40c58077207204bc2ee85d90656148413982f107d21f1c2958b068a4330141be802506e60c6411785210e9924c609789210d2647441104927865200640c88a39280e2db2490c12f00f60dac490882b00ee42fc110492186523cd40c8867910b521a623d89f28e230cb456345d9825e21a41948f350e22176449385bd2a720a6449889211fca08641108826924304bc38888690bb2249c2de9539053224c4490832d180a1434194822103ba2fd2498c31d00f60dac3ea91d122961a4c4154927825e21a4388837d06e617641968c050a1a173c17a831906523cd403d80250cf2216c330896b0e992486196910f158a1762434c8530e2304bc194831d0bc21c440408c0e8e231c4409782208e2304bc2f0812f06d60ca48a4891300fe077212ec91313b615dc4fa42579ae2276a0eeca311e69056614780a6825f0ca40ac8f3304ae174411981dd0e22095c2e8812f00f60ca44118931125e1b043668933124e0bd4a928473124a21a412e831e90d30a5c427c3f910d120ae415884f13aa1b044e8484f8d8e1b34502482b93fa280436189cc84bb0ca41198823126224bc41586cd0322249a0eec25703ba077c12e47cbaa521ea212ec58f04b91c46097829903ba077c01295b28b73150441d425786fa0dac12b854f89de166a13fc87f07fe26a212bc1dd03be095c12e407d80fe061403e4257825e51040978c0503ba077c2ca81590ade0cb41b9854b0a9e144498382f12a72324413f894113b6185c26e87cb0e22095a2a7c1dd03be1654997812f06fa0dac196801f06e6008c17a866119220c6413082971f5a491c055452d8a82259212ec02528a904be09782ff174204bc296825d043e07740ac856f00f606ec4b884dd0f961d1c2dc89210a9e25ec50a803f109d153e1be852d06d609740dd859b0fda14a42a745b982b215bc097825d037625c426e87c50f9a0df4296836b0b3607742dc89731002169c2ef854f825e09740dd897103ba05642b784dd12e61f2c3a381df06524a0c4bd854f05164da401f83508b730cb42dc90768a5b04bc51d425d83ba077c01290f303ba077c03d837d06d600940e0852d0b164b745f041f185463e420f6c1f104ba07b2570c025037d0bfe1948f18825f056403d832906060bfc5708fe5050e04ba47bc53b13350a1e5b988f6825f0ca45708fdd05fe0df41b5812f04123f7c9488eab262a07740ef802503822b8417f8159050e15bc0f8874125061f0460a84dd13c5305603d86cf056a2e164fb911f12b52dce29b853517c52b86185807a91ef2b845f048f38da21b4c4fe486598da27f436989d08ea3008c05542ff82b201ec19482ff06163f9217fc07b06520bfc3a8824d0c4e21948e286610cce23cc158895b0d922582479c8f3122a163c4f848f38d9223dc48d4865861637ca3a8c1dd03be14b22e1c3f1136114b601284ef0381077643281dd05ff186c31c837d06d60cb4194832b003e0dcc01188b7250644641308fad29d5077629688650ea2077403d837d06d60cb4194832b16e623cc60a85c305fe167c2a5935d24e206d45c286d3139211cc4db83f111ae26a25c2c95b055e250a479c07b03ba14b45b98b8511e623bc2a2899691e71b24479854513392e161be836b0b3e23dc4f84b738a5a219403d858716e621940ee856f06520cac31d8661147e446a296c52d03ba23744bb854512c928ee2c7897691af189451d48658a5a077403d886511ad27de50086c513f9235e29681dd00f62f34476854111bd1d460ee875111ae0ca447685d1104523de36786c9140a163c4fc48e397c215145f148239e6e08a478c475183ba07ec1b58823043e01f43a8807e904707ec471882291cb0c2c1868fb491c707ec2a2808510752196277837d06d6166c2a2854317c5213e0428c928a5b077403d837d06f60dac195884f052a14b418c827504d60bd417786732236166c2a28543191514b6427829503ba0c6417882f505de0c742968b8503f6208e04288528a5b0cb419485d10b1e14b443289111236208c47b486583f632740c292a70109213e012884f11da163c2c381be909f077403d88f111da174442788ef0d821b3447988e505ea1aec23988e313ee0a5c1fc8864909f077447685290532213c18c4c09a1c63022636c6cf0da227325ffc8810d9e21b2565c3f112d12796106857e909f23ac19482f105ea235c47987c7104716ac79b41dd980e056628981dd10462b2c0ac858f0b0e213c196802513d2443c0df484f904605642c3858f00860774289837d06d60cb4012801f06e6213c28d89e50c7619847d690e903852b1e2da850893cb161c2c7807b17fe1b244f28c6d158e1f1c2ef4ac7804a2b1c0e14c6d865a1434602c26521652ffe19689ed221e23ca4f2c32d12e6443c46e484f8b0e01ec19689d70a12) (ReplayFast.packedGroup 6 0x20ac1478475063d136e1be837b04ea0bbc50f44758322216a1d9c0b100f61a6449083b308ea1514645447580f602c434c8bfc876702c403d869917fa23c405889fd128a1834142807b0d32248419485130766278c645852b13d60d44264803f26d21cfc3a087cd0f82200426d85a70ade17721d9c0b100f61a644908537191502c603d8287016211d40ab89a9250614a44a286190ea653bc28983b3133514a603d80b108ea055c4d48611050e1d4ca77851313260ece297807b13ea18cc32c894113b6279c12384c90a52509c4db83b30e261f1433c84da8a530f0c3a8447593ea1b0c4e440b1850e19544cd82870caa01ec36180b105db26240ab8984816301ec36182870c660cac4c487530a52150c4c788df03924a0c49c8247050214d44c391a3284e11d4058886f11760a0c176908c8a6b01ec361898907e628e44374287830625dc4798964830701ec0c186990d8a0a1c5ac88f31335060e181807b0306281429a8be113fa21a44f187d30a2614543888bec8fa7060c502807b0a6a0c0c4fe828910d2278c5f18be1065221942de8879110a1f4c3a3834f0a8a2e645e648658306281403d853510ca27f444889bb05f6257c1fc83f1110626b405182af128921e65f085a70b7a16d44428bed03961fc2434c07b060614d45f1853500f60c0c5f08329191d14d60c18535133614ec5a14535830614d44fa415780462cac39887c702ad14d60c185350a82266a29ac1830fda266c464852d804a07020ffc54122f1060e166818300f61b440ff852d288621e443489c10a6a302243cc07b0a5a15044c4486989a60094acd41ff859a21a416581fe90d3060c94182c7128107fe166818311e6225c166818311e607fc48295f1107514d62c585348f8f0ca4195844b10f107fe166818311e6061c41d418380f61b3c4568b8500f60c0c36787c717fe01ec434823310ca060c18181fe90d321940c1828706062f842de81ff910a215caf881ff12291f1e03d86cf0f8e232c0aa88650606215c0c380f08f8f01ec143886500f61b3c43482b512b507c61f9898682b323dc4bb40e783e2039c0ac80ff004602b459580a68a5b27d436889c883e34a0c073412f924e3b72073c0e70a5a01ec0f8897f025e231a296c15901fe01ec0f88865050e1f1c83f815900f607c444986cf0a59224e159895e8f8f0dec01180fb10d203da143c9f70d9e1b2450241f1850e1f1c097861d02b2039c03d8693049a189c612802301fe0dec07d86750652224c4c1894b0d8e3cd44b68449015225b407f836b065224c43ea818d03e225ac7c78f83072e2636aa391d492d70ca40818d6e92630ca44728f751d3a040c74448e5831a20da449c24d0c4e309436482b312c11f1e0ac80ff01ce01ec01180ad014e18942b587c70892224c36989271392238e31d866100864712449c96907ea25b23e3c15901fe008c056868d8c4a1486194832b07b90a1e0ac80ff01ce01ec011897b050e148422480ad02b2039c4bd812f0a5a187631389ca8a5b0acc4ad428781fe008c49389cd0c7619844988043238a1894891415981ce04bc03d837b065200940ac868d0a5a0a1c30e889311c6113c22889270cc21f1c4e6893112d623940e147c780f6039c0ac868d0a5a0a1c30e889311c6113c49386610c761b4c4e48043238a1f1c2a2898891c700945f088e316e60702449c12f065201ec14380e7131a0cb427e86231125263630e8025038614b43468159025e01ec1bd8329131a113c22888e591ca1c34110498d850e039c097807b112717845f0461d825e01ec1948f350cf21872446c32d0652518230ec07b050e04bc0ac868d0a5a26344464287825e009444982872b2214d619683290c3a14d427e42878a5a1a340ac812f00f60a1c2278acd11ed0a1e44980e7025e01ec1968329004a4a0c14381c09127510c44942878c3a0a1c27e498d80f6113c31390f7124d24ce4e489318da627c2493c92713aa1b244e649278da61b2c50048f793f21b2c4e448f3865215041a748b587fe21b2296c0e7025e01ec194852d116a25fa296c8f30d1a0564073844f08a225b44b3897701ce009429683fb12f64364acd452d81ce14b41fd897a91e71a340ac80e7025e01ec196832911e6113c311868f12da13f433089830d8e25dc29a897a91e7039c097807b12fe231e19488b58cf23cd2346c0e7025e1a3445a869312fd22d603d812f06523df2346c32900f604bc7be868c912723244c9489186562632346c12f0d261a340ac807b111b223419488e4911b23cc5be468d8a421a3243cc61f07b91a36097832d06521a3430e88f709f91a360129283038223244cd4521825e1a4a0acc159115a1484941888c8a43008c12a80a702b222b40128c1d28a6187443c88a882b305640738893025e01ec36786d30d9222c445088b50d1a189444d83ff10c6131c450818d10350566073889300f60dec01181590a4222b436986c9114222d4454863b2106198402180f7238a41fc3138891055e2232290c0e711260564097807b0a4222843658acd11691486073889302b251d4431844911360dec1b5832b296a099c8d183f31139056603d837b06d6008c458845b0d9e22b4595964681cf0c7407381890046148417a818f02b20c62290c31d01ce063c290812f0656231c34984b908920f9c4d4887f07e626da463c31d01ce)))) (q (q (ReplayFast.packedGroup 6 0x2f9c4c483fb130a15ac5f446598d9601ec012801900461bb44cd82cd058e225449c809f10de02941fe89848a4307c4071852110760bd436f81331326010c32c8c24907714840f88989133a264c37a807b0d8e51044cb4521933602d429086e9132514864cd80b503e226243d38beb0df6264a0f8c1f113250bb6194832b0c5228f20f8c1f105da235c4cd42ed804a006401180b50dfe25941638939014a0b3444a41f183e2265c4c283f107fe2cd20f8c48f06561be417680b5133651d445b886f04ce468c0f840e390a6232c07185211075038e47880e28a43214c194834f00320d44a0394270a4120fe2c3853709f920ae196882a906f0934313860290670b0c47e482f8cc2186c92d481f8f4e1a343b54741a4e22562123c2a31f0d038e42980e300f6091c37687408a43215c640883e85632584158891a88a30b8c170896081c7038c290883708a2211a40dc93312ed1486123861b0a42211a40bc02d28511f5610c8f128b871c4c4d5942707f6170a32cc6250c361c4a32ac6090a2a191a290c0e3106e091c365885311c6217a228c6d310ad038e0718247107e1484051828f0cb2205c22886550632215c37b83f90f4e210a228c2470a420a3c32c885f01c620fc051885b08a2206c1b587d506f60cac1b9827305e64b94aa58195103e0fa422488691085148612380e3107e1894228881b004a0064011882f0a421124a1288f712020bbc15c88329203091c071883f0c4a01ec18c82610532309442b86c710bd216e12380e3107e1894228881b06d61f5442d48f79202091a42dc32d06560c7447b89050c06098442d490584d209d418b49018dea214a47bc37b0046199c34180fb171123ce30d8c2491e3091c46bc3290656235a472c6251849114612380e306520cac41f862508a20f7246fc32d0656300412b863d0b72188c86a45b9865a221428440e3804a006401180e30b72509442982470cc218ec196832b0086180c30d8be48b73091c07190c11086214c46583f110ad038e42f885301c616e442388cb10ae0ffc51c8816919723cc41d45b980f6091c363885710a616e424140e3848e009400c80230dee1bc407145ab93f216ac4f348c184f209b45e4485b84d60c5a3b0c9df0a32275a123c85b048e1d8400c8b6f00ba0184429942711821be437d8541285e232ca98893b058e25b2465c76100322dbc02e806110a623042a0941d107d230646088568a570ca4295834e918f0ca42eb834e918323043b08b6f004a008c00c942500ba509c1fa88429183091c42986ff106e216c3b0801916de017416682c71766206a45dc32917e23f9245cc8ef0a2a23a2455c329065618b41ee48a586fa0dac2cd81bb0b4122860e495e0912f00b4969489393ea250416389768e7f1cfc59d488586fa007c00c83730046076455985c48e7f1cfc5da48798c7218ec3814877817a26da436c9f113ce14544ed486988d23a42432c2291e391d863b088529057074c299850c903b099c13b81fc8e2726ac38983ff07fa2732389c8770e2622023b5c81d10e61dac438481d903a1dac1fb89a0903b26c41fe899e8fa71bec37487c18f4e1e7e3e0879f136210044dc47c190ee22041fa88728f4f0dec195837307ce468c06284888c27184c30389428f3f0fe41fb89cc8ed70fcc1f788768ec31d84b1742eb8b560baa3a0c0250032008c3a047618a8a20ea3a0cbe528491ca619587288307060c05a897e816302d40588a0485030a043b0473f858e0ad449a43b382160eca26dc2f509b51c4e1fd8b328bc715a42f147118416554a32cc2f5161519561498a9e8c630c9c3cf4619abfa1e9a308c63b114918361c892908a870b2c4604535873a55aa294c2991155120e30d8aec816b19d405a447b8aaa4f321d9d0a923f90ba625b8482855718e4a60429f864e54b2143c1112941091e05a885a82af0a3c0de40bd87f221fa05ac0b5017a0c7205ac28700f6060c05e897b0d9a25b4262818300f625ec366896d02ae24dc14282470162260c239847b12d222e448080b5030625ec318807b17c202c44c1832d065619b44ff82fb2c86169c2da888517da0ba40e5876b0fa234fc1f889710c52259a0abc32b065a02c40c18983053e27fc941897b00f61b344b6815707650a7e0c180bd250625ec03d86cd12da055c1bd836b0c5a599a0abc1830162260c052896712f6224456540bd830602f4155815712da25dc294829f12ca150440e452992ee21b429483fd12cd14a60ff896482af0aac0c180bd02ae02c44c1889112d223944b383f310d90aae05e80b1055609ac17a82ef09b6258431082bb128d0aae05e8299063102f603d82ab0d9a02c40c180bd130625b429489f308e625a41fc88e510d914a60c180bd00f60aac366896d0766061c41b43b383062c8205ec07b05561b3405880250032008c1d980bd10562ddca12807705aa242a05ec07b0d9a0ecc07f837b004605f40c880f710be0b0405e883287670ecc0c4819110350ece0128019004622840c29424863f0bbc64842ab8162060c4bd8a0105ea32444a1818312f60b4c456818510ad02f617a82aa8163060c03d8699016220ac05e86c112f60c740c88856817b01ec05886991056060c4bf89fd07660c7c4d680bd08eb0ffc44140bd86f60dcc0c78049017a131218fc69900f602c44908043030625fc1d9862d09b6) (ReplayFast.packedGroup 6 0x47141f386a706e61c1c0f8966f065203148c883dd0976021c03a808c81e3057c22880f1039211d441d807f0cb2279a228c07f016225da078c15f00f602c40c1883b08ea192403f861301e1057e03f88ec81e301fc43f807b107602c40c1847506fa0dcc0788451136e0fdc0f889c90a5e1b8c2e2823281e311d441d851300fe01ec05881830d7e1de44db815f02b60fcc4e480f10f8e26a232cc52f03e1184e196832b05c60b844fc89ff12b114861cb958d26420d2223ac07f00f602c40c185210e05114603f844b847a24b2078c8a900ff20ec03f854103e101fe19481f1069e038c0f8807b01620dec1b5832b00fe03c4225885707ce114404384c108b601d432c84750c2626b416589668c272cbc1f989b888a301ec058818301c6061c25e845088eb21c444083f110e5114619481f116520d42225c07f079903c603f83cd01e2038c0f882b102ae00940c395f1037d03c603f80e303e2008c07892df0d4103c603d80b1030612ec078837b06560dcc24293b7032d03c6071872902e61e7a03fc1f10562055c012807f1156070203fc1f110ae01ec05881830baa0cac23a8705091e12f422584b707ce114403f8f5104662194497884f124901fe071807b0162060c2eb83c30baa1f241b5808700fe08241d488410f461e8400280010e9642441bd802301e2040c30980fb05421a544948f630f7e3c8234ad3751e85184e77d89291de911d6071807b0162060c1bd836b0dce11640918127010d055e41d81570a6e07c20abc83b08ea055c290c07b0162060c0f8870b13e2215c448887688eb20ec03d80b10306055c381427f91da22844f3426b816201ec39f40b5875e4b5c3d040b184d6148405a81f10162215c3e9426b80f602c40f8827f004611d442d836b06fa01ec13f826b0c52166c0588475004a219c0e1426b80f609fc0588521016a09ac38082f50c76038c1bd836b06520cac1ee8459030a028434a91c50d4e0f9c3cf426b8a4202d4058827f00f6038c1be837b06d60ca419586390c3e1b9413583dd08b204740c2869523ae4712290c07b0a4227f44fa827f05321bec398452180f602c44e8832b0c2626ec9db85208c2702c403d83f513a11486200888288eb0dec1b58437814a116445540b184fe01ec1958b3903e2215c23a88ab086e27f444183f9137622441f384b7016110de13f8b39086e27c413f81f1065611d445580b5096e0f9c21b885710ed11d621b894100f609fc59c81f10652038c1a78475016a1afc309851303220b4c1688521050a1fda290c0e3115a57c448a447593ea10de07181912a5509fe290827f00f6188423a84370169188642b81f08a4309fc290852888eb11d44fe44378dd61c4a219c1cf0b9110c621889ad116210cc4e84431886e10c444d44db8046479c055427f89b601ec05886fd03e2215c37f827f13e111d623a89ac8b8759bc0f844db83e2038c429871300f6038c01180a9030a0a6401194e30156188426d83168a43038c011818b030a02a2234c32d10da443c12b43cd8656170c4d58713139a0fbc9db89b883db25cc159895482b31024248933482af14ec0f8412f80b207f203dc0e30652008c0f8884303da055c1e6807b025e05642a081ff06a61fb435843cd83da210c0f880e32cde015c1e68689103d0f360f8884303da14840ab846901c659bc02c861b0ec2539c434868307991d8619683290a7613f23a1c24f0cce21a2290c1f1065214841a845458ec2146c28b89e88557188c155452183e207b407180570dda15120abc52101c61d0c0ab86f522911d0e29080e3030a07c402c808882af1484071818503da210c0f88025063a1bc4043808900ea1d0c0ab83168e87038c02b846906f60cac1b9827305e612241f4879e8d430224071469584c20c5a290c1f10046148442b86950c72029c2b5868325051a560f681f110ae151642187c084d309a413a83188a4307c40718329108e07b4421881e88a3218c45683f911390f3602b881e83db07c4011885711ae02a407181ed00ea061c04342b18562038a0f6c02303da07c442b88d701510ac62a28c9685570cb4194883e83db1a340f88857014a148437b86ef111a148437786f70de61afc3468627014a113c071818703e2215c4218329004a0cac44a82ab15821a542288657069e0d442608513007e016422f88b5234609cc13b822f037e1fbc15886a110161fe43a181ed11de238414483cd0c8d22d622f8513004a1afc052824d037e2f4c11988b50fdf2f0c3f748b588a222d440586a1056122d63a181ed11de2cbc4704895849a0df41b58bc90b3e13bc0dc88df1bde0c246fe468d90be113c0f8885700461a34055488d92ce22d44bd486f81c60ca41a7835100b2152a434c6390c364712290c52101c520ce47c894b106624d2433d3bf01c5217e0f8802310b7215c053484383e20ca442188e504de0984898885728421804224879e90af038c429c329108d210e0f880e30652210c423c05706a1210e31d86610ad61d4241dcb4303e120de2c785e08bc713bc2f1481b911a51f2370c6ff0fa51966484886707e6241a135c26b09b511a640d870900f5119623288c308c222fa232c46508d226c22b5c32d065620da290c187287d0fee3118c2483e3264c021852103e215ac1fd86e111e6060a1fdc1f107f626222b5c9651312267432c83fb932e)) (q (ReplayFast.packedGroup 6 0x2ae0f880ab0a5601ec1948f1900fa03144f580ab03e201ec19480e301ce0dec1b5812f0dfe270c05888a708b210d4806901926a6394c02b87d2816301ec07386ff01c602c448881f100ea12043e9412f80fa031405580b103e20ac44758973047a24ac87d807d12e627ac03d80e70e0a0b340f8885710f6038c488807b0652229c03a818702e223140aa8fbd1f76504c74e40c5815601f4058891113d207c415888eb051601ec07386bf05561b6c37a86f313ae27b44e1890d0ffe1dec0628867114d03164b982e300f6039c35f815d062207b411e9271125502c60f882b1004a082429f81be815701f40f880ab1056279a055c0ab00fa07c406280b115c102ae058807b01ce0cb419483631036095c055812f1c1e51f412e85090b721a942b5412f80fa279a058c1f106520d3c071807d0b860164058852d018b14944f340b187f606ec0f8832910de0d4431e807b06523cac1cb81f101c6015c03e80c5091e0ea43d0909101620d12062c24d06f60dac1e680bd086d02ae03d832908d240aa03ec157018a02ac03e81f100f6039c35f837d06d60ca409781ef122a24640ee85a10372181c29b88d306a6072414588e7007e43d20f7c12f018a01ec073832903de174c2eb858b205a22ec80d807b06fa0ca49ab87a30e3e1d2c3068b511d7d07be05588a5018b02ac12684ff00f6039c1948157025e2f2470785d709de07740da854a8157055c055868d10be01ec07380e30d1211d40f58bc9018a56120f5c329051103160c289048157217c07f807d00f6039c071832903d601d40ab812f0156175c80d901128263afa055c0e310be055c09781f100f6039c1be836b0652008c2cd81ef1c1a383c1218057015618a417691c50e161c047f2911f0d4a1a9c0c2902d204e3f048b18f9525960312121c32906aa07c20f7c36b06fa153a0f5c15703e20df41b585a1056251f20abc07b0652055c79a412f83d601f427f81f1025e0ac42c58bf4825f07ac09781b7121d060e1be836b0c4a18a42cd415783e20ca40c18c8f09fe060c4f8807d122606ec0db890f11da07244a0807b01ce1afc6a887fd0e8a1fd440387cd050a134c13f81ef007e098433a85810fc21d6c121897702ae0abc3a0424389fe01ec07386bf06061b7c12189f90b560bac2f2850284c3250407189f511260b4c454818500ea022a0c1c261065207c41a882ff03e2038c02b826b00f6039c2ea81830ade01f41948165060a155418384510aae16bc34c870509fa25fc2bd83091f7a1514040913d1d71155e03d83290fd21ea49ab8f2c89fb19fc2b7816500f60ca427e8309059a15141738f0700f6039c0718329010212f475d454580f6039c1949019097a3ef227ec07b0652598c796445180f60ca4411430780f61b84073430584d601ec07385d5065201ec79b426b83d601ec603418388a219d40f5856f00fa13fc0f8807b01ce1afc27e826105621b6c37a818304d60594b3183ab060e0c143d187a902a2437c2be85810482155c40087cd0fa21fd440686550d3e280227ec07b01ce0df419483732036381480e85d50b8a1a9436f911f0ad647744bb44518cea01f42bd83fb80f60ca4796426189fe09821b1c1f1192e038a05ec07b01ce0ca41958625017a0f72144c601079909ae0f5828904d623ba144c07b01ce1afc144897117562372144c1cb00f6039c35f823d051223a432a94f10fe1098643781f080fb01f410481dd00f60ca4109836283d713fc0f8886d0a8a0ac445c41dd80f6039c1be836b065215bc2d1859f147e174c2eb8bc91866383a03ec20903e201ec073837d06d601f40ee807d04c2077c10481f100f6039c194832b05561a0448795af09de383c9f241dd918e168203ec07d041214fc4f8407d841209840ef947d2b5e14fc22881c900f6039c35f828b00fa1d1c3ff86470c16181c0ee83fb1352028c46b87c083bb082403d8329135a22ac9a081dc80fb08240ef881b0a7e01ec19481eb119e2f0c760892d12ee01f417891e684c3082413084fd0a7f07c41588537103513f60f880e311da14fc64b426184c208240f8807b01ce0df41b5832908ea1684476853f1c1a383c5e4447583e201ec46380e684c308240f8807b01ce1144463812f8a2601ec073837d06d60cb4195890f0b42188c0dc812f110a1b7c4ff8832825f01ec07388c10a2607c40718c331792098409744518a2608240f880e30652325440d444b821a47fa17fc07b05fd09ae11e897a830701ec07383291fca17547f44157889625da078c5ab1259031603d837d06d60cb4194901b204e3f0481084fd075e168410f8af90f4608245c040bd8d064712058c0bd13e101ee03d807f81c6170c02c81f080f71884058807b00fe060c0788707018a20ec23a864906d60df40ab859b10f20cac70f91c50d4e0f9c3b5832d00f602c40c1883b08ea1924195807f01e21c1c4ff836b06f60ca41ee8aff04d503c6062883b00f602c40c184750c9219041b5837d02ae01fc2cd832906560dcc24786e301e20f0c1ee84b703e214bc2e287c91e9e0ea43d2879d08063d0c1f18f6081e3188403f887f00fe26a41f980f082bf1a9c8d1826f238903c603d80b1030603141b5837d02ae01fc2cd832b079203c41f384b71eb103c603f89b6818b1884071815700fe01ec12e832b107602c40c1847501e2468c324887904de) (q (ReplayFast.packedGroup 6 0x11a600c92b288cf006423b446580324562230c0192581114600c92e6886f0064331443580324d6a0eac01903a910c600c92c68853006498143fb80324ae21fbc01921350fd600c85b287df006458943cd803241f21c2c01907090ede00c9070804f0064013437d81464aea1bdc34d21110dce7ec8fd486c30d84783436ba6ae0d9e3d183638e3e1d2c5a8436186560d561089572865b082c114855f0fc50cae0038e6e86530f241984323a6264dc2188cb891eed0c1e26785ce800f001c8f68f091e1a0e5c18381d31e250c1e00390bc85db43e43eb40079e0a3c2400382ed2c9e3c4c40987a30f420544193838f0ab2475433a86791e2e03f4787948d01723bba182c30b18a10bb678a82ed0faa0ac478942ed9e2a0e5c1d587a30e961c44777828b843e502a0f7c229000a4bb2003c00703de3c22100c3ab23e2541a003c9af0516001c78682ed1e11001e7828f0d1e12204c3d187710e561e84777810b287a082c9f7872f0402001c78b822300fa174c5a284ff0b8e129488f8cea85db3bbc1cb8327081a0d9c789428b85163c14a498f091dde0c9c786840d05da4d2c78942ed881a3f6c085867f07561e8c25294148517524c77780891e0a0a2c94382ed1f8e3f142af822904160bfea0b840d06c248c2176c3271e1a103478a855f045248542808f108517524c1458fc71f763f14388855f064a1034916428b9e1a082c085828b1e290bae979938885c719c415642cd8812124c21e42bd86c2532a158c2290aaa4d5cb3187a302a21d2c8b295048557175c93242a7a28248f419a428b8abe103415182dd0c610a2631e9598850b0d4441c427f8d522bca137c03f04d509b620c934284d702248f6426187f2147a12ed34107ae049c984904884af132426f9348849f0c2ca7b424d90264d4c3d187a102a21d2c848820f0ab2475484792f326924dcc32e860f09920eda121c67923a90896185824483e351c49b7861524ed07be7868f1303db060c40941eb8226465a0eec67f0afa1f64aa341db8e6a00c411241d7811242f20e9c3ab03071e8c0a88b5281af035c0244171803226020afc115127905760e9852721c1056e2b39289186102e6093934100ce107c05c41578d7e131205cc019011e4b2407b92e5029602e406182a7014d05568198491206904be6818cfb07ea33e2078c6c50d922aea073c93d244a10a459840e394ea288c15c8a68818b006417d915913e502f60628667017a2bea062cac9083a115c22c8019070e2c7c2fd85f310ea0b5416982cd15c62bc4582828f2c1a0274a8e920306a22c2205ecac905660b0415e8b05163e2b8c34282210d0647b458d80192292199c18e866510ea163c3fd85dd106e02f4040870d071e2e9c2db94412c4206d40dd90c72a2502f62c78220816314c48a640ab8032075c0ed802680ff006474796610d7101f61cb93b080f72ac428d8ab4804b4e4c8708c1680472c74385401f98f231dc28b8bf8803300640f8807b01ce0df41b583290656007c01186f9069e14ec2cd807d08be0f9c0128b712025009603e807b01ce006401186f906fa1b8c1b981f106520d3c29785c5091e0c8c01283e3202a402c4fc846717bd01f603d80e70032008c37c81f106520d3c32486fd10ae0cac43f807d0f8e0f7425b84bd1f7e25dc0ad88a880fb009403d80e70032008c37c81f110ae21fc1f989a8804b01ec073801900461be41be86e306e607c4194834f0a5e1714324801f0c720dec1958025234609bc13b91c50ce653140788f36804b0064011807b01ce1be44db402380fe00640f8807b01ce20ec2a08649004a008c4db89c907ee0fbc43f80a31351009600c863900f6039c19583e702be1e9a011c01903e2009429d81c0803f00640f8807b01ce1bc430d801f0b4a539c00c81f100f6039c37786d90f4e18e40718329017a211c3b5401f8032186c3a1863903e201ec07387610d0216542b58832803307c41be836b065202ac00f80190046166c292834e80470064055807b01ce0cb42e985d70a11006600f8019015607c403d80e70046231c3854023815607c403d80e7118e01f40f8885710f627a400c801f00f6039c381889107f226d200fc01900fa007c4b98023049a093c49f82af12a9008e03e801f0046270c055807b01ce1a1c1bd832906e62f24612863f22d627b44da84611c15008e03e801f13d202ac03d80e70ade0ca446b8a3f134a2f2431f83f11369007e055807b01ce15bc194863d147e2f2200cc0ab00f6039c00c86f70d12007c31e8022803f01ec07380190dbe01f44f680ab0d121bdc00f802383d62f2200fc07b01c60dec19483730c7e45ac4828e0b02f2119200cc0ab00f6039c1be836b01621ba42d0859b025e00640db8c00803302c41b5837d015601ec07386e90b36229406282f50c760cb400f80190046142455986a504da47140c1885f02aa038a097c0b106d60df4055807b01ce1ba42cd88a5018a0bd4375863b01c60dec19683291c1a04bc28486a5238a060c2299021086205560c2847f09b504be055807b01ce02c437488a505ea01f4071832d065627ac49f82d305762b0c4538955030a27fc0c184da818b02ac03e81f1065a0cac275852513fe27ac49f82bb12a902c60f88857015601ec07380b1114a175c41d40b1815601ec073837d06d6008c3a8883b0bae166c38082ed014d) (ReplayFast.packedGroup 6 0x4e149888e311c8e201471f4525849a1494191424d864614a4289824c8adb103433f91a48a8b19fcaca94be89d70e8c275452983da0f2a292c5a70a26095a1e5c38b0646019c71e8dc71b961e3c7aa84f323d213941d1921b07a6153c8a283c788460e12191c06b0a26060c2928323078e48dc1c88f6c864701ac2898183078e48dc1c883cb0a8a14941cb8f350242020403c8209246e0e4479293570f461d2c19143c78a4a0f1c29443cb8a4a01ac2898183079648dc1c88f58879714941e383cb1cd5151629283c700d6144c0c181212c4a14a61e58e428a4b14940f68f5a8a4f227c25f4525878e149c9ab87a30e960c9ca76806b0a26060c09085252c221c5c71a8db31de248dc040807906da08240b14527878e01ac2898183024238f478f808100f20824158452580d6144c0c181212c4a38f424582090aaa4d5c3d1815118710f1e2898525078e149c1cb852904ae4f4c7f44529aa324092293c52726ae1e8c3c0871724423c62293d3572a2e3cba1e3c52500d6144c0c1812109160824293806b03060e5c19382b1078d149e7ad85250a263c9c12bc257102514961e5806b0a26060c7b68035072e0c9c7ac93832a92157c3d18f61262257421e5c06b0a2659340c143c79e3e4e0c2af87a308ba4c4479089e11de107260e4935286fb0c243d5873d0f52437c25994f71caa3e640678544833f08e464f41838656060c0cf837d07960f1c73e84f3069a4a1c1a083c3095a0e5c3238e7e878f0f2c195837d0306067c1e38e7c89ff18ec047911f2af510be263831d0b8629f21e3c397264e1e8c8d583c7085e39ca194c4d3065110be25685aa878f39fc57c87a121221e8c3c08327085e36446ca8e731cf611742b195dd078d10be2e887a1212207ec2568397074639cc738937100020d2427f854b0f1214a43548e83098e149a1e5c183033e39f4195837d072e4c9c195837d095a060c0cf85a7072e0c9c3d187a10f4a46ac8488719085e364471393732796033c1f083cb008910be1be8183033e0e5c1958e271cfe462c2b285d11ce657dc4d18675078614921bec1831cf2067e195819f06fa10bc31f856d1e4518fe1cb93270f4646ac25684f328e60f0c946456d872e58aa296c397264e1e8c8d584ad2c0d10be0cf832b06fa0e5c99387a32356198a12bc327072e1e8c979855902a2423c8ea820f0cfa10bc3d090910f461e043a593cb279e095a0cfc32b033e3d5cb298e3d01123c7c1848813245612cc06787ab01fe4ff20cfc37d065614b407a8f2f0b4e0e5c1938dcb1b92371478f88130f461d2c10792f301d2101c77c816380ce046c04792c924224b94150920326ea067c01340e990261eac39e87a121221e8c3a58151072e0c9c2ac820f25e647548478415082e183c26a87350f9e4d241a48345001200049ba936f01d203ac0b1452d8a5a3cba126c5a7072e0c9c2b68e091c0e394c1268fe08adb546471e44eb884615b41c2437d872e0cac1be86670c7e3d9c2b292a709f2268c275860c8c7f12b41cb872d09e618fa333c32b06fa199c7b38f33254e51e407f87a3023646ac97a8efc8ccf1cb479a8f2528f21eac39e87a3235612b4318c1111f3e04ac1e491fb2972101c99d8efe86fb3d643968f568307060c318437b89e60d341a081fb010e0dec1be80648af315e42d4928c8307060c1954647a64e1e8c8d5928c8307191c1cb81828cc712b41cb962b251a0f2478c46479eb63c7c28fc51f26ad18c63188e7f1cfa18c41958e79095a3a040438e71046608a452e8a5f0bae131a31fd47307864c9c3d191ab2972594c77f80892bb518c6318863f06563da4a3c87a921be53e4791463f865618fc7b694790a3e3c9231fc32b09de191c31f4659895a3c6432ac51f0761191e2568397064e51e43d187a90c52437c95394f9264918fe27792a7095a0e5c19394790f4618a431bc11b1e0118c619584b31eb656343d490df29f23c7a205c96f0fc907c6aee9370839300ac1cb871b039207c21e5d2f30cfe04449468213081643241e593bc8af319fc2bc856a8c5346ac95380ff262210342a9843d0cea18321b7ce7b0a6a39b21adc35b06dd03b6395874b01d918861d1841922d60e3c03384350ada049c1ad92fa8c271e8c0a8835b2205182e2b292628c0f4d0482482092ac107be1e181ef06650a7e9a08209024e15541c78397064e4d3424783ad0f46054414f8601880e440a2dcc5b91845179625087268b870c241868f288b734a2c1ab45b38d8a2ae20c1c183264d16ae1e4928c8b4b54843d14581845e171a2bdd30d01ed15d61d283848ad719fc8c345578c6a18dc1a2454fa8e6486c90f45458612542a2a0c22925d914fe2b1879689d703fc1e184ea8a772ec4718452da31638f2295c3a3086e140a236cef308da3cc2293c30f1a211496088931e8a3f0c243e545038746352c27ed09d070913ae33a931e878f0cd41998615078e515a26fc111087a101c20683850746511477d432b86563c221b0c21100e10cae782832b06c20e5c27583ab239208341cb832709be3c32275c4eb24d23c4a275c20d072e574c17344df8aea204c1738eef239a1e8a00cc0192a39024e00c809289b700645eb448180322e9a226c019089911fe00c9240839b00640e640b7803202da063c019018d08d600c8234828700640a144778032513223ac0191f65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15640b480b31e4105a601a8397064e48320b1c07d000e049c8f6806702c60cac07a804502d205ac6d98ef11e32308c1eb904925de181c02b80911e4e02bc409862b0f4226f43cd85351e4105ae003804502c60cac03e934104120e5c1938db11b5a3bc42ac94b30546105c20a93af09661e8c3a5878126ea001400481a103460ccc29083c3053e0a9a0b4c16302d1011603e80451e49058e03e8007240a38d203ec00723da0e5c03e816307561e84848816b007e0224b1989e113b23cc20b5c00702c60e5c1d587a30e964ac41e883d925960a84afc963300fa4d04104838f02d636dc05c83fb1a763cda0b5d2051c6d058e0b1839702d6204c3d0909126e60f7c3d18151007e01f4003934104124bdc1cb83271de6156415891d50cf2522c79b8f3904da3cc20b5c163007e001c8f680890bfe01f4022800723da3cd46eb825d031a453a0b1c07d008a001c093838f072e0c9c0b1832b02d60eac3d1815103c604d48ea86750cf211b49878f38826b04d48f641e38f4605443d0832b000e0e5c1938559211e4bcc8ea84d3080e41248818e4929160df433c8f3105d2395a0b5c327072e001c022807d02c647b40b481351e6905a6135800682c748147188e431c6e1db41d5944f1c7d04d6611805704b901f6a8c807c816755e4b11407d800e049c1c7806700fa4814059841f0172023ca2c814325d2034623c84588167001c1c7807d240a03d41958045268208240938397064e02cc2ac88130f461e840a8874b25e6424496d908f23aa101c32e84d509b219d488184590786123c9b78005000215049ba8521068e092431a94d08167001c9a08209024e0e3c0338eff1bae0c242f28f6108324ebc3d1874b0ee21c448db8f6d0cea10d41d184eb06b501f600391ed024e0e3c044807d083e023c951945880fb001c1c78127008a47b40448397064e38c4721855910261e8c3d0815125e6522c8ea84071c7e19d44594045ac9e001e00380451e3e03447ac88130f52437c09a96270656544410c80b310261e8c3a581511b8e372c1cb832725e6423c203851702c601f4a538ef8826b0e2c40987a302a20934a6c833e81a3093412a4007808a001c79740b3849a3d5a022c007049a07b412a8045072e074c7924045849a001c12b81ed10261e8c0a891ab04aa0114b13832b095a15e425688130f561cf43d490df0f46044418493ed02d603440598309022237546e884ad2356082c9eb8b1103c6089c3b2825f0eba05a41308eff026a4944407426182221dc48d594b905460a0c16b404584aa0e2c19f84d310261e9438c87a121221ea43878397153a01147214255871609520f6cf1904c207b479a426190261e8c3b88397064e0e44953821f01fe048408d832b095a3bcc32c840d04160a8c79b8b970e5e174c79c404583ce01149b94257800e0934035818302424a9c7b38f330716122cb138f2304120cfc72084d3263a095a12ad2a7217a087c27c926113460cfc02c9254808b09840224007849a001c12a8f590a5a3d5a12ac007064601ac1cb8391246e0cac0c192a7217a087c07f811b1e3e3be41d583090f461ea43b890df29f2082c15191b71eb609142b882d70cea077c1e18255272e06f418e90ed00ae313a21ed3ef1dfd001e21e8323049a0e5c193854f06564c9c3d1878108ba0c8c003824d072e153c19593270f561cf43d191ab095a18c47924571872e0eac3d187a90f424dbc3c090df2122000419892850489117626b845d0661153e197832889bf036caa191ea887b0c8c197824d00d6060c194c12101b6020403c834f2471001e191806b072e0c9c1c89237000e060c25693270f4646ac3c092a7043e03fc08d83291de210343148b97087a134c33d83351e5200042e993551e4d0ca61cb8323072248dc00393270f464a9c08d91ab0f52437c25683292c0e153a194c397264e1e8c3c091ab095a0e44033856509be19d4194860c8a9f4a9ca7c86368a5b204c3d181510a53156410990a488bb05442964323864614a41268f5706470c8c22e8397291e38d498c8e428a775534980452d8ab2519c9794323849a0c8a22ec06b2c9a060c22e8529a91e38f213fc3a304fd1176035964d03060cac1cb932722d214b429d43cbac9a075a191c39727a63902126c06b0a26060c19192370722589c1268f3500d6144c0c18323246e0e441268397064e3d640f88f6113c23bfc20684a507521e8c3d091ab0f024c448488dd51ba2144c1cb83c926e20cc421c8001068e0f842b841f1875e1e84848839703e10c8e1e5824d0646169c39685130392390a1e5c39708ba0f2c9c18f2e87970e5c9c183ca88bb0934191845d0e5a3cd222ec323049a1e8484885ff00d6144c0c1812108b914161d184eb0a561a4428292f088bb0e2c03392a709e613946eb8e430a9e27642758f60849b14a40358513030604841268081246e589c1918397064e15641b680db10aa07ec92291eb002a00e401d94230bd2484490986970a4a4e2422e93111df514961b683690a4916ae25285448a5301ac2898183049a48dc1b683690102036c09088550646372c0fd924523d6508c00a802f007200ec90995491eaa1496359813f0919093612685290a4a38d41cb93d31e311496126806b0a26060c1918397064e0eac3d185250b55191e09b95928c7f12941e495008b5705442ac820f2466) (ReplayFast.packedGroup 6 0xc7453f413d81b604f207ec24f01fa3c6440987a1212202f41cb826f065602f41cb8217111e0b9c000810712523bcc20a8f3084df085c77340bf8aca0e341fb80be849f0d5405e418384220b9a0a7c20d290903f605e839701fa3cbc78c820d06f903f605e83972ae600b4106826e818700242a040bd818602f40038e81275e1ea486f94f91ce103a61ec92d08187060c06192c3000e03f473e40c3800e39cc06180e9072e0eac3d090910aae1e8c3c085a7017a001c1938d911cf6156412792f304260f8c494840f27a20d14000803709aa0a9a074c0c301fa169c05e8007072e39c41d587a30f521e843d2878121be424438c85571b2239cc16c822301d203f40038e7d1b2e060c20c80bd029a03d4a2c808f023a4b940a0814f239e389a0a7d2112406053a074c0e91cd9030e061857081fb030c0c180071cfe204c2ac87a30f4205442948e73070e03f473d92bf1cda0f5c95740fd8306001c0618e7f10261e8c0a885291ce60e1c2ac82130afa19d433c80fc828b0c7441a40c38306001c0618af9017a0534201831d0b86021c73e85d114fd030e05e814d0306001c0a280bf072e0eac3d0879b06dd02fe2b2838d00d2107c08e9459011e0e14972814b018602fc00c846125d20dda0a2c513029a11940a2808710a2174c741830f106a1d4c4164183800e02f40a6818306623a04289854e86630e5c0038e790662074c73f4331800e02f40a681831cf20e5c99387a3235612cc6cb851301ea021c198834f13460e241e183d307b652e473683fb081639ea198ca910ba6196a190c7e929b90b5e357878a849f104429f41f18d5e43a20f7c3752449072653a818719d502f605e82d70a6902f60e4856f05ae07c40f7832b000e0e5c6cb8d931ce6389c40987a30f421e04848812301b6474c1278e7b097204f474184b1064213941a484d309e251c41988603000211b405e434983f6144c3c089e11cda036c0918d911b2a39c42d38327080a0d1c1a483e1082d10162b7800106660f0c110927286430d3c2f08d2e849f001c40987a30f021e848488d911b2a0e5c19383e32a920d140008037066651c41e183c528be11eca468e6c83930b5c0f780070642093c2d380070a2607247394403871a174c305432183e2001c73f81ef0656101473d84190972100c19044058a5a001c19581ef0bfe07c473f838d0aca101427284ef03f61744997859b0d0a1a2c301809107a2048c8d34405800e0cac0f78e7109320f8c22f852d05ae07c42d38397069e39ccac695490f461e843d2802f000200dc3c090910f3a0cd419983450c2a0f0c93b8515080a032c031812323a602bc1f3942f036a082c639452186864e8c268932885af07c498281f1000e389c3ef8521000e39c46c98d970ade07c41c3834303de0cac73e88130f421e94848879d153a134c9d183cf05ae451473d84b9086a0ba42f08e8309622712290c1f1260a07c40f7832b000e093473f84f91346100c73d84991cfa0ec43d087a521221e7416b440388ca12e420a92cd05d239b48658e83054612c44a742d787860e5c22f83e3093225bc1a284030a2a19146aa84bd1d0507c616b800706560e5c73c84a507521e8c3958e7326e207c40018e7b13c24fbc73644178e9605442ac820f211e4bcc8ea93490c1e132420b922685af001c73c85211ce2001c19581ef1cf20e5c19383ab0f4605442ac820f270e48cc98882d71cf5148600381ef1cfe204c8f98565071213e44d183c30a4219d42cd85d30cf63a0a290c3890506129421c840d1cda11a473d42838926565a127ce7d291e39ca124c40d2a7d07be0038e810a42093c195800704924b0c2f28e71258615c40fd8007072e0eac3d181511ce653641cb83ab0f461e0406d874b03de001c1cb83ab0f46048c0a8915724e639b410482832a0a55c473d45e5800e0e5c1d5852d2a2e39ca2b8c0071cfd148612780071cfa001c73f881326aa1e8c004874b0a8239c2127c007049e3a02158c3cf1345093e1958521049e0ac229ac007072e5504739424f800e15bc2ff83971b2e39c41d587a921be048c48e824f1d050ac61958249800e39e412482b11cf5148629a85208a9f148400383970a9e140473c94cf270514d629a854f800e39f229ac3972cad14b60038e268a43001c73843c78ad20f1a26cc55f297511b61f9834688d702ac559445d989223245058aaa81fb03f4741441582320682087c10f263d0df608982e686b70f0c19043238d0a4ca216bce83100a39b2158c007072e0c9c73c93830abe1e8c98889e11cd90a7e1638a6485070e5c193849908d6568c1d4426fa6e23c7a136c3c91e3d04f613687770246474c09e91a284c31a2425e955c84bf048c94e425d8d021c0a12bc67f290e44f2124c46b0491093671392871cfd09261cb84a507521e841938950844f159459f41ed875a1e8c61b95cb15a1078e1cb81a384360b9a0d0d37d097204ec9b180c1243105ae1b2863e82d3102424993f7075d058e280832c81a34bf484740b3895a0caa03ec7c3292101161a98a40800f001c0229459024e107c97292cb071e019c03e80b902861f9c068407da8b2023c20f812723da0e3c9514045800e058c137804502c600d403e80b302d2552479041699b5e001c9a08209024e0e3c25c91e50eda188433a95a11fd102ce03e8007008a058c1cb802b1de2)) (q (ReplayFast.packedGroup 6 0x61c69746239ace358c3648d108beb042c74c454396822f045e740bb8bea02ec2a18cc3056e336a305cb9f16960b2c5c342d18c160b4466682c31a290b4616882cb197d182e6228c7f058e3142303d0ed27d246ea2fac303197a02ea2f2c08f2cbe02b21b9d06b06e50ebe33882a885070a0c1d7457d86a221322b8c08909822a9c5454561a23e50cc154413f827e1acc24345358a6a302a2aec6c11965155e614848b022e02222a7c30b22e51506180935c8a7f291c52482af149514d661586c518590a1e33d8287061a04acaf182da8a5b45f47b2452b93c238c2294c3890b3513d6206810b26a113c6151895689c7534c77a446d896a1284826445d9e523fdc8e08ff88883415483191c120b910fe08993ba886f042c20683c916c110c687085c685071e8c8d58282885f278477b442ba40602540134427881a3bda166d0a30599105e2cc8415886e43a21ecc38d0246166c8e9927a821f036ca2f8115084e04e42fa4035806a1cb4b27810e868f042c7464035800200d473b40bf893a1c9a01ac001006a105420280bf068e0f6420f93f5023204dc94e83ed082e09bc7a583e3085e0d3c69690af250630748569616882f107c1c685650ba21394277859b082e1a2c34295ab25d10f661a380bf080a00d420a80011e963bdc1f183d9085e0834215442f9e96268c27c896f080645e47a9826f09360c2c5528d0b03223562215c0011e9a3d2c1f1839d069e3cb4016939d1a9e036c091871d0e420f0c8e99091216e02bc1f38345066a50bc28a8d2c87b30e342b287df0ba213bc79682170b36100c9ce86751ea61c941858107054621aa19bc38d0b360cdc2294347817e101401a8415071a00042b28435259a12e410b834707b249a479643d980020cbc1a795d504de0f621a3c01d0ba213bc0fd840303824a0c64891111ea502fe0008f0b068e00d420a80bf00d6021c0008f2d1e96268c27c83e3093a25bc20184c515410d1e01a8415017e01ac04380011e5a05162b2838d086a268c1748347028909be7a686451ea502fe01a841500d6000413780871e1615941c6832f069e20e421a8001085602fc0a395c1145d10ae0008f4a84df00d420a806b0002174404384ef080609ba1ecd431132900d600080351e390d2e0848ea0806b000401a8e3a84df0d1c13741e184c64d7201ac34b006a00047a682170e7100d601a856f0b4e144c10b81e086970f641a585b900023cb21ecd645085a043c2e8800107b23cb220ac0011e3a043c1a5820d0829105e31e863903f62c9a20ad2870002520c7964411827e200a1a5c0011e9107869ce9195252e353c38e872103c21854848871924ee0d2c9cf440f8ac25732205c4eb0a05043e087840483430e242b284f50b3e168c2e981a0880b000478e410f881610142b7810f00023d241ecc3890aca13e44d18c470b360f0c1048675022601c439190a1246a0f6421f440b8ade043c0008f492c8a3cb2202c5d30ade043c0008f491ea6129cb228f2d13460f0c10681130cf6531a1eccf4b081a0f621fdc57f047e3484b1c8d2287ef491c4d143e1a1c2060a1b0c42b0709075e0348170830759242e4410f80023d3c0c1810f04aa59340eb80011e163d2478e83e11b7e0e440338565254e087c08d935f0b3e3bdc31184e706c214ac7a543e180023c7478583091e92174c7a9831d095e19ec127c5d300ce087c1278c510746130a1ecc4691ded0dbe893822f090e09cc8984361892e1c9a1a3c5c32a663eda198c1c1099e30ba127cc59189e292c875858d086e43a402c81c483c7313c02c8a4a834310dc3484183800239da087c001000d03f613890e1222502f61058e70800f082c78e4001817a2e0c9e180fd030602f400091ff25ee55f2000c0fd030602f408783610002044c0838e6b02ee38c2000c0bd030603f41b0810f000e0844037800124d2068451989e12a9239a20d0c1130179043e07e8183017a001c1cb808b065645ec2ff810f042e393a087c209065613e44d18389078649a41e9833f096610bc2eb84e30b3a363c33a810e8307078c0d080bd0662060c3ef83d883070cc40d08183017a0e5c12780db1e3208740838d4f2b123bc2127c32b042a569c78c41e38662093c1cb80bd03060684089810703c60874409888f0f42000484883471e3e1db40bb83e31f150cc60c180bd042a504a127c32b030602f49e1844a83c73c8c2ae8f188343068405e818310261e8c002c21b0e3e01bc002874b02a2475416093748343060c0f180bc8307060c1b78f2483070dbc1aa9269071a0cc42d380bd049e060c07f8107021a3e0c195841f011e068497283a508610d561988183017a0d541ecc1131e3d0dbe1988355817a0e5c1a4c20d2aa10cc607e83311e4a03f419880bd072e0d2410b82e7020e043419581771dfd0d2607e8331017a0d540898f58830702f41cb8182866349a405e839706920cc480184a507521e8c38f811306c10cc64d183c3071213e405e83971e3e0cc408984a50cea11021a4c0bd072e0d2410682e702263d6a1a4d28706aa13e41c483310cea159405e839706de0d24623436f817a174c40987a90f72044c7ab8f5d0616191425886d686ab02f41cb820d05cd0cc62b280bd072e168c19883498412204c44787a1000242444948113020e3d542348ef88663168c10482e6854f12fc7c6845c84df) (q (ReplayFast.packedGroup 6 0xd3c39a457ba1c215ea39ad39500c60a3c3ac461789f20d3c30b46e9841608447564617806a0afc4f9807f017606e430b935f1e3616f425f87348c2f021c273940d00762b542bdc56506d216240c142c99efe171a15fc4f9069e00d485682c9057d0b3e0ae8a1c859313e4104858b036e1fdc3f78d79180a009215fc08700fe42b427b84f9006a0afc0dc80550592061457e42c98c1e0b3c3ea81870dd10afe01a84d309f2021c3e3807f215a13dc27382bf059206140bc819103160c7c986957b12ba183c1a38e91093e0fea164c03509a613e404387c700fe42b427b84e70c1e0b243ea927902f6061c0c6857a8c1f3b4456e879e85a30efc3ce42bf837a005c031818b05a1071e2b283690b122bca03fc5650ade169c15f838d24120d4cb2d87f50b36168c3fd87ff0b6a16f42dd8a8d152a01fc30781b5038d01fe1a98a8d1072299430b807f174a071a3ffc7fb006a0afc90483532cb60e342b287f50b4608243fb868d0ff60afc3f6875324121ff61a9829e8ff70afcb2d80848ff340dc76591ef20211fde81d8ed1202e558c82647f589ee139c15f920906a60e3401a808510721f3431d918107ea1e9a3e6c0850fe21fb459e829e857f0d5c15f46059d92127c76242cba06e12ac81f42bf8c0a159415f860d006a498416587cd0fea27cc17a89dd0bee1fdc10491bf180a2a643f7904e8fef16742de8a5b2c3629323fac7cd0c0a00d43f8c68d1e8d1f3e7c683fa8597159415f860d0f9e1f343028565057e183401a82cb04121a343cf42cb8f9a2a5453d82cb14991fbe765903f208e470480847e59ca240440f38fdc8f3f40ec8228ed10f3e4132168c4bf05a118161ab87cd24c20afc2b785a70fca0a6459e86050bda42d460295390a1a071e546804514b6071ca7a8a8e8fcb1f343f6829e8f9b159415f860d01091e7e089839905cd0afe3e690bd254e0afc0c28088857f1f343f1821f006a134c27c87cb0f3e0d4c3ea89f3057d1f8e9ec84c28fab17e41fd963721311f3601a84d309f21f2c3cf83530f82162404287cd0fa720e434687d1965a0fd23e6c4f906a61f343e7c9f30cd91f36042803509a613e43e5879f01e10fee69a8d330d8234c215fcf8d1a66337415f8c5c85930b240c383fa8f9740ec8228e63202e2bd482647359f1a1cd23e3cd9b1c02385c70c877b1c351f0627c87bf86a61e9a3dcd0371cba40fc8238af520211e9e0428a908f3f13dc3d3858b0f3e42f4953864f04c6022408b90cb0f1d1e9e2b2879f0722087c2d0479f89ee2cf43f684f906a6021414fca95053e29ea3cec0c707d11e3e3f68b3d01751dee016947a8d4f4b3418c86a6856b06140c884588473269c4f783ff10f905be11c816f0d42245c47f82b511f505be0a4818702dd08e683f943912fa08e4794423ba73a01c40838f9a847308e43bd88d1047623523bdc23f047a23d211cc8ff11b608e448f47798e9a0c7496683188d4f119496690cb0d4d1d162ec85ca8cdb02145378a7b056a2a521b9c3730cda1d148298fcc8ee7570478547718ee23ca238dcd630e3635923b8cd1118f608fc613476b85fa1acc246476588422baa3b0c85108151d763f690af03891d46445885886e70dcc8308fce8e8f1dccad2961d0da62af23a2c4a3092a3f2a368ca9515161b4453d4743803a2bdc0a4466d896a3f6424f8fd086730ce451345398cda29521fdc57f0cfa14e43a183fb047e58dc3668d248e871d0c24a84ab1ff11d0e800849f1fed1cfe521873f14a51d067c68bc68e7f08e452f46fb8b7a1bea39cc2630ca50abe6278c43055e312a39ac6fb18b9054e4128153104208e4414472fa23e172a2d9ca7f0b662ada394cba5052a07f238dc6c11acd1c4e53f8ab50d922ae2386cab7156a1b3c53f470594e629f415a8aac8e0329dc1608aba8cdb292c3678a56882b163c2c6841503890a962b0866d054a076486b40f781ee03e418f93a88dff336466082bb1a391bf60c580868393072468882af1995117622e8eae8df733ec11d8ca28deb1bd45ad8239166d1b6e37d8d052b161b6a37dc23b0db61b2465346f997262e443608b8e8deb08ec5b186cf16c91bce255849f1ea91b9e3738ce3196a0b0466246f1a23e50cc86546eb96ae2d1c15a8b4888bb11747ef46e9973e57245c346e7973e2de415d8b6a8397072c93b40f1950a03c4b0f8a808dcb06545ee819c8abb28445108a17144a289c514851b0ab9182e63f8c7d0d9e314216ac09d0fe50b2630585f50afe0b541648d048dc31b0468246db995208ec68346b19f1a19c2353c83510620ad442c46a184163ca234fc02d22551a665de8a4f17b22f5234ac42329f91a3654a8a930d822a5a341c02127b919f644496371ad21b14689453f84ba499c38142c38616344215bc53f05860adc9d242c394c20b0c53646718ce244dc67646718ce20b1c15d8cd68ce332dc15a8cbe8ccf33446ba82bb19e5198e17e8d4b2af60a942b0465d8b3616741b8801880f701ec521465b861634022e5c1d9045e172a220ced70882406a32cccb919a60abc67a463f94c629ac15a82c714c118f65438a8907e22a4a219cfaf1d2507f640e843303f90bf618082fd0b9510ce84084328beb18f42fa8ee08c7b044c0838fb08c6f189486a4631961a2da45ba82b516cd0d1e7d183471da50b467c682d08c571aa425d87088c53) (ReplayFast.packedGroup 6 0x29ba169c04902de087c04584f9036e07f41a7829d8ba600d414e8aef1c390a7618a831324064e5437e949083fb05bc10f84f9037607f4043834f053d07f627c834f03f9089644c83c083fb05bc0dd829f02de01242e984f9037613dc0fe82250e0d07f625e8187031a2bf2045c16f043e01242e9856505a606dc5d281b50b360da439481fd053a1c0c385911f07aa022c31f43d58aca166c1c483530dce061c31f42d382de087c02485d30aca0b4c2cd83890f7d0b4e0b7821f006a134c27c81bb06a602145208a9514ca1f941698d2907aa46e47654225a23e30f20b7c0490ba615942ce9397157e352c07e822508a205bc18b828f09b505be1b881c70d4a4f9418a816f09b5114602485d30b3a4e5c1b88565157e352c07e81c70d4a4f94112842b188e114402485d30b3a4e5c1b88565157e352c07e81c70d4a4f94112842b0722134c6239613006a11f426d818f0e160d3c1488025031a09949ca44dba7d615ea23ed0371d9640fc823877b202110ae0fb81ad08561d9a228c34f044a01242e98565157e352c2ce939701fa0e44043829180c20a4490143d59d5a34a47ee42258092174c9cb83910aca311c01a835303ff1ba4631418f852605be048920308c104be553815480fb0d4c61e40498092593c03e407f9fd6127c7f7407d809249a401a80491e8e01f418e838d00fe04bc0c7816f069e1d4c54a86cd1525063e0c7834f0ea6019454890d10d1905be55481ff0fda0a643af8a66825f00d42b28049071a3d1c03e831d00fe06448a482b528de0dd420e841b165a2ea49f2812f0c0a110c34c810709623e72097c34f0ea60fea03ec049071a159401a807d02de166c097822513460f5449180f10c7616ec2da84d1119a212a112c0351e360c2c1a78a7a825f00d4024807d02de41241a78225091e159401a807f009201f40b7838d1e360c2c22181490b361f542dd83f508a2106c13983e9025d110e3f6834f215e3074b0b4225809200d403e816f2092021c024838d0aca00d403e816f0b36082478d830b044a110c2da834f0ff2340c67e851519fd110e1a7862f0dc2340a112c04900fe1fb4221867113e60892221c7ed031a0d3c8579616844b1fb43388d15197e0b4c3268b8b0bd60464156416f841213e40dd858b1e361fdc8568d7913e61bfa03ec049071a00d47a3807d02de15942d1935f08fa13e41a787d283ff21143e88a3482df0e342b285a309ee139c04382b506ea2ea48c0407d8aca00d4024838d0b463c6c7a384f709ce4d7c0ff816f00fa0c2c3748c590d9a315a0ffd0ad01e218ec8c088cd07e905be2b2803500920e342d184f91e8e13dc273935f010e01f40ff817b030e0d3c112863b13e6460405d94af07ea06e40b742258aca00d41c685a31e363d1c27b84e726be15fc4be86db0b7e0e1420d844309b656f20ffc1490cfa18ec8c083f480fb15941c690ad0b45012603f8035009242f40408f47063a012403f90bd01020dcc2b2860d09f21f8c856834f1a6633ec3678d30809301f41048049006a1594112817d0712268c930859b03fe12fc7c6860f0ea228d43e88ba282fb1fdc379864106160eec33d8a83155a0c740c4817d144e044c08580e71d150eee819900d02623b1a112c03500fa012403f8565010e08941c489a324c2166c4b7804d00b2015c0ff84bf1f1a183c1dd914902f201dc34c837701ce027474888bd003113d675681131fd90eee01a860f009215942cd867d029218ec4f985b507ea134433583bb0c0618b43384225810e00d410487f70fde08940c89149031613d429a82f500ee32448df83308a6b14d434c44f58fda2cf430f80ae844b00d410487f70fde1bcc320830b010e08944f985390c1605ec0c382c10b6a18c41c9893d0a323a441a38ec71d160e6427a46318c6206d444342c19a3a2e341608cd88c833fac75694e51fb9182e01a8bc70b6a3c6c1858d0f1a1a145468945398fda12fc3384225806a08243fb86f30fde021c78d830b044a19f40c386f90a6b0e4c73a8519822604c481943939d6e044c8064377a752029a112c30b0c820ddc0ef82250eae437c3d687a90dae19ec1d8903286ef1fb40e084cf097e14d468785171a1904c68ef948480fb01242b285a3071201fc01a8393026227cc1bb859d21a201f20e5c51503950dde05d87ed0a72183a098c03506ee1154098860b0cce0c1c3f6860f0dd21462305c0350c1e1d740784393809215942d183890b3a01fc01a8087072627cc305818b21a21f0ca6d460b8c1e02ec3f686e90de612fc30546f38de63b1481a900b238240ca1c9c03500fe0124043860f06ee115409883930322199c02c83070fda1f3a183c5650386447418346678aca49ac3e1846b1efe173a1c9c0490eba12fc7c6867c857f3b44794820d0fed012601a84f909ee0afc02482090b1606dc3fb87ef1e360c2c53f8a43167a3014870839280930afc03f86670c761e3c59682f5009215ec117935f07ea43440a9404984ee09940f993eb009248ba3c7c03509ee27cc3c78f470a731ba429c4667806a0afc27c90ad1e8e185e1a7868c8a33295452b86c114b10afe27c8035057e185c10481bb0b161fdc3f789f3010e3c6c18586ff030a05e45968191283e301407c8a2d0cce43841a386f322e614646b046ff86161bfa30bc4f9057e18ec03f80870c2e0bd40c591bf0feb)))) (q (q (ReplayFast.packedGroup 6 0x28c02e40518aca012402d806100be02642cd85a3063a301403280af134601dc01a860d0746022c2348465070a3d1c171847100a2452c2ae84330c8a1c02028c31d180a0e8c1b785cf099e11ac0e0874d00a202943724077874605e40c88077009a0dbc24484870b9e0e04060846a815f0d3c032c0350aca0264306805f0092016c2d1831d0746022c104859b24c23d1c03281b5237e4344966868d030a062c0c880f1015d01962b2805f01320184024805b063a49841d18ba9180a0324009801700724aec1c2874d04fa02dc21080650322468c09f40f1878603c204cc05f00c2016c02483a30aca02642c583e508522ea40a29107010e0b3c0a94145802613dc27c84e70aca05141a780c8828b0e8c0f9815d223a0b5c2e786b303f9032641394908133159460283e080bf0e241a7805b063a032403080490746016c1b881450b2211543a98035029207dc04c8f470d1a18ec35980d900bd02660bc819121a202620a4c7c3104e0e0a0a2c5650bb232448df816e81930e241b8806100b601240e385970c761acc35793e509b610ac0d980b70fe9018602d8049006a15943a98357028a018430680851072032423387f0828b01841c8835700b61d4c01a856f0b4e1e9c0428a93151a1fc430485bd0b6a296c0e58a8e81e31a641fd83931a9e0fd2064ca9515162a4c3668f468117301459e941f053217b4a9c960880c3012427384f909ee0d4c0b683bf0f4d016e02483a30aca016c2e986a90e0e1c0c57981d90b8a12dca17912f0b3614341b885ed02b6304458c93aa80b71594030860d011601241d180350192052402c805b02e611a45d4834f215e05142b2803518823d1c0cd80f1119a119a0b9c14907120d3a0a4c0350aca0184306808b009249840a48f4702e6021c22184610d1a119c36841738aca01241d180610292168c5d480c9036a00d49308f4708d2022c2218461070a0b8c1ea86b3053e1f540c386e6829300d403081730b221d740bd814883fb0b4c301417b8aca1834374414998ce313c63286cf1e8d032601a856500c21834024829d0712268c23491790192021c0a2c14908ca051441a85c3065505262638f4702522e2419c8ba2819301842b2829d03fa268c8bc808b02e601241d18ba904b2004c00e81c10146017401a8f4712fa1acc009801b12fa0524880847302f6061c064921284b30e244d184eb08e211f40268051257609640529659240511f6aad933e88e302749d4429d869e07f62b28049074601840458ba9006a1834930844303fa3d1c2308465053a021c26386d088c326644b186cf13290a762b29261074611941c2842101b60194031930d2c2e2c3c12c825b24060f7409f8187015107f604580610aca18340b99261088601241d18ba9006a0dc42c88455070649ac3e1829d010e11ac03185cf0d6603620b9c0350aca01842cd83890b3a01241d1808b1a960dc41c681730d660d3c0fe43f59d8a12ac76341fd87aa110c9c981fc82e715942cd836d074607642e285cb0a1a09cc3b585fd2345018627c834f009200d40b985890b160f947a3842900c2438c0dc897d0ec602ea1f2c4f709ce0e8c01a856500ce0fd2030c1730b16162404580351e8e10a4009806107ca021a214c4f709ce01241d180350aca0fd61c284eb084256f21f2c01317721d0a0b9c4f709ce022c02483a30aca352c57980fd0d5e4f941df8173036e10ac1b8935e877f15940338391081505ce0b980490746159407e8af31a96022c04382910376447c31f417380920e8c2b28d4b15e61abc9f280fd011605cc169c1f703e61d9c620920301b20f9404a80c882e700d40458049074615946a5876502e6165c1c28f47215a25e20b9c3a30aca352c57986af27ca1d9407e935f09b60a441b8825924064e54230818d02e60efc242429da1b616f46098ecb209e27947f841fda09e40fc33d8d4281170d5c01a8565011605b4306808514f63d1c1858f1a82db01241d185650b1207f403390bd254e0e14044818702da55143b241fd8b1213dc2738049006a021414e408b8aca022c30687a6811701241d18565011606dc0dc81fd15e5022e9308049074600d42b2808b0c1a1e9c042804514f62a5441c823f0b223d1c1c286d10d8a11c454b423f951a071452687ed047e2a4c28d8ff0853b1f34308883907e9022e27b8049074600d42b2808b0b120b4c13a86b30eca0a743e642d38092022c2c48469074615945d490cb0eca19b414ec067070907f688f80ba811713dc27380490aca022c10f8597010a1d82045d35f07221e9a024c5650092174c0fe859b07120d3c045416fa5764ea40e0846b034a060a045c2d3009215942e9816f03fa166c1b485d90712352c1b8808b07aa087c14e91e72386585a169c16f0092174c2b281fd0b360e241b4840301160b4c1a785d308521aacaf64429843e021c2e985651a961cbc31f81b525790b4e02485d30aca07f42cd838906d210a41a782d288a3556c96a442984c61aac56b87030bda194a169c03502de087c10480490ba615940fe859b07120da46a5837101161cbc16983d583ee480c21442d388a20f54169863e88a31c2c9c9848f206e3b2c8088431a3be20f21eac29305e3036c9ca42d3ac2e05fc37342bb84e20bd4178843083fb13e40b7808b037606dc10f81fd05a6021c1a78065152a29948e182bb05de) (ReplayFast.packedGroup 6 0xe8c01a89a324c245e402f856f0be201240ad858f028a05bc02c817302f6073c412417b82e6007489081f1038505ce1d181a082df5794009415b8aca0fdc2fb866115ae172a009c0610ade00d42f8804900261194374834f1206163c4c84013869e15bc01a85f10092017c03080130b1e16340a290d91e8e16342c780350aca1ba46328c4f12061b4c3648c5d08ce31a20a2c3a30aca07140df8627175200740d383c709f9004e0a28061074615bc01a85f10092159400981f300fe060a009c56f006a17c4024805f00c20e8c0a2815b00ca3d1c0b6801322220d3c2638bb9107105b62b2841702dd056e2b2873304c620bc2e5414580c2017c2b780350be201242b281448293317c632851518c1011e81b8e5d209e3fc476582cb008d05161a9808514f63d1c3df858f0b1a05140a490d91525052641c86d30d922a2c2338a9680ff443c2f685f70d210186030807f217a052493080592ca1052603f821f268201fc95380ff0ade00d42f8804900c219d40b9815b029201fc6d38373217a018402c80350ade17c40248675254e03fc2b2805f01e2056c0b987e3043e43640bd86fb18b905263f1821f21b205220add03b209a05a482241498416056a03fc56f006a17c4024806121b2017c2b2807f134649840a492090d0a111c22480591e8e1d1c31d85210b6a17048888d36829301fc93089a30ade00d42f8804900c243640a482090b1e491c33095e50f3e0164389414980fe01842b28c4724c2268caf2805912de0a9a03fc56f006a17c4024806102da08242c787f70f7e01fc24781f680ff08243fb81b521b201fc043874713e630fa03fc2090fee06d40a481e300fd05263fb90d90c4605244f981c882db00d402f81cb0ade17c4024806121b205b437487f70366123c0e341b3871a15942cf856f006a17c402481fd00fe06cc185863b0b7616d447f84d11f5907f61828640839715bc01a85f1009201840e582090b1e1fdc37987bf03ef19040f1c30b14fe0164680417b80b205ea0e7cf29041a3b420e5c56f006a17c4024806102da1ba43fb86f3038f190418581e282f734c467d86c90bf105b686c8353174a02149ae8a9314f62a5c3648f468293188c554854100aa065a030c05f0292412412a856f006a17c402480610b1e0524b0a801d00be07143f681a10dd2183c2dd84bf1f1a430a0a4c0350ade17c4024867500be01842c781c50fda0524a3f926b0f86019caad816d217a02249a0817a83670c2c62b86c718b5067e00f8f4082f7017c2b780350be20124030858f038a052495387c30cea1fb4a3f926b00ce556c0b680ff0fc60dcc20a85bf02e605ec1278bf9047a30ea0bdd4d5033e302a0b9cfeb1fde05a47f6416da54e03fc6d3812506a62a640aed037208e05a481f415b86a6317463286d3189d052602f856f006a17c402480610b1e07143f681bf099e1ba43fb80a317f6056c185814882b7314c28b8bf6828b0d4c0428a41047e29ea030c56500be03c40a2806082a71fb439992bb22a1051602f856f006a17c40248f47134645e43129049027f1a4425f8f8d0cc2188a07ed03f206e0a0c82340f18722592a030c06100be00d43df806504121fdc05181490616346468d851b1819028e81b904720223b2c8ef949880cb159492c859f24d61f0c1b8845508d6060a030c56f006a17c4a1d804880bf15bc01a85f1009215942c3805f074601840ae85c9039e060a030c5650ade00d42f880490b0e164c27384f700be0efc03080870ec101862b780350be201242ca85650b0e164c27384f700be102c00e81bd0fda0e8c57986af0d2212e48888f4680bf15bc01a85f10092161c2ca84f909a6019403090d9035a06e405180f100ce42f4953804b00b201541e6805f05a2113c58340f1810e04fc4f982b6814701840ae81b90ade00d42f8804900ca161c2ca84f909a6369c0518685013203c40a280fd00b20ada0a2c9f305ee171a07ec6e9055d02667008df50132366a078c5870aca4d74045837915e5022e21593e480c315bc01a85f10092161c2ca84f70aca018404580f1028a03f41bc93410b0e165427b84f909a6021c09f82350e7e1ba4794814980fe19020a2c0350ade17c402484f70b2a161c030808b01e213e4269935d268204fe0438713202e3ca404c8ed081e31a4426183730cc2188c3b840c9810e2aa2045c4f9069e022a057d0e10b01028e2c3859509f2183c37486f315b21902045c56f006a17c4024858700c2022c13880250145022e2b780350be201242c3806100ca022c051d04f0cb63fc204cc2170db9022e577802504ca0bc2032c56f006a17c4024858700ca2e940ae935d222e171a032c4f906a615bc01a85f10092161c0328089152101962b780350be201242c3806109f20d4c2c384d300ca4d741388077804a3d02032c3530f4e42f495393d9024a17e43e586290d963402030c7330a460994131935d0b01017e26183731a5d016e04893e480a312ac24f903c8093159402483a300b601442e986a90e89014602d830300920e8c01a856500c2017c23480990c1a166c2d18209063a30140458065015e268c03b805103be07dc8df90d10d4e09cc7a39131027e123c8a58baf09ea45cc1a340518aca012402d806100be02642cd85a3063a301403280af134601dc05180510d660c6464880b7a5760382051c01321e2)) (q (ReplayFast.packedGroup 6 0x662009c02124c2159400985d309f2268c1e1856f006a17c40248689188e007c36f86750e8a0de41d18045008e009407e40478aca007c2b780350be20124009868900421b7c2e987450746268c27c804512de0de41ba839501e2557c93083c3188e1bdc33a911d00b20a241ea82f30626118ca4e80f9206a40f47488076804b120c198807b013a013400c40218ade00d42f8804900261a242e98565004203c401290111fe240fcb228eca804b00d400985d30ade17c40248689003e1bdc1a780210aca03c43d386df0d0e014c548911d0dfa021c3748227030a01740558afc804300d41a780130ade17c4024801f0dbe120c34086890ba619d42b2827f05762bcc1bc8021004a011c81b9011207e411c1e4828280a700d42b280130ba603c42b785f10092007c36f84830d1201ec03280870412557c3a2818502f20e8c0af805b0a850096269856f0be20a5404583171b4e0262010c4d30ade17c401083530f7201fc023401f8ade00d42f880490026174c02f80450aca007c9308c4700b2014c0124055971204a45114025835206d44288171219e30fa00fc0350aca004c2e9802501e2035c2b785f100921a1c344801f07461aa431585cb15ae021c13985fd23460f741a7863c803f00d42b785f10092004c2b285d3004a03c4374805f008a1a1c344801f069e13046318a91030e06d402a8afc803f00d42b785f10092004c34485650ba6009407886e90cea007c06b804500be561438486ab0ece0d3c4c887eb18c6133c88785c10b32024c1b040d780be15bc01a85f10092004c3438b18815715940da81ab0b3e49641b885cb15ae0bf42fe879d17b5017e02f80130ba600942b780350be201243448675008a019406b80ab134649841e180fd185e01ec19884cf009a075c04e80a5219e00642a18957056625d206bc56f006a17c402480130ba6009402280650b32017c2b280f10d1211a431580af971204a40438a22815715bc01a85f10092004c2e980250aca03c402f86890cea007c1a79392808b159400985d3004a03c4022405f804a15bc01a85f10092004c36c85d30d0e017a051d5691de9017ea1786530382099413184cf0b01017681a900f02623b2202dc3930a320eec0858e8a8097026c9d4404586ae1e9a012c56f006a17c402480130d021a242e986750aca09fc0128067217a4a9c07f804500ba017c03f804b00b60f3203fd2a7217a13e41a9881d01124f640bf963e80bb14f4022c02500ce004c2e9856f006a17c402484f90d020f2c022805d069e011a03bd31f0655017e70b8e1b02d2386202ec025006a15bc2f880490026174c344856504fe4a9c07f867502b9011627c834f002615bc01a85f100921a0431c93e500ce165434387390c72063c0de8653002e037a010c4f9010a0082012c4f9069e00d42b785f10092004c2e9859503fd007e81b904720223b2c81f8409005a124c089924e8027004c00f90bd22924a9a00fc01f09f2011482483a3071213e4009856f006a17c402480250b1e0514af2845501ad011600f84f9209200d400f926109f2268c009856f0be20124012858f2bca115425f8f8d248e1ba42fb8a510a1a01640cf402587ee17dc3308c050a1a0b2200fc01f00260094232801d0ef215bc01a85f10092161c1a78044804b15bc01a85f10092007c342801313ba017401286e90fee0d3c2b780350be201242c786e90906017c2db81490145017e2b780350be20124241856512063194634844d0d8e3172012c56f006a17c4024801f00260e3402e8c05063a1a144ee84830aca167c104802500be44748df85c704e6443c2fe83e9069e2a4402a8191160d017e241834f00ed00963fb8c0506a642d401280a280bb15bc01a85f10092007c342801313ba161c15d8c05015d011e5778025182e4f9404880aa803f004c2b780350be2012400f83a300ba017c03f81f3008e035e2c7963521a21e2c874830680ff017c1d1807f0b1e16340a2407f8aca17640328c9102da00740e0405f874615942c38af30d5e43fa02ec035003e15bc2f880490026120c1a98085152620e402e8a8d00be42d4520405d8aca139c27b85870b26102a022c56509ce13dc2c989910815007e2b780350be20124009801f03be011c2c780450dd2183c3798a510c82452c1dd854f1426044c76240458ade00d42f880490026011400f80470b1e021c02c81910c1e1ba43798c5c808f58d48df82f500fe171a00fc047006a15bc2f880490026011415f81330b1e06fc3e181c5099e035c18e86e900ba1bcc0518191003d04ce2418065041230143f78c2f06621434030c5f721d1011e01a856f0be201240098587057646fc2b780350be201242c380130576134c3e38595008a0d3c14881330e690116241856f0be20d4c0428a9300422a3402f8045052a20745d29081151e1454023405f8a363d02010c3530b0e2a42009c05f00c2004c033821f08ca05cc030801307220e8c033856f006a17c402483c708ca491c02f821f21d2070c01081c5217a2f14009805f00c2019c232856f006a17c4024839107460f1c8748565043e070c26781a5038a436407890bd06a62e9414d8089045e4f642e783ef160d004e0098061071211a44d1926122f2017c2b780350be201240ad920908ca112486786e902de163c0a28059104905be88884f11f41056e00980610712) (q (ReplayFast.packedGroup 6 0x1a2c2b785f101b20f62011c01309de15942e8838d0b36100c02581e12549007e00984ef0ba200640fd932f09ca1cb42b780350be2159400f86e900460e8c354822703b2172c893913f00b618ac381825d0a7e021c343842100aa0c44a4e8b890b322064281405b844e0e8c00984ef0ba24cbc272856f006a17c42b2864900be1a5402d80550c05017e3778681213a1ab202dc0130e5a174490b80ae804700d4009872d0dd2008c33a805f00a74784374805b1cea520c81984992079008e009801909de007c0fd85d100a6152c39680350046123c03bd1e11e56016e3748e75107a3cea029c0130ba213bc00c81fb003e4cbc272856f006a17c42b2864b0c92014c29780770d561a9436c86030b360da41b8805b0b9101de00986490c9600d439684ef0dd217440fd932f09ca15bc2f885650f12171c1b4837506f2166c2f186750c06017c02d827307da4a041e180659a9e39d202dc22f240609dc04881d480a7007c00986490c961744277801903f64cbc272872d0ade00d42f8854d0a0e017413986ab07da014c340860300b649e404b83c125d20284052961680b700d4009872d1cea00d400985d10e5a00640fd84ef003e15bc2f8932f0c961534283805d0d56014c37780af0dd219d402f856500b60dd417e93070446036c9ce871d032e03fc051405b806a004c2e8872d003207ec277801f0ade17c4997864b0a9a141c02e86ab00a602bc374867500be139432486810c06036c13983ed002607ec02d405fa016403475b900f07260b34038405d83f64e5490180d9010e4222029c56500261744277801f0032192c2cd836900a644bc32480350e5a1ba40fd932f09ca15bc2f885cb0e0e19cc13984c10c060fb479580db1cea016e98694470781015604b8662803f00d4009872d09de174400c81fb265e13942b785f1003e15442a585070dd2015402f805b222a017431b86610d6643a430381c080bb44541d1801309de07ec2e885510aca172c389827300ae468c3b58423248e43a49d5405b806a004c396801903f613bc2e8801f0aa21ba402f80550a96141c997856500b61acc02e405fa08a3b44a41901680bb1ba4386804d00ae3cac73a8d4f07864eac29d809b0cb9016e00985d1006a35e47a340559f1a12fc0278aa90c462f1c02b866126ba04fc92382730bde1fca027d03b1da210c480b401f802613bc2e8801903f64cbc396856f006a17c42b2801f105e447c2cd836906da4a0c95d81c1034a060c29796172112021c0c680d908221ac200fc013003213bc2e8801f0097186c0fd92830ca2446413282632c2e08bc29785c6803f004c00c81fb09de17442b2859b06d21e242e5852f04c6007cb2095b2803f098c00980190e5a07ec04392830e625714ad9401980261cb40428019003e0a14232401f8026174400c801f06a213bc2a881f907461594029805c803f00641d185650026174400f86a903b2089c6a5872d010a00d4272856f0be2192c32485cb00a6449c02586810dde013c301404b802613bc39685d1242e44bca4e92e500a9007e00c8013006a1cb404283a3003e3d1c02d86af0ba2012c38690e9223e15f202dc5d10f1214c4389401f80261cb404284ef0ba2007cadf804b905e447c941863e803f004c3968085006a174400f87131e8d007e00c83a3002617442b284ef0b96098c451826304e60e8c1b6876b07d6194200cc0130e5a021401a84ef0ba2159400c801f071a100c2cd8f470e264d741398271007a004c272856f006a17c427785650ba20e342cd868b0d0a18ec3019253009606a4201935d04e60d441f685490b82459c00d91110892089200fc01f00b60176009872d010a01740da857c80bb004c0fa80350e5a1ba404284ef0ba2159492c81830a662932024c275045e0a2200fc01f00920064009803509ca13bc2e8856f0be2016c0fa86810aca1f9c88f8561219e09cc13a853f06f2496404b803d076d016e00c804b802613bc2e895be8093007c01a80130e5a006404285d11e8e1c4c4f9866121d230fa00fc03500261cb400c808509de17449e3870d1e8e1c0c88f863f036a56fa00cc01309de17442b2801903f207d4298818306d2166c952801309de15942e8872d010a012400c81f50a62060c1b4859b036a151c41785c724e2213200cc0130e5a0214277804b0032100c952928304c61f9c2be40198096186c01a80130e5a021431c84e50ba215bc2f8882f00421a0437786030032007c02d857d012201741de927901f60294940405d9712051c0948a0e80b71f9c13982f907da118a00fc3510ae240d200cc01309ca15bc01a85f10c72012c30d85d10e5a20bc01086810c061bbc27783510a9a141c04280490aca016c2be81af0122007c1ba837908ea0064940803d014a560200fc565260e172c893963d013e007a02dc7e70ac2433c09c81ee8097004c27785d106a2153428380350e5a0214024856f0be215942cd8369071a008432580530c7e06bc02584c1025e1c12025c5650b360dc41b4863900b61b8c2e58273009600f423b405b8e0e1aac06e827d08fe066a010c0850041012e2b2859b06d209cc13882fd007a064c025865c80a71cbc37882730549012600984ef0e5a174401a93c724a649641c6882f0f1214bc3748a4c808f02549624045a50622dc0fc81c4804b1744010c4bf1f1a2aa200fc19328ea) (ReplayFast.packedGroup 6 0x1ec277854b06ee0184288407b9f1a301488a801300f60ddc87485f70a1630bc2198bb680f713e427b83dd011a1fca023c0210026006488680db008e00d630d8691116e193494181f909de4a1c60f93aa804302140098233004249a401a8f290d423d4ca74807e806b008409180190d161a140098233010a443402a809109de00d4aaf807b04d24a5430181a7074a1d3442880e3089a03543724035806a1c4a048d2692afd01fe776906f2ac640c201ac03503f222da03dc12323a602441e880d5015901de5488d411a8a06443638d2e80a334046a086c91a89011e7c684bf0c45006603e8013003213bc023838d0b364d142b4837f278e08cc10f805103f6015403d8b31056a01da03dc30b006a35e468e8d1f0d8634440c3818d25060dda02ac4051e350146042805100aa2adc55c86c10d862ad459c8aa880ef2adc55c960f0d824a0c55a4051810a16ca023c019278e087c02392870041011e00c93c70026087c104804700fa1f24119807700a23d444328a5e80a308cc0008051075a2adc03d8a5e80ef1f241198191030a01dc7a888651f1a32b203bc00100a20eb45db8d650f4601dc1c9404780324f1c10f82090026011c03ec07f1e8d011e3e48233008e0c2c03e8f5110ca328203ec30b0466000402883ad1942347403dc7a3104601de33d871f273a3b1a023c45d00023fb47ee8ead23823fba01aca4314fe08f452f4019803200d401ec125254d00d600c838d002600f427c89a300460f3c1a1859b252a4d141348034807b00f400c838d04d201a402a8237056a004c02395250c2d01a61c6837f083a106c9f2859a80ab114c0c4845a807b00f4023c07f057d00f600c803d071a004c6bc8a71268a166c0dd86bd02461964160403d8fda42b403d84430109006600c803d217a0614953403d80260064a92803d00aa12fc023809280cb1d640704055807a0a643f6831905de583a01ec0132a4a06440428179030a1d4c02a84f9071249842cd805906fe024c07b803c80ab004ca92805500c9007e25f8046803300641c892a71b4e087c2d081170b3a15a415684f900f900660098019003e01dc03484f90712166c9a28d790127183c03fc0011ea501a6104817d00261c3403480011e52399c833906304a23b6a03bc07700461fb403dc4430ff901de3f68013074a165c2c184f70c9e098c012863e803f0064009801f0d764d1435a827104c617ac335850f0c9e01dc27c852880ef02141048013074a15bc0328979070a165c03b8c2f00b21faa03bc7ef06aa110200fc085002615bc00f8d7900ca13e41c492610b3601642b3860f0a120d546179062803f021401190ad088500662ce84f900f6006400f80698e1a019200fc01900f6167427c8013003e06e405d82fb00d1007e00c807b0026167426684f709ce13e42b7807f0d761af4180943700ca036c27f801f032e123c03b8355068e22bc37586f51e4501fe00c807b0b3a13e4034cd7900cb15bc15f83551ea5015603f803d8d320d1c748849f0e3500d66bc8dde804b0ebc86580690709008e8bc89a2803f061c3a040198f821672009c56f006a17c400984e50ba2159400f89a32bee18940118323002617442b2801f2bee268c00c856f006a17c4272802507461d141e98064804b004c2e88565003e57dc01189a30ade00d42f884e5004a1a0499f402580261cb400f9287006a17442b295f7134625bc00c955f288202141fb831d01263e3425f86651556011cae38a0b209a17d40c0817505bd007e00c80130ba213bc2b2801f24ca0c7401292cd08ca0c6400e874c804b15bc01a85f1003e159400985d109de0e342cd868b0d0a13942cf80230c0600649328c0501261d141bc802503f646fc139803d01220eda012c56500261744277801f071a167c00c92650b36024c3a283790ade00d42f8868b0d0a1394011860323021cb410480250786015418c8c9104ce4aec9d483ed08a1011e5548ab50d8e2ae200fc0130ba2159402383a30032176427787450d52507c18c8295051e0a5c7e992bb003d024e17a935c8117547c378407f822a039a03dd0ad0eb9019631d863680bf0e5c8ef405b8ec60312029c21709c1013e31a847a809700ec0e6404980d2050a023c013006a1cb40298f2a804b0194795401f86a249148a483768033004c27285d10ade00d42f885650032268cafb8625003e0f3c3428603004709e4024401f802615942e880192bee268c312872d250e021401a8389065e139427785130ade17c42d3801f08be0e8c23485051a96433c4248835106213741e9933f05c21f1431b8657100e1a8c42e401f8026174400c89a30e5a4a1c0428035071213942b785f1003e178c01181f500924cfa011c0350026268c2e88389003e178c27284ef0ade17c4997933e803f0094009401980261394277872d0ba215bc01a85f10aca00640fd932f003e0e34201859b0dd21a2c34291810c06008c1d18465256e158400e81c12506152c283804b0d663cac0238d4f1da23ab4745830b05462522023c3c3008e476a025c0130aca007c2e8802308ca0e8c39685cb259a456a011c03500260064396801f0aca13bc20185d103f64cbc27280230a96141c2b785f1071a166c34586850c0646043748f2b1cea353c1e180550d72012c027405584e60fb4940404f810e1c4c81d8fc908da013a025c38d0b36))))) (q (q (q (ReplayFast.packedGroup 6 0x321ca178c1b038902861e18327073a0f8c6ad8c710ae615dc10d81591da5026e04d8ec5043631c463583f301b62b9204dc3e3041e31c2031d3e703d5015e19d84fb00ae0cec04d83e300c6032ca61409ba076385470b806080c70f8c0318b171a9a42b41fe809a80af02841078c7118d60fcc572805714a5028606d81bb09a6028c8568653062a02841f18b171a9a332468483fd058e355c3778d5e8147018c050cec5206605542049537225207aa04ec96f07ce0fb44fd95cf0bde17f413382770072194c3b7809d23d20dc410780a1185e3d32050c3b7014631aa04ec3e70bde0fb413386532b9e25bc11c896f07be083c05280a080ff40dc031c3e3162e35741ff8d4c802f01ec03a809d01b6018c00b807f0151027604e834112de02a204ec1b7035a01fc04e821b18c502769708ec480ff25bc1f6833d06e2031a03ac09d00fe47b403a808880ff01ec03a808900fd02a602e8d2a80eb027403d807523da01fe26080a9155101d609a84c11e921244785807f00ea04445db40a9893a12447e5409d813a0f5c04e804b010e39dc10d93a310a22a6c0528aa307e60fc45068205156902961f385ef2b9e0fb413380c70ca606c4051cc8707fe2b92050cc6b1a9a06c44fd8026813b01ec26080871e921244554404b813a012c03d92f71e760e2c27991e9078638ec4ec878d23563d2404fc409092219fc21c409d809601ec04e809f1d8a0c9c1ce89d90f1a4bdca908ed2813f13cc824807b009602748c7872321421c7404f903302aa10240f5409fa122276403d409d89e638ac72c809d2092399204ec409092202743d781ea813b156487c404baca6012a02ec3e31e75012e1bd80db069a13cc1a08f7906da0dc40fd855129ce4cbc6109617261a012c149805d014a4b941a38b9a813712f46ab40998efa0d248254097a6de0bac1e195fa812b086ca424093894a0e9c3d191ab02a21e040b594be811b00047f7407b80f63d2a03fc20f18f501ee0008f3e80e7280c2e692b480cb02148da4061897a453a01ac2190cfe322200ec6bf003e007401a80611f9a3fe41878065063a0a2c009905f1f4a08a4151807280cb3f341b9807a80c3019435f801f096a0182032c035003a007c35f80131fae3ee4032831d06160a2c7bd822900e73364a158ca080cb007c00e8fb90d7e0dcc261831d058500d600e801f002600d482f8fcd1daa3fe4028c30f009b08a41068363235900d600e803500263d8c026918d0f52437c02894f91d6501460869176809b3af40288fe2806b007c00e80131d463f5c7dc8fbf004308343ca401d803e1afc01a807f011a007418e828b0d7e170c1c684a300264d0410480210d3a0e840268f87048e040c096846f01da1eea010cfff0e4e3ea200ec093011a0e3403f84a3006a007c35f8013012a1a7400e831d0b86008402680651d5d013635f8d1f0d7a4d14026406584121afc2e1831d083e055c009809680430e3435f801314e2347a00ec01f006a01fc0468093012a1a7425186bf00260c742e180211d1a04b400e80651a3d008601a801f00fe0234049809501323a7c35f85c304120e8434e84a3002600b4039871d0f3611bc0108f868133025434e838d0d7e004c538831d0b86347a04ac013012a3b6204bcd17268a443419b409580263ffc04b8fa9061e128c04c8209012a4e7204cc30f0d7e0c7410b8c54812f040487793b8812b1c8c39d94892945024e35f801f098a00d403f86bf0946004c80e869d061a0072046c07f006a007c35f84c30d7e004c18684a3011a02460098f50811b1a7400e407f803e3c2c01ac035093e007c35f8061898a018203dc4c300c100d603d869d003e00d424f86bf0026131435f830b003901ee00f807780263c5202cc69d09b100d602c80352c9e39c2032cc4d17dd00d600f86bf0026130c01a4061863a170c6884035893e1afc793869d0069016602c801f00c23c6434e838d0732127c35f8013075a1e8c38f939d041229c49d6406180263cdc0168399093e004c78a810d2775016600f86bf0986127c03580c880a34f8c1a49028809b443437f81bb0b3500861148021286e347c602822928d632c2023cfdf008b4b5ca324035803a359c181910d26ca2f1a010ccb12a4a328200fc01f0d7e36fc00c401f8d7e15bc2ff8018803b359ca928d10803712ac21f4019ac9a01f401080130032443400d801d01b6007c342868b0246474c01a860327ca069c94984df0892481c3a686e4806b09a4389401f8032008400d801d0026443400f401d803a00d40fd88b7250602da01ad0d902a50076277859521c61ccc3f680648037008401a812301b6474c00d81fb00b200740c891bf04e60fa4118401d803200d4010801b00b2004c00e910d00a1006e01a801d0246008406d91d300321a2c3428013221a006c0c88c0504d21da494a93e50c060ddc2688c9104e6143c7e9804d05aa556a00dc035003a048c01080db23a649a400c868b071a004c886804508921114054801b261a0d3c277932f252a15d200ec1230042036c8e980190d161a1431c929527ca180c26880b125060072022c623008a1b4c3658d76808b188c68f86c71a35007631c80190026011c27780450382161400e81a7074a49d2023c68b0c9900d601080190026011caaf8191030a05e40c5893d006a018402c910d00ed01866028013006a) (ReplayFast.packedGroup 6 0xd40348f291ce208540008fdd1fda00b409e94011fe902d601a8f25006a006403489e1145639c410a80710e464284252948304923e0a04ac095201900d600c8069016a000401a876d1eba3b4405b9050806b02d47b78035016a3a0c05a821900d200644f080db04761c8485b8f5d02463ce4781802d23de041c19983fd159d00d605a80351dd640bc56e9482806b10b43498034816b006405a8069000202ec3b68f3c817701a40518069003202ec4f080c580023a2c0b284a526d6092205dc069016f0864089913d06be0b9a05ac019016a39fc79a82170976036c1108c7b0cd22b9205ac069000239d400c806913c2000477a8165020e068a034c0691b4e01a400c80b5240a416c832808113c204847d586930cfe042c51340b5803201a4057c4bb010242fc06d812114f20da41b6916d033a0654a0d8315188248ba034cf1d1cee01a400c80af1ea602c620c825e815f006403489e11dee02447a48099042e011204cc39f1e7501a678e80691ced02364f0834680d33d4c7a780690032011c7a4808d020e10ba046c4bb08323d4410d80710e4a280c9c68675011a431c796408d9a9e0f0caae40478226086c023807080d30064034813d1e91022e26b889680d300647a7867f085a20141a3821b07463bdc20682210116156415182dd0f6e036c1a58ade808f3d443928a032a0e3d3a00cc0051b4e0062022c55f04520bfa00cc04500ea011400c80051daa004c76c83a11d5e4a1c76b8ec525360c843c94045803200149348005008a011c04680050032004c022804700d23fb47fa96290f4646ac4d183c309ea48d2034c0010089011e023800100260262023c399002612641d687a306c60eb43d1871f000250248214045800a00649348f4b000a00647a48045008e3cec24883e31aae3bdc0848bad030e2a8a022c04728be0f4c1ed90b1022a1244204838924c20cec03483e31c2e5124022406982262eb2023c96f13450116a2f83c302264e2a00cc0191ce6006402280050026320c05880471cf612641d487a30f021a2425e81232aba4ab49964047803239ec0028019008a004c74080b51cf1011673b8019808a0014023856f0bfe0064091856f0bfe12f4344929d2cd201a2023c047008a001400980af20123f8ca289000815f011c0228f1907321264016937110c20f0ca2f93bb020e3e22023c045000a004c023836b1ec5011e0228047262e1e8c38f810f015e085c0384047aaca01160028f53002601147ff8ff9008e3fdc3448df91b5e1adc034929c808b011425e838d0d1259a47968dbf00d20834aba4045802602dc7a48f2d008a3d2a05bd05920be40741e48491169e043c7d440b19b4a0062057c113020e3e4a056cffd015300047f940a5864a0e649d387a3017254f47784005800a015204bc0011e35013e0008fec802f00047f684f50cfe05a2002c04f000a005c031c0011e55013e00b80a8806f47b473f4017806e028c01b806300f6005c052826b07320c940278e470056156417583ab26de104c3d183c31e06054497f404f87320c9425e804f0056025a027c399064a013ca9d8e30814b00dc00b806300bb481403d805d09424e9c00087ab0e7a02e4271405da40a0caa00bc037000201ec00b8e74806f3d3c031807b006e017404491ed1c7600ac78580891cee086c03787230e7602948fb8ef6814b39dca2c8f0b0e920c24086811d1431017603d800500c600dc785805d017e3bda04ec49d29a5017605c808729c20474af9841f03f6460c40892e5029609ecad640379ea600dc192806300f638ec02e804f0ab23bdc2098f3b073a1e6202ece3b005639dc10d806f0e3a42444ec8f3a809f04941c784bd083e4a8201bcf5300c6481403d8e77005a086c037871d212212f402e8dbd1e761b746a78929073a0f0c1e28037068a557402795ee80c700140318f3500c63d64052807b013a018c78983c9022226fa052c07b013a0e6403180a527a6390a052c07b013a018c00283c9137e043c0858efe813b3d3c031c005014a3cbc03d806301390296052809d0157000479e40a5814a02760028f2d1e9201ec204809d1c7600ac1e484910cfe1eca04ec0051e5a3d2403d809d01563c2c24b8409043219fc2b58111061252943da812b0ee61dd416d82a1295102ae03d809d010201741e48aa312de2a6a04ec0ab000a01ec04e80ad00023ada056c21b00024034249840900ad0276055807b064a0272055ce771e923064054c0051e590296a81807a802f0e640168814800b001400b80a380023d0a032c48b261251ca002c065000a04d4002807b002e0194b1384c1154e271c04ec0010ab24e1c79e4065802e01ec0328005002e01ec04e84f328e60f0c000849907320eac3d181512356151479e409d802e01ec04e8004814347d4a39409d873212641d687a302a2034204dd5370b521512032c39909320192002c07b002e001403ac0011ce9019692e904880c70e640e9404ba5ca191a002c39907561e8c10d800505cd005e7a7801725ee005c03d804b1cb23994032855905d9012e03a801700c608641c5804b02420cfc24584d3037606dc7a681e71e922d04601867f058a4f52032cb531cc9018e00b821900c9015e0898062802f01d4b13807b009601d400b809d00ae412403d804b00ea005c04e80570442026c0508ec5043631c406d8ae507f2)) (q (ReplayFast.packedGroup 6 0x18e34484bd07ae5572025c03b1ea23d3479d809902c500ee0019627007601d4025404d8cfe129403f404b8076000cb138e768077006400981650046000c01d804300020834025837d2081012e0008045816e3cf201dc0190046000c01d8043897a010c06d904907ae048c8e990c725f6482c20e8ba909d100ee7a4820d00d6044c0388723214200ec12b913d0cfe0f0c1b2805707fa004c00c802301b608844e786ed15d100ee0098f4e801b0e5c78d40038006025c78e80038006018c796800380760034001920500e900ee00680030037481473b400d805a006c006800124fe3d12006c013003600040168003240a006401a806f0e4a280c00685d51e86090c7a3400d803600b40019205002600d403787250e9e0064011888f008a00ec1af8399001a3d84103880505463bfa022c02d00de223c38e835d0732421c01d8f61100a1ddc77f812b020e03ba01dcd4f078600b44478399051a45bcab88f5e803700b4001801900363d4443280450076175c0268f52807700640168233041a3d4443285dd097a370c90280190086088447a81671dee107c08c813701b6518c0258683011e00ec01340458046176c25e8689071a51bc0b38ef68037004c01680191e9e08345ce85591e9a17547a9958f1e9d005633f8b55297d000e00a80630036369c00a80ab008a006c00a81fb02ca0204090810f23d60f0c25283a70f461cac3c083330006024c21e40458652006e00d8f2f003639cc00a801b008a3cdcb1487a30e3e5022022c0150036004c79a821b094a0ec43d1810f0e3e48a4779401b808a39e4022801b00260054016927f1eb5011600d8013002a0114522810f086e39b2022c1d1002900e685c953680370054000801b02ca3b1c04a9040803700540008165021e006c0a78ecc80370314089867f003500d610782111629006e016916f0345005600d8da71e5a00d400c80450d7e177400d81fb0102006402190bf01b604848d791eb002a00ec01c85e92262484490986e50a4a12fa022c32502ca0114832905b021e532c7d540459e9e006401a85d50432043c02240358652006a011c5e10026177a00dcf2d1cee083492f40198032025c78e8019803600d400980191b4e01a200fc001076239d41b38f44803700d400980190d7e006c9438091004608cc432826f195d006e01a80130032006c00f920500d3000473a8f45009b0c2c026401f803200d400d830b240a004c73b804d1ea1006e00c801f006a004c00080691e5639d479e8f45005a0e6c00d4069810208cc52f82291e89007e01a8019003e004c7968f511e920264217803500263d446d3806d1ced01167a88f491dee0264022403580d200d40514069806a3d3a027c0c9156900d6057801900f2013c03480350d7e1f7c491834301b219e435f80011fe212c405d8645018e0acc6ba89cb19e501e6034803500321afc3ef8923009e3fec3228eaf042a0884643404f803219e4027801900d200d400086bf0fbe248c03c84b9096203546b1407980be12c44c6404f803200d403487df0d7e248c05a80190cf2006403480350fbe1afc491804f06861afc185808d16061a3c2f985fb229e12e40c6844900f102360548d64809f006403480350d7e1f7c49182190616123c1a186bf009e1a3c330822115b5013e6ba8d1d0802062c592403580321afc034808d009e032401a80d701b3000455a86451fe1013e01a801901ae000402786771fd9013e06b8001006a006435f8a3700321afc34984f5009d035e00c86bf00d2023401a8eaf1fee3fec33b84a70c8a044c06380c90d2635d2063c04f2876358c0c38bce806b006401a80c70cee02aa06ac6451e8102361a6808c818f006435f8693041e322201ac019018e006435f8069006a2adc06a834d287602d206ac0190d7e01a401a808d283202d605a8ab48193307497c4035806a0062063c6771e9102d635f826e811b07ec279945b0aa24a0c5959616806b1afc34986790616347401a8191011a3e346b2407f83ba1f641b293f7074d01e61f380790c8a2c8c6a983f31ab901e603f905c80d302d403c801900d2481404086bf0d2600048968ab6816b01a4057c019240a020435f86930cf22ada034c0691e4a01a478c80691ce201e400c82152b0d01a60348f3500d201e473f9567003101a605a8e73003201e405a86790616000435f816500d212c41d687a30e3e036c05791991f1d02ee25886452bce45f2034c693072601a205ac079041e0064ac380748153064468e40799e3a02a403c8081217e0db406d92050032048482b86bf0d260c2c33d8bd11a3a042c05a8fa680f302a4040812100f2036c85f8019240a1afc349830b0cf22f4468e810f09be307c1568cf50572334c12d828f19220ee429386e4816b56e418f92c881533d3c73b821b1e5a006433c80db1cee02a40578ef7020e205a054cf490152129ca4d8ef6815f1afc4f092cb2b7227cc941861d063e35e2054c9e11e963cb48e08f4880d300d455b404f97a2061c6b240358e2a2f4200cc0352c4e00d40348019009e3ce49028f5d010242fc4f083911e063dbca6b83971e8d013e00c80af006b01a404b8069000239d40348035002600041b58f44806b01a400c8035016a1db4027803500d202a401a801900d2278451580011d5a000410a80710e4642842b68f84816b00d479280b50032) (q (ReplayFast.packedGroup 6 0x1e8c1b18ecc805f009c0178057826a002a017c02f00ae45fc3de40578016000c1958ead096608544e9402f8b9a009e0558027005e00de2b7800100ad00be010800101660cac32a8f1a804f00047a280011e86009c195800b2c4e00049c78e74804f00047a280011e8612b49ed87a3235605442bc839b00023c6c4048e748043000c005400d824e4c3a005c027012e00842b7800d00ea002c0008f2b012e00842b7816507561e8c0a880d1005e000473a800b00023cac97b803680d308a4b3140378016000405580371e5500f68d58151013500de01080970ade13cca39816507860eac3d191ab02a200842d58096805f025c010856f0019008601080690002002c0098021292a394401792a71b12186472d80ff09f2087c25280a1081a155c725402f802600847309495012e0d24714400d82ca0032010c0011e8600bcb2d8020805f0084009800b000200bc2dc9014805f008401b920900160e6c000802f1d6d00de04b839b004200042ff803709da0ac41a1803d252a1ba4155930b1da212c41d8830b0452504201ec39b0692366a01bc00b012e00041b58eb680430f2c0108013012e000401e90431d9e268c1e184a524da1e0c08990948043002c0108096805f3264985402180023adc009901507362fcc985400d80525952005c021012e003401780791c86002c72283ab0f4605448ea92db0cf2390400c8e46805f00bc010800d006e38f40058e4500e209aa01bc0970042003472180371c66013657384ad243900de010800d012e390c10c804d021614aa017c021001a025c721800b1c8a389c016828d1c8200bc71f801912a6391a017c021001a025c7218e27005a4f2438f87a30436223c6a783b122de0f0ca8d84b30cea38f4ab68e32801b00340448037005e025c000832b233647b43d18e750e3e463a023c4b3043647ba01bc00b0042025c0068047011201fc01b84b3278101fea848f58801b00bc04b800d00420004015800b064a01fc0468f3f23c24c5c9b787a30786156417581510c01023604080750056463c4a6828d0e3e0e647af87a3003214b2040c0011e8901fe017800d012e0004015808100fe39d2040c4b908320e3c092962308b20f0c33a950d279d01fe4a6821b22de353c031c6752add00be000802b2a363cf2006c021012e002ca848f59005e3d841cc807f1cfe0e641d587a50e3200ac9b783c328e218543d08dd51ba20c941e2934125620824031948b0996103c0f3913b22e20334069800c80ff00acb2a402f8042002ca848f591eda387c25c86210042002c4f080632a123d640918021012e39fc042800b1eda0cbc1069587020e3dbc5118a1b0baa0d62005c00b004f000471c400b80fe025c010800b0112009c8f69357073600ac3d1874b0e2e3c340619336804f4d5c3d1951523da3d62005c02b07364dbc1e193570f4605443d080810016548c2038325296d002e015839b26de0f0c9ab87a50e321e8c3c087a1011a045c0339331011e00bc00580272bbe101c0d28696811b4d5c3d1874b02a2541c3888ef881030f0ca8a8f592c463d8404092b11dfd02061928c8480ff0e6c04b8001029e39d201ec09700020dac73a40218796004c01e8e45007a389c0108096807b01fc046826b00fe00f4046407f80fe02040098e8080ff0234b2d809726ae1ea43f490df07362364015936f0f46020419280bd0ade01fa046c08d0416025a046c013011a54247ad408d812e00ac2b7832507364d5c46c936f0f461ea486f87e900ff18542af807f076a1e5a03fc74b0452092ca5682410a2e01fa040c097010208341b580130ade45d438f87a3011a011c9d38f6316f646347b8408d9a9e0f0c1b5838d0026558ca2e8f628103025c1b58013041a55da03fc07f0ab61e5c2d785ad0cbe13242f3407f8c6618d42d84079873238fa012c119083e4b2c97283a5004901de15182132b8501c61c7812523ca588c03383a305d21202037c7a30e3e04349b6406d88264dea022c559008901a60008e5e808b0414206821300890096154866f00490116022856a80c73c040098efe80af3d14025c0131e85011e03b8f12808b0a8c637404384260af200fc11b2cbd006635f85d50009005e17782f3131500362b1950e8007000c00687df0006003400b80190046018c2ed400d8006589c00f8f1d001a000475684f50dd20b9a00bc003002e1f7c00180170032010c01140178026007c0018019002e17547948045146e589c00f80ad00023fb4000803b1d5901160018ff72ca6129c7fe803b1d5d005e0019627003e00640118013015a005c4028045001a011c7588e87270619fc51584a5081a4fda023c21500023fb427a804c808b007c78e4017803e02b4022801f0002005a022cff71ffa3fe475784910077085401d4017802e3fba00fc003003e1f7c001801f00964a1c02381652ca64a1c01f80451cf23a04100824c808f000c00f80470fbe3d22023c003003e4a1c7a78219069a19fc0239625136603fc02b40478006007c9438f4f0096011c73b404b8096006400f85d500064a1c0b296270fbe4a1c1a6803f008a39e4741824d094a08640f64045800201147a1404b8032007c2ea800300963d4a02bc42715a5012e9438f4f0432589c3ef8e771e92129c01dd13d06ca015a00fc0030032008c01d85db00c6012c01d80032c4e000479e84a5003d) (ReplayFast.packedGroup 6 0x463c10d87250e421d3c38c92cf28ed01460378055000e01745bd805100f9012e02f801b000a015c026804b25160082025c055001a009c8c7821b00e61c92024c00700b9010e08984911699001e031804b001a01240848003004e00a421680070026008490087250e3a1d3c84380428097014c03e8049094e015402580210ab2083c91987dd2142001402f8249013201a2029c00500be2014034804b00420154107804902160042024c04d00a6015402480210006086c0358085009a27840918069020e41ca024c04d016201340248053801a012c002807100bd0126024802100a6018e4f0806880a71db4037821109721064083835b0d3d0126024800300d615bc2d385dd010a08cc03f8a5e8093012401082150ab2000c01380290eda01bc6a780632285013e001808280230a8c008404b800a0126009805e804b000c135400580d6000c012804d23da0014044403f822212a45ae403989ae00e4853402d8006009a00dc42d000d00462ac8b53081a31d2001c00300ba004400d802c80770174016c04d0952001c009804d001a00ec010401b80060044043800d00ba0154184810d003601a400fc11d00da286200dc00300ba0044006810d00aa0c2404380e5003e01bc9b687230e76027403d804900360084016805f006b024c01a402d8a26000c008800d00ba04349b687230e761c8485b872521be280c38e802d00aa085c184803f256a0b64029822b050200bc8d8952f235203ac0b0401b80aa0174086936d0e4a1d3c009801a8093000c008805500ba0034086801f00de4db4391873b013a01ec10b808700ae022c0108b7b0102008c027401f8006004402e800d021a015400f8725005e280c387924900f601543ef83d72092015c01784d3211e0084009932300be020428e401fa70249a40104011802201341c7800300ba01540238127254e00842ac804b00d2040c15191b300fa02fc03d84b7261e188433a808d00bd0046001805d085a12a400380130042004421680070026008402a820f0ab2000c02e8075008e007c89a807a803f046c03383a30092109499e838b25ca007a046c0550006017418482192a0a1f843ad94f6804b10b42d38006800b053400240158d3a549c55c8303221a4d943864011808a01a2003c00700220154026805f002a0174254802500d20234010880f078602aa012c04d002a0174254805500be103401280212a0e44a42b54025804a0f2a00ac05500be000c05189e100f6124420483cb0042155440783c30029028e02a805f00d2593405180208023013403783c9000e015402f801100ba12a40548069011a0084055d28d2252541a046c07f04660232054c06f00be0044026805d09520f24a5c87b50e9e015400dc71100bd00460378055009a000c01392210efe006c00880688037278496b807a802301bc02692210f0e1d3c388400780aa013402f800d005e02a4037801100ba006c0138007271e0082003d28700ae00bc28080068023003402a8003004e00441cf8327081a4a3a00dc3090035004603489e1002201ea054c3c9001a51b402a40a5a402428c12440a3aa0e0ecc3eb4011841a00a41d08409251e49f4008908a80ef0864122404380ee010a050c21904a5026e8bc90ad28e502661d18117027610945808b95223e030424640978ab208548a140958ab2085439b406d883e047404792e500d9024e18e8c8d0eed00d611080351495024618487b0811b12a408d828b072204445af84c1267a11e4024404b809602e2036d1c323ce029a025c127071e106499e808f00924ba423c804a803f0504047811b003e48442f294b104fa480c0d28476804b4a1c12a401b819e12a4899400b82220a1a003c39f06590016026805d0016006c00683cb268208241c785a7004e01540108555000a01bc192802b00fe001c03d8025074201b40344007824a0e3cb1191e5078619d4003400598461db4824817700f614dc034802f0f220012003d50d06650006000800681030004137407f8002219203cc0011b8101d60008dc280df0004796406980023bda02fc0011ea101760008f0a80af00047a6404d80023d22023c0011b7d00de0008dbc805f000479d4027800238ea010c0011e9d006e000801a801700047a480011e16048c0069205001500360008e76801700042d38357254e176c11988651949000600080370016147c03c400b8736008402b84b30016008400684b300ae0e6c0008e71254e09b478f80ff08761034992400d80ae00841cd800d233e39c2006d64f0001002e03783a88003028c04b80790002011c000800b0006009c0178f0680030134005800d000601a419583252992017c00083ad1e7e169479e404d809a01d4005800d00b9013603a8021001a3c840058003014a015a025c38f083e012a006c079012e013400680aa80f3002c001832a8043002c0018f04801b0084006807501ea025c033838f086a154c20c83a309d605940008dbb071e019c30983aa80d300040138f2a801b008403a838f00d201e478a84b307621e8c0a891d50cea19e40068f7080f301a40008ff480d3025c195820f061201a202bc0271e31012e08f8458804f0004013804b0016000c195802f012e01d402b800b0006013419540578002015c79e402fa33a112a013c081000200bc9348026805f002c0138003065600bc7f9919b026a)))) (q (q (ReplayFast.packedGroup 5 0x44e2004c00b009a0174000805f000a0034086804f005a2dfc08e90cd019e281a000c055001201f4009802100f600dc03c802d0002079433c830b003201bc01591d50fb61f743f08719216e1eb43ad80a109361b5436b833506661a6c32183ff09aa0f140ed80408033006402b800b25860132000c055001201f40098021000219e4185802f04890066009800900320034016805503ce144c011802100360094037809b010230d2012c021273200b200dc00b009a4d0402a802d036e41249cc806e8033004c010802d001201f40148679012d00460bb80688013004c010800b009a011c03a802d0022015c00c800d001212f402a918f0e4242dc853914f00dd002600c800d0022017400d802d0026008402b95830e421c64392874f0b4e00dc03c8559042a00a474291f9001200cc01881e926ea080c172822c8037006402e800d0022015c0098021005a4fe48c740198022015c0098021001601340238075005a01549cc806f00c2005e00580250099004600980188017002c03e801b0026004402b8019000e10b401d801100ae00e403784f3001601f400d80130032012402a801701fe00840169473078612a406780908023015400d8013004219fc01681e7002201741848077005f58b43aa4011800e01ec00d80130042015410c802d00220034014802e8023005c07f801b0026008408b801100d100e6005807d0036004c010802d007a01740038055003200e402b403d805a006c009803f0041005e00d8013004200b400b805d007a00fc037403d802e017408880030036004c010805501120864509922b044100be00d8013004210240174017802e0152017c0430019005e00d80130042084c2ac800700f619fc005807d005a475400c87db0fba1f8402b871921421e0c85d918f00de003489d809f01960f0c032400b80160174003807b092a006c0098021005a0114037801700aa00f43c689d9005d0116005805d000e01ec00d8013004201143c290a107922efa022d2210059005e00d8013004200b400680290129002e35f801b002610b43498111095e006c00980210cee00b400b800d267200a4927821d014a1c94391840700d21dd439d808f0015005e1868111095e053400d8013004219dc35f842d008a01a4047811b17762e442618425002e4b24849831b014d011600d8013008a0082013c04b00be0014006802700420144955806e80a3001c02e805f00360134002800d004e008410e810d0b9a4212013c05f003600140068007009e0134025800700ba144c01380cf24d201bc1ac8b7b141202049f9404b804e017c00d8005001a001c02e804d00aa012c03780510042) (ReplayFast.packedGroup 3 0x17c002800d0016013401691750e4a1fa4130807b00aa000402f83a100b201f2007c009005a000402f8005001a00a403d800b009a000c0108555001e01bc1928055010a4f2410d91430e3a19d496c80690232005422b84bd00210056000805f000a0034010800f00de00b4014805524864f22008c07d0bba0052007c00100be00842aa8009005a001400680290016013410e8019001e01f433c9109020e0042007c00b009a0e1c00484bd268e01a4016800100be00140068029020e480438e908700f6104c1d085552916003c15180f28033002c1eb804c8013000402f807b000a0034004806900ba043401680290abe)) (q (ReplayFast.packedGroup 2 0x3c005804d00220f5c03e801d00f6126c000805f0d3a01bc023807501d20f0c1c68005001a000c04280231a9e2a5c55782090a6e11242d140158016013400883d700de0f0c000805f000a0034016802906661dfc192800f00f6016c9658c8500d1004600880550002017c002820d0019004600780090002) (q (ReplayFast.packedGroup 1 0xd2002c001000e005a000c0110786003c004802d0002017c002800d005201ec1d0800b009a0f5c091806f064a0ccc3bf8015253a101c9374015802a) (ReplayFast.packedGroup 0 0x2800d00060004013801300aa001c027805d001601340868309003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33263 : (runProg 6 (evenMask 217) (s33263,get4 s33263 0) p33263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h30 h36 h38 h44 h56 h71 h74 h82 h85 h88 h94 h99 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R Z7673 u88 88),(R u1 Z3 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4728,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2242 44),Z5347,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2944 121),(R Z6536 u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z390,Z4112,Z390,Z390⟩,⟨(R u27 Z1396 27),(R Z4856 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,Z5493,Z2427,Z2427⟩,⟨Z3186,(R (R Z6899 u7 7) u71 71),Z3186,Z3186⟩⟩,⟨⟨Z673,Z4328,Z673,Z673⟩,⟨(R u91 Z1598 91),Z4999,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,(R (R Z5713 u36 36) u56 56),Z2600,Z2600⟩,⟨Z3311,(R (R Z7066 u7 7) u71 71),Z3311,Z3311⟩⟩,⟨⟨Z815,Z4550,Z815,Z815⟩,⟨(R u101 Z1902 101),(R Z5134 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z5968,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3633,Z7305,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u8 8),Z7755,(R u65 Z31 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R Z4762 u8 8),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨(R u101 Z2313 101),Z5390,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R Z6626 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4164,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1447,(R Z4876 u8 8),Z1447,Z1447⟩,⟨Z2444,(R Z5538 u56 56),Z2444,Z2444⟩,⟨Z3234,Z6940,Z3234,Z3234⟩⟩,⟨⟨(R u74 Z708 74),Z4380,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R (R Z1658 u88 88) u94 94),Z5045,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2674,Z5750,Z2674,Z2674⟩,⟨Z3375,(R (R (R Z7113 u7 7) u71 71) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4596,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1972 37),(R Z5156 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2803,Z6092,Z2803,Z2803⟩,⟨Z3689,(R Z7369 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4018 u8 8),(R Z7784 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4789 u8 8) u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2355 u38 38),Z5432,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3052,(R (R Z6744 u7 7) u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),Z4226,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1510 30),Z4904,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5604 u56 56),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3265,Z6998,Z3265,Z3265⟩⟩,⟨⟨Z763,(R Z4456 u56 56),Z763,Z763⟩,⟨(R Z1762 u66 66),(R Z5084 u56 56),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2690,(R (R Z5783 u36 36) u56 56),Z2690,Z2690⟩,⟨Z3509,(R (R (R Z7141 u7 7) u71 71) u99 99),Z3509,Z3509⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4652,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z2112,(R Z5179 u56 56),Z2112,Z2112⟩,⟨Z2849,(R (R (R Z6139 u7 7) u71 71) u104 104),Z2849,Z2849⟩,⟨Z3756,Z7449,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4050,(R Z7811 u104 104),(R Z190 u66 66)⟩,⟨(R u91 Z1378 91),(R Z4826 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,(R Z5468 u36 36),Z2388,Z2388⟩,⟨(R u121 Z3132 121),(R Z6854 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z608,Z4280,Z608,Z608⟩,⟨(R u27 Z1554 27),Z4957,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2567 u18 18),(R Z5669 u36 36),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3295,Z7026,Z3295,Z3295⟩⟩,⟨⟨(R Z798 u8 8),Z4512,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 Z1882 37),(R Z5111 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z5843 u56 56),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3568,(R (R Z7164 u7 7) u71 71),Z3568,Z3568⟩⟩,⟨⟨Z995,Z4686,Z995,Z995⟩,⟨(R u44 Z2172 44),Z5235,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6246 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3817,(R Z7646 u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R Z7680 u88 88),(R u1 Z10 1)⟩,⟨Z1095,(R (R Z4741 u8 8) u36 36),Z1095,Z1095⟩,⟨(R u37 Z2278 37),Z5360,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2948 57),Z6547,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),Z4128,(R (R (R Z404 u71 71) u88 88) u104 104),(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1401 27),(R (R Z4860 u8 8) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,(R Z5504 u56 56),Z2432,Z2432⟩,⟨Z3198,Z6922,Z3198,Z3198⟩⟩,⟨⟨Z680,Z4340,Z680,Z680⟩,⟨(R u30 Z1620 30),(R Z5014 u36 36),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2641 u99 99),(R Z5728 u56 56),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3315,(R (R (R Z7073 u7 7) u71 71) u99 99),Z3315,Z3315⟩⟩,⟨⟨Z819,(R Z4564 u36 36),Z819,Z819⟩,⟨(R u101 Z1937 101),Z5140,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2791,(R Z5996 u99 99),Z2791,Z2791⟩,⟨Z3641,(R Z7337 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3994 u8 8),Z7761,(R u1 Z36 1)⟩,⟨(R u21 Z1152 21),(R Z4767 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2322 101),Z5400,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),(R Z6722 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4176 u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z4885 u8 8) u56 56),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u44 Z2448 44),(R Z5550 u36 36),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3245,Z6945,Z3245,Z3245⟩⟩,⟨⟨(R Z721 u94 94),Z4398,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5066,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2678,(R Z5761 u36 36),Z2678,Z2678⟩,⟨Z3441,(R (R (R Z7117 u7 7) u71 71) u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u82 Z910 82),(R Z4608 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5165,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2817,(R (R Z6110 u7 7) u71 71),Z2817,Z2817⟩,⟨Z3694,(R Z7375 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z172,(R Z4026 u8 8),(R Z7788 u99 99),Z172⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4801 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2367,Z5443,Z2367,Z2367⟩,⟨Z3089,Z6769,Z3089,Z3089⟩⟩,⟨⟨Z560,Z4242,Z560,Z560⟩,⟨(R u30 Z1514 30),Z4914,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u57 Z2490 57),(R Z5628 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,(R Z7004 u99 99),Z3271,Z3271⟩⟩,⟨⟨(R Z774 u71 71),Z4470,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1788 u36 36),Z5091,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2694,(R Z5788 u36 36),Z2694,Z2694⟩,⟨Z3517,(R (R (R Z7146 u7 7) u71 71) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u27 Z945 27),(R Z4660 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2128 44),(R Z5183 u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2855,(R (R Z6147 u7 7) u71 71),Z2855,Z2855⟩,⟨Z3780,(R Z7460 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4068,Z7833,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1382 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2401,(R Z5472 u36 36),Z2401,Z2401⟩,⟨(R u121 Z3142 121),Z6869,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z628,Z4292,Z628,Z628⟩,⟨(R u27 Z1570 27),Z4964,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2577 82),Z5688,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3299,Z7033,Z3299,Z3299⟩⟩,⟨⟨(R Z802 u8 8),Z4524,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1889 101),Z5116,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z5850,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3575,(R (R Z7168 u7 7) u71 71),Z3575,Z3575⟩⟩,⟨⟨Z1009,Z4700,Z1009,Z1009⟩,⟨(R Z2219 u108 108),Z5251,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),Z6272,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3824,(R Z7650 u88 88),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3890,(R Z7737 u99 99),(R u1 Z17 1)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R Z4752 u8 8),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z2290 37),Z5372,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2952 57),Z6562,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4144,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1423 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2436 44),Z5508,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3207 u94 94),Z6927,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u30 Z687 30),Z4352,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1631,Z5022,Z1631,Z1631⟩,⟨(R Z2646 u99 99),(R Z5734 u56 56),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3339,(R (R Z7078 u7 7) u71 71),Z3339,Z3339⟩⟩,⟨⟨Z823,(R (R Z4574 u36 36) u56 56),Z823,Z823⟩,⟨(R u101 Z1941 101),Z5146,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2795,(R (R Z6029 u7 7) u71 71),Z2795,Z2795⟩,⟨Z3647,(R Z7354 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4002 u8 8),Z7768,(R u1 Z90 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4775 u8 8),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2341,(R Z5408 u56 56),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6732 u7 7) u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z512,Z4184,Z512,Z512⟩,⟨(R u30 Z1502 30),(R (R Z4890 u8 8) u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u44 Z2452 44),(R Z5583 u56 56),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3252,(R Z6976 u88 88),Z3252,Z3252⟩⟩,⟨⟨Z737,Z4416,Z737,Z737⟩,⟨(R (R Z1733 u36 36) u38 38),Z5072,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2682,(R Z5771 u36 36),Z2682,Z2682⟩,⟨Z3449,(R (R Z7132 u7 7) u71 71),Z3449,Z3449⟩⟩,⟨⟨(R u82 Z916 82),Z4624,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5171,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),(R (R (R Z6123 u7 7) u71 71) u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3743,Z7387,Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4034 u8 8) u56 56),(R Z7795 u99 99),Z176⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4806 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2374,Z5457,Z2374,Z2374⟩,⟨(R Z3101 u108 108),(R Z6839 u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u44 Z584 44),Z4254,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u30 Z1518 30),Z4918,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2537,(R Z5647 u56 56),Z2537,Z2537⟩,⟨Z3280,(R Z7008 u99 99),Z3280,Z3280⟩⟩,⟨⟨Z780,Z4490,Z780,Z780⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z5096,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2699,Z5799,Z2699,Z2699⟩,⟨Z3525,(R (R (R Z7150 u7 7) u71 71) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u91 Z970 91),Z4668,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u74 Z2150 74),(R Z5188 u56 56),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2886,(R (R Z6157 u7 7) u71 71),Z2886,Z2886⟩,⟨Z3789,Z7474,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4088,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R Z4840 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R Z5484 u56 56),Z2411,Z2411⟩,⟨(R u121 Z3150 121),(R (R (R Z6889 u7 7) u71 71) u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4308,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1584 91),Z4984,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2582 82),Z5699,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3303,(R (R (R Z7056 u7 7) u71 71) u88 88),Z3303,Z3303⟩⟩,⟨⟨Z807,Z4532,Z807,Z807⟩,⟨(R u101 Z1893 101),Z5122,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2758,(R Z5857 u56 56),Z2758,Z2758⟩,⟨Z3599,(R (R Z7172 u7 7) u71 71),Z3599,Z3599⟩⟩,⟨⟨(R Z1015 u18 18),(R Z4712 u56 56),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u44 Z2226 44),Z5285,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2934 121),(R Z6454 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3839,(R (R Z7656 u88 88) u99 99),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u8 8),(R Z7742 u104 104),(R u65 Z27 65)⟩,⟨(R u30 Z1110 30),(R Z4757 u8 8),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z2304 101),(R Z5379 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2956 57),(R Z6580 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4154,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1427 91),(R Z4869 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2440 44),Z5525,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3211,Z6931,Z3211,Z3211⟩⟩,⟨⟨Z701,Z4364,Z701,Z701⟩,⟨(R (R Z1654 u88 88) u94 94),Z5033,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2656,(R Z5739 u56 56),Z2656,Z2656⟩,⟨Z3353,(R (R (R Z7108 u7 7) u71 71) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z827,(R Z4582 u36 36),Z827,Z827⟩,⟨(R u37 Z1960 37),(R Z5152 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2799,(R Z6056 u88 88),Z2799,Z2799⟩,⟨Z3665,Z7360,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4010 u8 8) u36 36),(R (R Z7774 u99 99) u104 104),(R u65 Z116 65)⟩,⟨Z1202,(R Z4783 u8 8),Z1202,Z1202⟩,⟨(R Z2350 u38 38),Z5417,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z6739 u7 7) u71 71) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4212,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1506 30),(R (R Z4900 u8 8) u56 56),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2465,(R Z5594 u56 56),Z2465,Z2465⟩,⟨Z3260,(R Z6993 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z753,(R Z4432 u36 36),Z753,Z753⟩,⟨Z1750,(R Z5078 u36 36),Z1750,Z1750⟩,⟨Z2686,(R (R Z5775 u36 36) u56 56),Z2686,Z2686⟩,⟨Z3470,(R (R Z7136 u7 7) u71 71),Z3470,Z3470⟩⟩,⟨⟨(R u82 Z924 82),Z4640,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u121 Z2093 121),Z5175,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2839,(R (R (R Z6134 u7 7) u71 71) u99 99),Z2839,Z2839⟩,⟨Z3750,(R Z7429 u88 88),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z186,(R Z4042 u8 8),(R Z7806 u104 104),Z186⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4812 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2379,Z5462,Z2379,Z2379⟩,⟨(R u57 Z3106 57),(R (R Z6848 u99 99) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z596,Z4268,Z596,Z596⟩,⟨(R u30 Z1522 30),Z4939,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2558,(R Z5659 u56 56),Z2558,Z2558⟩,⟨Z3291,(R Z7014 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z787,(R Z4500 u56 56),Z787,Z787⟩,⟨(R (R Z1870 u104 104) u108 108),Z5103,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5820,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3550,(R (R Z7160 u7 7) u71 71),Z3550,Z3550⟩⟩,⟨⟨(R u91 Z980 91),(R Z4678 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2162 74),Z5192,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R Z2907 u88 88),(R (R Z6162 u7 7) u71 71),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3811,Z7482,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4098,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u91 Z1391 91),(R Z4847 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2417,Z5489,Z2417,Z2417⟩,⟨(R u30 Z3173 30),(R (R Z6895 u7 7) u71 71),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z668,Z4320,Z668,Z668⟩,⟨(R u91 Z1591 91),Z4994,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2586 82),(R Z5709 u36 36),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3307,(R (R Z7062 u7 7) u71 71),Z3307,Z3307⟩⟩,⟨⟨Z811,Z4542,Z811,Z811⟩,⟨(R u101 Z1897 101),(R Z5128 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z5871 u56 56),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3616,Z7301,Z3616,Z3616⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4720 u56 56),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u44 Z2233 44),Z5320,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),(R (R Z6464 u88 88) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3860,(R (R Z7662 u88 88) u104 104),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7676 u88 88),(R u1 Z5 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4730,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5348 u56 56),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2945 121),(R Z6538 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4116,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u27 Z1397 27),(R Z4857 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,Z5494,Z2429,Z2429⟩,⟨Z3187,(R (R Z6900 u7 7) u71 71),Z3187,Z3187⟩⟩,⟨⟨(R u30 Z674 30),(R Z4330 u36 36),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1606,Z5000,Z1606,Z1606⟩,⟨Z2616,(R Z5714 u36 36),Z2616,Z2616⟩,⟨Z3312,(R (R Z7067 u7 7) u71 71),Z3312,Z3312⟩⟩,⟨⟨Z816,Z4552,Z816,Z816⟩,⟨(R u101 Z1903 101),Z5135,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2786,(R Z5982 u88 88),Z2786,Z2786⟩,⟨Z3635,(R Z7333 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3988 u8 8),Z7756,(R u65 Z32 65)⟩,⟨Z1148,(R (R Z4764 u8 8) u56 56),Z1148,Z1148⟩,⟨(R u101 Z2316 101),Z5394,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),Z6656,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4166,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R Z4879 u8 8) u56 56),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2445,(R Z5544 u36 36),Z2445,Z2445⟩,⟨Z3237,Z6941,Z3237,Z3237⟩⟩,⟨⟨(R u74 Z710 74),(R Z4384 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1659,(R Z5051 u56 56),Z1659,Z1659⟩,⟨Z2675,Z5751,Z2675,Z2675⟩,⟨Z3376,(R (R (R Z7114 u7 7) u71 71) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4598,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1998 101),Z5159,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2804,Z6094,Z2804,Z2804⟩,⟨Z3690,(R Z7371 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4020 u8 8),(R Z7785 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4795 u8 8) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2356,(R Z5433 u36 36),Z2356,Z2356⟩,⟨(R u44 Z3064 44),(R (R Z6745 u7 7) u71 71),(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨(R u91 Z555 91),Z4228,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1511 30),Z4905,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2485 u104 104),Z5606,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3267,Z7000,Z3267,Z3267⟩⟩,⟨⟨Z766,Z4460,Z766,Z766⟩,⟨(R Z1763 u66 66),Z5085,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2691,(R (R Z5784 u36 36) u56 56),Z2691,Z2691⟩,⟨Z3510,(R (R (R Z7142 u7 7) u71 71) u99 99),Z3510,Z3510⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4656,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z2117,Z5180,Z2117,Z2117⟩,⟨Z2850,(R (R (R Z6140 u7 7) u71 71) u104 104),Z2850,Z2850⟩,⟨Z3763,Z7452,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4052,(R Z7814 u104 104),(R Z191 u66 66)⟩,⟨(R u91 Z1379 91),(R Z4827 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R (R Z5469 u36 36) u56 56),Z2389,Z2389⟩,⟨(R u121 Z3136 121),(R Z6855 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4284,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1560 27),Z4959,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,(R Z5670 u36 36),Z2568,Z2568⟩,⟨Z3296,Z7027,Z3296,Z3296⟩⟩,⟨⟨(R Z799 u8 8),(R Z4514 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1883 37),Z5112,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z5847 u56 56),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3570,(R (R Z7165 u7 7) u71 71),Z3570,Z3570⟩⟩,⟨⟨Z996,Z4688,Z996,Z996⟩,⟨(R u44 Z2175 44),Z5240,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2916 57),(R Z6248 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3820,(R Z7647 u88 88),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R (R Z7733 u99 99) u104 104),(R u1 Z11 1)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R Z4744 u8 8),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z2284 37),Z5366,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2949 57),Z6552,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4130,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u27 Z1403 27),(R (R Z4861 u8 8) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,(R Z5505 u56 56),Z2433,Z2433⟩,⟨Z3201,(R Z6923 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u30 Z681 30),Z4344,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1621 30),(R Z5018 u36 36),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2642,Z5729,Z2642,Z2642⟩,⟨Z3316,(R (R (R Z7074 u7 7) u71 71) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z820,(R Z4566 u36 36),Z820,Z820⟩,⟨(R u101 Z1938 101),Z5141,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2792,(R Z5998 u104 104),Z2792,Z2792⟩,⟨Z3642,(R Z7338 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3996 u8 8),Z7763,(R u1 Z39 1)⟩,⟨Z1155,(R Z4769 u8 8),Z1155,Z1155⟩,⟨Z2325,Z5401,Z2325,Z2325⟩,⟨(R u121 Z2981 121),(R Z6723 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4178,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1496 u94 94),(R Z4886 u8 8),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2449,Z5567,Z2449,Z2449⟩,⟨Z3246,(R Z6972 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z724,Z4404,Z724,Z724⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5067,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2679,(R (R Z5764 u36 36) u56 56),Z2679,Z2679⟩,⟨Z3443,(R (R (R Z7128 u7 7) u71 71) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u82 Z911 82),Z4612,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5166,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2824,(R (R Z6112 u7 7) u71 71),Z2824,Z2824⟩,⟨Z3696,(R Z7376 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z173,(R Z4028 u8 8),(R Z7789 u99 99),Z173⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4802 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2368,(R Z5444 u36 36),Z2368,Z2368⟩,⟨Z3096,(R Z6770 u99 99),Z3096,Z3096⟩⟩,⟨⟨Z565,Z4244,Z565,Z565⟩,⟨(R u30 Z1515 30),Z4915,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u57 Z2493 57),(R Z5634 u56 56),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3274,(R Z7005 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R Z775 u71 71),Z4472,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1789 u36 36),(R Z5092 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2695,Z5789,Z2695,Z2695⟩,⟨Z3519,(R (R (R Z7147 u7 7) u71 71) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u27 Z954 27),Z4662,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z2129 44),Z5184,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2856,(R (R Z6148 u7 7) u71 71),Z2856,Z2856⟩,⟨Z3783,(R Z7462 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z247,Z4076,Z7836,Z247⟩,⟨(R u91 Z1383 91),(R Z4836 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,(R Z5477 u56 56),Z2403,Z2403⟩,⟨(R u121 Z3143 121),Z6871,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z634,Z4296,Z634,Z634⟩,⟨(R u27 Z1571 27),Z4967,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2578,(R Z5689 u56 56),Z2578,Z2578⟩,⟨Z3300,Z7035,Z3300,Z3300⟩⟩,⟨⟨(R Z803 u8 8),Z4526,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1890 101),(R Z5117 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),Z5851,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3577,(R (R Z7169 u7 7) u71 71),Z3577,Z3577⟩⟩,⟨⟨(R Z1011 u18 18),Z4704,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5252,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2931 121),Z6276,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3830,(R (R (R Z7652 u88 88) u99 99) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3891,(R Z7738 u99 99),(R u65 Z24 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),(R Z4753 u8 8),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z2291 37),(R Z5376 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2953 57),Z6564,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,(R Z5511 u36 36),Z2437,Z2437⟩,⟨(R Z3208 u94 94),Z6928,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4356 u56 56),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1642,Z5026,Z1642,Z1642⟩,⟨Z2647,Z5735,Z2647,Z2647⟩,⟨Z3341,(R (R Z7079 u7 7) u71 71),Z3341,Z3341⟩⟩,⟨⟨Z824,(R (R Z4576 u36 36) u56 56),Z824,Z824⟩,⟨(R Z1957 u104 104),Z5147,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2796,(R (R Z6030 u7 7) u71 71),Z2796,Z2796⟩,⟨Z3649,Z7356,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4004 u8 8),(R (R Z7770 u99 99) u104 104),(R u1 Z91 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z4776 u8 8),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2342,Z5409,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6733 u7 7) u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4186,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1503 30),(R (R Z4894 u8 8) u56 56),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u44 Z2453 44),Z5587,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3257,(R Z6977 u88 88),Z3257,Z3257⟩⟩,⟨⟨Z747,Z4420,Z747,Z747⟩,⟨(R (R Z1734 u36 36) u38 38),Z5075,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2683,(R Z5772 u36 36),Z2683,Z2683⟩,⟨Z3463,(R (R Z7133 u7 7) u71 71),Z3463,Z3463⟩⟩,⟨⟨(R u82 Z918 82),Z4626,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u57 Z2067 57),Z5172,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2834,(R (R (R Z6124 u7 7) u71 71) u88 88),Z2834,Z2834⟩,⟨Z3746,Z7394,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4036 u8 8) u56 56),(R Z7803 u104 104),Z177⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4809 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2376,Z5459,Z2376,Z2376⟩,⟨(R Z3102 u108 108),Z6842,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),Z4256,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u30 Z1519 30),Z4924,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2541,(R Z5648 u56 56),Z2541,Z2541⟩,⟨Z3283,(R Z7010 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z781,Z4492,Z781,Z781⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5098 u56 56),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2700,(R Z5811 u56 56),Z2700,Z2700⟩,⟨Z3539,(R (R (R Z7151 u7 7) u71 71) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u91 Z971 91),Z4670,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u74 Z2152 74),(R Z5189 u56 56),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2887,(R (R Z6158 u7 7) u71 71),Z2887,Z2887⟩,⟨Z3792,Z7475,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4092,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1388 91),(R Z4842 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z5485,Z2414,Z2414⟩,⟨Z3155,(R (R Z6891 u7 7) u71 71),Z3155,Z3155⟩⟩,⟨⟨(R Z643 u5 5),Z4312,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1585 91),Z4985,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u82 Z2583 82),(R Z5702 u56 56),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3304,(R (R Z7058 u7 7) u71 71),Z3304,Z3304⟩⟩,⟨⟨Z808,Z4536,Z808,Z808⟩,⟨(R u101 Z1894 101),Z5124,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2760,(R Z5863 u56 56),Z2760,Z2760⟩,⟨Z3602,(R Z7295 u88 88),Z3602,Z3602⟩⟩,⟨⟨(R u82 Z1018 82),(R Z4714 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u44 Z2227 44),Z5293,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2935 121),(R Z6456 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3854,(R (R Z7657 u88 88) u99 99),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u8 8),(R Z7744 u104 104),(R u65 Z28 65)⟩,⟨Z1111,(R (R Z4758 u8 8) u36 36),Z1111,Z1111⟩,⟨(R u101 Z2307 101),Z5382,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),(R Z6584 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4156,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1428 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2441 44),Z5529,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3214,(R Z6934 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u74 Z702 74),Z4368,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1655 u94 94),(R Z5038 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2662,(R Z5747 u56 56),Z2662,Z2662⟩,⟨Z3359,(R (R (R (R Z7109 u7 7) u71 71) u88 88) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z828,(R Z4584 u36 36),Z828,Z828⟩,⟨(R u37 Z1961 37),(R (R Z5153 u36 36) u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2800,(R Z6068 u99 99),Z2800,Z2800⟩,⟨Z3666,Z7361,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4012 u8 8) u36 36),(R (R Z7775 u99 99) u104 104),(R u65 Z117 65)⟩,⟨Z1203,(R Z4786 u8 8),Z1203,Z1203⟩,⟨(R Z2351 u38 38),Z5424,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6740 u7 7) u71 71) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4216 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1507 30),(R Z4901 u8 8),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2471,Z5595,Z2471,Z2471⟩,⟨Z3262,Z6995,Z3262,Z3262⟩⟩,⟨⟨Z754,Z4444,Z754,Z754⟩,⟨Z1752,Z5081,Z1752,Z1752⟩,⟨Z2687,(R Z5776 u36 36),Z2687,Z2687⟩,⟨Z3472,(R (R (R (R Z7137 u7 7) u71 71) u99 99) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u82 Z927 82),Z4644,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u121 Z2096 121),Z5176,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2840,(R (R (R Z6136 u7 7) u71 71) u99 99),Z2840,Z2840⟩,⟨Z3752,(R Z7444 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z187,(R Z4044 u8 8),(R Z7807 u104 104),Z187⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z4816 u8 8) u36 36),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2380,Z5463,Z2380,Z2380⟩,⟨(R u57 Z3110 57),(R Z6850 u99 99),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4270,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u30 Z1524 30),Z4940,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2563 u18 18),Z5661,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3292,(R Z7015 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z789,Z4504,Z789,Z789⟩,⟨(R u37 Z1878 37),Z5104,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2712 37),(R Z5824 u56 56),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3551,(R (R Z7161 u7 7) u71 71),Z3551,Z3551⟩⟩,⟨⟨(R u91 Z982 91),(R Z4680 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u74 Z2163 74),Z5214,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6165 u7 7) u71 71),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3813,Z7486,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4104,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1392 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R Z5490 u56 56),Z2418,Z2418⟩,⟨(R u30 Z3174 30),(R (R Z6896 u7 7) u71 71),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z669,Z4322,Z669,Z669⟩,⟨(R u91 Z1592 91),Z4995,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2587 82),(R Z5710 u36 36),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3308,(R (R Z7063 u7 7) u71 71),Z3308,Z3308⟩⟩,⟨⟨Z812,Z4544,Z812,Z812⟩,⟨(R u101 Z1898 101),Z5129,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z5954,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3619,Z7302,Z3619,Z3619⟩⟩,⟨⟨(R u82 Z1031 82),Z4722,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u44 Z2235 44),Z5321,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2941 121),(R Z6470 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3861,(R (R Z7663 u88 88) u104 104),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R Z7678 u88 88),(R u1 Z6 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4732,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5349,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2946,(R Z6540 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z4122,(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1398 27),(R Z4858 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,Z5496,Z2430,Z2430⟩,⟨Z3192,Z6917,Z3192,Z3192⟩⟩,⟨⟨Z675,(R Z4332 u36 36),Z675,Z675⟩,⟨(R u30 Z1608 30),Z5005,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2621,(R Z5715 u36 36),Z2621,Z2621⟩,⟨Z3313,(R (R (R Z7070 u7 7) u71 71) u88 88),Z3313,Z3313⟩⟩,⟨⟨Z817,(R Z4556 u36 36),Z817,Z817⟩,⟨(R u101 Z1904 101),Z5136,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2788,Z5990,Z2788,Z2788⟩,⟨Z3637,(R (R Z7334 u88 88) u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3990 u8 8),Z7757,(R u65 Z33 65)⟩,⟨(R u21 Z1149 21),(R Z4765 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z2317 101),Z5398,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),Z6666,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4170,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1489,(R Z4880 u8 8),Z1489,Z1489⟩,⟨(R u44 Z2446 44),(R (R Z5547 u36 36) u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3239,Z6943,Z3239,Z3239⟩⟩,⟨⟨Z712,Z4392,Z712,Z712⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5052 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2676,Z5752,Z2676,Z2676⟩,⟨Z3378,(R (R (R Z7115 u7 7) u71 71) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4604,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z5161 u56 56),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨Z2805,Z6098,Z2805,Z2805⟩,⟨Z3691,(R Z7372 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4022 u8 8),(R Z7786 u99 99),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4797 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2358,Z5436,Z2358,Z2358⟩,⟨(R u44 Z3069 44),(R (R Z6746 u7 7) u71 71),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z557 91),Z4236,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1512 30),Z4909,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5615 u36 36),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3268,(R (R Z7001 u99 99) u104 104),Z3268,Z3268⟩⟩,⟨⟨(R Z771 u71 71),Z4464,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1786 u36 36),Z5088,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2692,(R (R Z5785 u36 36) u56 56),Z2692,Z2692⟩,⟨Z3512,(R (R (R Z7143 u7 7) u71 71) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4658 u56 56),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u44 Z2119 44),Z5181,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2853,(R (R Z6145 u7 7) u71 71),Z2853,Z2853⟩,⟨Z3775,(R Z7455 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4060,(R Z7816 u104 104),(R Z193 u66 66)⟩,⟨(R u91 Z1380 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,(R Z5470 u36 36),Z2392,Z2392⟩,⟨(R u121 Z3137 121),(R Z6857 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z618,Z4288,Z618,Z618⟩,⟨(R u27 Z1564 27),(R Z4962 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u82 Z2571 82),(R Z5671 u36 36),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3297,Z7028,Z3297,Z3297⟩⟩,⟨⟨Z800,(R Z4516 u36 36),Z800,Z800⟩,⟨(R u37 Z1885 37),Z5113,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),(R Z5848 u56 56),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3572,(R (R Z7166 u7 7) u71 71),Z3572,Z3572⟩⟩,⟨⟨Z1006,Z4692,Z1006,Z1006⟩,⟨Z2209,Z5242,Z2209,Z2209⟩,⟨(R u57 Z2923 57),Z6256,(R u57 Z2923 57),(R u57 Z2923 57)⟩,⟨Z3821,(R Z7648 u88 88),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R Z7735 u99 99),(R u1 Z15 1)⟩,⟨(R u21 Z1098 21),(R (R Z4747 u8 8) u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z2285 37),(R Z5369 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2950 57),Z6554,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4140,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1404 27),(R (R Z4862 u8 8) u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,Z5506,Z2434,Z2434⟩,⟨Z3205,(R Z6924 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u30 Z685 30),Z4346,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1622 30),(R Z5020 u36 36),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2644 u99 99),Z5732,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3322,(R (R Z7076 u7 7) u71 71),Z3322,Z3322⟩⟩,⟨⟨Z821,(R Z4568 u36 36),Z821,Z821⟩,⟨(R u101 Z1939 101),(R Z5144 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2793,Z6006,Z2793,Z2793⟩,⟨Z3644,(R Z7339 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3998 u8 8),Z7764,(R u1 Z42 1)⟩,⟨(R Z1173 u7 7),(R Z4772 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2329,Z5402,Z2329,Z2329⟩,⟨(R u121 Z2982 121),Z6725,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4180,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z4887 u8 8),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2450,(R Z5568 u56 56),Z2450,Z2450⟩,⟨Z3247,(R (R Z6973 u88 88) u99 99),Z3247,Z3247⟩⟩,⟨⟨Z728,(R Z4408 u56 56),Z728,Z728⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5069 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2680,(R Z5765 u36 36),Z2680,Z2680⟩,⟨Z3446,(R (R (R Z7129 u7 7) u71 71) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u82 Z913 82),Z4616,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5168 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2829 u56 56),(R (R (R Z6121 u7 7) u71 71) u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3727,Z7383,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z174,(R Z4030 u8 8),(R Z7790 u99 99),Z174⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4803 u8 8) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2369,Z5452,Z2369,Z2369⟩,⟨(R Z3099 u108 108),Z6773,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u44 Z574 44),Z4246,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u30 Z1516 30),Z4916,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2516 121),Z5636,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,(R Z7006 u99 99),Z3276,Z3276⟩⟩,⟨⟨Z777,(R Z4476 u36 36),Z777,Z777⟩,⟨Z1860,Z5093,Z1860,Z1860⟩,⟨Z2696,(R Z5792 u56 56),Z2696,Z2696⟩,⟨Z3521,(R (R (R Z7148 u7 7) u71 71) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u91 Z964 91),Z4664,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z2131 44),Z5185,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2857,(R (R Z6150 u7 7) u71 71),Z2857,Z2857⟩,⟨Z3784,(R Z7463 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4080,Z7843,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z4838 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z5478,Z2404,Z2404⟩,⟨(R u121 Z3144 121),(R (R Z6885 u7 7) u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4300 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1572 27),Z4979,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2579,Z5691,Z2579,Z2579⟩,⟨Z3301,Z7036,Z3301,Z3301⟩⟩,⟨⟨Z805,Z4528,Z805,Z805⟩,⟨(R u101 Z1891 101),Z5119,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),Z5852,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3578,(R (R Z7170 u7 7) u71 71),Z3578,Z3578⟩⟩,⟨⟨(R Z1012 u18 18),Z4708,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5255,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2932 121),Z6280,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3833,(R (R Z7654 u88 88) u99 99),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u8 8),(R Z7739 u99 99),(R u65 Z25 65)⟩,⟨(R u21 Z1105 21),(R Z4754 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z2294 37),(R Z5377 u36 36),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2954 57),(R (R Z6570 u99 99) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4150 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1425 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z5516,Z2438,Z2438⟩,⟨(R Z3209 u94 94),Z6929,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u74 Z698 74),Z4360,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1651,Z5029,Z1651,Z1651⟩,⟨Z2649,Z5736,Z2649,Z2649⟩,⟨Z3351,(R (R Z7080 u7 7) u71 71),Z3351,Z3351⟩⟩,⟨⟨Z825,(R Z4578 u36 36),Z825,Z825⟩,⟨Z1958,(R Z5149 u36 36),Z1958,Z1958⟩,⟨Z2797,(R (R Z6031 u7 7) u71 71),Z2797,Z2797⟩,⟨Z3661,Z7358,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4006 u8 8),(R (R Z7771 u99 99) u104 104),(R u1 Z92 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z4777 u8 8),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2345,(R Z5412 u56 56),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6736 u7 7) u71 71) u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4188,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 Z1504 30),(R (R Z4898 u8 8) u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2455,(R Z5588 u36 36),Z2455,Z2455⟩,⟨Z3258,(R Z6979 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R Z750 u7 7),Z4424,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5076,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2684,(R Z5773 u36 36),Z2684,Z2684⟩,⟨Z3465,(R (R Z7134 u7 7) u71 71),Z3465,Z3465⟩⟩,⟨⟨(R u82 Z920 82),Z4632,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u57 Z2070 57),Z5173,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2837,(R (R Z6130 u7 7) u71 71),Z2837,Z2837⟩,⟨Z3747,(R Z7424 u88 88),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z184,(R Z4038 u8 8),(R Z7804 u104 104),Z184⟩,⟨Z1307,(R Z4810 u8 8),Z1307,Z1307⟩,⟨Z2377,(R Z5460 u56 56),Z2377,Z2377⟩,⟨(R Z3103 u108 108),Z6846,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z592 74),Z4258,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u30 Z1520 30),Z4925,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2547,Z5650,Z2547,Z2547⟩,⟨(R Z3288 u56 56),(R Z7011 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z783,Z4496,Z783,Z783⟩,⟨(R (R Z1868 u99 99) u108 108),Z5099,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u37 Z2703 37),Z5817,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3546,(R (R Z7158 u7 7) u71 71),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z973 91),Z4672,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2160,Z5190,Z2160,Z2160⟩,⟨Z2890,(R (R Z6159 u7 7) u71 71),Z2890,Z2890⟩,⟨Z3799,Z7478,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z287,Z4094,Z287,Z287⟩,⟨(R u91 Z1389 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,Z5487,Z2415,Z2415⟩,⟨Z3158,(R (R (R Z6892 u7 7) u71 71) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z665,Z4314,Z665,Z665⟩,⟨(R u91 Z1586 91),Z4986,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2584,(R Z5703 u56 56),Z2584,Z2584⟩,⟨Z3305,(R (R (R Z7059 u7 7) u71 71) u99 99),Z3305,Z3305⟩⟩,⟨⟨Z809,(R Z4538 u56 56),Z809,Z809⟩,⟨(R u101 Z1895 101),Z5125,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2762,(R Z5869 u56 56),Z2762,Z2762⟩,⟨Z3603,Z7297,Z3603,Z3603⟩⟩,⟨⟨(R u82 Z1019 82),(R Z4716 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u44 Z2229 44),Z5304,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2937 121),(R (R Z6460 u88 88) u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3858,(R (R Z7658 u88 88) u99 99),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3982 u8 8),(R Z7746 u104 104),(R u65 Z29 65)⟩,⟨(R u30 Z1115 30),(R Z4759 u8 8),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z2310 101),Z5383,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),(R Z6588 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4160,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1429 91),(R Z4874 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2442 44),(R Z5532 u36 36),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3219,Z6936,Z3219,Z3219⟩⟩,⟨⟨(R u74 Z704 74),Z4376,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5039,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z5748 u56 56),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3372,(R (R (R (R Z7110 u7 7) u71 71) u88 88) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z829,(R Z4588 u36 36),Z829,Z829⟩,⟨(R u37 Z1969 37),(R Z5154 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2801,Z6078,Z2801,Z2801⟩,⟨Z3668,(R (R Z7362 u99 99) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z4014 u8 8),(R Z7782 u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1206,(R Z4787 u8 8),Z1206,Z1206⟩,⟨(R Z2353 u38 38),(R Z5427 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6742 u7 7) u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4222,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1508 30),(R Z4902 u8 8),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2477,Z5596,Z2477,Z2477⟩,⟨Z3263,Z6996,Z3263,Z3263⟩⟩,⟨⟨Z757,Z4446,Z757,Z757⟩,⟨(R Z1760 u66 66),Z5082,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2688,(R (R Z5779 u36 36) u56 56),Z2688,Z2688⟩,⟨Z3475,(R (R (R Z7139 u7 7) u71 71) u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4646,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u121 Z2102 121),Z5177,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2841,(R (R (R Z6137 u7 7) u71 71) u104 104),Z2841,Z2841⟩,⟨Z3753,(R Z7445 u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4046 u8 8),(R Z7808 u104 104),(R Z188 u66 66)⟩,⟨(R u27 Z1364 27),(R Z4819 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2381,(R Z5466 u36 36),Z2381,Z2381⟩,⟨(R u57 Z3111 57),(R Z6852 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4272,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u30 Z1526 30),Z4947,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2564 u18 18),(R Z5665 u36 36),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3293,Z7022,Z3293,Z3293⟩⟩,⟨⟨Z793,Z4506,Z793,Z793⟩,⟨(R u37 Z1879 37),(R Z5105 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),(R Z5832 u56 56),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3563,(R (R Z7162 u7 7) u71 71),Z3563,Z3563⟩⟩,⟨⟨Z985,Z4682,Z985,Z985⟩,⟨(R Z2164 u108 108),Z5215,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6166 u7 7) u71 71),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3814,(R (R Z7643 u88 88) u99 99),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4106 u56 56),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1393 91),(R Z4852 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,Z5491,Z2420,Z2420⟩,⟨Z3175,(R (R Z6897 u7 7) u71 71),Z3175,Z3175⟩⟩,⟨⟨Z670,Z4324,Z670,Z670⟩,⟨(R u91 Z1596 91),Z4996,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2588,(R Z5711 u36 36),Z2588,Z2588⟩,⟨Z3309,(R (R Z7064 u7 7) u71 71),Z3309,Z3309⟩⟩,⟨⟨Z813,Z4546,Z813,Z813⟩,⟨(R u101 Z1899 101),Z5131,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z5958 u7 7) u71 71),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3620,Z7303,Z3620,Z3620⟩⟩,⟨⟨(R Z1040 u88 88),Z4724,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z2236 44),Z5327,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2942 121),(R Z6480 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3862,(R (R Z7664 u88 88) u104 104),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R Z7679 u88 88),(R u1 Z9 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4733 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2276,Z5356,Z2276,Z2276⟩,⟨(R u57 Z2947 57),Z6545,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),Z4126,(R (R (R Z403 u71 71) u88 88) u104 104),(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1399 27),(R (R Z4859 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R Z5503 u56 56),Z2431,Z2431⟩,⟨Z3195,(R Z6920 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u30 Z679 30),Z4336,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1617 30),(R Z5013 u36 36),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2627,(R Z5716 u36 36),Z2627,Z2627⟩,⟨Z3314,(R (R Z7072 u7 7) u71 71),Z3314,Z3314⟩⟩,⟨⟨Z818,(R Z4560 u36 36),Z818,Z818⟩,⟨(R u101 Z1936 101),(R Z5138 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2790,(R Z5994 u99 99),Z2790,Z2790⟩,⟨Z3639,(R (R Z7335 u88 88) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3992 u8 8),Z7759,(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 Z1150 21),(R Z4766 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z2320 101),(R Z5399 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),(R (R Z6713 u7 7) u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4172,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z4882 u8 8),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u44 Z2447 44),(R Z5548 u36 36),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3240,Z6944,Z3240,Z3240⟩⟩,⟨⟨(R u74 Z715 74),Z4396,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5065,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2677,(R Z5760 u36 36),Z2677,Z2677⟩,⟨Z3380,(R (R (R Z7116 u7 7) u71 71) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4606 u56 56),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5163,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2806,(R (R Z6106 u7 7) u71 71),Z2806,Z2806⟩,⟨Z3692,(R Z7374 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4024 u8 8),(R Z7787 u99 99),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4800 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2361,Z5441,Z2361,Z2361⟩,⟨Z3074,(R (R Z6747 u7 7) u71 71),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z558 91),(R Z4240 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 Z1513 30),Z4913,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z5616 u36 36),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3270,(R Z7003 u99 99),Z3270,Z3270⟩⟩,⟨⟨(R Z772 u71 71),Z4468,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1787 u36 36),Z5090,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2693,(R Z5787 u36 36),Z2693,Z2693⟩,⟨Z3515,(R (R (R Z7144 u7 7) u71 71) u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u27 Z941 27),(R Z4659 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2122,Z5182,Z2122,Z2122⟩,⟨Z2854,(R (R Z6146 u7 7) u71 71),Z2854,Z2854⟩,⟨Z3776,(R Z7459 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4064,(R Z7817 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1381 91),(R Z4831 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2394,(R Z5471 u36 36),Z2394,Z2394⟩,⟨(R u121 Z3138 121),(R Z6862 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z621,Z4290,Z621,Z621⟩,⟨(R u27 Z1565 27),Z4963,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2574 82),Z5687,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3298,Z7029,Z3298,Z3298⟩⟩,⟨⟨(R Z801 u8 8),Z4520,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5115,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2732 101),(R Z5849 u56 56),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3574,(R (R Z7167 u7 7) u71 71),Z3574,Z3574⟩⟩,⟨⟨Z1008,(R Z4696 u56 56),Z1008,Z1008⟩,⟨(R (R Z2217 u99 99) u108 108),Z5244,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 Z2929 57),(R Z6264 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3823,(R Z7649 u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3888,(R Z7736 u99 99),(R u1 Z16 1)⟩,⟨(R u21 Z1099 21),(R Z4751 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z2287 37),Z5370,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2951 57),Z6556,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4142,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1421 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z5507,Z2435,Z2435⟩,⟨(R Z3206 u94 94),Z6926,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z686,Z4348,Z686,Z686⟩,⟨Z1626,Z5021,Z1626,Z1626⟩,⟨(R Z2645 u99 99),Z5733,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3326,(R (R Z7077 u7 7) u71 71),Z3326,Z3326⟩⟩,⟨⟨Z822,(R Z4572 u36 36),Z822,Z822⟩,⟨(R u101 Z1940 101),Z5145,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2794,Z6008,Z2794,Z2794⟩,⟨Z3645,(R Z7353 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z4000 u8 8),Z7767,Z88⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R Z4774 u8 8) u36 36),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2335,(R Z5404 u56 56),Z2335,Z2335⟩,⟨Z2998,Z6730,Z2998,Z2998⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4182,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u30 Z1501 30),(R Z4888 u8 8),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2451,(R Z5581 u56 56),Z2451,Z2451⟩,⟨Z3251,(R (R Z6974 u88 88) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z731,Z4412,Z731,Z731⟩,⟨Z1712,Z5070,Z1712,Z1712⟩,⟨Z2681,(R (R Z5770 u36 36) u56 56),Z2681,Z2681⟩,⟨Z3447,(R (R Z7131 u7 7) u71 71),Z3447,Z3447⟩⟩,⟨⟨(R u82 Z914 82),Z4622,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5170,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2830 u56 56),(R (R (R Z6122 u7 7) u71 71) u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3742,Z7384,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z175,(R Z4032 u8 8),(R Z7793 u99 99),Z175⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4805 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2371,(R Z5454 u36 36),Z2371,Z2371⟩,⟨Z3100,(R Z6826 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u44 Z583 44),Z4250,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u30 Z1517 30),(R Z4917 u56 56),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 Z2529 121),Z5644,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3277,(R Z7007 u99 99),Z3277,Z3277⟩⟩,⟨⟨Z778,Z4486,Z778,Z778⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z5095,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2697,Z5793,Z2697,Z2697⟩,⟨Z3524,(R (R (R Z7149 u7 7) u71 71) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u91 Z967 91),Z4666,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2148,(R Z5187 u56 56),Z2148,Z2148⟩,⟨Z2858,(R (R Z6154 u7 7) u71 71),Z2858,Z2858⟩,⟨Z3786,(R Z7467 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4084 u36 36),Z7848,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,Z5481,Z2406,Z2406⟩,⟨(R u121 Z3149 121),(R (R Z6886 u7 7) u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4304,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1580 91),Z4983,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2580 82),Z5695,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3302,(R (R Z7053 u7 7) u71 71),Z3302,Z3302⟩⟩,⟨⟨Z806,Z4530,Z806,Z806⟩,⟨(R u101 Z1892 101),Z5120,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R Z5853 u56 56),Z2753,Z2753⟩,⟨Z3579,(R (R Z7171 u7 7) u71 71),Z3579,Z3579⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4710 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u44 Z2224 44),(R Z5264 u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2933 121),Z6336,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3835,(R (R Z7655 u88 88) u99 99),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u8 8),(R Z7740 u99 99),(R u65 Z26 65)⟩,⟨(R u30 Z1109 30),(R Z4756 u8 8),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z2296 37),(R (R Z5378 u36 36) u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2955 57),(R (R Z6572 u99 99) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4152 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,(R Z5522 u36 36),Z2439,Z2439⟩,⟨(R Z3210 u94 94),Z6930,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z699,Z4362,Z699,Z699⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5032 u56 56),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2651,Z5737,Z2651,Z2651⟩,⟨Z3352,(R (R Z7081 u7 7) u71 71),Z3352,Z3352⟩⟩,⟨⟨Z826,(R Z4580 u36 36),Z826,Z826⟩,⟨(R u37 Z1959 37),(R Z5151 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2798,(R (R Z6032 u7 7) u71 71),Z2798,Z2798⟩,⟨Z3663,Z7359,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4008 u8 8),(R (R Z7772 u99 99) u104 104),(R u1 Z104 1)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4781 u8 8),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2348,Z5415,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6738 u7 7) u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4210,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u30 Z1505 30),(R (R Z4899 u8 8) u56 56),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2464,Z5591,Z2464,Z2464⟩,⟨Z3259,(R Z6992 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z751,Z4428,Z751,Z751⟩,⟨(R Z1737 u38 38),Z5077,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2685,(R Z5774 u36 36),Z2685,Z2685⟩,⟨Z3469,(R (R Z7135 u7 7) u71 71),Z3469,Z3469⟩⟩,⟨⟨(R u82 Z922 82),(R Z4636 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u57 Z2076 57),(R Z5174 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2838,(R (R Z6132 u7 7) u71 71),Z2838,Z2838⟩,⟨Z3749,(R (R Z7426 u88 88) u104 104),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z185,(R Z4040 u8 8),(R Z7805 u104 104),Z185⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4811 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2378,Z5461,Z2378,Z2378⟩,⟨Z3105,Z6847,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z593 74),Z4260,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u30 Z1521 30),Z4932,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2553,Z5656,Z2553,Z2553⟩,⟨(R Z3290 u56 56),(R Z7012 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z784,(R Z4498 u56 56),Z784,Z784⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5100,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u37 Z2708 37),(R Z5819 u56 56),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3548,(R (R Z7159 u7 7) u71 71),Z3548,Z3548⟩⟩,⟨⟨(R u91 Z977 91),Z4676,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u74 Z2161 74),Z5191,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2896,(R (R Z6160 u7 7) u71 71),Z2896,Z2896⟩,⟨Z3810,Z7481,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z289,Z4096,Z289,Z289⟩,⟨(R u91 Z1390 91),(R Z4846 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2416,Z5488,Z2416,Z2416⟩,⟨Z3172,(R (R (R Z6893 u7 7) u71 71) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z666,Z4316,Z666,Z666⟩,⟨(R u91 Z1590 91),Z4989,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2585 82),Z5705,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3306,(R (R (R Z7060 u7 7) u71 71) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z810,(R Z4540 u56 56),Z810,Z810⟩,⟨(R u101 Z1896 101),Z5127,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2771,(R Z5870 u56 56),Z2771,Z2771⟩,⟨Z3613,(R Z7299 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4718 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u44 Z2230 44),Z5316,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2939 121),(R (R Z6462 u88 88) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3859,(R (R Z7661 u88 88) u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3984 u8 8),(R Z7747 u104 104),(R u65 Z30 65)⟩,⟨(R u82 Z1140 82),(R Z4761 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z2311 101),Z5387,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),(R Z6618 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4162,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1430 91),(R Z4875 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,Z5535,Z2443,Z2443⟩,⟨Z3233,(R Z6938 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z706,Z4378,Z706,Z706⟩,⟨(R Z1657 u88 88),Z5040,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z5749 u56 56),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3373,(R (R (R Z7112 u7 7) u71 71) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z830,Z4592,Z830,Z830⟩,⟨(R u37 Z1970 37),(R Z5155 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2802,Z6084,Z2802,Z2802⟩,⟨Z3670,(R Z7365 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,(R Z4016 u8 8),(R Z7783 u99 99),Z141⟩,⟨Z1212,(R Z4788 u8 8),Z1212,Z1212⟩,⟨(R Z2354 u38 38),Z5431,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6743 u7 7) u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4224,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1509 30),(R Z4903 u8 8),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5601,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3264,Z6997,Z3264,Z3264⟩⟩,⟨⟨Z760,Z4452,Z760,Z760⟩,⟨(R Z1761 u66 66),Z5083,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2689,(R Z5780 u36 36),Z2689,Z2689⟩,⟨Z3508,(R (R (R Z7140 u7 7) u71 71) u99 99),Z3508,Z3508⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4650,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u121 Z2106 121),Z5178,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2842,(R (R (R Z6138 u7 7) u71 71) u104 104),Z2842,Z2842⟩,⟨Z3754,Z7448,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4048 u8 8),(R Z7810 u104 104),(R Z189 u66 66)⟩,⟨(R u27 Z1377 27),(R (R Z4822 u8 8) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,(R Z5467 u36 36),Z2382,Z2382⟩,⟨(R u57 Z3117 57),(R Z6853 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4276 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1553,Z4954,Z1553,Z1553⟩,⟨(R Z2565 u18 18),(R (R Z5668 u36 36) u56 56),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3294,Z7023,Z3294,Z3294⟩⟩,⟨⟨Z796,Z4508,Z796,Z796⟩,⟨(R u37 Z1880 37),Z5108,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z5833 u56 56),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3564,(R (R Z7163 u7 7) u71 71),Z3564,Z3564⟩⟩,⟨⟨Z989,Z4684,Z989,Z989⟩,⟨Z2170,Z5221,Z2170,Z2170⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6168 u7 7) u71 71),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3816,(R (R Z7644 u88 88) u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4108 u56 56),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1394,(R (R Z4855 u8 8) u56 56),Z1394,Z1394⟩,⟨Z2425,Z5492,Z2425,Z2425⟩,⟨(R u30 Z3178 30),(R (R Z6898 u7 7) u71 71),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z671,Z4326,Z671,Z671⟩,⟨(R u91 Z1597 91),Z4997,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z5712 u36 36),Z2594,Z2594⟩,⟨Z3310,(R (R Z7065 u7 7) u71 71),Z3310,Z3310⟩⟩,⟨⟨Z814,Z4548,Z814,Z814⟩,⟨(R u101 Z1901 101),Z5132,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2778 u38 38),Z5966,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3632,Z7304,Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1044 21),Z4726,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2239 44),Z5333,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2943 121),(R Z6486 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3864,(R (R Z7665 u88 88) u104 104),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33263 ok33263)
