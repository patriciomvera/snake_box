import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 136349911810076) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744829) (lf 7084360466799689891884) (lf 141300197744829) (lf 141300197744829)) (node (lf 70926084186161) (lf 693629115714191368) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 92919001325701) (lf 12886040640) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060943) (lf 16644636792) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 9298113878533520130106) (lf 1925339) (lf 1925339)) (node (lf 13872528070710259515448) (lf 7305703364793423233038) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253401) (lf 1026927928699289640) (lf 1253401) (lf 1253401)) (node (lf 134702859460773) (lf 9150539907251877609496) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402653) (lf 846775145363636232) (lf 8389402653) (lf 8389402653)) (node (lf 70926889590897) (lf 7305757417884556427296) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 855771350710796430) (lf 1008922874092453972) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221977629) (lf 9150539909450900865052) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925227) (lf 12013830180) (lf 1925227) (lf 1925227)) (node (lf 3277089) (lf 8781713125362212110384) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 95668786282536) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545760) (lf 9150539918246993887276) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1007715) (lf 7305703361494888349704) (lf 1007715) (lf 1007715))) (node (node (lf 1216014782356905990) (lf 16644137080) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 9372062987713613070400) (lf 5839167571) (lf 5839167571)) (node (lf 17114816747) (lf 129751902421006) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404369013426366930962) (lf 1035935128222482476) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023615) (lf 7084306414808068325404) (lf 2023615) (lf 2023615)) (node (lf 794719) (lf 1153057303420731400) (lf 794719) (lf 794719)) (node (lf 141304358969537) (lf 129753110380576) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 106113677893785) (lf 1135030264486920288) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138589) (lf 9372026939125384740892) (lf 106115557138589) (lf 106115557138589)) (node (lf 62129722712165) (lf 12617932860) (lf 62129722712165) (lf 62129722712165)) (node (lf 3473717) (lf 1062957271447486532) (lf 3473717) (lf 3473717)))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 9372062976718496792620) (lf 125908377215173) (lf 125908377215173)) (node (lf 1728691) (lf 108860778528776) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 774704907143184412) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 9297861658262689251352) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 9298239993616737894484) (lf 16443416773) (lf 16443416773)) (node (lf 141304224719085) (lf 9445525683944693301274) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4093878299) (lf 1008913530995081268) (lf 4093878299) (lf 4093878299)) (node (lf 12416622745) (lf 8486276978811053899804) (lf 12416622745) (lf 12416622745)) (node (lf 15772459235) (lf 16577052686) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506746634698944) (lf 8707745998485074772004) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 55528357437477) (lf 1135043454868357240) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 9371720700947792756776) (lf 4362592315) (lf 4362592315)) (node (lf 139104396091621) (lf 1112518863621029958) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 17180917854) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (node (lf 4094009381) (lf 105565599039546) (lf 4094009381) (lf 4094009381)) (node (lf 963880284776317062) (lf 9298276001523035996206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16712114357) (lf 7305604285601620901902) (lf 16712114357) (lf 16712114357))) (node (node (lf 954862087250788484) (lf 1116999920441557020) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 434227) (lf 6641611576436974796824) (lf 434227) (lf 434227)) (node (lf 8120967253) (lf 9150666049822886068324) (lf 8120967253) (lf 8120967253)) (node (lf 140204578824383) (lf 1071941381092261914) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52229017165839) (lf 1080969473014235200) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004373065261234) (lf 7084387479601361141788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 134705543946405) (lf 846775146974248992) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293453) (lf 7305793455477668479024) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 136349643374616) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325179) (lf 9298113868637915480104) (lf 17114325179) (lf 17114325179)) (node (lf 110621361578709332299202606) (lf 17180917811) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 94568603549726) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 7084387488397454164012) (lf 106115557171377) (lf 106115557171377)) (node (lf 141303419363565) (lf 9445426594857286320136) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 900803497552822404) (lf 14228217940) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221927) (lf 123159530176596) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 9298276008120105762874) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 9445525677347623534606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954929289) (lf 1116999921246863400) (lf 88520954929289) (lf 88520954929289)) (node (lf 516135) (lf 9371909843336049639448) (lf 516135) (lf 516135)) (node (lf 1567320846489042972) (lf 98415418261512) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70926889525313) (lf 882793494203629600) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 35736342732825) (lf 1135023663659057236) (lf 35736342732825) (lf 35736342732825)) (node (lf 33538661785629) (lf 9371909845535072895004) (lf 33538661785629) (lf 33538661785629)) (node (lf 893035) (lf 1112518861339328548) (lf 893035) (lf 893035)) (node (lf 3457321) (lf 8781532987974186729532) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 101716705222793) (lf 116559507521576) (lf 101716705222793) (lf 101716705222793)) (node (lf 1597507) (lf 8486466138791496826924) (lf 1597507) (lf 1597507)) (node (lf 2007267) (lf 8781442887394336833544) (lf 2007267) (lf 2007267))) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695688745) (lf 138553901154406) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 1117010368754810966) (lf 14295916691) (lf 14295916691)) (node (lf 16846119099) (lf 6493974574551758274586) (lf 16846119099) (lf 16846119099))) (node (node (lf 102815008776339) (lf 1135001673426501676) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 8486258964412544385052) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 738668407637180430) (lf 6510338081) (lf 6510338081)) (node (lf 141304224751841) (lf 7231916400593078714404) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 864779649745649816) (lf 1117018065000661092) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472861) (lf 7895981169550786134046) (lf 139101174472861) (lf 139101174472861)) (node (lf 68727060930605) (lf 1112497972765573188) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 130855037943876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 7315267629) (lf 131952938975276) (lf 7315267629) (lf 7315267629)) (node (lf 954873085387358340) (lf 9150395804158429397038) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121131109) (lf 9127575560) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295474323) (lf 109961632899100) (lf 14295474323) (lf 14295474323)) (node (lf 132504104607919) (lf 8486213926217247342616) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839052823) (lf 9372081013107238862932) (lf 5839052823) (lf 5839052823)) (node (lf 1153060609606975724) (lf 8781496940485470027802) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270365) (lf 1135014320561684532) (lf 270365) (lf 270365)) (node (lf 16711688377) (lf 9371720694350722990108) (lf 16711688377) (lf 16711688377)) (node (lf 15772442787) (lf 1112485875318915098) (lf 15772442787) (lf 15772442787)) (node (lf 3252619) (lf 8707755005684329529380) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 1144052856904466556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341807) (lf 9297942731852075089960) (lf 4228341807) (lf 4228341807)) (node (lf 1135039063399416036) (lf 2023518) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195205) (lf 140753461313646) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 138550948364346) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 9297996781644673400884) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547861) (lf 6493974567954688507918) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838675991) (lf 963857191004717086) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 7895990173451506008088) (lf 1482931) (lf 1482931)) (node (lf 1549304248956272724) (lf 9372063014101892137072) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153061708850118846) (lf 9445804907121590779930) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88521357615255) (lf 1135012668542779456) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 8412553052910864777244) (lf 1548349) (lf 1548349)) (node (lf 1099004218327990436) (lf 135800424218656) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244303) (lf 8781532981377116962864) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855906) (lf 94568469331996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 140203907735727) (lf 6051171642093026263048) (lf 140203907735727) (lf 140203907735727)) (lf 3162451)))) (node (node (node (node (lf 548883) (lf 3539303) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 116558836432926) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728433) (lf 8412580083304722071596) (lf 141300197728433) (lf 141300197728433)) (node (lf 141303419363505) (lf 6493992579054663139336) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 900812294652502148) (lf 14362894422) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 8855446067257749012544) (lf 6375989263) (lf 6375989263)) (node (lf 8523849851) (lf 882783598598979598) (lf 8523849851) (lf 8523849851))) (node (node (lf 101715631349897) (lf 878297596391964716) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 7895918118056491204636) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 1062947927477813256) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926620958785) (lf 9445615759235775758368) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10625756967207516225560) (lf 1080981567642140758) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899919622172) (lf 9371954881531346681884) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 876643) (lf 11811577904) (lf 876643) (lf 876643)) (node (lf 3260715) (lf 129754989428796) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 136350717116456) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1614019) (lf 9371909854331165917228) (lf 1614019) (lf 1614019)) (node (lf 2023651) (lf 103363220307976) (lf 2023651) (lf 2023651))) (node (node (lf 95668115988618) (lf 109964250251288) (lf 95668115988618) (lf 95668115988618)) (node (lf 62126769446957) (lf 138555109113976) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 8265105231896812109908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8658067565) (lf 6493992588950267789338) (lf 8658067565) (lf 8658067565))) (node (node (lf 8043492070650799079562) (lf 878307492130979886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639541) (lf 6420241642551826022428) (lf 8120639541) (lf 8120639541)) (node (lf 8657838113) (lf 846775145766289422) (lf 8657838113) (lf 8657838113)) (node (lf 141304224555201) (lf 8707655926492527198244) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1008911880453062808) (lf 1135033563021803622) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905906333) (lf 8855392005370522796062) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314407980) (lf 16577495108) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440955) (lf 1071965570348073030) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 499757) (lf 105564793733166) (lf 499757) (lf 499757)) (node (lf 12027736550504854511682) (lf 9297996778346138517550) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389566549) (lf 129751499767816) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147957893) (lf 963856091493089308) (lf 12147957893) (lf 12147957893)) (node (lf 132504104607913) (lf 7822176175558769311768) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108003719927611542) (lf 9372081014206750490710) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054703804) (lf 8707745992987516633114) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103914654638235) (lf 1080971125435793466) (lf 103914654638235) (lf 103914654638235)) (node (lf 9150449853405299277976) (lf 8264925057125391384604) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 13134604257418382426180) (lf 891811142845382682) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178761) (lf 1071946878650400804) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130211) (lf 98966247473176) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341871) (lf 9297996775047603634216) (lf 8523341871) (lf 8523341871)) (node (lf 1135039063399366828) (lf 135805658841182) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342661))) (node (node (node (lf 1122313) (lf 11543863340) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025444) (lf 123158187999296) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 745551) (lf 8855464075059188760628) (lf 745551) (lf 745551)) (node (lf 991351) (lf 9445453619753585475598) (lf 991351) (lf 991351))) (node (node (lf 10268893319) (lf 774711504212951080) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 8486367048604578218008) (lf 1482805) (lf 1482805)) (node (lf 745499) (lf 135805524607027) (lf 745499) (lf 745499)) (node (lf 70927023841393) (lf 8707601881097975398432) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 105014166282383) (lf 117661167542358) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 9371783744745506291740) (lf 68723839311931) (lf 68723839311931)) (node (lf 13208400242012121219110) (lf 16577200160) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162395) (lf 8781541988576371720240) (lf 3162395) (lf 3162395))) (node (node (lf 8412526040113757855876) (lf 105563585773596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35737953509409) (lf 9298275998224501112872) (lf 35737953509409) (lf 35737953509409)) (node (lf 1080995317913796782) (lf 78074452492296) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218145800) (lf 136350046027806) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 141300197695649) (lf 1135017068803883052) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175177905) (lf 90169080578056) (lf 16175177905) (lf 16175177905))) (node (node (lf 17985536004) (lf 15302418532) (lf 17985536004) (lf 17985536004)) (node (lf 1071953480082833550) (lf 131955757547606) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1835208) (lf 9150620994035402981440) (lf 1835208) (lf 1835208)) (node (lf 17114833147) (lf 891790797853736974) (lf 17114833147) (lf 17114833147))) (node (node (lf 50029859659795) (lf 878307491996762156) (lf 50029859659795) (lf 50029859659795)) (node (lf 1466535) (lf 9371657643955939688476) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 1071955126732570632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002353) (lf 8781541979780278698016) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 123705863954589) (lf 1026943873429831776) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472891) (lf 9150620974244193681436) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943843) (lf 1112518862144634928) (lf 16040943843) (lf 16040943843)) (node (lf 3211569) (lf 8707755023276515573828) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 1342104577880981538) (lf 98967589650476) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 8707745983091911983112) (lf 2056403) (lf 2056403))) (node (node (lf 1237139) (lf 1080971123154092056) (lf 1237139) (lf 1237139)) (node (lf 11216124826914795126824) (lf 6420169582758764707864) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 696389) (lf 9298185950421209350228) (lf 696389) (lf 696389)) (node (lf 114852675792889672658419772) (lf 7305703371390492999706) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 900814493943431196) (lf 8120639529) (lf 8120639529)) (node (lf 6913040483) (lf 1112496869630050318) (lf 6913040483) (lf 6913040483)) (node (lf 141303419248833) (lf 8707709969688055742500) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15235063971) (lf 1135039056821846128) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 9372080983420424912926) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104396091627) (lf 1153029268759904324) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326269) (lf 140750776959046) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 126455917625396) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 9150611976940543574062) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852433461) (lf 9445795890026731372552) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295670941) (lf 1008913529384468508) (lf 14295670941) (lf 14295670941)) (node (lf 1080969475564880044) (lf 8412490000317058220056) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167513) (lf 9298276029010826690656) (lf 5839167513) (lf 5839167513)) (node (lf 115457138711704186634747966) (lf 108861986488346) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 954868683447631936) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 9297942725255005323292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 125909316706469) (lf 1062934181702950938) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178765) (lf 7231970450385677025328) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 117657945423896) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 69826572574767) (lf 15838666860) (lf 69826572574767) (lf 69826572574767)) (lf 3260743))) (node (node (node (lf 1188972293469052934) (lf 12080734260) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025444) (lf 139650862661696) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876635) (lf 954873084648259642) (lf 876635) (lf 876635)) (node (lf 2040055) (lf 90169483231246) (lf 2040055) (lf 2040055))) (node (node (lf 10671546503) (lf 878300894658461736) (lf 10671546503) (lf 10671546503)) (node (lf 12685090997) (lf 1008916277895102488) (lf 12685090997) (lf 12685090997)) (node (lf 137453652033690) (lf 1112477078017802248) (lf 137453652033690) (lf 137453652033690)) (node (lf 70927023808609) (lf 792721501656055840) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 720663361889681550) (lf 136352865214584) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33539064438813) (lf 1026930676673052700) (lf 33539064438813) (lf 33539064438813)) (node (lf 1108016365720846502) (lf 882803944261713956) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326235) (lf 1153018270220795952) (lf 3326235) (lf 3326235))) (node (node (lf 6912598055) (lf 123155772080156) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 8412499018511429255212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 5903651732698609958920) (lf 1974385) (lf 1974385)) (lf 3162463))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 138548935098396) (lf 11745419427) (lf 11745419427)) (node (lf 106115691323553) (lf 8264952087519248678956) (lf 106115691323553) (lf 106115691323553)) (node (lf 1657395039200723052) (lf 84671522357256) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 16913072252) (lf 7449468943) (lf 7449468943)) (node (lf 1794187) (lf 9150620990736868098106) (lf 1794187) (lf 1794187)) (node (lf 141303956283577) (lf 792711606051405838) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214797321) (lf 1035935127954047016) (lf 2214797321) (lf 2214797321)) (node (lf 16443220149) (lf 9371900836136794882072) (lf 16443220149) (lf 16443220149)) (node (lf 8389304349) (lf 882803942382665736) (lf 8389304349) (lf 8389304349)) (node (lf 70926889590881) (lf 103364830920736) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1318945) (lf 1008922877850550356) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 9298113862040845713436) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449976939) (lf 11006828580) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 7305793462074738245692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 98967321215016) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595480224) (lf 9298113870836938735660) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 111830139851395718072385586) (lf 792708307516522504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1216014783430647814) (lf 16643981379) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 26941189365801) (lf 138553498501216) (lf 26941189365801) (lf 26941189365801)) (node (lf 102157552558725185994768402) (lf 9372081002112122585152) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17114816731) (lf 130851414065166) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 1080958477897957420) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 7822176177757792567324) (lf 1368215) (lf 1368215)) (node (lf 8657838175) (lf 693632411363393550) (lf 8657838175) (lf 8657838175)) (node (lf 141304358904001) (lf 130852622024736) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 123705863938201) (lf 1144037459983581280) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472885) (lf 9298275991627431346204) (lf 139101174472885) (lf 139101174472885)) (node (lf 68727060930667) (lf 16577429564) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522869) (lf 1071964470836445252) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 3288703013) (lf 117659287601196) (lf 3288703013) (lf 3288703013)) (node (lf 117111478853765) (lf 9372080991117006307372) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224480056518695862450) (lf 8707754990291166740488) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957907) (lf 878296495806578716) (lf 12147957907) (lf 12147957907)) (node (lf 132503030849709) (lf 9371648634557661675544) (lf 132503030849709) (lf 132503030849709)) (node (lf 134154714497220) (lf 9372026969911710318676) (lf 134154714497220) (lf 134154714497220)) (node (lf 141304224719037) (lf 7231970438291049119770) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 237595) (lf 1026927929504596020) (lf 237595) (lf 237595)) (node (lf 16711622837) (lf 8855211860285916020764) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 1153019920428040206) (lf 15369789603) (lf 15369789603)) (node (lf 9482770504547611443392) (lf 8781532974780047196196) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 6641611585233067819048) (lf 4362592303) (lf 4362592303)) (node (lf 132507057823917) (lf 1071965574978715718) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522881) (lf 1071986461069115486) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 13423296570) (lf 7315234853) (lf 7315234853)) (node (lf 1035937878814244998) (lf 9372080992216517935150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980549861) (lf 693632414249074702) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087519223940) (lf 1134992877333479452) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 483379) (lf 6862972505321892069400) (lf 483379) (lf 483379)) (node (lf 6510256153) (lf 9372063007504822370404) (lf 6510256153) (lf 6510256153)) (node (lf 1153061709118619886) (lf 129752707727386) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 52228882915351) (lf 1080971125838446656) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227824150620029082) (lf 900822190524940316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820260036) (lf 1112492472791433248) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326221) (lf 882802290296651824) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 9371900844932887904296) (lf 12819226783) (lf 12819226783)) (node (lf 132507192090799) (lf 17181335680) (lf 132507192090799) (lf 132507192090799)) (lf 3260747)))) (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 95668115193886) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171361) (lf 7822257251347178405932) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194349) (lf 6051252706886319079432) (lf 16175194349) (lf 16175194349))) (node (node (lf 900812293645844612) (lf 14228676692) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015240155279) (lf 126458065109076) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 9372062984415078187066) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 7231970431693979353102) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805780617) (lf 1135014319756378152) (lf 10805780617) (lf 10805780617)) (node (lf 93696104730989123072213014) (lf 9150593950447406153752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846086340636) (lf 135798813605896) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 70926889394241) (lf 107762877497376) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10625756950164884652056) (lf 1135023667417153620) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810925) (lf 8412724189696705167388) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449960547) (lf 1112496871911751728) (lf 7449960547) (lf 7449960547)) (node (lf 3162411) (lf 108864268189756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 8855401020266358947884) (lf 565315) (lf 565315)) (node (lf 2007251) (lf 7231970428395444469768) (lf 2007251) (lf 2007251))) (node (node (lf 783713206178758790) (lf 17046790270) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446959) (lf 136355548954736) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 1144031966519083094) (lf 14698602707) (lf 14698602707)) (node (lf 9372081034554964132026) (lf 6936696432321592819738) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120407194820755) (lf 1135014320024813612) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 8855193845887406506012) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 738668412200583182) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224751809) (lf 7305703376888051138596) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1008894837821505688) (lf 1135032463510175844) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 103915996946589) (lf 8264916051025648255006) (lf 103915996946589) (lf 103915996946589)) (node (lf 68726792429613) (lf 107764152778820) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522871) (lf 140750642741316) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1351813) (lf 3473789) (lf 1351813) (lf 1351813)) (node (lf 4094009381) (lf 136350985551916) (lf 4094009381) (lf 4094009381)) (node (lf 1026930679425286276) (lf 9297969756748374245422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121131093) (lf 1062924286098653192) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295670931) (lf 109964250284060) (lf 14295670931) (lf 14295670931)) (node (lf 106114751766697) (lf 8855148807692109463576) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 9150593984532266614870) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 7305793443383040573466) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4093911069) (lf 1144021519816441908) (lf 4093911069) (lf 4093911069)) (node (lf 12416524441) (lf 6862972507520915324956) (lf 12416524441) (lf 12416524441)) (node (lf 8634112179769926238370) (lf 1112492472388780058) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 8781541981979301953572) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044026257412) (lf 85772107743256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 9371729708147047514152) (lf 4228341791) (lf 4228341791)) (node (lf 1080994218402152620) (lf 129749620604979) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3227973))) (node (node (node (lf 13355901063) (lf 10604339230) (lf 13355901063) (lf 13355901063)) (node (lf 130304812916909) (lf 13423345728) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512009) (lf 8265006135112823734324) (lf 13490512009) (lf 13490512009)) (node (lf 16443547829) (lf 6936696425724523053070) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838725143) (lf 1008893187278503966) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 9150368770466037219352) (lf 1532083) (lf 1532083)) (node (lf 1549291054145634328) (lf 9372081028500401651824) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1148555360443678910) (lf 7305649331493499338784) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88521357615247) (lf 1135014321366990912) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 8855274910680699322396) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003074083391570215076) (lf 10737836064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260687) (lf 891809489551409200) (lf 3260687) (lf 3260687))) (node (node (lf 8412490009117514285188) (lf 95667980976156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 9371954888128416448552) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407411994799) (lf 6493893499862860808200) (lf 131407411994799) (lf 131407411994799)) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3178861) (lf 548899) (lf 548899)) (node (lf 31338833158153) (lf 117658348077086) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728417) (lf 9150449846254446313516) (lf 141300197728417) (lf 141300197728417)) (node (lf 16175194289) (lf 6936714436824497684488) (lf 16175194289) (lf 16175194289))) (node (node (lf 1171595) (lf 15033524320) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 139652204838996) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 9150593972437638709312) (lf 7449731087) (lf 7449731087)) (node (lf 8389615675) (lf 107761669537806) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302635278472) (lf 878300894926897196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515671) (lf 8264852999531353325596) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 1062924286836965384) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926084087873) (lf 891800693458386976) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10625756967207516209176) (lf 1080981571400237142) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187765) (lf 9150611967044938924060) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040960235) (lf 12013928496) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 140750105870396) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 138549740404776) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630403) (lf 9150593961442522431532) (lf 1630403) (lf 1630403)) (node (lf 2023635) (lf 8781496930589865377800) (lf 2023635) (lf 2023635))) (node (node (lf 783713206178758790) (lf 954870333587488792) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446953) (lf 139654620758136) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 70926889492541) (lf 90170288537626) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618172539944263818) (lf 1080959577409585198) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543145) (lf 6641602571436743295004) (lf 4362543145) (lf 4362543145)) (node (lf 8657838113) (lf 882783596854009870) (lf 8657838113) (lf 8657838113)) (node (lf 141303956250849) (lf 8781442902787499622436) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1335331) (lf 1144040762276560998) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 9298113863140357341214) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13429788191944845590572) (lf 1062957276212330564) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522875) (lf 1153030364848701510) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 131953073193006) (lf 7315365933) (lf 7315365933)) (node (lf 12027664488512300269574) (lf 8412580084404233699374) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389566517) (lf 130851011411976) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295441541) (lf 963877533110681628) (lf 14295441541) (lf 14295441541)) (node (lf 864788446912544936) (lf 7822194189957278826520) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 135254360244374) (lf 9298185957018279116896) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153060609204256956) (lf 8781532969282489057306) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12684861595) (lf 1135009370007896122) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 8412499009715336232988) (lf 1531963) (lf 1531963)) (node (lf 13134604257418382426148) (lf 98416626221082) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211529) (lf 129753378816036) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499043) (lf 105563317338136) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 8265006128515753967656) (lf 8523341855) (lf 8523341855)) (node (lf 1957999) (lf 140754065293406) (lf 1957999) (lf 1957999)) (lf 3162439))) (node (node (node (lf 1188963496369373188) (lf 13087637548) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129754184655012) (lf 131954281152576) (lf 129754184655012) (lf 129754184655012)) (node (lf 876623) (lf 9150666023434607001652) (lf 876623) (lf 876623)) (node (lf 1040503) (lf 7231862345302922264590) (lf 1040503) (lf 1040503))) (node (node (lf 14429659287) (lf 878296496611885096) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 8855301930079440338968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 806222407751811080) (lf 6376087579) (lf 6376087579)) (node (lf 70927023841377) (lf 8781388857392947822624) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 87421577519247) (lf 125357748936804) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 8855301932278463594524) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407143526599) (lf 1112518861070893088) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195163) (lf 11811930160) (lf 3195163) (lf 3195163))) (node (node (lf 1368103) (lf 13423050780) (lf 1368103) (lf 1368103)) (node (lf 70922862469153) (lf 9372080988917983051816) (lf 70922862469153) (lf 70922862469153)) (node (lf 1144046262788374702) (lf 8707502788712033533960) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 138549069316126) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 141300197630113) (lf 7896161321232462676012) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248952497) (lf 8781388844198808289288) (lf 17248952497) (lf 17248952497))) (node (node (lf 17985536028) (lf 15436636262) (lf 17985536028) (lf 17985536028)) (node (lf 1071961176731410574) (lf 136353804124246) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1966280) (lf 9150666030031676768320) (lf 1966280) (lf 1966280)) (node (lf 16980599019) (lf 108861181181966) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404224882845128286226) (lf 109962706640940) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466519) (lf 6346436651858344083484) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186910) (lf 1071931486091722760) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304359002337) (lf 10738188320) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 106113677910169) (lf 1080987068958376032) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399599773) (lf 9298194926834138529820) (lf 103916399599773) (lf 103916399599773)) (node (lf 16846282987) (lf 1112519961656279088) (lf 16846282987) (lf 16846282987)) (node (lf 3309873) (lf 8781541999571487998020) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966160048162) (lf 102266124582956) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1459212463387459588) (lf 9150611975841031946284) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2056371) (lf 8781532959386884407304) (lf 2056371) (lf 2056371))) (node (node (lf 1269907) (lf 1116999920173121560) (lf 1269907) (lf 1269907)) (node (lf 11216124835161333678124) (lf 7084252369413516525592) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 958549) (lf 9150621005030519259220) (lf 958549) (lf 958549)) (node (lf 141304224768237) (lf 792718203121172506) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2214830107) (lf 1144021519413788718) (lf 2214830107) (lf 2214830107)) (node (lf 8120639513) (lf 7822194192156302082076) (lf 8120639513) (lf 8120639513)) (node (lf 7181492323) (lf 9529876494) (lf 7181492323) (lf 7181492323)) (node (lf 9482770506747171700960) (lf 7305793448880598712356) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1017911383462019235) (lf 1135039060579942512) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298010295745849426076) (lf 6420241649148895789096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132507057873069) (lf 1153057307447263300) (lf 132507057873069) (lf 132507057873069)) (node (lf 3350935) (lf 8781713137456840015942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3309953) (lf 4765048839) (lf 4765048839)) (node (lf 4094042157) (lf 131953475846196) (lf 4094042157) (lf 4094042157)) (node (lf 127007083520135) (lf 9371972905825460846638) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980582645) (lf 9445804897225986129928) (lf 16980582645) (lf 16980582645))) (node (node (lf 810733705035399300) (lf 1080949681804935196) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1080969475564880040) (lf 8855211858086892765208) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967255) (lf 9372063005305799114848) (lf 8120967255) (lf 8120967255)) (node (lf 115457138711704186634616894) (lf 8707755000186771390490) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022454287) (lf 1008913531800387648) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559963) (lf 6862999529118679597084) (lf 105016045559963) (lf 105016045559963)) (node (lf 134706081079493) (lf 1062934182441615386) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195149) (lf 846773493277622320) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 123155503644696) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 8486457129393218813992) (lf 17114341567) (lf 17114341567)) (node (lf 69826438291503) (lf 16577822828) (lf 69826438291503) (lf 69826438291503)) (lf 3342663))) (node (node (node (lf 1188972293469052932) (lf 13087703092) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 14362935382) (lf 1433647) (lf 1433647)) (node (lf 1486246157188972610) (lf 1135017069743407162) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2089207) (lf 9445471634152094990350) (lf 2089207) (lf 2089207))) (node (node (lf 14429708439) (lf 878307491728326696) (lf 14429708439) (lf 14429708439)) (node (lf 12416622757) (lf 1117002668952191000) (lf 12416622757) (lf 12416622757)) (node (lf 8389353501) (lf 738665109102297096) (lf 8389353501) (lf 8389353501)) (node (lf 70927023808577) (lf 96767761055776) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 855771900802187414) (lf 138551888470140) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860077) (lf 1080973872201596956) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108012517094375590) (lf 98417297309732) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440927) (lf 129754184122416) (lf 3440927) (lf 3440927))) (node (node (lf 11342766243) (lf 125354795368476) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268019740704) (lf 9150368781461153497132) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70926084202605) (lf 6493947543058389352456) (lf 70926084202605) (lf 70926084202605)) (lf 3211615))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 139648446742556) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744817) (lf 9297969755648862617644) (lf 141300197744817) (lf 141300197744817)) (node (lf 13577380161132323242032) (lf 8707556831907562078216) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 110512261243017) (lf 1638539) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049777679) (lf 17047289982) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925259) (lf 9298194943326812946490) (lf 1925259) (lf 1925259)) (node (lf 140754200477940) (lf 96766553096206) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10805780631) (lf 1080956278874701864) (lf 10805780631) (lf 10805780631)) (node (lf 16443154597) (lf 8265105198911463276568) (lf 16443154597) (lf 16443154597)) (node (lf 1567320846489043028) (lf 891811141637423112) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 70926889590849) (lf 8781496943784004911136) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 35736342749213) (lf 1080980471888609364) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221912093) (lf 8265105201110486532124) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742819) (lf 16577232932) (lf 7315742819) (lf 7315742819)) (node (lf 3309861) (lf 107764756545596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 105564391079976) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933327044768) (lf 9371900847131911159852) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023669) (lf 96766150443016) (lf 2023669) (lf 2023669))) (node (node (lf 1216014783430770703) (lf 16644595832) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 62125695688749) (lf 139653010145376) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 1080980472224153684) (lf 14430150867) (lf 14430150867)) (node (lf 17114816699) (lf 140747018862606) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407194837147) (lf 1080971124496269356) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023591) (lf 8264898035527627112476) (lf 2023591) (lf 2023591)) (node (lf 6510338081) (lf 693632415926796302) (lf 6510338081) (lf 6510338081)) (node (lf 141304358772929) (lf 140748226822176) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123708011454621) (lf 1144037463741677664) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557073053) (lf 9372062967922403770396) (lf 106115557073053) (lf 106115557073053)) (node (lf 68727060930661) (lf 1112518862949941308) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359031) (lf 1153029265337073732) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (node (lf 4094042157) (lf 123156845821996) (lf 4094042157) (lf 4094042157)) (node (lf 125907571875973) (lf 6862999539014284247086) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007157) (lf 8781541966586139164680) (lf 2007157) (lf 2007157))) (node (node (lf 14295441555) (lf 837755301926486044) (lf 14295441555) (lf 14295441555)) (node (lf 106114751783081) (lf 6862900447727854010392) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 9298276022413756923988) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 103364428267546) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4093878299) (lf 1080971125033140276) (lf 4093878299) (lf 4093878299)) (node (lf 12953526441) (lf 9150359765465805717532) (lf 12953526441) (lf 12953526441)) (node (lf 15772475619) (lf 806234503587856410) (lf 15772475619) (lf 15772475619)) (node (lf 9482761497348356702400) (lf 9445615761434799013924) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 55528894341157) (lf 1144050657881211000) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 7822203205952626606120) (lf 4362592287) (lf 4362592287)) (node (lf 139104396091565) (lf 1112519963132674118) (lf 139104396091565) (lf 139104396091565)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 10470121500) (lf 10134610055) (lf 10134610055)) (node (lf 7315365933) (lf 123157785346106) (lf 7315365933) (lf 7315365933)) (node (lf 1035945575395639430) (lf 7084387492795500675124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980549845) (lf 84671925010446) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087519273092) (lf 1135014318951071772) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 417827) (lf 7084333434206809341976) (lf 417827) (lf 417827)) (node (lf 8120868889) (lf 9298276032309361573990) (lf 8120868889) (lf 8120868889)) (node (lf 9445881521099734106302) (lf 130852219371546) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52228882915343) (lf 1116998270033264704) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126003273486450842) (lf 7822257242551085383708) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099008066820260004) (lf 882803943993278496) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162383) (lf 107763951239216) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436549) (lf 86871887822876) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 9150548923247225389096) (lf 17114325167) (lf 17114325167)) (node (lf 140203907735783) (lf 17180917879) (lf 140203907735783) (lf 140203907735783)) (lf 3293515)))) (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 105563719991326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 9297996777246626889772) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507192107185) (lf 7305631303900850290696) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7379454317793297612932) (lf 14362435670) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458762415) (lf 131955623329876) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 9372080998813587701818) (lf 5302181903) (lf 5302181903)) (node (lf 140754200477880) (lf 103363622961166) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12416458905) (lf 1144021519011135528) (lf 12416458905) (lf 12416458905)) (node (lf 1515699) (lf 9372062965723380514840) (lf 1515699) (lf 1515699)) (node (lf 1567320846488993820) (lf 12013600776) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70926621089889) (lf 8707745996286051516448) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 87046201075363972919820312) (lf 1008923973604081750) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570810909) (lf 9150593952646429409308) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255299691) (lf 1112497971423395888) (lf 8255299691) (lf 8255299691)) (node (lf 3195179) (lf 8781541995173441486908) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 828759099802173604) (lf 123156577386536) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 581699) (lf 9150548925446248644652) (lf 581699) (lf 581699)) (node (lf 2007219) (lf 7305757404690416893960) (lf 2007219) (lf 2007219))) (node (node (lf 86871016292486) (lf 17047249022) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737416605737) (lf 138554572243056) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1117015866312949856) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 87971265249306) (lf 2072701) (lf 2072701))) (node (node (lf 120409073901723) (lf 1144021519279570988) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543157) (lf 9297915703657241051164) (lf 4362543157) (lf 4362543157)) (node (lf 1056865) (lf 792711603165724686) (lf 1056865) (lf 1056865)) (node (lf 141304224686305) (lf 792723700679311396) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1008911880453079196) (lf 1080990367493259366) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905971885) (lf 9371720695450234617886) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788193594314408036) (lf 135802840137796) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 13288325190) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 368677) (lf 138550008840236) (lf 368677) (lf 368677)) (node (lf 1026937276495052932) (lf 7084387489496965791790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121131061) (lf 1071931485487611912) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147990681) (lf 954848892238331932) (lf 12147990681) (lf 12147990681)) (node (lf 132503030833321) (lf 9371657641756916432920) (lf 132503030833321) (lf 132503030833321)) (node (lf 135254360342726) (lf 9371954913417183887446) (lf 135254360342726) (lf 135254360342726)) (node (lf 1153060609606975676) (lf 882790195668746266) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 499741) (lf 109964250529850) (lf 499741) (lf 499741)) (node (lf 16711622825) (lf 7084333436405832597532) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 882803943590625306) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 11006623780) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552483) (lf 92369177608216) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341883) (lf 8855247895680004816936) (lf 8523341883) (lf 8523341883)) (node (lf 1135039063399415980) (lf 135805524607070) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260741))) (node (node (node (lf 13356032135) (lf 11275427880) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 116561118134336) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 9298023803242437673012) (lf 13490495625) (lf 13490495625)) (node (lf 16443416757) (lf 7231844330904412749838) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 1080971123556745246) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 9371783742546483036184) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 9372081032898448162936) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 738678306127511584) (lf 2105473) (lf 2105473))) (node (node (lf 105014166282395) (lf 1144021520621748288) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 9150422815860589019164) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820014244) (lf 12013797408) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293455) (lf 108863462883376) (lf 3293455) (lf 3293455))) (node (node (lf 8412526037914533249156) (lf 98966515908636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 9150666016837537234984) (lf 70922862567473) (lf 70922862567473)) (node (lf 140203773452463) (lf 6936615357632695353352) (lf 140203773452463) (lf 140203773452463)) (lf 3178845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244397) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145828) (lf 123155906297886) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115288670369) (lf 9298023798844391161900) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248952557) (lf 7305649318299359805448) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 123159664394326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16175079625) (lf 9298167925027583557696) (lf 16175079625) (lf 16175079625)) (node (lf 8523833435) (lf 8707745986390446866446) (lf 8523833435) (lf 8523833435))) (node (node (lf 1269787) (lf 837764098019508268) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 8412426952121298173980) (lf 2023609) (lf 2023609)) (node (lf 69825364418591) (lf 1112518859460280328) (lf 69825364418591) (lf 69825364418591)) (node (lf 116061638510497148122693696) (lf 108862389141536) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 88521357631641) (lf 1117010368419266646) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557187757) (lf 9298185919634883772444) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906726115) (lf 11812134960) (lf 15906726115) (lf 15906726115)) (node (lf 3326251) (lf 891820484667686980) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099802157192) (lf 139649252048936) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1728707) (lf 9298167914032467279916) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 882780300064096264) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 963877532842246168) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 139654889193596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 696403) (lf 8412724220483030745172) (lf 696403) (lf 696403)) (node (lf 8658067517) (lf 6936768489915630878746) (lf 8658067517) (lf 8658067517))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 6862963500321660567580) (lf 8120705081) (lf 8120705081)) (node (lf 17248821409) (lf 882803942785318926) (lf 17248821409) (lf 17248821409)) (node (lf 141303956250817) (lf 7231970443788607258660) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 303139) (lf 1117024658312331376) (lf 303139) (lf 303139)) (node (lf 9298023808194401697964) (lf 9298194927933650157598) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13429788193594314358828) (lf 1071964475467087940) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178813) (lf 129755660517446) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 892973) (lf 102266661453876) (lf 892973) (lf 892973)) (node (lf 12027736546106338197510) (lf 9298023799943902789678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564565) (lf 140746616209416) (lf 7852564565) (lf 7852564565))) (node (node (lf 14295670937) (lf 1008892087766876188) (lf 14295670937) (lf 14295670937)) (node (lf 8855301943827497320616) (lf 7895981166252251250712) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510272597) (lf 9150666047623862812768) (lf 6510272597) (lf 6510272597)) (node (lf 2089087) (lf 9445615755937240875034) (lf 2089087) (lf 2089087))) (node (node (lf 12684894365) (lf 1144021520219095098) (lf 12684894365) (lf 12684894365)) (node (lf 4094124059) (lf 8855220867485170778140) (lf 4094124059) (lf 4094124059)) (node (lf 130307497681093) (lf 135800021565466) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227913) (lf 130852890460196) (lf 3227913) (lf 3227913))) (node (node (lf 125905692565667) (lf 13423018008) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575611) (lf 9298023796645367906344) (lf 12953575611) (lf 12953575611)) (node (lf 69826572574823) (lf 15838576691) (lf 69826572574823) (lf 69826572574823)) (lf 3211591))) (node (node (node (lf 1188972292462395396) (lf 11678081070) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129754989985965) (lf 136352327729216) (lf 129754989985965) (lf 129754989985965)) (node (lf 745539) (lf 9372026952319524274228) (lf 745539) (lf 745539)) (node (lf 974951) (lf 7305649321597894688782) (lf 974951) (lf 974951))) (node (node (lf 10671546515) (lf 783718703467708456) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950966136882) (lf 9371810764144247308312) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569883) (lf 806229004821676040) (lf 14698569883) (lf 14698569883)) (node (lf 70927023841345) (lf 7231916398394055458848) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 105014032031887) (lf 126457260564582) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504349) (lf 9298023790048298139676) (lf 33539064504349) (lf 33539064504349)) (node (lf 131407143297191) (lf 846775147242684452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277083) (lf 1062946276331208752) (lf 3277083) (lf 3277083))) (node (node (lf 3154452519) (lf 116558702215196) (lf 3154452519) (lf 3154452519)) (node (lf 96716463925156082222497824) (lf 7084333445201925619756) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1144046262788341934) (lf 8781289765007005958152) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 139648580960286) (lf 97318121824421) (lf 97318121824421)) (node (lf 7121298999747529801888) (lf 8265096202707324796972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153054011731837104) (lf 9445471630853560107016) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 147337511141380) (lf 16107266160) (lf 147337511141380) (lf 147337511141380)) (node (lf 8781505959783715618958) (lf 138552827412566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1966304) (lf 9298239982621621616704) (lf 1966304) (lf 1966304)) (node (lf 16980599003) (lf 9445624756539425865742) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404368998033204142098) (lf 1008913530458210348) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564839) (lf 6420223628153316507676) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 1112519958971924488) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002305) (lf 1062937480238186528) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 123705863954585) (lf 1117015865977405536) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021037) (lf 9150666010240467468316) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126030764565946594) (lf 1153057306105086000) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375413) (lf 9445624786226239815748) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965370924) (lf 105564659515436) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1459221259480481796) (lf 9371972904725949218860) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1859795) (lf 9445615746041636225032) (lf 1859795) (lf 1859795))) (node (node (lf 1728659) (lf 711654512359882780) (lf 1728659) (lf 1728659)) (node (lf 11216124835161333661736) (lf 8486204919017992585240) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7852433477) (lf 9298194957620464107604) (lf 7852433477) (lf 7852433477)) (node (lf 141304224768189) (lf 96767358402586) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 33537319477275) (lf 878307492533633076) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 8264916049926136627228) (lf 12953526453) (lf 12953526453)) (node (lf 6913024035) (lf 12013649934) (lf 6913024035) (lf 6913024035)) (node (lf 9482770506747171700928) (lf 882795693226885156) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1351717) (lf 1144046255204073539) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 900814494748737576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104127639781) (lf 13289021510) (lf 139104127639781) (lf 139104127639781)) (node (lf 3375425) (lf 15838576734) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 13422911555) (lf 9597689991) (lf 9597689991)) (node (lf 59927477755949) (lf 138550545711156) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023044231) (lf 9150620984139798331438) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712114405) (lf 6493947546356924235790) (lf 16712114405) (lf 16712114405))) (node (node (lf 954848893111255172) (lf 1080971123422527516) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1080969475564863656) (lf 9150359763266782461976) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510272537) (lf 9372081019704308629600) (lf 6510272537) (lf 6510272537)) (node (lf 141304358985967) (lf 10335535130) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52229017165851) (lf 1026927930309902400) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001394393243) (lf 7084360458003596869660) (lf 138001394393243) (lf 138001394393243)) (node (lf 134706081079461) (lf 1112518860668239898) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 103365904662576) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 126454038577176) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 8855392010868080934952) (lf 12819325103) (lf 12819325103)) (node (lf 110620845065368920025317422) (lf 15973376110) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 12483387450) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719375) (lf 15034024032) (lf 3288719375) (lf 3288719375)) (node (lf 1794243) (lf 8855392020763685584954) (lf 1794243) (lf 1794243)) (node (lf 2023655) (lf 6936768483318561112078) (lf 2023655) (lf 2023655))) (node (node (lf 14429642887) (lf 109964250382376) (lf 14429642887) (lf 14429642887)) (node (lf 134702591025317) (lf 7896161310237346398232) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389402709) (lf 738665113665699848) (lf 8389402709) (lf 8389402709)) (node (lf 70927023743041) (lf 8707655924293503942688) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 855771900802187406) (lf 139651400097918) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723570860061) (lf 1135017067730141212) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720617126) (lf 135800692654116) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178785) (lf 130853695766576) (lf 3178785) (lf 3178785))) (node (node (lf 11745435815) (lf 126454307012636) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 9371729710346070769708) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856946225) (lf 7231817306008113594376) (lf 62129856946225) (lf 62129856946225)) (lf 3244383))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 11745419399) (lf 92369580261406) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744801) (lf 9371756731943835041836) (lf 141300197744801) (lf 141300197744801)) (node (lf 1657395039200722992) (lf 8781343808202534502408) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 756688309476966532) (lf 1638595) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524477583) (lf 117661971955796) (lf 97318524477583) (lf 97318524477583)) (node (lf 128657491771530) (lf 9298239979323086733370) (lf 128657491771530) (lf 128657491771530)) (node (lf 1153058410315284664) (lf 8707655914397899292686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893321) (lf 1080971124227833896) (lf 10268893321) (lf 10268893321)) (node (lf 9002857885867424759972) (lf 9150548914451132366872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1567305452923551772) (lf 1112497968739041288) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 70926889525345) (lf 7305793446681575456800) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 35736342749209) (lf 1117009265149542484) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311917) (lf 9150548916650155622428) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255283307) (lf 1062947929356861476) (lf 8255283307) (lf 8255283307)) (node (lf 3375401) (lf 8707746011679214305340) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 13423149096) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602263833815416992) (lf 8265105209906579554348) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056437) (lf 8707655911099364409352) (lf 2056437) (lf 2056437))) (node (node (lf 9961593105864873598982) (lf 16912572540) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 1008923977697722454) (lf 14698586323) (lf 14698586323)) (node (lf 16846250171) (lf 6051252716781923729434) (lf 16846250171) (lf 16846250171))) (node (node (lf 120409073885339) (lf 1116999921515298860) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023575) (lf 8412471988117571960860) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 806232303759261710) (lf 8657838175) (lf 8657838175)) (node (lf 141304224751857) (lf 8781713116566119088160) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 123708011454617) (lf 1080989267981631588) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472877) (lf 9372080982320913285148) (lf 139101174472877) (lf 139101174472877)) (node (lf 62129722662957) (lf 891820490371940420) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408183) (lf 129755526299716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 401453) (lf 125355869110316) (lf 401453) (lf 401453)) (node (lf 1026937276696404162) (lf 7084360467899201519662) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8389599349) (lf 9445624753240890982408) (lf 8389599349) (lf 8389599349))) (node (node (lf 12147990675) (lf 878304192388087836) (lf 12147990675) (lf 12147990675)) (node (lf 132503030849705) (lf 7084261376612771282968) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376054855) (lf 9372062998708729348180) (lf 6376054855) (lf 6376054855)) (node (lf 139104664527037) (lf 8707709964190497603610) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4093911069) (lf 1116999922052169780) (lf 4093911069) (lf 4093911069)) (node (lf 12953526425) (lf 9297933718055750565916) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 1112479278249050138) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 108862657576996) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 1144052853146370172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 9150368779262130241576) (lf 8523358271) (lf 8523358271)) (node (lf 139104127590573) (lf 1466462) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178821) (lf 140753327095916) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 136351925076026) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 8855274923874838855732) (lf 13490512069) (lf 13490512069)) (node (lf 16980549813) (lf 6051252710184853962766) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080579607) (lf 1144021518205829148) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 7822203197156533583896) (lf 417811) (lf 417811)) (node (lf 8120967193) (lf 9298276037806919712880) (lf 8120967193) (lf 8120967193)) (node (lf 1153061709118619838) (lf 140747824168986) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 86441664369572614550798358) (lf 1116999922857476160) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126004372998078618) (lf 8264979100320919928860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1062975421309026468) (lf 1112497970349654048) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211535) (lf 8707746005082144538672) (lf 3211535) (lf 3211535))) (node (node (lf 6641602578041397330052) (lf 92369446043676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9150593959243499175976) (lf 17114325151) (lf 17114325151)) (node (lf 132507192058031) (lf 17181892736) (lf 132507192058031) (lf 132507192058031)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 13423067166) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 8265006130714777223212) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248952559) (lf 87970057289736) (lf 17248952559) (lf 17248952559))) (node (node (lf 900812294652502150) (lf 14362001475) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221903) (lf 136353669906516) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 1135017070146060352) (lf 7449862223) (lf 7449862223)) (node (lf 2056315) (lf 7305793436785970806798) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 783720902490964012) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 6862900449926877265948) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 16577003528) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926621089857) (lf 8781532972581023940640) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10625756967207516225564) (lf 1008923977362178134) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570745373) (lf 9298167905236374257692) (lf 68723570745373) (lf 68723570745373)) (node (lf 909419) (lf 135801497960496) (lf 909419) (lf 909419)) (node (lf 3244331) (lf 12617236540) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 131952670539816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 680003) (lf 9298122878036193493036) (lf 680003) (lf 680003)) (node (lf 2056439) (lf 846751503045066760) (lf 2056439) (lf 2056439))) (node (node (lf 95667109314694) (lf 702645114081869848) (lf 95667109314694) (lf 95667109314694)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1135039060915486832) (lf 14698569875) (lf 14698569875)) (node (lf 70926889607277) (lf 8707583863400931000346) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6862900449933387776138) (lf 878304193596047406) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639465) (lf 9371702679952213475356) (lf 3825639465) (lf 3825639465)) (node (lf 794657) (lf 792711607729127438) (lf 794657) (lf 794657)) (node (lf 141304224686273) (lf 96768029491236) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1008911880453079192) (lf 1117019164512288870) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100905971869) (lf 9297942726354516951070) (lf 139100905971869) (lf 139100905971869)) (node (lf 13429734148749317144620) (lf 13154803780) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391803) (lf 1062958370959114310) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 139649520484396) (lf 7315234853) (lf 7315234853)) (node (lf 1630279) (lf 9150422825756193669166) (lf 1630279) (lf 1630279)) (node (lf 8389566565) (lf 1152996279988240392) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295474329) (lf 954870333855924252) (lf 14295474329) (lf 14295474329)) (node (lf 132504104607917) (lf 6346436649659320827928) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254360342678) (lf 9372026971011221946454) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153060609606910140) (lf 107762474844186) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10805813403) (lf 954865384912748602) (lf 10805813403) (lf 10805813403)) (node (lf 16711622809) (lf 7822203199355556839452) (lf 16711622809) (lf 16711622809)) (node (lf 59930162274341) (lf 1112496870435356698) (lf 59930162274341) (lf 59930162274341)) (node (lf 3383707) (lf 1062939679261442084) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063587) (lf 94568200896536) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228243487) (lf 7822257249148155150376) (lf 4228243487) (lf 4228243487)) (node (lf 1135037413930598572) (lf 130853897093214) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103365905588388) (lf 117660629778496) (lf 103365905588388) (lf 103365905588388)) (node (lf 110514207752328) (lf 9298167918430513791028) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023543) (lf 87970459942926) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 1144001176099864606) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 7896071238244798824472) (lf 1466515) (lf 1466515)) (node (lf 778331) (lf 1466487) (lf 778331) (lf 778331)) (node (lf 70927023841401) (lf 90170691190816) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357582479) (lf 116561655914580) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026781) (lf 9297996768450533867548) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 10738393120) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 8707755012281399296048) (lf 3326223) (lf 3326223))) (node (node (lf 8412526040113556504708) (lf 102265050841116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 9298239969427482083368) (lf 70922862567457) (lf 70922862567457)) (node (lf 1144046262788374758) (lf 639585920185647112) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 10920724715757726105608) (lf 131951999451166) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 141300197695665) (lf 9371810775139363586092) (lf 141300197695665) (lf 141300197695665)) (node (lf 141303419347121) (lf 738665111987978248) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 17985404932) (lf 15301959780) (lf 17985404932) (lf 17985404932)) (node (lf 1071961176731410598) (lf 126458199326806) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16107962568) (lf 9371954901322555981888) (lf 16107962568) (lf 16107962568)) (node (lf 8523833403) (lf 8781532962685419290638) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 878304193461829676) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 8855148809891132719132) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 1071931485487259656) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304359002361) (lf 8707755003485306273824) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 106113677910173) (lf 1144031962425442390) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187741) (lf 9371972895929856196636) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846266603) (lf 16577331248) (lf 16846266603) (lf 16846266603)) (node (lf 3178801) (lf 108864805060676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 3959808045) (lf 95669054717996) (lf 3959808045) (lf 3959808045)) (node (lf 1859779) (lf 9371954890327439704108) (lf 1859779) (lf 1859779)) (node (lf 2056419) (lf 107761266884616) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 1008913529116033048) (lf 5570256915) (lf 5570256915)) (node (lf 91882494649641645491191848) (lf 5829873772398985314328) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5704933445) (lf 9150593983432754987092) (lf 5704933445) (lf 5704933445)) (node (lf 8389500989) (lf 7231916395095520575514) (lf 8389500989) (lf 8389500989))) (node (node (lf 8043618172539877081226) (lf 1116999921649516590) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 7084324429206577840156) (lf 3825541145) (lf 3825541145)) (node (lf 17181712544) (lf 882783600276701198) (lf 17181712544) (lf 17181712544)) (node (lf 141303956119745) (lf 103365099356196) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11208532131) (lf 1117024662070427760) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 9298239963929923944478) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 132507057873125) (lf 1112519962998456388) (lf 132507057873125) (lf 132507057873125)) (node (lf 3309885) (lf 130855172161606) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 3288703013) (lf 105565196386356) (lf 3288703013) (lf 3288703013)) (node (lf 98531217821735768159698950) (lf 9150539919346505515054) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564533) (lf 8781713103371979554824) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147990661) (lf 1008892084880957468) (lf 12147990661) (lf 12147990661)) (node (lf 1080961229026328744) (lf 8264916047727113371672) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8120885333) (lf 9298240000213807661152) (lf 8120885333) (lf 8120885333)) (node (lf 70927023726687) (lf 891797394923503642) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 103364831715482) (lf 109964250579008) (lf 103364831715482) (lf 103364831715482)) (node (lf 8254873627) (lf 9150368772665060474908) (lf 8254873627) (lf 8254873627)) (node (lf 130307497681061) (lf 16577151002) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326217) (lf 140748495257636) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 116558433779736) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575599) (lf 9371810772940340330536) (lf 12953575599) (lf 12953575599)) (node (lf 62129856897071) (lf 15839158380) (lf 62129856897071) (lf 62129856897071)) (lf 3227975))) (node (node (node (lf 9740061028098481635332) (lf 13087653934) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989961380) (lf 138551351017536) (lf 129754989961380) (lf 129754989961380)) (node (lf 876611) (lf 9298023806540972556346) (lf 876611) (lf 876611)) (node (lf 974935) (lf 738668410522861582) (lf 974935) (lf 974935))) (node (node (lf 14429642899) (lf 878297596123529256) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 963880281621315608) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 806232303356608520) (lf 16846119067) (lf 16846119067)) (node (lf 70927023808625) (lf 7305703374689027883040) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 7010483411371519295630) (lf 131954818703472) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 1008916278163537948) (lf 68723570860085) (lf 68723570860085)) (node (lf 1108016365720846534) (lf 1112492473059868708) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3293467) (lf 1071953475720167472) (lf 3293467) (lf 3293467))) (node (node (lf 6912548903) (lf 117658213859356) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241712) (lf 900815594528817196) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1144045712696983726) (lf 9445372551661757775880) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 94569274638376) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595545776) (lf 8486457131592242069548) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1007733) (lf 7231916385199915925512) (lf 1007733) (lf 1007733))) (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 139652339056726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16107962568) (lf 9298276011418640646208) (lf 16107962568) (lf 16107962568)) (node (lf 16980598971) (lf 9530228750) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426501156891) (lf 1026927928967725100) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564823) (lf 6862945485923151052828) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 1153019920025387016) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 1071944679627145248) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 123708011454623) (lf 1135030260728823904) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138605) (lf 9298239962830412316700) (lf 106115557138605) (lf 106115557138605)) (node (lf 1941613) (lf 882808893070671932) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 13154107460) (lf 3391797) (lf 3391797)))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 1342130966965354530) (lf 13423181868) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 11953940565910645915652) (lf 9298276000423524368428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859763) (lf 891787499318853640) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 756690508633669660) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 8855139800492854706200) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 9150666041026793046100) (lf 14295916741) (lf 14295916741)) (node (lf 139105067180221) (lf 8707655920994969059354) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2214830107) (lf 109964250480692) (lf 2214830107) (lf 2214830107)) (node (lf 12416622761) (lf 8412490002516081475612) (lf 12416622761) (lf 12416622761)) (node (lf 15504023779) (lf 9530433550) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171569856) (lf 107763145932836) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 29140078370853) (lf 1144046259834699888) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 7822194198753371848744) (lf 1564735) (lf 1564735)) (node (lf 130307900350637) (lf 16577511494) (lf 130307900350637) (lf 130307900350637)) (node (lf 3408193) (lf 15972810846) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 10201686040) (lf 10134560903) (lf 10134560903)) (node (lf 7315267629) (lf 139650057355316) (lf 7315267629) (lf 7315267629)) (node (lf 1035945575462789314) (lf 9298194936729743179822) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16712114389) (lf 7231817309306648477710) (lf 16712114389) (lf 16712114389))) (node (node (lf 954862087519273106) (lf 1116978478823964700) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466419) (lf 9297933715856727310360) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 9150621013826612281444) (lf 8120885273) (lf 8120885273)) (node (lf 141304358887615) (lf 1062934181703303194) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52229017165847) (lf 1035935129564659776) (lf 52229017165847) (lf 52229017165847)) (node (lf 855787295844221082) (lf 9297969746852769595420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307497435301) (lf 1071955127940530202) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 8707709976285125509168) (lf 3260685) (lf 3260685))) (node (node (lf 125905424130181) (lf 131951596797976) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325087) (lf 9150539916047970631720) (lf 12819325087) (lf 12819325087)) (node (lf 110621361578709332567638062) (lf 16577839214) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3195211))) (node (node (node (lf 110511187370119) (lf 13087752250) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449485359) (lf 15436677222) (lf 7449485359) (lf 7449485359)) (node (lf 1925315) (lf 9150539925943575281722) (lf 1925315) (lf 1925315)) (node (lf 2023639) (lf 7231916388498450808846) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 1008913530189774888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058213) (lf 8265096191712208519192) (lf 12685058213) (lf 12685058213)) (node (lf 6510256157) (lf 1112485874110955528) (lf 6510256157) (lf 6510256157)) (node (lf 70927023611969) (lf 7231970441589584003104) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 855771900802154638) (lf 963886881576763476) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221977645) (lf 8412670146501176623132) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076870067985174806694) (lf 11006271524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 140749300564016) (lf 3211553) (lf 3211553))) (node (node (lf 11342766215) (lf 131951865233436) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421857) (lf 6862999537914772619308) (lf 106115691421857) (lf 106115691421857)) (node (lf 70926084202545) (lf 7305604282303086018568) (lf 70926084202545) (lf 70926084202545)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p30108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c1b050b7886e190a85ac347083942ce2918508a15711cc85550b18a6a2592857c10b011142b6294818e8ec71eec3b14781903e1e023f7c8410fdd134633f84d0a1570d5411e50a98cca1b2a853c09300ba02b2852c0390131428e18c863f0af1428601c80748eeb207c3ba46bd8d7a1b0c321509fa12e026284ec6b704ca05342d88fe10135426e40c87f48833101c20c8328a1330bbc1768034a12f3f842d8479b90021e6a84ac16f02e20ca2849c1f71f9542467f085ae9033200440c508f8696044a823c0f7099d270633d83e1208d1b9e33d86e6936b1a4433986f10bb21b624b2c60f093925864b0896513821c244da508982864242829c1b51fbd1a2e33c868a961701cc3b2c765107e1d424b4c09501260c4c1878180914f014c43cc09910eb1d6c420875300e51f9e3f3847a90bf0f6c20f47a392d2229c3d181a5034e067c847886b10ca025400c802910be21f408b80db05fe0e7c758824d10e1217e00c802921111e8e453887910be224c58586f30e0e0d24455889d0f460f6c829887d083e21d484983a5046e21c2844c39301b53d6e3ae8eb580ea39f64198754961722843818892922b19e4585468d8cf21a32462c915118a0dec460491586fa0e3c48a487992d2104c1af8485114e21f48479095032e21ac73e837706f621e4438826f04ea078c2e48735114242248484e7d90d6104c04a80931d6a39f40b28f5aa12b224c45390938a022192844c413211e224c1af887d022e21940d09088a123025475e508f86be21f404a81a5033e2194435837d022e3ad2846c295041217ba4b4ce5d012639a404a8ea912d2059477c4969812602540bc886a909f25a442750878f7e0bd2344c34f0d1141ee29f902c9ef30f6c39184249cbb3de472e886a86b30b8c08b8358a0bb0b8c1ac4f7983064172428c851109d397604a80931cba3aec0ad8e829cbb0254049815d02c23972343c679069a1a1a760c4f302ca0472744c31f0849217e04980951d1221ac42f907b10ca06640bc47c990821f22744c0951d82024c74481651ef1217e049885f012a05e242fd087032a217a6cec7710eb1217e6ce889310be139c27188a11112197c342508b885642060209081012d4226273885ea10f41ec4325085894a1342841c42b0132420621d907f8ec61eec3e8507d8fae20cc3b4507b812a050c7605079891a015c04d8fe90141414e04990528f871f0c3e2884c8f5b21443d6506190ca41844354df9828637e283bc66701c541d6100857aa0e30f5c838507382fa0bd2838c1fd058a0a52837c6790d0d41b633c8688a0d7198c2e086c8a0d319e41a68688a0cf18e4366506587ca17c282dc34507b60b4420f4ff7842a0c2c7fb87868f470f8482d474d8e9a1e8a17ac2e105e9418e33d86990dc541860c288809373103c367496990a220d24b0c9690e0a1c044b0496993721c3c4b4505f8f3e08623c4c8270f11417604a809302f1416e04a82eb0d4a0d9a82cc5c50d9d415e3e08839907620e282ac6630d99414e2f4829886bf0254175835e8f3f1e24413883c82fb1e7c41b417982f20c7c0be50518316413e3ad88410efd413633386cc86bf0f541af480f904e203a825c6790cba41241888686905319e433083430d0d1d3e3a788290c45412629f857a8f7f1efc3cfc8470f3d411e35286e68f4b1d3c3d2830a901321444044825904e2092822c63b06510fd63de83f4a0870bac33d86a50c850c1e1748306a083093412a8f30a07f09542c485b085371a64372429985320c7414d503d95ba138456946d385d60d8431783288d9f1b4c31386cea0770bac34f8364a07319fc07984a5099d40de33c865d160140d631b8564a0670bac1af50318cf240c2582c6650da115b633c8b048acf19f410285470af1109e2b386290ad9108e213830f084540c61a6865f0d1540be187831d046133a664d8ce70dea33a2816c6690ac540ae39283db0dcd40a61a58232a04f0d1c0cd8112a04b105c2028328902b20543e5c8330f95408e1a28233161b0c7420f4b0b86921a32231c43308c52bb633c834d0d190f261e483d115d92c1e1a2834b035d08d63138639098508be117831104692c061a6868a95ff2bfc5808b0709aa2c2a584c34f0d192c161a7868a95ff2bf458284d715fd2bf626d84e115f92c0e5868b0909ae2c0a810c093015d407e104853f0af1407632e8684a03700fc12b809920330ae480bc75b10821e6280ac093015a02bc045808901f60f8c1a58fda8f1720fc3c5474981321d743a487cb0879404e3af9011903e1fca3c9c42b0a9e010c21e474b8e961e4a807c593090d403630c849c8f0b20043c2500b8c16164c2e5478d90821e32804c28101453f8e7f1878c9fbf00fc7ef8098a00f163c13f823a8d13196c344500581160224801c34b045940061a384249fff211c41547d3907e1f4a7fec5fd0b5d3fee2c485ae9ff30c2c3ce8ff790a21e927fac22501153fce3c5883f0eb13fc602b80a29fdf182c24d4fed87ce3f7634c8fdc9fd711cc11d4fe98eb23f9e41f87649fcb04241944771907e1dc27f1c8410ecd3f8640c88010ec13f7e0e4875d0f0720cc3c14fdd8cf61c6c3734fdb8cfa080419441df83a2077c01a4fd98cf617b47ebc2090afd3f5610085789fa7080422c857a9fa303cc2674fcf80d611927e6c32d06d60fda7e5c5390ae1) (ReplayFast.packedGroup 6 0x6d404e91b19fe6401a89bc269226d46be419876721fe026a8d6c759013946ae027855f089946a63a28743234f1a6437543e187c21a9437551a58a7e15e23f0c553100a1f828d1cfeb217144be249912ea3433fcc11d519f815a0194194519d894a133a8cdc593233318342e5516b892645aa89bc0470c1a089416b911705ba0a247f29136a32f13bc2834fe582223f928bec4ef22f946563b18096a32710ec3e987c6a32314648c7c7ff0fb1463633286cca3171f4c3a85189807a461e3e59156a30b03d407c8034a3071dd43b580a08b6b1ac430085b4a303008c044517f836a08ea8bec5210a0d45ee22491798cd215928bbc6b10c0216c28bac27d22761d9c051513b8f1a162413e913b0fb945ce3a887d308a545c63a38812a2db45b411d516fa22a021a8b6c7950fcd45ae0299008a2d31bac39e5167883606ba8b2c14f228d458e020843ca2c30a0c11d515f8eb2026a8aec28b06c1456e27787e6a2b301048abc4b9087545560db8034a2a713c408f4859897e190a3d9c7b310b1454623c8508a127053c849514f8ab2158432141098212216a895c04b225545363b884f1023a00443a35149808e45228a5c05300e545261128086a28f02ec098511f8806447a8a2c039012d43ce08590f2a2870a3c8105141808210ea89fc4c7108d44f62c48746a277004c11d513980a6028289bd11f010d44d612f90a4a26704140868328a2630a3c058512f80a60a0c05150b980a6028a851c0690165424e05d80dca02b09f40524ff78d4a0f841b04fcd85023fc2760c1651d823f2e00480a095fb00bc06d485b844208a4194484780ae114a422c0690159210602987591fce028a41fc0a3001608ea41dcfe7106709f47f8483184fa028a417c0391fed20b602e90148e9310ac3a4482b8cea424a413c4e715f9207e33a8fca8ae319d42b8443b885610ea21fc42b087d10f6215843c8d0319c434046db8ce61b6a36cc6730db1115e216845688a310b42284455885a1152179c2e105e5114e21684528fc70f047e647c585d642e23d9c7c50f651eee41d87e2861720ec18547b98f761ee23cac7bb0f291de63dd87788edf1eec3b747dd90821f72402c82710092006423882a8ff3211c42247af908e1eba3f5c80110b51ede40087b68fd3207c3f547d790661f5a251c83f09451d1e41f8746802b20fc00a47e5907e1fe2311c8310c451f8e41686228fc320bc31144a38fd2128a23dc7e308f51f7e3f0847a8fbb1f7c23d47a98fca11ea3a3c7dd08f50c2e3d4830a802b1d1c00a4ff1891a3fc283ac04908951a2633c8688a0b71cd448a49b587a226d2823c67d20e912b62569046853719ec14d50498cfa4122391c72320b540ae33d902a961319e4584501d8cf24072580c6791601407e33e901e82670254099412f812a04ba09ac095026904de04a813688cb10cc232445f8866117a059c09301653f3e2198fce8dc719ec371436785d60d9a1b2c2eb06c91bae33d86ea8dcb19ec3724131812a04c2258c43509611a1633c86848dd319ec374457b8cfa15ea7ebc67d1fad15fe33e857e8aef19f42bb4fd58cfa3f522bcc67d0af115f633e857c88c310cc230454b886e152a223c431088d112e218844a83770bb40dd4fd38cfe3f4a058c093016102b604980ac9fa319fc7e844cd8cfe1332267c67f099d134e33f84d28c6b18d4851512d8e4e41a23ffc81f0ffd44ae194810d05f6036a894c7c90ea502ae08590f50452088484a80ab0351449e263847b08a61f7c42087d4a24b0a1c194482190022082891c6d70bbd448614785f0815742540498403058a0ca403280aa8eb721043ad511f882a445288ec04b03d5446e02b842d0ea61d9c3ea807300ea0284051845301d20f3c0fa8ff68e930104131854f0e911d6e3ad9118a22b017c88a511984aa026288bc403051a0b6a88ac06106513fde8508073066e3fda889c25501391d5e40a85ae81231eec3ab408f811e005c04851118cc61b2a855c6b70a113ffe02a90a08f6b015487647a78616188c7ff87a683e307c415587b483e311c485541e983e200740f440af8126019c14880aea21f129c27c510d82e60ca2885c00f024144260208748a20f1d2c3bb47ab86161f143d550bb8e8242ec3a1477390821dca882c3450839440e13a81f0889310c42244eab8292050c75551018ea643fe420875aa1fb076c11750fb8862013c22547f38fe6207c3e650f989c6142a87bc6a30dcd405e35b85b0857b405c15e4bf197e22fa437c8bf28577405c15d50f580ba43ce0228086a1e31b7c14985f2a1df1d6c420875321db040c03950eb94f229c437c8a74a1d314c4284436385d60d8a406c83b1019439e0d681ab068e107a870c01721c14396113810f010d20ae41586228f6b11c43da50dda1ba0482871c02503d5438601281e6a1bf1ce45a150dd801e08fa3dac391023e1dc43da444d8862113286dc52f0a0d43660818078a1af057429490d58206062a3aac027090d01ee419875500f301ec0008078a1a712e484550cf8862433a813c0ef204d43463af87810325433e026844ca19b07f414b436185d60d82865cabf204e2dca864c05d2041431e8628486a10b19fc84250c58b36166432150c387d6063a855d0ab06aa1e443ba811ea18307b417d8328a17f011c0888227012142f631486370da142ee32d86d0a173)) (q (ReplayFast.packedGroup 6 0x59489c530f84c20272986c6650d9130061f386e881a739e4749854f1d41031606980c500692cce26788268713453c1c2c04f08990e061c2838906f231921bac38106de2ccc1b58b3686df0e041b7837518014c2e13492b0981309541288f9097ff133c2324381966a2ffc1c08c08994f09546534c05a6163054602836b18194c2e9858c0906ee3002985c37107062ffa984c413035903b607880ed00692c2e0298b0b01454c1e2f38462a40b097c6534ec18ee23f9c2488ec08c1318249584f3980824812656c0f7006932a62b98464994f329c7af82611e61329e12d82571e712bee5228a4309b6292a57cc0f500692bde57b8ca715f2136c57d4ca789be13746564af7994e2bdc2738ca8a60b015c24680a695bf2b7c56d85a515b14c0e24086090b9149663269258904720e441153018f5a210a841c04121054bfe24092fd8cfa19ec2f74ccb80ae014c7104cb780a601d2659c06b08c532c602580da95ff02e406d482795fe209c65884dd09b232da658ccb309c6332a413c4e5104e137c658527f8096037c06e82e924fd4bee3078496a4d349a43af4fcb9f9604728c3d1870eb94be68098506a5ef13c428452f589721412979d2d721494bc61f18296a5df050c4fc40f981f203bc04452ed80824a62801c089011607f480152eba0221432974c6d70a394b9e3f287c6a5cb0d2c1185097a12e0272971c40f05b14b863f9850a8f731ee43fb52338912131c91952df89724b7621d87f30a0d4b6e0b580aca5b305ac85352d78072014c85c80a1214201cc1e780e7054607d441752d5821e4b4e17c80daa5a3162411f52cf80aa114a966c1432597010404b52c99052079a963c5e7258b08242bc52c38d3240aa34ec0352132080c194469b8d361a7424343d187a21b62960c017004a07ba149c293257f05c405852bd84fe08f295dc7430e82196c58051098856442295cc69720b94ade0d283a108414ad60349020a5671a4436c47198e320f942f4829aa563164c2e652af8d321b9a859c4ef21654ab601f826301314aae0008096a55318342f852a787ce1baa952c747102616c2951c5930b914a863c487a0a4a349448a3529f8902172a94ec065204921662608858a53700e494cc149012d4a5e0a184f10a0d4a568088504a3df17442e5869b23dd491e8be84ef248d4a4e31e859ca52309ec058528f88360b72898c1592261414e1269052a51b06d40e4528b807216bc7f08098a51313c43ee52879fce1e5a942c53f08c5431e21990c6a50700f48ab52818b2617ca931c66b24c549fe05c8328a4fb09fc93b527b8202038293cc4c70a3149de2c487e70ef21e5492d50db807a12e486d87f3087549d610782d6a3b3122c8ec527380460382938c7730f1a496e92d811ca4df45c42d7526d8086153c21f526b80ae123405047df8fae1f7a934d01121b51fc686d87ed0fe21dc43e5811d000610ea933c7c9087949963b7920ea4c7078c183476b82061daa930c5890fb9497e28c84c508c149762c4823a8f8b04d43e28130905b018c231882d08c1496e007823aa013124c804525986621a0292bc2831fe149561918296a4a71f943f6525187be04d2927c7f90d7149363f487d8a49713dc27a92498aaa156c3215247a02211ea922d197241e1dbc3fb524389aa114a3b5c0530ed5436e25c90daa48308142a381baa4770174892885b247548fe0b9817510b648f6194923b821e43d291cc0fb09a53ff62c18ffca46f13cc91ac48f0e8d48b602e922d229148ce09d84f302ba14643fd87fd0ee61f5c08e800908a544960569125204148c60a49080a29301748a4522f89b2062a916c0ad2042043c083912587c64492915c04700ba3fd28cbc525232d48a691287b4a2e71ed402a8489098e45ca913c487026a1a9c1b052258ea643fc8a2522383ae00d2910c30f02f5487e0ae84f3023948762c7823aa43701940338328a21b05d488650ef80a643ba8c1c4f102b6460c08e5081885a420290cc10f2229485e01281eca20344043da52158866403a3b5c1610a52483c0c587810ed5484e0838328a42301b4194520f89220584050520d80ae12340ad813b1fd302847f480968f8b0f7c3e2520b8abe4662904c3410225481e081914aa40b47cc04b52038a461412900c257013147fe0228088a3fb0d141165081897242028fdc0db0cda03728fcc30701b547de84a90a6a3eb0cfc18351f3a0fe10f28f8c59723df165432151d184fa47447f851ed81b603743368306a3d7042c8a451e988aa09ec2b785f0a3cf1ab428251e58fae1fc28f1c4c708a54586126858f036a45828f0c02901b9477e123858f214a47763b187e681cb00e407251db8862121a8ecc58f0fb9475e31e84cea37f124485c51bd809a112a83ec55f21f50bc68de8ffe838f115483e8ff081cb12e421d87d10ec646fa03cc03904ae084485287610eba1e1473e87cb214201e421d800b020212cc0e382f101bf039400d80dea3ab095c10890a523a7440485051d18ece43fc8e7c2470131473612680988b7b16f424351cb849a42928e4c4f50c85471e03a875321fe46fa8e2d1010131470e0b59164a3830f743e251bf848e42928ccc59304d246628ded101214946ee12690a50eb246e67f3912e907720ec3ac51b7898e29ea8dac05d032a05c40b7885b010d20fe3b087590e963f9c41f51b3807e) (ReplayFast.packedGroup 6 0xca2a1fc3b502460ef2891c48f22452be602e809310b6020c57c543d8cc615a29d5c40905b94dde08390f48997052479c40f781ee132a932c14f26ed425e1329096a30704fc8c1513b849244ea090c245024136760a18d9c87f31c141fc44538912114a1c0c48d24c90dbe1c0836ea367091c8d9417d866205f24c0c13913014b5638093aa88eb004c23a513f891a44fa95bc04525a9128e19e92b6885f10bc251541f8a92507a9d4c3d927514d76022935ca6bf011c9af5225879a4892a1dc65f0d154ae61e692b88eaf1d5c21e53a787464e9aa1cc0f3210912b633f84aca86f197434354358c164ac2a19c6190b9950c617f81e8a85f163c11f542d956629e43828ab4a857103c16e542980c611ac7fa53658ec2163c9b2542781de05faa12c46b0935508e2778518a84311ac9ed541f8d4e1672a0ec14924d349a497652e98a464ba2a08c04b2821132e07984cb26e9506e37385f2a83308bc1a84477808a42bc085814f00be447c23b5417808a042c8495065a0ca17baa0ac0450866025405d93730069504e29f8fd4a6c3012c9b0541185fe45548998cb0a81f18542e6540d88d241d29d8c74b2761502e2369074821305441ad816d025d017e02f80890212022a02fc06100be3f9442d808ea81314a426384890a31501e031846b215f011485740a782b209ec0534ff5808e3fd2a02d0a725e24322a01c34f20dd500602091ce8f6320e43d853ff892209ec85c53fd897245f29fdc4b904aa420a9fcc0c3006946268c4875ca7ef014487653f589de14229f9c14921a542de21a90b6a7e301440ac80aca7df1d3c42153ed8cbe1a129f5c4790b5d49d613d9274a7d3184c24d53e7885a13bc2448746a2bb05ac27b80b122ba4f0a223c54d088d4f9602a91e2a7c747643ea53e180aa1d643e991e2a7bf119c24d53dd8922497a9edc61909354f66024846908914f5e2338496a20f0584248852509de441a9eac0bb026d481e01c9206a7a712440504feb84fa3fac4184457898e015c2168583092613bc29087e708f61f743b787ff0faa145c22b85db01454f4625284cca79f067404453cd89de48d29e5c613279311b424d53c780ba450a9e2c257013903e602e90a701f243229d4c19b263547061ce91c082fb4ea40be9258a78702ec09753c1829e04140b49376a2ab10cc0369154a3c712248f153bf8a6a12729dec64f0d26169435c53bb8cae0bd2755c14d1d554ee60fc85d7103d4ede32493b586721a029d9c4850126423414c53b18ec202629d7c2ff03dd4eb61ee8294a757191c34047c38ca60bd21fcc3350c8e0dc434983f90f861ae29d4c64d05e54e9e19e93a58cce0c1a9d1c72b069241b29d0c65b0d094e7e42892b28db71a4436d539d876e0f741b3510b87ba17ca81dc82915da07b211ec095073a40ea11cc78b0ee208f411c847922154d6e1f292ae9b3b13c49ad8d9d0135489634b86da80eb00e4029922500e94c2e306930aa72b19849ca51a38eb23f9c3b0874b23454e561a1868aa3d30d0c3308306933f12348f44981a72a267c2818980a737185c36285cca73309ac2e65397801a028a8d7c247235d4e569ca84ff0a0226229cac8cd09fa238a474c50f0a2623a29c9c433086a4c629b5c895112600d238bc71720d903e61f18089011603e408781fd06514af632f856ca20f4dac28c412189e20d54090910725794e465768b09010d4e3e1d284228e2b0fb435a8714a4f313bc93c538d8292026a9c5c1b5200d480601f9200a71301a4231538780d200d29c2c1b5047d44e62489138a50f20c494382b8a52313c41aa8121001e4a429c1c47f0bed4e061a28424a6cf0fb49b352bd8b1e4af29bfc06301154df60808192a6f70a3c95a53798216023a7c3c2511f0d4dde05d916509ea4dd68fd84c301b9438e00b90e2a6e700942b38462a6e311ac0318462a6df1254550536d8a7e15da9b5c8030ede02825fbc28317ed4da680c809aa6cf1ad41c8477782aa06c223bc16d035111d623a801108ee04841aa877726cb1d2c11f412186aa051409040bf817e05a409853638296430a9b0c2ff03cd4d7e10f81b703cd4d7605c810701c14d6e0a1811ca6b3404c04d5357844a0b729aac55d0aae190a9a9c1991089425e35b8583212d4d4602582ff03da00bc176934f836e44aa9a6c3a70d9d16362c1858d0fc147a602b8fe70fa647a4051534b8602190a3d4c58904a60d5423d87a90eea1d2c090800f25a1499689f805724ca1f6a229c055098e4644229534989e204fc08e53478296149427790aaa5231dc43c5811f04720564948534588ce111a92fc4ef0fca3f9c292920f02c2014492f445580aa11529a1c21100e94d0612f8098a45300e40a49228a67f10ec3f98504a67b1f3c40c85aca1b7052486d533b894a4ce607d84cea66f05ac422533588ce1122999c509232b46543fb5331818212c297cd2f90139273e08189cea65f1b142e8532d88124cae11182dca6530524993d2f9013548460359210a64b3b043ac4c339866139460e532386c204d2990c433090d1e9e29c87a6a63f04ec965531d80d2118298dc34708414c6607984d0a62f0c7c187811293ef28044fa84d713ed485e00b921690f3014c01c8878a62b280427089f8a62700bc0f65273808a49cc043531180921132423c48d108d47de316862523ed01ee03d875ca273))) (q (q (ReplayFast.packedGroup 6 0x466aa9dc619048250ac707953b28c5554630c82411cde34f46a0840f28560b640fe955105fe51cc1d986bf07ba0d9c8999486aa734fec7288ea1008254e41079129a25232daa9cd3fb2a7136261268d889d5f050c7575129a2524a0a9a4c15b269154e612084392a72554a7a4c24d1e91555e11295569de30934778511f810e447c16e55598fa202448765557849a3cdaaa7c7c70fa23f9c048954e9c2709347095555a7f6554e1268f52aaa3093473c554f996e49d485c554d8eba1f2c8ac554b828e55260208255230d4866022808b2432023aaa3d54305ae0b741eb902526353586a7d8d60aa830f6c2f9428985125502a7bc13929ed541e0209506aa8b104416e553f808e0894aa1943126c248b42a1953eaa870ba417681e6a6ff11ac9bf5541851a0ca2a9fc6250ac554f6237849aa183012ca54802500ca4302a75c2e929d554ee020943105fe4d842a6802f087a32c43e881010122452aa9cc04b05fe50c49b0802f037240b40715537a09e025a16ac41105a954d636a90eb0df61bfc55054b18c4a18bc33d94b0aa6705ac09b553182a206a2a97c7d3259d4aee8d492bb1602189c375552d89f2121aa95d235029a46b2a71d3cd29c554a691a94e2aa4f11bc9f45515829e5452405c6b31015532e279916c9afb532c9414d7b9af635f48cf515da386053c8ae5091a14a160c848552589221d1a848c54f2121548e23d90110a15548631c86c8aa3f343c6868328aa3b18cc26145ad8b0617ec2d6551b8cf617d2a61c2ff29855466017801d01c5545e17482eb076538be2778e2eaa2b02ec8955513834e1272a61d4c326c1202e2fd880a8eaf17ec3ab503f903240fa84bc40f212d544633c867b0e85461e8c3809ca863099ca18550f8ec6095485242858926014c3ac875d1fce39f405080a3050a01caa86c61b29fd542e30d93beaa13099ca3944fb8f9e1f1c3e888190e8e1d8c2d984fb0139541e24995058506540e41f8098aa03472409b54ff8a6a127aa70c0990ec21d643a58fe729c153f63b487d7227d5386a7080a2a9f7010425c814d20fd425e13382dc905f053484b428581ce0f3c142882ea997532c3e3423986aa050411c91aca9f3081c34e50e9829243a2295c13b02ba14aa874c6b121d149ee90f815d24f5521e17f9486a9ef02742a691f2a6a305549a85493a926133431584a529424d740aa8306a9eb084403d9200a45f135491754f38276062a9fac52527e953c62098740a96f02e4a5b546189125182a77c437037200d2a76c2090af9487e09d921e909f213c36c501985ee0d422c6d0192681162e2c5858ca9d70cf419454e9848e28faa73c06908c6539695a820925e14b8625c92e12505538e3e392828fe71fcc9fe54e18016497291bc583246d537e05e84c2a9bb02b401180db067a06a2a6dc2fb01bd536617d8350903b1f7440e54d78d6e051428454d58e3a0a6aa69c4ad08c953460fe822ca99f0f5c20f54cd87ae0a5aa65c7d327c953262c193cca98f12947e880daa98b1dcc90f54c3805e32c2a60c58309161d1aa5fc58309161f72a5ec739084552ee1ed86e8a523051494852eba5d61f321b2c6a706c952e62ba8464a8bb0d54a2e54b7817605eaa5ac7c9250552ce0dc854a9057083c0f6480b8b0616c2400c801101620aa93dc18b016a49eaa58c6d10e79096612c87cea92f043ca4b5255863e4952a57c63d0ac552b61c1817ca9571e3492e54a985d20bb40f654a785de0ba407054a580064d22a51c2e905da18b431f856303d95286022810701720372a4fc31d02f5087e113821f0651523e0a98134a1cb4394a47549d898e1462a4dc00b23c552660778328a92f0bec658549587be0edaa49c107017203faa48c7930f9e1fc63a58589049e45fa3abc5830ead04fe25c84f1027e1fc23d4c4f1028a1ea2a47d37702f552361ee8296a1cb011c02e90e522194a3609e90c284b3096440c8589251a3fee1248ffaa51b1d2c3c2928d055245faa45c4f1027e141a295c3f30a56063aa44d3e7268f1fb49a3451982ba13cc28c54878176054c65854858a9e09642d752f1908a4bc495a5483828e063aa40c05d00d211baa3fc28b01620f6416c522383ca488aa3ec2e905da07baa3dc13705de03048f853d5a7aa055aa3cc041028651d4a3bd013013951d627881430a1151ce17f815528e3103c1de546f89021732a36c067224951ae034884502de4492a34c67d0cfe01a42324ec9829a050c7645467829a3c129b2c4a5098541fe04e907f087543d6020814106aa4d9404e4171851605c40594af989e213bc700482d821643d2041c083256a0a2c143884508660174049804526ee43d484c810f2476510433e846481074ad41458845278e0174114882d0106118c230863501f63f6a416c229256a0a2c143884508664f1c02e8093213220b4a2084650cfa159c57c521d836a48728cbc149232d519624592cea8c70934777546189e61d1aa2fc1e925820b1c810523589de163c91a545d89e6057408f4ea782863a9aa2dc0ad02e64492a2cc4b92105515e01180aca8ab089c043545386ce0f74810545182d602ec056810900ce467c899840b0351513e02091872801513605d815300960bfc07151c989ee4722a25c4810b9d512600f803303cd511e3358306a88b189c31b8568a33f42548cf544380ce4082a20c67f01f6) (ReplayFast.packedGroup 6 0x4aa6147859325511e4602e8790a10f0dac84387e296eb2dd41bb8b60a7570bac17489ef13da0dac4f8530f8226036a96cc0dd0682038a949c2512a5549c605d835d291d216e0a5885aa4cf4f343ac480b84ca202a91fc4cf247b18e4949523b8a8a15e2286c75f202214bc286523386a64f52880c0392202446257ecafd26c148b61a38112a457409416e51ed84a202723a8c7510eb94716356850ca36b175c90e517f8916131c9f286d721cb1f643ff85168497092c8724d898176523a0e5c1cb06ee3622872c3551b113cee21684ef0fbf1f7c9f24d75885a4f9427793e282e300ec0b845ad8d6216b210ac3390429216e35b850c905b11bc24c47b5a46a1fb49fa41718f6a098c8e240ab8c56133a041c083245611b40558170845300048f1417180ba024c0b88083044a011c916818daa8609a4a5141718f223d3a041c171010618c4312846d28164f6c2b24171810602ae0c68db08107063402e93c7012608a404187911b69020e0558229031a4f1c7a780831f3502ae7a7822901564f1c0c68f0f1f4605c46ba8ed2845308a40c6809300ba1e44864827b1af200fc12690e48f2310c40249098845347b4041818d04523d3c7ca4229a3da3d3c1144775828247da114c171091e02ac041818d1e0e3cec765803f0a5204ec0ae84f3219209ec143828b247a163c12681b522fe49c410782c70f1e1e443a587fb0f061dd43b0851d0392517488986d70a9a3e0c7cc911f1f3905c686490a7050e48fa055c045010601740b8882d0156216c11491b5292547b67a791eca3ef00fc98751ed831a4324853827b050e48fc245842d1e7e3b3c7cf858f036a0934a6545af902616ba8c3c5410b3a189c2b2514989be2772872c58f276245fa7a7c04908da03e279ac9130386247a079c0f309a5369613d921c9b1306d4a174d7b84ca098c79a4d7784d64eaa3fec4c702ba1464279813d0ff61ff43b987d72a9e04726b0c43708fe1734a1e85ca9a8f011caa14d458c6206ea3a8c7cb087d063602e93fb2192429c145818d02de1d446a291eb105a55b46c4885a9a8b1d44853818d02de4b64864828b050e4fec02093c7021620b411482c5057e41148fb83671a8e04e476381b1077214d43644751a14e06340b792d921920a2c14380410c32403428f819d033e45243a8824105ba08a46b08d7b1a8a13bc25c814325b935861268751a14e0634806819d229206640cf851f0c3205bc96c90c905160a1c21c8045105a08a415f904523ee0d9c3a89517077202ac35694788ea347b4ab580bd0ea106369fd8439008a06346bb82251ac20904a9f95431b4a48b26bbd3fb031a3c846b08149049a3d3a6bac529246535869e393fb031a3c8402081491a8f557404e418da01a14dc30c8d61048235d411282dd07d24324022954305160a1c85390e522920404806851f02b2010420887312aae17440a4818d0a9a499c3bf4d45a1920a2c6a38d45247535d66b0900d0c32011421c90c90516429c9e3956f2ae205cc126825121920a2c6bb8d7524753586806861921920a2c14390a71ac24524112826901de043c16e8041296e14dc0bd84110e6251bc2e894f72acd358680686190872432414593c72ade3582753c1491d4d35860208d610292461a6b0d0a721920a2c022957102e6516c6b08315247555c6a5b817b02ae0c4c07791ecaadf14dc2089561223e1b1481b944522d15576215955d0eb136961288da4a8f351e46ab553182d654c2833c62b20cd2ffe320863517fd4dde36b8aa4a47b4ddc91e556d849a361aab5d447274a1742ab0c26b2ac1516e145805d2ad63584a2d94fb1ac555ae0bd80acaad303bc0bd556782e61b4c09a5565826e04c40a88360aac718f42bc55618c2e55127a4c2551e9141163179044aabf18a42ce555d9f8a48d47de555b82aa0bfc1d9555784a2358a6fcc1491bf108fe4ff89f10dfa281208fc669098618f42b4411b8236047c0078479047d3b1e0a681431d8d55561d580e0aaa7088c10e83289e9f3d3c3f9c7f322b15546031846b08c1553e00491e2aa771a7410383289c270944709553984a23e4aa18c3112861541e51f82cf14d53b060a18ec0a8e74c842375431861e0a7a239c47108e6437287ac1b521e939ae0a4814d1cd54f06020814d28ee4cbe35a90b2a25f131c666c5270dae333288fc26b265d01d603a94588443163ca83407584a24fcc9fd807504423c0c022824102163e446d18da10c32555c88f5129817610260a780da844301d4110820f008238c48948e8c844301d412093fb008210ac7188e8d1f22186416b8f8f04f6124427790b92a9e1d9c21e87dd0a9a16042e54075a7f601d4204822504424f040aa912ea78310241129462a25f0904085840f035206c4aaa861905b20f8c14f849b0b26466c958846b20923fb42f747518986037a204c241081205543a84409808a09046b68d711e42186416b82dd07fa10248b7810728c60ca479cc20326c11d46085840f2856023c24a81b080eb1d4409c81551c1e39bc03a8f39041e15340e094311ddd1d46a9c955104820104a9d820f2782383c65b87530ea21f247f3843d0a9a466c8978f22a783186421c840f05b2545c0fe955300960bfca39822307661afc1ee829f06ce164c97e93c10511554e30c840f05b207f4817823106960be406f94710cca130c31e829f0ad2)) (q (ReplayFast.packedGroup 6 0x51862169460a65b099c996538ba8d251aa1fcc3c107f1476621691d88487090c9c5454b8aae152aa1ec3492af9494605d9250a23f1044a1e46178c2e447a96ac33925a9446e246911aa8230554a085227812a489a8bac24922e9569e3508486ab4b08bc50f55a38a5e4c9a973c0bb24a24c8a955c48925cd43be877929aa4bf497c883875925555686020920ca41f056409841c78be617bc13d856f038d00362488fe70e8e0034907559f815e0a4c8cf559d885a53028a6c1430926056c8a687592532000400191829ebf09541238f5e9fd700040028feaa68700ec9a1454b837215cc2a5529da28602bc94e51718b0645c47fe559ba0ca0a52accc5ef20ca43daa5ad16b296a1d9a979c7d50fb643fc048876f24024bcaac8c24121054ec600b93b108914bee29a92faaa5f08d48c6450d8972052428692eca2c31d843a59160aa0b186c29b54d1a03a4fb48675451809a4cd2a06c46d0931229e01c8255114d4f3e12a9504a763117c659919ca3eb073c8fa52d78d621adc7c9518180364602963c2e9067e42528dcc2b3143d46de853805d279d44e65248a4d0b4a291a80ac10b02aa06a27abc4ef27613d567d38f650c023eaa3f8c7f10ec13d4e0a691f69e9b00fc04c4f4784b653ea79fc4f10a423cde0b291909e5f17a41f286e4865f0cbc10b401d804a00740454e79aae20a5a6c2d51d1a96087a674cd851cf233a2777ce19285939e66c28e789c333bbc6748d851c313bbe37b86fd0de2327a759c63d1fa139e63848cec9b0b1c3c37d8d849c331bdc3778c9c9b0b1c146754d838dde1be464a4d81863619042674d7f858a0d14a67475180821d4404e4a25858e53423f9c04524c908fe3f9823f2a9a3cfa3f9c23f1e7e1fcc03a94011e5d08fe3f98e791e9a08fc6bf8d83236e405470c8a2508ce3d1c89f87d50fb643fc048876f25ae0262512d0151c3246dc3f98e791e9a08fc6c28d81009a112422584b3097e13049228eef093214d479b87ed0fee46e47f387631eaa289489c90b9012e43140ac8eb304f604e48b293c309ee2704ac886429e6f3d343f98e79009a112425992451dde126429a8f570a4212fc22584ef1b0a36048be8505029a050c3588f371d663d4c9389248a3731fcc73c90151c3246e43f650159e9a1fcc73c846d009240528dbc7f31cf23d3401b80391c3211b480ac449096612fc9228eef280e3d1c26691b69e9f1d9c80a47f39e9a1fcc79f92c71e9e38642338f4727ca1f5487f8039281a025a963cf4f1c3200e47a6823f23ae50347a38097098e54bc3ac51d7a63a01a4231849b108a408407d91d7258d1fce3f9940d827236146c0814d0292050c79b8eef28a23aca3f9c7f31e9950262f5820924753d3e85381591b0a36047a78f3f010601748648f4d047e0114801846b1e8e4b9e263852122b24b9ca115245a32e052492287f700024a163b19298a4e313dc93850dba81a11a4031928521b5463e8f1918f2811479e25991e6ab2f15cc8bc5595809241d422486692b2715042b255918a7e17daa70c25f04fa5382ac7cfe72011563603184632826022aac5c643097e12c2ac4c01700da469422542858eb23f9c8b58284ab0f1e543f355598c264f7a9ecd283007a014caac50e9a1fe4372304c6c50c1111c612f938d0ec21d7c40c901122ee11e4874423f847e39e42488f4c847f11c403490211e9a123c7aa847100d24c1c11f8f531e9a123c7aa828f1e5e097c238846728b23cfa983d3070935436ea06917927b108fe11f8471ab0e3d1a11fc23f1dde11c47a6848f1eaa182c9ef8fef1e7e11ac86d8e18847f024cac38f4700d22114ab88f4d091e3d5490a860b216243dc24e8f570332067c11f81431d6605ac7a6884509123d1aac3c4891e995616305849cab0700e404e4547840a151c2bd558182b649aa8a8c09b0ec21d7c40c901122a216caabfc08300e9464624884c72322211aabec73520dd52b639b906ea5431c14a56421785e64a8410b557b8d0a1a3431483110af1200633a853910014c8e05d9497012a54746a58235008e445499180d5020e0ca410f81b703da00d433490b6a64702ec11a91fb290e130c2539322aa3b1894a8e4d4b8c8218b42614b618286352a1bac55f28150dbe1ba836f16c22d6c1b68b5c96c30dfc1b98b60a75f012c9d7557981de03c405655778dde29daabad5351549152e2ca854aa95752ac3b3557384aa088284fc6b1213d55c681083e301594f4e0a18096944b014c9e94a21945e28941558a20a1bb091c9c647958ef21e5486e556f852e4082204c045081155b617582ef02d6053c097440985d20bbc0858408aad718b432082e905de130c0715567800a401aaaec15505d60ba4207826b0765555e17682e9009607b2aa7c247044154fe1238d92a70f024c17682ef08664e1aa95c4c711214f8e18c830d27c654ac1348232a87b0bac174826b287954ae17682e90abe07b28dad1b51bb9545e362826e901f203c3d0479181261e42a7bc26d07691eee13f8dce8103020403e8034896b12d43dd54cb824a055aa49c04f04da4f8a987c30d06360ba4177930ea91f0fac48c4a6185d60ba452bca5714c20ddc53b547984c655b2a2ec31706360bac177945b82fe04baa1ec6c5076950be1348d46a7c70bb4174855f03dd351e1128d46a7ab0bb417793c7809a00d29d8d2610fa9) (ReplayFast.packedGroup 6 0x55fc58748bf80da52e2202c34104360354a2390cf274e47a40668981080a234c45f88cf08064c5c46dd57f1f55234e1ed88cfaa264c6a45fd5e70e021bbc5d04405843647a406689811401086e4c080cd043620a445f8405140122fe066898101aa27d2432c0c301a20b041eb94f8880b13842028981019a27e23cfcb6516da13845b34405843620a41a080d51302033418288cf14c6069c36995e1010a21949fc849513ed086e1a080d51302033418288cf037a030c0688a630542106c0898071010a01fc9ca88d3080a1ce439889f7006a22fc46d88e306724b543cf821a93ef034406a81d3036e551c33f89f6880b234c1a080d51302033418288cf14c6106c089807f0252030c0418953080a0ba446c93f903a606dc812867f25dd236646684e111a9234e53183410836044c03f939501aa26040668305119e234c1a08305119e0ba45c088df171a4fe426a81b7170e19fc81248d394c60d0420d811300fe101406180d1019a260409487370e721cc446f8b6d17464fe40e98b4529f20dec6d148cf919e4e4c46984d709aa2384a5688d8a5df57749778928a63f233446f84d711a13b160948341018603349e1819b2bca254a4c0c981027204a49e1819b1d89260698f898114c63aac20180d10186042cada950716c253e61a094eb2b8253e416b5507a63e04e430c8ec7029a57d20f5c1b703d52d860a68b60a63f0b3ca898eab1d8b04e4094834105d2030c98f8d632be653aa4c0c09501aa3b1475581a713013b1604a95ef1d56106c80686ce94c704a4af680cd1d8a0fa44f9950706f2298a977d5dd29d619fc6e4825117513b1606681292bd2069c0cd841b27863e4c762852d25dd4f3e2498583279d57d67628255028627a2af9d3c3033651b44a955f196762d941bd8b82abdf069c75555ed893e069caf4c0cd018604a41a081130106254c9e195e8abd72a9454a8515142957a675589f2961f3b3c7c28f0b1d2656cc58741419d9e05047c255e7973e2e8c37b8ba6abcb020c0894b0f82b62c3aaf1cf852b66094459a55cf96fa2d8c1bd8b3892a70f64ae7492996223e3a462c8c51252254c1bc88e2abc301fc36955df89621aac32155dd8cf60f6ca7555db886615eaaecc3d70cfa0824a7555cfa8b605da98fc3d908062e269e18eaa8da7069c089435f870a11ba143c6ef17d508365ca8b6906f62cfa094c34107aa04a4ae7830682530f541a082e9019a2e241b0862f02524454813417f8a061404544412982fe0d7c1a083d506c2411498f841d019a2e24819812901a24554174862f2aa61a9c31b8ff726361b4c1068287059e18449b6911c850f17cc2bb417f86820f541b09045263e10740668b89050e05fa8a8c2650d6e45426b1c149029a358a98fc19b03422e261ea8b89228e40ca5c4c47d263d2c661ea836096232c4458c8b850a2a2e4258cc5130a222e22588cb131622143c58c55d780ce02b2715c4b91c55575603382870165574e06180d101aa4fe49b5888b2726574626a8890ab9f189c1b055cd952227e4ae5c4fd13e92a465018a9109fe2a8aae4cb3d168e13f459d46d3836e1b4a911d223288d57061a082e9065207fc0fd93f981a24fe2a73c1ff2b81493e34983cd2566214c124924e87a31a5c428827f07a151d696284648fe7042c3f950ef807243ba954d2a929cd4a1694287f68b47168c9fa50f989e243e4a3a55c78d6242caae2c45f08c214fc1058643234a13dc2cd9320a60f13041c452a980d24c1c95a51f3807a47cc8524fed8b2602bc14792a9209202c42f98fed0b91071e02b848d038d570e342901d0cb61722868d29b02924342499c1d9126557060fd8034ab7f192434055bd8d421b8aaddc4b90a5a4b724d1c54f134556e62159234ab6f182c24b500f8126403a269c845015a019426954c58c9a49649278836a93b08d488747fd89121ff28c7c52909e60574244949d231e1fec00494c4ab6b10cc218846eab670d5476750358c4e40d2ad8c543037554b631e863709f13cee2c48bb989123cea5d7cbb7175e17645dc53bb8e6e14da2a4c033037618f431b85492a59265e31e862909851d563aa90209047265c34047e390461a023dfc32d0fc60dac3df93ba8c0f17543035087866a1934843445d895a00d422e80fd09a5181e36c86072b5f209442b559d80e2044aa08cf9306aa3b9a9a3c1c3047d4c7e8198361017613dc9135301863a0c3c115517589de124402991748f2b1e5440d525f897e13048f751c589664712924c46720f9469e2f985ef041215ea8b9c4910292497a839c7f70ec64f4a82ec1092821414602692490895319698b9568986f057409d9051263d309e277959d268d2eb62368fee975700e48b949a384c61d42254c4a9094e04d2148c2912219265e4118606931b1a4c35c930120b924ce19f93a492470ba419f8328921f0f948d3490587160dec63248f58e4a1ba2477c64d20e64962475c3f720ae4962474c8e91346263428a88ea91d323a44cb851111dd23c6478890f11ea0a94482490f855e0a8c49948f1924623c4154890e97532ea46138bab0a2a30da5d4d5af1752143c5d655af8a22144c6184c6986da0e1c1bf8c68ab5b0c441918112ab5712cc2824469809211a4031808cab53084411f546b8a9e08fa7afc2511ebd386636a8e189b071bec6c153e3809e4f8a6b0c4311ac1)))) (q (q (q (ReplayFast.packedGroup 6 0x307215ec2bd1112140427e8b22857b2f845f484ff16590a8e150807f019a0e7c1d0839307460d040898425018602141df83d907b60f5c09782bd0cc20a8c4f542bd8542057a03fc0cd07420e8c1a084130226021403f82bd02fd222650e8b2490af13fc61147a3948a292c2708a40857b03341cf83a10682104c06882ff0186044c2008411040e0e4c1d187250e7208fc3d1885708fa4c4415e869d1bb61d246d842bd847e4084a2d82bc90af03341cf82ff047e0e841c98d8905791e8e3d193b311e11e7e241847d0069057e51b8a4d1476292c5048a4f143e191c377815e8e7735c46d88d571b7e56846a046db848e410232ac1a724110a161429118880f0bfc0dd93f8840f0ba41a080cd07460e4c1d0839f040e577420386552896174417f8d890c3208b411f82bd857a19860a181491d591956a2581a703360ffc7f284130266045a203c2072bba03341d1839f28960e841c99209034e066c1ff8413026653ac08bc6790cfe143c6aa8dd3022e101a289c32528d9081e066839f0746174430c80cd07460e7c1d0834101aa174418e820702ff05fcae641178a26195408b89f90e06280a32aca690e062992289ca150e06286a203ca0114ce045c50c42bd93ce27ec0e089e8843711fc2e7420d8082473c12382bc840f069c39c842481e72e545bf84fd1715033610d8341019a0c7420e81a701e603540fd81ff01a2030c9ca8207006a4dac45084e11111081e01695d281e70d0410d80cd01aa0ba41068407274a03440618b61063a10740cd81b7083e1cbc395871d034e0c9410385110a26484458780f30a1d144e9b58035115621ac2898b0e8a23227c43b82a910dd081e18e8325040e4ecc9b5869d1116106627088a4880f08341a0821b019a0c7420e81a701aa05fa1acc3cb06b108369ca821b019a0d0418e841d0342069c06a885713f104a646488cb006903361a081290cce0334395906e819b086c0948407041a033428880d513f213844fa4407834e0f463988422841b14440668b8d0a22033406a88568253033428880d507a219840948b81174613f45c641298436035409495dd0f3e0f642888b89019a0d04106926307a219844fb873b0caa298c1df86db06420ba44628b67171e2e443778f930832101c46c808516ed231606a8511019a0f4433095cb118927de5bf8b9309c22e2a32ac6490caa2e0242bccd313e91cee33081292bba1e7c288820d07a2086c2038857021609e421186150e7523665898b8d164a057c5c848c597062e3c2708ba290af035419081d3019a2364548806310ad101e06680d50a221e7c1a08113080e3b1242bc0cd01aa0d0493183d910ae3dcc7a390cf1f3d215e0798b108cc30f441a0866120de1cd424e46db969e2d6427e8b5087a308345c480cd0a221e7c1ec8a632bba086c09481a7196a108c376873713d60d0406a83bf24c60f4436d8b69162a2e5c5bf8b9325de057c59381d9260202145bc46db90ae27fa0afc2e30ce207d419c93b5106a21443d286db2566057c0b1827f1d51215e1a080d5077e498c1e88a050b4a17644da8857104a180a1e8cb6f174e2d645c18b95173e2e8c34b86550bb21b6442a8839276a2cb4089808516f90836066851114c6577410d8129041a15341e88b4b118a27dc0d38cb5084617443768b3b1ebe2d245a185d9136a1694ad7860493ef0354af88b4b13ee13f459dcb6f046e2d1a462c12914c61444066821b2bba08341e882450a2203344f443d181aa3d744628b3f168e2cec5a48b3516622d143778f9307a2210c27e93bd21bd2cfe1238f5c85470a8c4f348c59eba15341a0866113d209247c8957d0ba10836066851114c6577410d8129041a3d74462866123d22cfc0ee943d048e2cc458d82a9168523167ae80d50682231459fcb6916a608dc59f48c5a88e07741238b4716762d2459a8b31168a2c6c32886ef07a220d49da420d819a14443cf812901aa0834af888c5034e101c4fb882909c24c52462c341288e075c06a81290a220334462879f064257741a08113152201fcae7531596da2e8c1bd8b44a1bf437c59e4b4b96962d641bd8b30a5df192c3288ba29d8b27d4414931499a713845004cb98e061bcc5d249f796ce27dc5c74b89819a2e2265ac1a729792e26094879f07b24f0a288c79f07b204a409c93c32bde04e43cf83d9025214445c44bd997b213fc2808cb897b332d42818cd2970f06e43214a91860a030c06882e927f253bc23e847f2726577a0bfc13902fe2a425b0c14d1eb928765ec850317d11446aee879f07b2101c41480d5161e143c7e8862b0c721b342888a890a062a8a288c5110a262acc2708a928a2328442708a188a1f57ac2888a1d0a1e284a587c14d1f1d14462888513153d1e7e1a0821b083a53ac094819b03424f0c0d395dd01aa2d8433c867f0f3d298eaee821b025203541a083d7083a53ac0d3819b034219fc33c93c316c21e7a4c0c0ad0529254e12882389253066c1ec817a919f0f5c10394ea8f3f1e7c588892906aa3552202c19b12a5086e1a0821b01aa511c86780c3019a3b144c08129119e4ea420282c9059e0d0410d80d5288e433c0668ec5130204a405880752bc5236646c88de93ef0dec59e48e38df22e9a469cb8d171e1bbc5c844058682086c06a9447219e030c0668ec5130204a420288cf8836044c04189530106) (ReplayFast.packedGroup 6 0x183c30583fd077e375a27fcffb1026206c7f3878b0ec6101e7f59340877f0efc89a8761103216248bb8de28803013ca54420d841a0ff63098d92841b182c1508319061a0ff4203820d0466528c200420d880e0ff4316830d0c1e41bc15080930bf2017486490990bd221cc45688a504e6528c6f18daf041e1bec10644078c5a18fc1fe856305420c6418682e9080e011c1168273143e291c9a38a38880f18b431f83fd0ac6375c1868319054208cc2fc8d0d1b5e42942c4876110325214aab823e87fb0c3415083190f2208cc1fe804f08010ff63c88dd7080e16241fe4407861a0c64150823305da0ba40f68401879a09cc50f43fd8f2217e42a6928b1a190f36ad483bf86320c5c186831b2a3d0e8e23392a886b329741b58a68849f350c69883ed14c105fe5508aa30dde2a92066c431086e15a203ec0cd0742035403e817e843316dcac941178cf6045a10ac46d084d07ce3778a3482c70f5c164842481a31bbc527407d80fa069c29b407d81aa4e54066839f07261bb420887390e4a058c127807d0a060854068867d03e62efc6128c211816307c96a83cd0baa4e7c41a41f38a060e7c1c983a306d216a41ac8d99028651bc6c48d4881a308540b1807d0a06093c39280cd08021bb406a9395073e0e4c1b494eb03e6195403882190b520d640a180d1179e31fc19cd2d50672417a068c3bf0c8e331c06892b919761ebcaec8853136a315a1dfc6930d72263442483cd1072331c96a8be286b30abc1528bdf17c62f3c5e286472bb2493c2ea8bda84332efc6128c2118164b5419c86910c8e0f3441a883d106e21443c487f90db208642fe86b8842b0d04066840105d23f6c0b1807d0a06035454580cd068214040b1807d049e1c9437680d507260da42818143152631e4068c3cd0baa4ae43d992b280fb0334200841101aa0efc1d18341042a26244c5835917c2077406880c329ce53ac115863100fa101a1acc0cd06d20e8c0d380d502c608541c98c810e4a332427f8787272a33141cf8c23049e10041a082af0672044c038821903e607dca75867d197908561278725019a1bb49ca839f07260e8c1a08359181a322464683fd042a2f421fec0cd07460e4c1ac83410a0231ea1acc725019a10049ca83a306b233b41fe94eb0cfe135c66843fd864a03341d189c713920e7c621834101a2030c1fe885686b3093c0b187250e72033420086ed06d20f3434b8359106a176436c88530f5e050c95c45d9a72a03341d185d90baa181439d8c612bb23392302c0cd07460d0455482e92bb23f6c5e443598f5a21443d1424f82c61c9439c86ed01aa4e54066839307460da4302824f106a1eb442883590a0633ac3d18c8686b3330c63e869725720d6408a8929176118166738503197d093e0b18739019a03541d18341049e18142818bdd0a023292302c73917de1404657424f819a0e8c06a8739049e1bb49da424f8c96191c6604163819a0da41d086ed0822100439c834107460e4c1cf939501aa1c94432824f173a2d0c5d08b9f0d26058c41a8647276a2cac2808b7a82c70f3433882e30f5a214411b92b9244a1b645aa81150ba624a414b8b1703e607f40b18b2b06721e92127c341019a0da41d1839307420e7c9ca80d50dda1ce43928865049e2d145a38b490c8e1a4c1e68605106a214436c89b50baa2cc4aec8b408c0b2d149da8b1b0a022ce2127c24f068203341b483a307260e841cf939501aa1bb439c872510ca18145d38825106a2224596850116f9209634b83cd10a208dc36c8b590baa57645cd46058d2616a435c92ef0c8e2e02127c341019a0da41d1839307420e7c9ca80d50dda1ce439288651092212c41c8825049e210c44492d5046e2d5caec86049113033437680d5272a0e841d18ba30e762e0a302c2af25aa16a45cc8ba50baa1812421cb4525aa2d1a127c84310a20ba41a080cd06d20e8c1c983a1073e4e5406a86ed08021ce439288651112093c5a48b1b079a4acc7ed85d5168122265968ba71fb60f3434b86d90baa2e6a127c84310a20d04066836907460e4c1d0839f272a035437687390e4a21944448b2f049e0f3495995d90baa2ca2444c341019a0e8428089f290cb2cd45b58b6f16e22d945b685a90d224bbc35c884910724b5458f850116c5093e11b8b1c842b0abc19c873b107a1e24412821518a2576464281f7043201c43694215855e17640fa8605049e085242bc23718c51e8e06683a306d20f3434b835925721b6408a8929175e2edcaec85d517691cee32593b489ff1a5c3d68359257213fc5d94501810a1b4a27fc115125113f62248568880b0f6c37343fd87ae233c34e43bf81aa01fa15ec4fd03820af2151c2492081081e0a48eae82bf0954778407f868213fc0d3811300fe03341d183a1073e0a8c27f81a7040e0e4c06880c305fe057c20293c313e6052475382631d5d0a8e52689e90a0629020afc08300ba400c810407fa72a03341cf8341054601fc36987a280ff0a8c03f80cd073e0e841c983a3010a13f40d3940b092a11ac061815f07fa020c16b945b0cc21cec46088c310c9057e1a08425077e0f641ed83d72786057a151c2a309fe081c06683410da6502c17f9041010608fc03a82631f4d13fe06683a102ff0e8c0bf40f397b203ca151c0cd07420e8c15181a702fd13f6ae484fd10ae30d227ec5030a02)) (q (ReplayFast.packedGroup 6 0xe411c8db304ca02743af90110d6e13bc2908508862f160c5dc42439b26103c106849d02e2093c11c8db3041a18ec3168317061a14d48378db90dce1b2412142399b26557412781710c8235346cf825105be340c01c8dab041a18ec18b8475252608e46da827b0b2642c4a0d4641849e05c46cf8d9305d60bbc0a7812f029a4eac0cf900c856f17241348568849f093c32082df02e2364c15b846e8c8301d46c945af83461272268c58f09161f9a200c58309261f9a110c24d04410b7e0b882df1b5d0f364cf875885bf55fc6c942cd88d6283a0b8c20d2792364c1068319062e0c3418d804d2a3e05c49c3849d1b7a0b342008d6c82e305c411f93e31bae0c3418c831b062e547c01c8cef05be34f412784671b7a1d6c88d417182e2364a1bbc263264d05c610693df02e20c6418d84310c8201bc6de84d11b8e131c44693d482e306f4106863f0c5a0c6418b830d0c820c6c17493df093a13446de857b2a3e08c434583cd059a044c6b6817102060ddc6eb89d113be27347f681bf23690b3628f85351bc6371c166917f08a644c46ee44019756371a1e6c0550f1e1f5c8f18dc684871ac41214377954e452454b42cd89da13c42778d5305d60bbca9942b7863601a48a18bfe849f083424d42439c3233a46514217833e02b2106c2172a7e083210bc20d0c32085c0de9478842f18b430d863b0c32083412082eb05d2085c6c3824305a209447c886c90769090e31f862d05da0ba40f381e9009e158a10bc255041b19c42cf821701260adc121820d0c7e18ec16682c3256a186c6f18dbd085a093c133859d1b421d5440584ed2982204a127c30d06320c6c18b8243042e020ca8f80390c36378c15b8377049e1d5c6d743778b3e0b34316863f0aca085c12182c3256a36f430d8de306360c5c81080170c76083437282b7089a112c8428495225e371a166c217041a18d415b85830b3e024c2fc863f0c7618b4166854d0ac610c432a859d090e13b46de842d298216ba166c2430c36378c121821701060c6418682e928be08c418b863b041a186c37282cd187a301c9a38bc0859b0adc36b8dc6842f0adc121820d0c7e18ec3168317061a0f3430c861b0c6a1b9483782171a8e1594a0586051bc6093c61c8c3d1876176c37d8bf90592304210bc2430c32375c15b8217050634f210bc243059a0b3c16183cd041a18d418b863b0c361b9430c8071080206f4133862d0c761b2c186906f1b42085c1bb44018c7e18b42b2940b0802093e127823e88030c34316906f18a6316462d86fb1bc50ff642090a4879b0adc121820d0c7618b418b830d05d60ba430c861b0dca41bc1fe8401009e19c41e68cf31a3e1a4c16182cf04ce340436586b305063154625836b18a11a4e15b82432a860b1c168828317ea2ff437d8bfa879b090c1fe8401079a153415b86710b0617e49454671848618646eb440184861864200860580ea3e9a200d3fb1b5d0ff61218619056e17e41fe8319062e0c3418d8dd71b5e547c848823e87fb090c30c861b062e18ec10686e5009a10c4316863f0aca0c6418b831b0896113424a8467210a01bc84c8095030223a46e343cd809e1004166947c856f08346ee4243841a377418b820d04860c643028317041a090c18c86711b261a4c186831904660ff41e682b70d251e1e14b80b0856f18546f183170c76083434986150dca364c15b823e87fb0ff4a5446938d26375a39dc52528451a4e1218317041a0c6414b92f10162056439d84f10286090c18b820d06320a5c8648d930f0e1a4c68c47879b26083489a87611b3a1d2c00790071bb91cee10682431b260c5c18c829721924bc4058873b2042005c2fc831925e216243c38d1919ee341486e842d24ce34223c3c31925e2162418b8297226a1d843ac88190f363fec2a6878704fe370c9f387ba8f0f0bb41748a37057220ac139473b82d6354c6af8cf51aa2123c277842d23bd1a4e682842d091649f2338c2972191195623393888c0b005cab742438486364a1fec5c32a85090e1fe82428a0342947f08ffc87fb083431a4243841a0c6418b830d0636090c6ee8d3d2a3e45ac3b390ff2149090e9b883fd041a377469e8dbd047e090c3a5876d1f9913fe1398a3686ef18ec31682eb05d2311c62683770da2315210bc2eb05d214041998217189631446308c5f06d6193427f421786660bac174860518ba313c62481f706e2194c10b460585d60ba438292a11f260dc4622450197862f1c9508bc889ff07dc10b43fd87fa140402395430b8615342fc8d3d09fe375a1fec20d0bf20c64186820f0c6a08cc9b88d931bba34f41fe8dbc8bb30a0424992868a03011ca54440780ae563a1fec057091a0a0494343bf866223ba15bc20d0bf20c6418b827f04860a5c5dd8bcb0f1617143cb8bc90dea0ada127c54f1b5d08363098d93077e183c3058613041a17e46eb824f07fa083c280827d05721e643cb90ff0f1a3f9c20343fd8bf20834309860b0c1e0efc1278dd705da0ba41fe804703da153427f85019a8611c469343fd847e17e4106860b077e375c316863f0aca502c69e8daf0a9e13fa127cdd70c7e18b4127820f07fa1594a0585010eba1f2c11f87931b5d14069a08f4d008235e2127c63b0c5a0c5c18682e905de011408580db02720554364841f049e09f49b443fd808e528c2369378877f) (ReplayFast.packedGroup 6 0x2394474866b0cd20f6c21081a5034e037a5c4c431031a3e1423f860d02de46642e4823f0d5a0a6c8fb875f202242cc7cf4b8788622e046d7818d1f0a11fc30692fd02de10dc21983110af617c489085ef04f63a4c15b8b831362199c2e5919904820b0415f823f06a206d414d91f72346043c71b4b8388fe173416088e8856f11fc21b8431216e1a6415b85cc970311fc30695c296ff11fc836906f0cba17225bec30d0c5a41ba4d8c69920a906362188db10c3206324afc95f13612dee47d87051211257e4d7870512bd20b64ab89790e0a25ea0c6c26b054210c400f84331ac220b4591818d05be340c6d3820f00aa474c94d4b798072429487f911a91d323a44dd89b70e0a258a5bbc027058240825b8c7c5113d23965b8899d13421c044cd48e191ca237438088e096e32dc44dd870d13852dc63838703136d2dbe49689250dee249a554caa90dfa1c3c4e24b2996521bf438489c8965326fc37a89ba955325b437b896691d323a44b5870112cd23a638787091385236e0b787c5914a1c04454466da8ee142214dc47d086200c409c814d0f8a050c761416f88623eac474820d02de236c14d8f7f16e219b423f8f251caa379c5948fc691d30a6c5b8866d02de11fc7928de31bce3f1c4748aa885e3091c178429b88662dc4336847f086e009c7e380750c32173481095710f66227c14d8fd716dd2dc65b888db02de10c49fd8f11220238f25bac1611fd12dc62198fb896532aa445585cf0a9a2ca259ac48d10612aa659a8f7f0cda05bc5548f9291b7236c5b84aa98846523a46dc4311552236c7bf4aa98cda05bc4438873092a227c15882a5055e220c43b886f068a2aa25b8cb7116d6218e21a8433114a139c26d8863263222425b8c033003e009c018936a8cdb0904a2c866c96df2da47e44b6d810e56d2585c039161515fe100857e96d3226c2ea88ac907b220c454838310f520b623f826b11d105be336816f0972222a336c435086613342188f9d2a563e920b7c4b30862007c21a8031098619943368b6f23f620f45b4816f034e2db20b7c43302de10c44164b6dab220ef25b4cf93029a2db241ec47d086200c42198f9d107a050c76a8131033a2da25b7c431086604e40aa8b6d1f3a20f60b784311c7a20f47d24b6d9f2610ee020843b0fa21d8c8f64b6b803e009c9c8416f886205bc7d54b69886210cc7ce8435099a3e942638521131d05be5b2815502dd2d9e25c879882df2d940b781a30866007c013808715da10d42668863114a137c448416f80822d9409c801f086a009c085808715da2d9c056808302de2cd404e875d0f9645042598b3296cf0104019801f004e00c403a8b35013a1d743e59141083310649b54b658862007c21a803102164dd25b1c495236d078623793da83a7074c0f0803496b30c4c7444b57a49a13aa5a9cb7506d60e0c5b748378b2620da3fec5290ff92d461349432969f037ca6f80da969718549df4afd80960bfc136815515f92d262778523267d2d165a08576968713bc99f4b4194d241242f74b3b9ed22ce613e8e96966b3e4c12d8f7e96633a1403a8e92965f46e45244b2d863a15ec8324b29848e47ca4c5c0e1131647a2593d395206203822ecc56904d2158a2c6c5fd04be176414080010b191d561a58754964b0d141688f78964708e412781711ac92c7e1f485f90566288258dc65d0ac52c5e81e84e309ce308258ac2471df92c4e49c8705126d2c462208669161f129c26147a587b20f5c05840e781ce0f143d24aa987ae0b142124933875a24ca553c3450596107a0d0c1a121690fee19a83fb20ae56fa550d21b01652a4e014801901b52a4619e839f083d2a2e082807c94d317bc10485f294cf157c2e54a658a8e15ec21b80348ecb1d9465b483184be09f4a708589000a000411d8fe31061291ea358a4694c709f47b249c7809211224c6c9c71319298625c933e94bb0104aa693408eab07f43aa4a418a9a2092415c1b31055233e35f86c72356157c25f8b87119d28de17f826d0779287666a8cd70e0a324250dc6d71469285613e901a941f19fc33e845e9413336c66e8705192d27de30692b093eb15cca5949f3861e0c4c0cc812302f527461da8c051eb9271e4e38c150dde304a4e3c6fb0dea30fa4c6cc43182e1c14620498baaaa0372494c4f526a923c6235958c91df0cf41a281ec91d322ac2e648d9915609b410d48cf84da4eba465c66b01c5231633284c291831aec36090b691571afc36390b6911b13bc358920291131a6c8544865863a0c3c11948578b26182cae1485389de5492425c46723ad2126aa982da888f12cc223484384be3ff4409881b1fce1d8c804800126812106ab8817a907b4f948f2917c80db01b42ba8462906f182c2f9482589de16d43588523252a205a405c58904a6405a3fcc26321491f9e0bd83e70bea17cc2a2857a8f77157c92f91aa8f671864806828f256a3fb23d7c42b2a511e8e1239567239d1e66020814309e24b723cbc6b726651e3e810806505ae51fcaa9478993ce27fc15989f08eb70b841e28ff90dc91d5e1a4906e8eab0f8ca4c46e58ca60e0c17946cb8cbe500a07ec0fd19591aceade90630b991a4e06e80e105fe055a338c4790a424bd2320c46b092d18ee293917e848705c412782390292359211cc171049e36ac0b8824f0486367c0a682df1a06))) (q (q (ReplayFast.packedGroup 6 0x26fc313840480ff05bc48a88e111ca097400f803100fe0e4c0e042cb8596249203fc64d04ba0eec21880b304ba0bfc2138303003e00c424d864f01ba01fc08395b48c9f10c421a84c28c9b245412e816f003e00c41cf83a5074e239447081c181b6069c0e0442184aa3e9a165c9bb134e00cc00f81ef086216ac1268f4084bb10c4165825d059e02cc326887284bb02cc2188fa71f0a3d9412e827510e50b2e059847f086e10c401384330c9e10848238d7f059640842f8864d170e2442210c16f016610c444f849d0c9e007c01384331f4e3e5c7c285fb1f5226bc8a186ab1d26108498d848d04f6021c71b858904a600e4a8146ab8862007c0138433034e021ca93464f816610c47aa889e884311fc21b8433135e17c432784208c9b09547c343ef934e16ac4dd4301886e10c4019801f084e158c18081e68537070412a88c2838310c40c6c1491e1502ce0e084311b5e36c414d80b3041e06340b7860b0c9a108c45583ef16e1193e188857a8c9b007c01395851fde069c5b641c1838210c47d4864d0c9e3a4c14088768c9f009c810864d886236bc6d8829b038202cc107818d07ae193414b831113621094123864f1c6e56a413688728c9f007c853819b22dd19360c682988bef17dc32689a50dde2682326c6f90e0627222fbc9c3138a1bcc4ce4217804e085a214c4370866179c7eb429b8536220a0e0c18d08623d920dfcf35037e07044a1429b831a10c414d8f6487b30f644e486ff13410f6638586f513490de6385871113850a6e0b780b3054e0f641f4829b06f210a447483e50bd21ba22a8c55113861c444d043ef88fe10dc21885cd0b9209b411b4379961220a49f6801f0062038214dc16f01660acc15683d9003e00c414d837910520fb69f68b0901c10f660c6816f086236c46d78f6511560fb47c2429b8df60a6c4964397918a26121bcc9c50dea270a14dc7050df627242e289be848b2cec141827f1cfd086e10d8f5907e63bfa10dc3ed07de3bd2059c16f0166086c14d837907d20d241a282451212242a1bcc16f11d224c448388fb0e12242a14dc21b0166298c0c684311eca36bc6d8816f08fe007c01888ab1f0a0fb412285ff1f5217bc34c904d231a0a6c47d834b01c10a6e00f8031068e0382122c907068a258a10dc18d08623d946d78db102de0a6c10d88ab0b8a3e1412283ed1231086e14d839704360de415bd437056d0de60b78431016622a41bc833f07aa259c49e89190dde0e2c4b68f8513820ed21eac70511490e5e14d80b30656298c0c684311eca167c0b785c307aa0d3419f895f07b2270c4b589ab129219341f68539072d0f66059829b0b860f541a6816f07b215444b3870312b51546382870b13390f660b786b502de0a6c53180b30b860f541a6895f067e17e40c684311eca167c7c2826d047e08bc50a8e9307b2257429c893d0656194c1cb43d9831a10c47b2816f003e0fcc5b18f0a87ab02cc1958a63031a10c47b2859f02de240c1bc88fb1216240441483ed0a72193c47c83978aa2201c3a682f4853702cc1a2886e8167298c0c684311eca36bc6d8816f016622ac7c283ed0536171412288f3123224842fb8d7f0e463ea448885db125909162188daf1b6222ac7c2818d048a3d9214dc16f031a10c47b28daf1b6222ac7c283ed20da0a6c4b185ff15523ea434c89af0dcd0a6e2188f85031a3d940b7847f08fa00c4a67841f0be20f641ea8fa9026e17fcad989508167298c0c684311eca05bc23f829b16fe17342e488e511d20e5c18e894b01650e5e0c6801f0062109454881a512a90a6e437860b031a10c47b28daf1b6205bc47b86ab072e24341f68f8504da236414d824713191aae0c684311f5223dc7b2816f144a08bc8648aed1d260a0449c893b0dde24da1cbc431031a3d9423e8031072e35fc7c2841f20460f641ea90a7026e2e1cad9892e872f10c46d78db108fe11f421a826d11b24d54355835d072e3b3c1238143118524360b7896d12d61bbc346896691ef063448684311f523d94a5d88f6921b0f9486648f78862009c47b8281136523de0b7868d085102ce4818431004e0f5c1ed83d911ee24349c180b30bb62ce2484c7011211298e21b8433208e15ec10488f7086206340138a631367408474949b186222c324d7c47f086e10cc5964955834e036a4a5c1db045924c61a68b7e91cf19ec34c90b68dcb0cb437245f79afe1c8c9c1416388fe2c941a281630bed128e4bc897b0dde25f2214cb131261063630c818c86f32dec48542b7886e10c4019801f259208de32e8568831b11fc0c682b706f208dc2e58269086210a47c28fa9047e00fc9498f9e86f310c46d7423788fe05bc15b8b770b9a35841bc818d086a4d544d8823686f310c46d8423782de0adc5bb8d61046e0a6e019801f105250dc0f3423788fe05bc15b8b770b9a1a7c21984370aee063423e843100622dbc11b8aa9135e0a6c4e289550e1a26947c28fa906f20dccad985d711ce252c09b893b07c6128a4d7c9af0dee26ca14dc4310baa3ea211bc16f056e2ddc5b7847f0b9a1a7c6b0818d136e26fc4a886fb0df2258c4cd8237126a0f5c162944909460a6c46e4b77886e10c42ec85c70cba23a45c18b7717022e1e7d482831d252e0649a89370e0224e215bc18d02de11fc21884330c1a4bf45c08daf170e2e245a089b1056e) (ReplayFast.packedGroup 6 0x22a44568877113e226c37889b510aa203441c93b911320ce4452925910f6077433580cc878722a407383c30e4a1c842e1457f886e10cc2bf43c39152039c1f7888307861c7c24e43c390ee227c15583c308fe10dc21988a50bca411c2f845e5866a191c07386ed07c221fc1b883f70f8220e434043ef915210cc21a83ef092a133407387330bca22c445280e70e721bb44ab897109ae25bc06a893f07060efa2f2c97909be25c22b5c313064608ca1f7c3ef0ad617dc818864f116a1794459464f8c9e179426e89828c9f263c271897e8bef193c2fb898f09ce2652327c8b71176136c45a43ef87de1262326c6530c8e251a2fbc4df09ba26722f2c4d909aa22da2ebc66b0ad1170e019801f004e00c42d3c86326d5154e4d5895d13524a844a140b381ce02cc4e443ef810a56d219cc47f086e10c411b865d03b617342b1425d867224ac12e892486730fbc2d485a713550c2645480e70c3610c4219953d01060c242198437208e22a4073861b113e11fc2188339057e21cc2e685a90c090ce644d889f08fe10c443b85f10bae01d47d44309854221bc45480e70b8622940fa861b113d07d621884330bf24b5441a885103ea0ce4038953c83eb039c376843708660c240fa81f70aa621dc44d88ad1fae174c95945c381ce4e5443d886f086200cc00f80270866186c24d846f010e15b432e889903da4d1a2a9c437086607d40fb88771fb2226a11bc437086208da17ac65905e91546135939a89a310b426844a3868e1b4a250c387120911de1ed88f4885311b44e3440989564ce21fac3db29a9039e35680e687b304ec93d43d5821a53721e0c77125210e3e03390c086fb094487a43338cf252c2179c42d297d0b8e240947a85c3102423b42cfa85e44da0e0c8a901cf05bc07381c10066007c0138031114a1c0c9b541c1910e12540e0816f0e02227a0e2c4df1171070607388db136d06fe0df890111f2071447940e7922a0b3c07381c112ad0b3e0b780e70f590ade0b28eac830f061c461837d122d061e1c7837b118d03ae073888281d307e443b40b3816605bc36a80e9059e17dc24a84a281d31bdc37889c28167245436a80e702de25ac05986f10cbe258a073c16f01ce1bd445440e782de0fa4073882d01ce05bc2a883e9092a23a2073c0e7038225ea073c16f0e160f5407380e907b20bcc79786270d0e03aa074c0e707aa193c0c382b7092a10a44be856b1e5e189c34786a528061a1c47e896f12e622c44b8894d12ea0ccc0fb865101d219dc25082e307821e9a15bc18702de1c2421b8433165226144d3856b1fb219444c989ad15da19dc2508539120e20a44a282e103861b943ce87a10e9e20143578552830f05bc384865d2806061c4c288b90ad61932073c3d502de039c15b864f15da0fd4594849512f90fd60b7870908fe10cc2b589c118020ebc34781c107ea412c0c385f087eb174c4bb88fd12de25cc4b8894d0bca194425082e3100225d215bc16f0e160ada073c3d502de1c2c07382b785e62bb4075c0eb1332061e2e182b681d7153447f8033003e20a40f693471281039e1bc83d502de1c2421b8435165224d4476856b0786264c33b80eb0cae269ca1b865d120e500c821833303ea0a9c45c8951030e0b8c1b880e707e9195e0b7870915da241c414833303ea25140e1875a8b87170c3e2464f886210d432b43af87ce1b9a0e0cb6b2b6902ce1ec896d12d61bcc4ad407f816601fc0e08139003e00c407186cb01b50bce17989bb0e262682179c7090e16266a059c82900ff229432780b302de01fc47483af0aa102ce03f80b302de10c435582f312d51aae03f89670c9f193c059807f02de10c436783ad0d56108437d89188d570ba433388e708620eb435548d98cf61a6410690b68c9f070409c801f0062038c332864e900f199483b47c5886e10c458d4379892a221a0e0c869038201fc1bc896b01661b3c1d8880712311eb647489670e06256c32fc49512ad07061bc81c087ab0f540b7456b886a10cc2664379816605bc21882f38d623e9a0e0c86905e602cc36783b103810bce179816f06f226840b7807f11d20ebe24a882c865b19ac2b542f385e60cb45848431086a0ebc32bc65f09850ebe00f803113150cb6059843708622c6c019801f20750bce179892b0166201a179c869016605bc21886cf0cb61b2434f83b10f8a238446c82f30842247a179c3af076210c4179842112250bce37e83af0762196c4708369065a195c4728807124a245c89688f3037e0bcc2c4879d0b621eb440b92b920224bda472c4311f4d238621b84310ac5236632d80b30d921a6443486cf076224b4403c43108411f1632d80b30d921b3c1d8869902de10c437f86ab884224b2326c4d913250b3e4db89bf0dde26ea165c47f05370f5caa0425d8b4a247a03fc0b302de10c400f803104ba24547d3807f05360b2c1cf895509322d94ada42cb8166070214dc3a50752069412a892712561c0c48e407f816610c47d3825d00fe0e9416541c188620b2c7d3407f816601fc14d82cf03810a6e059843100fe3e9c48a825d02de0a6c165c25510e50a6e1cf83a7003e00c445288a90dde22b406d83471ef101fe44f825d00fe0ea432680b308623d5420781c188620a6c7d3407f922a05bc3e2825d00fe0e840b789150c9a02cc21b8431137626dc16586ef0ac6)) (q (ReplayFast.packedGroup 6 0x1b9a073c42d09de449a066c46708c2562422f40b380723d6cac1407f82922dd2019c3150642107a016c15523d1009e93688152909007e443801f092a00ca00fc02702de007c0598883113e00b438788a50cb6239c1868716805b009c0b7801f1106227c37e88ac804f00cc059847f086e10d4376872d0e360334013856f0bde07bc19a807f05d2199c074889f115a2da41e3802d07ee377c46086430d1e1a7c36c887f10aa0db441c88732b7e039a016c7bd10a21f0441c80cd078e07bc19a8027016600cc39686ed0d02187c32586d90baa00b2074c07f019a02cc019872d003e076203fc03301661c6c45681ef004e15bc066803301661c6c39686ed078e03a40b1807f0d2e227c43d8b69067103a60f786ed03ea21ec074885510724962074c0cd078e07bc19a80270ade00cc059871b0e5a1bb444f8b6910fe1b6492c88eb0c4220d41bf880910e615c48e080e883eb03341e381ef0dda21ec19a836b11d507be01980b30e5222920ecc3c31266058a013c03301661c6c39680271135039e0738898806700cc24e407f816621fc44f91c1055621da019c03302de02cc39385c28067007c03f88830066225203fc0b30cb601fa0e0c3b120b101fe03f889482c721cc158889e819b007c441407f803e220c05987130dfe227c46c88ac80671c444524031862a0c8420e402d886210d41cb401f8166007c2188435118a222a013c437086600b42bb401f819a02cc21b8033003e10d4013803102c605bc0e0867b0d320f6c0ec936b03de227c03f870d0c86196c45241ef81661a6433d8437086a0834321865b10c5076605992c3038101fe03f80b3061a093c15082af083e0e9c43941c182c605bc05988ad03b2227c37b81c083b3058c0ec8379112907660b780b30df207069d188a482c702cc019801f004e00c4398872b083103360598033003e009c018886f019a0fd44568163113e0704398872b0b4d0706059816f0dee41a4452416381660fd4456872f225a05bc45288870df2125444a40cd90de02cc21b843303820834823872f225a058c0b788a503b2033447341d9915a4e0c37c9071042e22520e0c02d059602cc0dfc71d255d03ae1288f5c819b02cc33386630c4a0b4421b8433208e0834019801f07ea1c8c38c85d306d20e9c45581ef0db624844898911123e0cc40fc82f5101e207a059c8a90382033400f802701d6021c03880b3272607640df87330e6a0cac9ca856d0c8a0854ae888ff133225044ad81f7038607d210ac0cd003e009c0758087037e4af444541f587060cba0dfc1bf1149076605981c1113610dc219860f0aed06fe0df80cd01d600cc018801f004e4dac043939309b622420dfc0cd003e009c075808b092a02ca0d0ce510d6e38c20bec54f1ef503aeada888681cf078c0ec40b3816603ac073817d272a1cf20bec0b301d612740d080cd0e3e05f2059c47f01ce02cc1cf85cd072600c423e83a1026a068418481bf115208544348efd02763afa0dfc413038102ce073833d061206fc9df885f016506fe073833d0612107418f807d06590686066886f01ce03341e1833d061211fc44f82af10e60e7c93185c904e9061e0d3900082fb21bc454889f03ea2292073c0cd01ce00cc00f81ed046e08fa073c8a901ce061c0be80cd0786007c013825d010e0d1c9df8309034210741eb851083430e94180417d819a061c37683c3037e11fc21b8431086612743928b41168a22a444f88a510f622b40d08b6902fa1a447d487492989061e2a680cd061210c40c38301048244247b2430188fe1734180418786123d741968187034322a443d838d10d1061e1848f5d086620f40d0831d05963df482481a107b6061a196c0cd003e009c043825c8657197400f802706550976ada849a846f0334437887b038622620dfc0cd061211fc11b85cd28921f1412e849d037e3cc41e18737038108de23f832d046e17241f7402d88fe007c0168027006210cc5348a650bdd0fbe1848272878721bc44f82b311050cb60668033003e07b432e8027093656d4195c56d010d085644f85a910e5076621b84310659071633c867b0e79061e5b4889e819b0fbc2188433093611bc2bf8433086a0fbc45480e7099a03340fe849b0dda0c242188085030e08b4187832b069a0cfc39e864d03b20854a22859f0dd6174c0e288a50fc6180a0e2c9b7038a264a0ecc3ef115211fc2e481d91132169444f41d9886610d42668fb52a563ef20c3c3ef093602142bf80cd03fa0f0c45480e7093a14d4184847f086e10c400f8027006217dc97e90650bde1b744c0871f02b2061c0ec85cd0aa60774816943f0d25154e21b8033003e10d40f7947d269507660de8431086607640ed826d0bca154c2d28fa71f6a4aac7de45f7a80a0a620c3c227037a0fbc2bf80cd03fa22a4073849d0a6a0c2423f8431004e1cf433d83e5219a0a544c08159030e07640ed85c90bca154c2d28dd71f4e3c84148813f1dc5061e06681fd004e0c241f28981052a43347fb867b07de126c04288a901ce127429a847f08fa00c42e685f7026a061c75588dc8bef089c218801f02ae05cc1488d85294d061e23e8031030e04d47c88eab0b52230a2f2c963136e4a844a2457f87de127445480e7019a07f41e1830908fe0f5c39285ef052d0f0e21b95da8673213c92c40cd87de11fc1e185f30afe) (q (ReplayFast.packedGroup 6 0x237603492f129ca534c8aa43a9875204ba03fc03900fd134e91c84d291b7091c46348d9895a531c07148d3829a4d6419548cf8b06499a466c4310455231e277872e91874f8489a48c1892220c245dd0c513e9142e92083ee86bb0d74921850a88031dbc20048b9821619da196c269065922de2af9446916b144c8cf48b3941e3712458c7c722c51b8eade86e30d460e4a172c4ef085617fc24782e485eb17fc17a489b898e333a35ac6b5113522be7a990130b51221e58b88868f472e743d18b72855328844578b1f055122be53982a714a522b641e9033012a0e4a455d3ed235521de0aa810b29850d961b2887683df053c0f748a98292519a386d01d0e190e36a49838c8a270c642894309812a0c22387c0952b891a4e02586928547167c15143fb8e1e0fea289c3230a25229638b8f7e85530aa45284181886a060244fc0c70035226e0a69332913318a431b86cc912b0c5419282329123032c00d44b18f3e12c2445c01b1961034652580d1149922262578642852b0a6c14a488798662b5a15bc2b71d223c240ad8ecc856f0adc736815d1cbd220e31c823516651c162968b668e031c1438087090e1e2ac2380ca750e0229da386c82915da07a2383c7070e1921fe87595352aea1c44559413182d604c243dca0314021c044ff46ef95562abc3778aac90e3237c46684e5115d1c4e023841d216a515237dc88110e20ac444e456f94e615bc556438387061bec38786fd15651bee55586fb155d0d661ac8f928e0b2ab4555870514e51c363868713193d0aae1558b7316560a9c5aa42ab90f60aac1548b2090f72c741598b4c90ef3fdc885903290e728744398cd90e1e3252439c7090e0e1c04649485196a62d6c5af837116b907e6a1681f92aee29d20f9ca3303e628c2143cbf1050e2f9a1bfc85106fd21be020907e90db234c65c88e3174521a65418a810dde2a12431c02f269d217e025809501764554a8a48519412360c66c86f519250dfe1bf8f92826b02ec8e48134900354d4a1644a1a8b23d921c1ca7314ea1bdc53c429594d20a542f9435994ae0d641b8838314a90f9e7b288011d090f8e02594a903da00bc0db80db292e484a1c5c3e707c617ca1c3c14d1f250dce4278c05094231b41b98c7686ff21441c38c6f06fe32521c3c38b070e31aa428cc03186a0e0c607484f87d231a460248418176012c97380e2907b1aa41b0483b8d82472241ccff722160d8240ec81d17a520d64f689fb0386279a419d5a91df520b619184cf117d207e1f392ae903b2fa437a8bea902b002c9a1480fa3124292404c7e5101120361e185c89013131428b407f80a601fa402c84101591cee3af90110f021d643f2814902c2124439d91968b871dfc3be87731fce3f2a2a4c0450dc900ae0158548856b170c15a473ba45e1cea400cebd1ee6050c99292cc8fc701b481c8469045a0c4c26747c580960bfc0aa810515fd1f06146840305b11ef60a691f70f73404c8be47ada88a1abc25dc6e7168112d625d84b48f5310c411647a789e2050c97c47a38df62e823d0c0470216505c0a7926502da4c8a3cec04d0e651e3699787b926cd0ade0b082b68eb7050c87c474f828e46ba39bc16b06011cd624484c70a42508a399c85908991cbe0a495a28e475114391472b89560e4a391d52d09f218ac2b447218632412436c471d8dba14da38cc0bd017613e234cc6990e361b3238bc86d113a0acc44046e5812a02ec01a46d9ab3617c2369c09524960e4a20cc1b90096024c1c794ef03da106406380cb0b491b2e33283c30d991afe011812e8d5f0c7482490648d57164c1368a668d4b025405d82a102e2013c13382ff0cb253bc2ac92c08d3b050c70140eb848e03aa34dc2471c4d1a3e0d681b10eaa0b62340c433154119de17f81551961199e0a68f848cbf47c41c94659a4e22164a26438da356130425f91f10abe0e3232bce792041193e35a8f908c9b137c540435d89e2535a099c15106ba04ca00dc01b2625192e0b78a648c8b12ac26646218482026a30fc40f2029183613592e28c07462ca3245f784aa4e322f2c5c923ce433a2e1c20f05664df404645bd84aa2de22d4c14d265d169e41d92008b4b536c93f457f83664eba2b7c6f5155d154e33a867708a11446259885a890f02ec928839688fb183423e447f84ce551223ec26b0d7e4ac222fc35308bd118606a81ec88bf04dc75641d3878613e200fc01f03a5117600f85bc886f007c4444435803e4612219c01f2a7503f600f80fc8103007c0404431803e539a076c01f01d9106600f93f887ef007c91143f5803e403a1f7c01f08b9031600f80c487b7007c84c43c3803e1a6a1d0c01f0d390e5e00f922683bf007c0ef4393803e121a01ac01f00690e3613688cf0b9d0de61f380e886d743fc3c687a2863f0c7c8b7433989e63cda19ad4fd10650cc623a87a8865f19f4a8d41bf87b606fa196c55f0ba10cae0a690aa863f041c03e4309803e02ec9e34301829e4f0a17ac489085a0b962c7827f103a448a168c2e505ce0052165c3ad274909768bd9074846f059424881431fd1085e04a84f7218d0856aa89371281610a4a09903908d1082e28f85f9093907e637a86fb156107d602b848d2306000c90641efa786459427b8b1883b30cfc0ee944682df007c102820b0069058e00f83e52a7503a600f90f72b4e) (ReplayFast.packedGroup 6 0x3ed2200ce491c82100472845db88da502c085808f03b653a218bc2e1009e174c1508b232a1624e418b855f04d246ac30c832d14ce1eec49e85970642463414f860c862f53442e989510d2a013c18b90fb089215349b684b327a2174c44285da862f1a54a68890f0ba6254418b852d1126125437785fb1f7a35d47da489391261b8c0bf896387861b2218bc6950ba6254418b49398c4a18ac3139306921f174c4a889388bb71b8c2ed890e92934fb480e8384862f0c5c7dc493992e639022edc4930bb5243e4b9890e8bb729fc5408a7b150a137c2ed8b0a924b0a0c585491f89de148446948039172008c85747d9829e06b234ac46d0d291a3e29a861b0d1d04ce27b8132894b11ac031941485c3242c11f422185c2129411044fb885600fc2c182630a9e13ea110c36b044219d6401823e84433d9411080411e5a217c33a477796ce3ae233ad4071e5512961b584a481fb03f448f44a585c2174c33a877708ce4dcc06687d912161292401d1bb1c4912967088053007208dc0268eb10892025425289568fb3249471147778eee3dcc11f87d9237638823ecc5210926131c3ec93e51c491f6627787d50fb243fc3ff8f530a2e3d7436a86d71efe14d430a86c529e11dde6658f731eda124c07385831ef519d62e9821508da0d8c20d8f7f0a5a3dcc36b8f6d09de124c263893888371854a7f4363842a10a49e88049281611b481a810b215e4604047802100c21ea481b91fd061e0cfc57b86eb01b644a429a815506c6187413c894885c30b8420d44578a6a459a20dc45700ea08fc7cf89630a4213bc30c8493280e106c7cb8fab098e1b5c45785171f0a200c207860d0cea405220dd4070216148427784930a6a106c8b38777036205640a791911d9611d47c14457847e01d47d38f9f08ae3e5ca038963a37638da170c2a116460b82487ce431c8e258c71f42e18ba60b84487861927be259c42a8971047e46ec7204971847e46ec2498e551c9214b427784c70dae24e628b91d90ff5215630c85350836215416d89390e85259e2ad84c1219d243e0268975121e25b411f8fb91f6a17ec4b8490f8926174c29a841b0c36259c42a82db27be090413d83fd1c811d0e3a1890f0e8925d611f91bb12e51bbe44e86e3070626e4377497380ae124c72889731c910c5e72a8fc7062e3f024b8c03f1f7225c47da49678a6a106c42a928e85c311b49ed896680bf008425f805f2b2a40d419082e109f20e4a4b9c58301cd25c62c18263213d25be2c1842b29c5187e0ac861e92db119c99a896b889645e429f846292c7258c2d64967809a042c236959500be47fc12e832100420b84a96839292c7426c446475b80724f3a29cc6b70eb601ca25ec277251d12de25b84bd0a71257e03a8e3692bb20a49f680de92b701d4785405f809211b412e863100bd255e07e84ce92ab11b49ed4463a762118a4a8c46721f6013c06693350ab212944a6c4cf12970c8c2bc8cb281db03b40894949a222251e77783731f25244e7598fd491e714d480640278bfa009a43bc4f3085a160c3ef4855a05e4aea41fc36b1df520560dd80348d1f106c94795110d1d1f86ae38f9289d712e427547dd9f36015c74b44b5896a21523b2c15b29e51a5611293788ceb09ec0ac88f28ce7099c43b45e1907e4e322efc9131db1177636b89bc839320540e4458b85421b6c13995a92b490f56056801707a90abe4a98ee8854b0a941578765217114e62f0858b0fba177c2ee86950a721f822f0c6730cea17821adc35b060125160aa810d05f24cec06f4943a4aa20124a0c143211524fe14592be88e70d54129847282c719ec0b1493d843a07aa49dc24d1dd91dd61318e148497092c3ba40a3a956028a49cd4310d15092e7f9824a926f4f942638b56926b0c8ca4f493187ba0d82497c4b3235522ee1c4914f098222ec42c492d8cc6433a495d4e508c9249e92a806928d2024c14b8311041211942568432924b46ec7964475828613c423a4773a1fe1dcca52929888eb163c128835508ea561a2d1c5a3001924868d58e1a92333f9c1419397246922de50788ac8d53013486792d9116e038a353c6a70d5122b62ad891886c30d8435388ac923f12fc267491da392459248cd1f10da5245e12a932692270cc47c548d384ca234a488d519275d243620a932a801b13bc006433184a60cc21adc35b2265242e01f916123991aa6354839290830bfc136944d02a62104991899723920d6c36383ba90830bfc42048ff82aa23fa200c42d09de1002484c58f01cd241e89e87592225087e023821f010d13ee27d926c91ff042c47f40c38186006a482c25b04be3e42481d1fb161e0372480c8bf095a455215dc25b0576026a47fc2ff1115096636792710d91010e0218258880f101c3e3435d8d6e10b427892890e8e1f543f6835c91fb05440d6477782161dda47dc4b910dd23e627884ef1dad23a601f93c486d70a04249858f048e0daca81876711d123de0ac87f291eb4504adc87c691e71dbc98248eda8d236a22e1c04102c2096c1f5814701321d7c3c090ac827b1244279813d0b864a3212cc54f04b249b2013c583004d1f7e24487de91d70c6c18c806f07b523a6000900891cf1e8476d48e58972491242fc4b9232644fa05fc0bf24a2217a471c4ef0922058489d8f4e880310047e648e1892201fa0d5c14f0355)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e7a16fd3cb281615642a682df0a5e05248a88f5d1b2e1962006c1dd050a0d7c7b284270c2605241b5815304aa27fc4fd938d0b421d640068f9e86d705243098d7b271a1d643af901104ee29242d18f9e86bf10a425993cb248a3dca0eec285000a3ea40028429096607749228f7683bb11b40ee4285850a0a04712428586d6124c14290ef04aa16249c68759001a38d2142c171050a085c025852f029243bc12a938d0eb21d7c80884b709fe0d7c2a691511c5a10b42468e2f227913fe9c6875f202214bc259872f10b638ba25bc4490966491442d8f8e842f18b42339451042e283c25f88ba8927001424982811c75124e14280050a5e05248778e3304ca45449c6854d0ebe0e14808851086d70c7c1b590ef1c6d0dae30981710bee0d7487781490a5e02543ac875f20220dac867854d22a21cec1ebcfe7017638fc7c7899f24d6054c240920e86d712cc26084bf0a0e13b41c98d0f21890d76026846728a2112cacb8462863f00148778e5285774ab494d8e1a856b056c3b9877f0ec90a0e809938c8503040c453407382a609da002c36b000a01ca122c615093900169f98004843b3e3c3a78f9481fb05241f5825b05764e343b0875f0f361e0415a40eb809a03f2002c36b0009007614c86db09fd0016002801d1b260a0424985d3013e08740758e1f1b1609142c785e1229a094475b88411eb903ae249837519fe0e34075858f0506178210ec01d043a242c794421d803a087421484b3248a242c796421d803a19d2002c01d0502174c10e835d000a389c75f81f5042a3dba10ec01d063e087400e8d930502174c04f80051c4e3664a05846d0ab2196414c82751ebe2fda18fc281003a0c7c7b2846d1c490d767b38eb70b06453218fc01d1cba174c7b2804d0896112436d84b30e5e13b48c3839280e700740398efa81fb119c99a80cd26e603f2140c281003a01cc41f421d800a3d9a00ec09f003a0c7c10e895e85c3093c6814221854205c468382211c85087618f82e1003a08741ae84671c820524297800524ae39443b391ab0c320cb43f791c486bb0b8418f801d20fa0014728431f843a0a0608184931249028e081852f21a10076170801d000a027c2e9860505420b7c134861905010076112821d092611b41ba801d0b1e0a0c2f0824126c23022002c49305064f3c12a80050002028a152d1c926410876039809f043a256a140c04b044a0a0210ec2e105422c8c039821d04d218646b887ba843b087401c8073279e3c8210ec2e105422c8c039821d06ea09a430c8cf90f7508760398e0f05c218b402782a1164601cc24982252852502c214846d003a3fd42ac808f00a2033c06a81e704ce0a946b88f031e423c542c7821d06ba3ab2152ceab1ac6087214fc4f509ee4d5494f42858d4a521c193831502250a0616e82d707ae50c414f8325063e4d7a110c61904d21eea10ed219239249420eec4992a0a126a039c09f03060a04110821d050a010425c81dd00a64a0ca5a908b0fa205340488f5d214201cc107810115f9077614284b9008208740c1809f0442077402584b710be0a941fe8139029a1a74ab5836b017602547108cff20ba3d72152c285008212dc42f85210ba6027c10e81830442077415287a106d61dda25bc36b043a3dca142c36b043a060c04f81dd1ec908760c1809f04420a042498269050a014c30c821d25061f1c3e88fe7012242e493a90a0843b0a042e986190306027c110826903ba23cc359870d00960a8411c84b7081e542417f81550c1a425caad83830d8e2d3c10e83dd1b7644ca25bc183013e077414280391f3e199c04b88430eb10ff68ca917c850b0a040c1809f044207742e982851c6e12e447a8e48862f027c142c2690c3208949ab82d7080647ac030829e85030a14aa782850306027c11081bd07fa0c5c14084b70f5e389a140c09f1c96372c14080751ee90c5e1fe8183013e088414284390ba612dc25c8041054a0c5c290885f0f32239a18bcf75062e3eba152c047054912de04f807505090ff6ab982858306027c0ee8fa70306027c0ee828507fa1d6c1b58e1e87fb060c04f8221096e103c13383fd02aa542417f955b0bbf1a7c36486650cc624421fec26707f912de0c1809f03ba3e7c29084ef11a63e121fec2a10472055434742858306027c0ee82851f4d0a9623580632aa24dc49bf891301110a161528183013e08840ee82851ec90a960c1809f03ba3e9c0c1809f0442089433985830306027c110942903ba124c7cf84ef0a423e1419587ed0f424f9c2ef4281808210ac140849322d60ff415287670eda1f24410843d096e4502420c38d1081210e24989188fbf10b43ef47d78f8a4d423b4c48924f1085e31c82168e1f2c244ae446388ce118a377c2a124091aae24095988c5b18b449c458d8c161aaa289c3110a25106627a9330880f283c387437f8e7e0dfa073c48901cd10063188418842f18bc10b4317880e4562142c583108616342fe909d0a9a083c47f8f8483bb0b842e9831712a207741ba836b050a3db46ba8f72850b332c2498e211212388a0eec5d312a207742ed840083bb174c0de8b231272077471280391ef636546c8828483bb2544027846d281610a4857810b217e4f44011808f0d1622e40ee8af701b614d40d2861d1efe1b3c3804401880245ac3b3876921fe1f5c89a8fbd27ca) (ReplayFast.packedGroup 6 0x294006419388ce3fba07ec42901fa12cc9228dc681ef01fc0068593012a0e4c276814b01ee064c9348468832700342c98095072613b403f80f7029614bc1b484f50c1649a405d8045038e3d8c1f5825b264e026c25987590ebe1f4c3c090110326142408084d90d5a038442385cd0b92498c7ca8313099e55420e3c60b0b2650847ca9585038e14dc4cf871b0eb22d447a98f3c81ef052c052c1610a5e491439d80a525321df4000922f220d0296248860b1fce1f94052851d04f61b54940407f801a164c04a860b25fa027c03f804d01ee3fbc23388eb0da6433c2e484b3248a3e3c362801c81ef03f4a2e81531b4101fe00680f700fe3e3cac285370c120904a2c846880ff03dc006807f2b0a14dc30482410a2101fe248924500fe38aa07bc09f05323e3c07b82a702924fcc8d78f94854f00347c7806327e63d8a14cc2cd001a0e0414c8f5d28424fcc7c14299801a027c03180f711ca3d8207ec5930c164bf4369940a80c7164c2a8801d8a6e5612006c00d00c6007407e829907d60014454824701361d7c3c080050a5e064ca41810302c2393214cc00521de38ca07ec01d00c600340028247115203f414c85111f850a66002852f01361d7c3c090112186058442d84b3097210a47d1427d8a5e0ad4248924509b21462040c2df042a3e8a00ec00500c6007410e809f02f20034150809f053209f4505401d8102521c031801d00190a761538a1e8103027c031800d0542020498b95ad053a054ca13827d000a282c4f58161030a028c72640818576027c031800d05420014214852f01aa11b40a9945d0936187453e87390e5a0ef41398ddf01010aee03182bb0966001481c9551056e49149188fb08577018c006944d003b0a8404f827d00390ade0028fa307023e6a140c46d13a908760ad81611dc1010e25c804283eb0a04327413d82ae3aac4f84063801a07d415b8f8f07d6028c03181f5001a1bbc09e85111c9104f600681f5027a502c1eb82b71f1e0aec7c7854d0a5e052c8a8413d80c607d400686ef027a14447258e350e92385a09ec00d03ea04f47c8821d056e0aee3a78fae856f07d41e8800c843b07d410e813d801a0a840fa82790dde14447c783eb028e026c3b0875f0f6e1e0429786b7056e234c9b1839109da0564919406383ea00340318f9105760ddc7258d110a52058409e83811c0a085c72143d7920a077a15dc1f500c63e4400682bb1c96170c71c43d1920a144215dc2bb03ea3e44006814b235e3ebc166c73b21b90aee0fa821d9f220034235852f043a4fcc7d0421d82c24f743be936280c7018c00684b711c6118a031c1f500c609549c6873b1f1e552c71a40fda71a1cec7c74063809607d4006827d0a5e238c7c786b700c6143410e406380c611ac07e42b785420fac35b814b166e2d1c1e88b3c83eb0da415b82cd0292003425b90ef0576097c238809b0eb21cec71f8e4f03ea183c1eb84fe859b052415b82cd0bc238e44728e4a8bc34f643b58fa0859b00340a4825f01361cec15b82cc88d343bc71a42cd9c924f647cf42b786ee0ada0dcc149037207d47ca42b7856e0b34006435f84e627a2166d3f30bc2052412f835f01350adeaa884c508d645cc04f80f702f23b740ad82cc81ef02ec0a9945d256e03da0efc4292816436c23695512072077c23481db123503de02293712aa219f42ba80f7099e0ca427a92508373027c15b90791d95020605d8095009a196417f94870ab206e404081ec8bef285c50382b31419168e0228107294247ec9b245a1872a2c62288c73b271912de9ef84670b45118e59a8fac86ef11b424d85a12819077e0ef90da86d7166c2cc873285031adc7c7400d801a0a041b593f31ecd0dae006828106d610a425992451ee90dae006828121de389a140c09f00ea00341b5828108c64f2c25b81f51f310a061b5800d06ee144400695590501144629781f50a22390a1b5c00d06d6118c9e584b70bc33e641c08fa0896f184ca124463800a3f121b5c00d06ee05c41b584630576085c1404463801a0ddc15d846728a201344b54377a1de38e21b5d0ef1c090aee15d838121de392a15dce4311c23eba140c00521de395a006d3f306d60aec140800d1eca184c1bb81f51f2d0dde2358063093e147c15a810123fd00361b5800d1d9d0a06006836b0502077471b4281850237f21b5c2bb001a0dac23193cb1cba10a41bb81df096607d49228f6a83bf10a425f846d28160124aa880631fa212b40ef808c86ef10a425993cb21b614bc09d81f509e20ddc7954463a79610a425992451d750dae00684b706d6118a2d1c4990b43183c29b436b82b604ec29784f1056a040412a8d9d06d64c9a288c13b020600e4a9b876488c7013429781f509e20ad4081846308ce3902231c44b089212cc23187750e5d12de00684b689ff43bc70044b7a1de380a231d1790a7e118a15dc00d000a0aec769800503ba38ec249c0050a5e07d415a8f9b020211ac03191fe85770aec21484b3000a3b9409d852f09e2245a16fc1f51f610aee15d85f70a5e1d643ae875f0ee239f480882df056a4d24a45810106d702d4259869285bf00149038e068577001415d875f20221d647f380050a5e0b7cac082b52916040c25994511c890b7e0028ee4850b00147268ee103bb040c29782b4801b0a140ee800d05be09549c6835f8e76)) (q (ReplayFast.packedGroup 6 0x521c32c944d021244ac43180c50ab207fc3eb41299c4a00348588f7f08da10a424d84b30bf21ac4446903f0fe9020600680ab01fa501c0408f7304be119c97d8e49226a1d843af8fc11032404429686b10b6a45dc2a684792b564d12040c4911062148427780ab03de119c50780fd001a08e47bf821d00a600e411b86b51eba3af404a9271009a514425f84c10252112c0408406843b07bc07e8f7f001a08e4055940728a212cc44687ed0fee3b043b18dfb255a085c70841ef8156003423392fa81fb02ac0068613279642c4aac849d0a3e03f47248039009a53440f7821d085a123488c8759227a13c476e421d9dae3ecc47c81430d624cca0f7c00d043a3f04380840f033e07ba07ec00d01fa014c01c8161046e3b64026809f044a3d2485288790ebe04048089093096622347dc40fd81fa3902112c095029e02ec10e9509090e120427b86ab1072151c325816f278610d4037421d812a053c05d825907864c3483b41f7a05e445a0b0c05327ca1f543ed90ff01221dbc85290a1237e090493a415fa1fe1fe411f40ab82be058405581f71f423d9c19a8f9883ef07dc055c15f02c2184c112821d015508960068f971f3e3cfc27785211d9e23dc8c8415f82c2057c1128e371f4e3e7c8ba8f64844b057c309821d0939087e7a990130655087600686130a3e14d471b8fa71f3e3eac029803909de1ac411b88d326663b3c7c281390176103c938870f02121b9c1c141f782c23d944608f9e82cf103c13387c504b505860b080e502c2027c03a8f7b2a1e1f44941416182c2059c9fd8e5083bf19c44294167a7f6057c04f807502ce08fc12b945882cf01040b3416182c24fec04f8075289e389a0b3cf6f10be3dd20b0d3fb001a027c03a807f0f423d7c76388fa82bf501c006407f8216012c0aa87c505fe19dcab580df169e008ca8e8665043e0ffca4a9014802b0554969400d800a003479180150c16164c03f8161001a383c0af8efb048e4f7c85283cd1e29057e0b08015241608fc00682a1164601fc70785930c164bf4a3181b523961d648d1827b106e17c40af899f1e29057e2338573092e1c74094c85928a104663668eee802b0034790800d043a057c0ef807f000a04a40298039214a1d643ae8fe70fa639f4112842d091a3fc493593e50aa63ffc1688455259e21e41e781f7066e13243d5830b10221dec2b881670a7a14ec00a81190e8d08960068f148253382c706803f085a123402b92ad0ec21d643a58fe7025244f210ec1df00fe00340de8f151c1e3c846b78d6b166a16f20efc4b702c101fe0b08bad02c24f2c0068f2104aa077c03f4161801a3c2c0b0800d097245043e8876328023bea0eec095053e11720bcc2252852184c2c9900d04d246645a082dd0e3a40aa0b0c09f001a256a094c4ed24d605640da913d002a4b4427880b508bd03f602b858901cd02062a1895680ff3c8478a8b351df50036040800d00fe00140a4821d050a1dac70387730ff609f2040c129001a01fc21484b30872001410a80fd07020204770412980fe003409482b5000a4fcc0ee8e3a825301fc006800527e6124c76940ab88de125a00ec2df02ad00360069585001a02ac0268967013e01fc0bc801d0b26182c97e84b702c214dc435839311d654b48d386dd0e3e21643218a19142212ac26b8a12815702ac09441b98cd6498c2ec83130c7a133c6544129813e01fc0bc801d02c23aac0ab89e481570034ac28537013e01fc0bc801d001a182c2c986c50c1205842e4826d1fde1c8c4359472814b4ecc9404063804200a4094401d801a182c2c98063003a02aca05846d06ea10a49e595b7097e02945a0871b02b709bc95840ab801a027c03f817900c63aac0ab801d0b26182c05580452ad64bf415b815b117a0e4ca9691a70dba1b7c27c8719094e4b640718299222a0fdc2e440abaaa211ac25685a3099e23243954063801a164c30592fd013e018c055858d281611b421495b7097e02945a0871d0e424142055c00d05760b7c05581b905990b7e305859320160ec42e442cd8c16164c0e387ad04da4ac215bd3f3056d02ae30585932aa24dc432085730a6e1b14a0785c9075609b408f935d015615a215dc00d057600740dcc00d0c16164c362940f0b9209042a681b88577011430585932aa24dc42358641095a23642d1919d0ae614dc18182ff0d8a13f42e442b79d9a0e0476542b5800a3b4c9ec8e06854f198c29f856883a7074c1c942998d76182c2c9952d09f212acaa891a70e3656120b0c15b02c213fa12dc2d905ba0a34aa941b980fe144426581b8838f2d0435792ae8327182c2c98b510f5a17220a5ceef06b10296214846d27961f8caa8407f80fe0c7c052800d00fe00141ba940b085208542aa855b096602ec07e848d00ae0e046e88dcf1ea221640a4803f24e2025c7f48f8f0ec20564130874b2a021cbc1a98479270903f69228fb0814b01fc00280a527e643bc71d40a580fe003400280a527e63e8c15b85112842096c7b440a580fe003400280fd1f1236d405282b681fb0524006807f0082001404f80fd02a6517405284b924620ff47d840a5808a0254227955108d64dc445980a481fb01047c780f789720ff2052c8410a1501fe03f800d0b2602541c984ed01ee052c07e80a50326164c30592fd21de342471f86d3133e402c3ac8620814b) (ReplayFast.packedGroup 6 0xa8411c846d0852502c34a805f215d059621581de82b700640028f71227e3dda06ec0dd00dd052e00c800d000a14842778f3f232223dc76940dd8032001402093fb01ba3eec42f8fc281bb0064002800d013e01d47c0940701ca395a05fca7b1f86131c7dd40819a32381c70d814f017d01be00c80051f510066040816501020064ac2406b8296235200cc0811fde0204035809f001a037403780190a6a182c2c98467038e1134332816705be056a0b3c6990301056e00680810b26182c06e853500d6027c037846708da064c0ad81c7201608f444b81830b1a0eb41178a93033a21f444e88a1110221ac38b83cb07f501be0378fee81e3182c2c9816680df14d4305859323b61aac23381c700de0b7c44c91a70af60c74957406f8b26182c29a91db08ce071c80586ab0a8e11b41e181b9231a443c2218719075a1b940b780db01e201ba0dcc5350c16119c2c981c7219d064e29a860b08ce164c0e3900b08da482c0fb826b255e060644c91a681bb0204ac280811fde064c0c08081001a14d42c9806b0c161724958846708da11045a086af21fa1b9c31c84cd01ba06940ff40dd803200a4006931f2112038c06e8a8b0e2d064e0c080950052020400685350a3e01ac30585930b92157c95882410b3e060c4aa955927d207dc135844106c21aa40d28961032606e443c84e5114106e67238e4f067238220c9c987129e26241fc8958830302042c9860b00d6003429a85c927be059e5a086af01d105960b2800c80d70204006806b02cb561430585930a6a570a0adc1bf0529052e46f84db11a103fe8e089c1106d01ae040806b2b090296814846080d702043058593001a14d4052814f02aa068c0d2806b2016172412090672a5e074c014801901c203fc4998717094103fe03580810b260034052814f0c16172429a815520ce074c0d2819323320d940fb92af0706504443e406b801a02940d28199034605540a780810a6a182c03580ff288a41540ad40ff801a0204052814f02aa068c0cc81a500d614d4305855d01fe171c82a869907861bec1c18f7e81ff020400680a5029e182c0aa83650aae15740d18199034a01ac7f785350b264ac40f181d503b603fc58881ff072503fe1a8804b25fa027c93994a701c211bc01480b9120207bc19486e1029501ae7f785350c160a840c9823908de01aca22811f0e46415490a92b10052008400c81b901c101ae7f7860b0b264bf42ae855704d24c2c34c82dd04b617bc7e980b900d603fa052c081001a14d43058593014a0a6c0d380c302ca402c2e48a91074e54bc06f41658c16164c14d92fd0302511408f840514d217bc29f821c8187182c2c980c32016172416081bf106d030e7f7819308de069c29a818102ce511420240a58102182c2c9809f001a02942e481050a6a030c0d4838b103e423441b40c38102182c2c9809f001a02942e481050a6a042c0ce80c3045e05944e092af07ca0c04154809f07cd05960068081020a042c061819d013e029400680810c16164c2e4900b106e47041808535070608bc7bf85f71dce05947e040c381023fbc006810b08de182c2c9809f014a172480581050a6a012c1369067105a3f4436c902908b6030ca9780e303ae0c1434c41d78096038c00f825d263d0606305804b0aba2d3c17f81e32562415411a91e10785029608285350c16164c97e8fef044a11bc12c81a907160294a22811f075e29a42f78573043902963058593071614d497e804b0aba55ac5a781e303ae4ac40ee92af014a060212ccfef044a11bc08285350c16164c0ce8259288a047c13e89c10dce0c0483287230ae648542b480290032232a13ec60b0b2620dc53485ef0ae60a9c2b492b10cd64eb41db826e84b33fbc112846f020a14d4305859325fa012c2a5855d2ad609644e082370d324ac487e81e303aa236445f91330dc207bc4b08f7f070e1e2212cc60b0b263fbc29a883714d217bc22c93ad046e096482a83c304ba08d498f425d87060e1a12cc60b25623bbc0f18f93070e214211bc26d2ab5089629a860b0b26501c08582cd16821abc0e381a9075e03a44b08387046a21c2082c5350c16164c9f4819308de04140d48225201617248cc826b046e2a4c36580de846f41341658969078508969f4819308de14d40b383af103e4c2ca224105854208e4305859325fa041408682890be20b6416d857504d24b920b3c2a1047214d4305859325fa20dc53485ef051a44cc2b9821d046a19a408f86432616059c833421d8b4a175c06f41938a6a182c2c992fd280e0b3c0c941ff92c222920c9c60b0b26064c3d6900b04d622648d38b2d255d07be97e839312021b6422d803507b62222094c4b9168503f65168a3109c2136c2738a29145650e44e640ab8c565482040c0811f7a124407e8081015604a47da8dd91baa3dec97993e48253184c0b08fb4815702ac07e8053010200e46eb82371dc6085c1ae40fd81023ef404080fd015604a40f781ff066a389a0ffc4c708da10a49e88a7a83df00347b78e430bb6057a094c00d280e394207ec0ab27963942040c0fd010204a42318f7282531244418812882bf0124236959504ba042c857808f004201841168393067e44a4a964129810203f4055800d0252014c01c84ef0a4208dc4698f5d1eda365c75e93e503de057c3ea41ef847202540a880bb0f8a))) (q (q (ReplayFast.packedGroup 6 0xc8c032865680b301648ac44b7a6060fd225ac61305b50e7e01288ef083e08cc871839f242d1286244848f1ee10856244821487cb0f94074449792864082249d2a70dd60f94058449180d224aa143c2870eae2072246c65700ca05ec3c344798af61aaa228c865220910be5eb86f317a907be1e1873f0d4607ba1e9c66512c50cee31594ae80b7182c95140118022532202cc4c7091212e429084ef0f8e1f343e987e50fd240448f184510ed2145c27484eb0a0a002402c805b07a61a44323833b27ce10bc3d5853b0c4511ce942919688d30c946a24463807e444a230c611051e450c058929d00ca05d4424445f8b12202c278879488b7423c4e54005800a2cc222ac0051cd5034e00280d2888f0014691441b800a3492203c0051a710ffe0028df287f700146fa43f9800a34ba1fbc0051d290fce0028e8687cf00146f543d7800a34da1e8c0051a690f3e0028e5e879b001473043cb800a39921dec0051cc50ebe0028d40872300146f6438d800a39ca1c5c0051bd10e060028d2a86ef00147384363800a39a21aec0051cd90d6e0028e8c86b300147454339800a39fa19bc0051d310cd60028e82863f001474f4317800a37ba185c0051d210c160028e808603001474742df800a3a6a16bc0051d390b460028ea2859f00146f842cd800a3a92165c0051d250aee0028e6e856f001473342b5800a39ea154c0051ce90a9e0028df6854b001473b429f800a34b214dc0051a7d0a660028d32852b001469d428d800a34a2144c0051a79006e182801a850b0a1456a8c2d09ca306a142c28515a6137c610428589b2135c56e428194da29d426b8a6e84fb09f454784df13ad09f626c84d713c109760a391f683034a6c3af87810301096e011801701b5096604e8489098e148427787590ebe1f949f390110ed2145c2c2858722fa571c28483d3096a4aca11ec9910dc6333a112c0051d09087628992db221a05cc29b82232455085626390e523c507fe24a8caa83ef258c1e1955e83df1a841c940c7876a0ee406b80c70069030e3f688130b5a111c44640c1809a030c828402985de00a406091c90cbd078e78583f31f55077e36e91a683b3120424341d789de4ba20eac095054907263f08f8e817f095405f41c7800a3a820dfc4f124d106e60b595d522ba053c207835b0351064e27987de830314bc86a416f813a1d8c2684167885a491a0b2c4c71709058617f827f0bfa20643cd874b1ffa0ae4803854d1055048604986808017002c75a400384fe0484001895282b701a495a88452a5a1024a3a414b842200ec73e8783039104161238039091e13bc8ef91cf002646c206ec3f307d61ae2061c4bf089102fe2c4926e814f162495240a18b264bf436940919a12342c4568e4a81034034061810480df025490a84f509ee02ec305859325fa012c2a593552392201c2e440578c163e9a029c47306610066215915a801b0a9c9584005801a014c01c8057000a56a48e34005800a00640378f7c80af02fc02b8019001a01bc01c800501224744002801901023eda048d1ab0966366c7bb838d16c20ff2040c0bf00ae013400c846728a2033422584bf0aaa2532037c00d017e0064002861900de05847df406f817e015c00c8619000a4f7c7db400d80320014040809100de00347228e1b0b4e38a2006c081017e015c006846d0852042c20d93d129a20a0404fc64d14f50246040805700320014048846d08524f4453d8fb7098e3efa048c00d00ae02fc0408619054208e403789670032001404f8d1d1c8a393442a8e1b0a4213bc79f91911cb6381c0ac88af029e24748a38e330aaa09ac94f408180ae013405f8019001a0014233821528a241f4225841b1a3212cc25f8e1b1cb622dc01f852d0d3a381c27890730a0d01be05f8057003200141ba8e5280af01bc02b803925061f443b191cf000a003400c80bf00ae5164869814d00724a0c3e880912296040465b820f010202843b191cb1e65028657e8b3e8103015c01c92830fa2024465b820f0f8e3f9ca2c824121a6053405f800d0c3250ac7c793ff05ad015e00c80051ca6020400c800d000a027ca038057014e3d0c7b487dd1f36123490087591fce02840ac87f31da63b047d140a780ae0034a0380810972010405391410f8e1f443e987632402056a053c019000a3d4442f8f4a80af0034a0380810032001402b8f9b02963e8a02bc00d017e1864a038019000a010425c91410f8e1f343e88fe720221d8c06e848d00ae217c7a88f531f1e103c30680a72029037625c842b017e186400c80051f623d2c3de885302ca3e342c086ad2731020600c800501ba38ec040944f1c51020600c800d000a037471d80411a3a34640de80bf0c3209a4726885f0a4212e472287991c0e0a7c04040dd801a0064002940702ce01fc3d08ec921a603720b3c00d017e006418b40dd9f3646bc7b440bf800a00647e280dd0032001405f81671f7e001400c8f3b1f6d059e0268166817f037405f8019000a3934248804d02ce39142168f57227d059e4a8896c817f037400c8005042a11b421493d1017e059c06e8019042a00140b781670302003400c80dd281611b421484b3042a4f4412a866906c642fc085868b011e460457b81d90a3e32c409c84ef264d06060b3800d01ba0064236880306c505be7bb8b351f61059e00680dd00bf) (ReplayFast.packedGroup 6 0x3fc71b804102660e4418b842b2525051e0a38af9169603fc71b869d036a393c3828e00837b14b43cc41b5808212aa0a3c13302d6053c28293c2826702640a383171c2e342468580ff169609b47e08e3705fe12e429687991c0205ac96d8133238624a49604147969603fc71b8099028e387429184ef19fa33ec1c580590a1a4cdc70a41478122051c5a586c720c606f40ee80ff1c6e0a840da8261047a148c277850c84c3142407f851d093a4b6c05686850332067c34e87a283bb03fc71282390c324cb416781cb89364e2c23741bd84da2d2c1538d1f1a4206f47128619265a51fc45a41bd96960a9c0498e5b1a42347c0a3826d01fe06f42e0845d03ba056ca9e41bd84da03fc71b848f09de10ac13f82470b1e15fc8b6414784da2d2c07f8e37028e402c2e785d10b2e18640da8e2508f2072c72d80410379072e27785230d3a0b9416a41479696051c30580ff1c6e18640da80930dc616dc2838e25041a15742ab826d039609840b591c92bae02c4190829684c3148c277869d04c20b56288824702aa2cf2130c6d702aa28120e5c0411a42396c8e481bd848e56e434e91ac836b389415382e507f5051e2a6826d01fe17349588597028e147424e8479015a514c0cc819f0771051e07f8e3707f656e445840998132024471282cf036a142a04cc03f039618540a381bd04c20e44362826b0c2e27dc2a6824d07f6414c04c820f0ec20b543a58da484c3185404980911696383c0a481e11c5e38cc7c78e13283a163c04e8e370eb203ac12ed3e71c59078628986c504d61544208956128fe165c118834d22d1072e16781cb03c238940da91b283c3403429b8619201a147c01f80ff0a3a38dc96d869d15f24b7a0e5c0911ca506d60a4851b1c1d051e167809104ba3d4c3af901103c238dc30c93df09a60a840b880ff1c1e051c130803f1c924fd429486ad0b9215340da8d1d1c8a1b4c3fe8e02836b1d843a58785036a072a294c5950b2e12042c08f530eb24f9c7228d070496380c4b380bb2b1509760488e5303c238dc07f8e0f028e46cc71241e19c9209842948e250f6614ec70781e104ba4ad43b0827b0e964874729453b84c223cc9e08e548a5314a429d41e1887214ec0f08e248a77024470781470a1514a65a588af1ca91476a40849a8a37024428cc1390d3a05ac96d80b12bae008ca46812e83af123c0eb451782d602c4aeb948d0e6d14467268d171a360fec28f80590a1a4cdc722450ba366394a284ce550bfe394a141c14905061422048c50b01211436020869d25bd142e07f8e370c162d2c42b82cf0126126c24e829308de520428f80e9108a4b6c0cf838316ce3822048ce0f059e024471b83f509da5072283c093072513fe1f3842b085a13fc70f450586c205d41ee80b089ff212c710407980f208fa27ec2570f4d13a602080391c6d12ee3018ffe896f0d144918372896318f405e8814895f2c1449686d08957148496f44838126237223ec5130526184c147859b0b321b9c2bd85f488f3120496d816b004602c409b83dd2ac910be217870b0dfe2fca1f7c4b72a2e402a1d1d3f30e5e24bc71b4167885a12249234151a8d2155480f894b0af218d4851831d0da605ea048c0930c16164c1fa809102a2119c32a92490aea4c7425581d30b9256c402683ee82a303fc049809107ea1914a9685930c16469c351910f09f212bc0b38241235613b47078df9015e56147f781bb0a6e1c6c2e48445096201440a88e4882cf182c80592b101e21b140ab86a882a3469c36a88c70a4a4e343ac875f0fca1e0410a8dff02ba48bc28d4131918e3922048c3f50b261ecc305809301fe0e8cac28fef0a6e43c404880ad025604c425b900b1fba1b142f7826f009e192a098c60b014211141ed4091ab0a147c3d983f501fe0e8c27a84ed0c16164c2cf8051026202840488b411a0a1b5410a4131802e147c1fa84ed2016113412084b32652383a07fce49059e059c96d816b004602c407f8131026e054449840ff9696212c0b392db002e03fc11e8d0f09ea0bd42268d0d115908f60b580b125b6019c0118b4b0c3208f47188109052d0bd6240816b0162126c22087370b9647042e440ff812a182c2c983f501e24a7c2e480ff0e6d059e1678479059e212c5a581671c6208f424e851f1caa13bc2d487ed0fca394c24786d70a2e131c720423d8c3217e472a85210b521fd43f58e530dae1c547124167847a059c17a847d1c5211e623c83f488fb1ecc72942f587ce0fecaac861308fa09ac85887c12336164c25d4167859e123c2e9823d01262d2c371884b05ea120c27491ab0b1e12cc0b344e9849a08fa241c4d3098e38942e9851304d618642be8c291862175461542f59096390211ec2a109d208f427782cf01262d2c8ed869d0b020e8c241848f23660bd48d584b31c82059e34e816685eb387417a8e1489071a747038e45085a1224a3092470eb212cc4748920847b0b3c2748b4b09064f7c2698e531caa39042ff86d7098e08f2241c4e909062d2c37184ed1096134c7298e551c82123c36b84c70a4e145c66687fb092a43fc83e823f0d3a23a2274c4e907ea0b3a23cd52d08f113a6a9682cf08f3182c5a580af27be11e226fc2932b3e02bc265c40b02aa44cc2658535036113369bd953c8997102c0aa913305f254c406f825b046a4084986939c8993)) (q (ReplayFast.packedGroup 6 0x11404380cf2016172438d86650d9a0e9c83082ba814f080418e832520f6225c1f180d280d71984035408d84020184879406380c242bc1008061040a15240228661011a033c03180c480a7014c18f409182920602029c2d100a60414000405385a20014000822500a6160c27787df0a42123c04886d705be119c066880901850246048858309de1f7c16f8467014e4f3442e80ea814f119c3ac929b014e098c15a950d056d029e3ac90a4812313bc2c189510fbe0b7a029c96f0595004e0aa840f04ce0bfcaad95090d1e177a002c00105a2071c18f80051aea0b7a002c00508ce04149ed8224800b0414002400782b20602000c2cf01220004003800f1c1e0524121809b0ebe40440098153014d0066ab883a12041004e00080bb0032004c96c80e305d2014a009c0910002001c0078e0f0292090c00980b480a7000400c800700a605d40b98091001e383c0a480bb0486024c009910d00ce40841d080b580960d7a029c0bb015a02c49e1801700ca0bac1ee92d90241003e28b956d02d6053c1ea959e800f00041218091002619fc317867b1a2a51a46858cff0b12341c9f388130eb245dc86e8d211c1e14d40b58737029e06b42d08ba88003090c009869d00023454a348d0b0b12341c9f3915e8007055429a89f880031a7412180910026001c13a80011c4e392c7028f9106aa000c3c68e571cb2183c1b28a3a8003001c57c869d048600642c480b5219e51442a6800f000202dc35b85b31026205c3b8878b2022014c19585211c0102de7c780e71c59003e2c4869d04860274007875904ba3e3a05ac0070d3a090c274809d0ec21d643a587711c62014c701400f84861a7404e876110322be4405820b0f2d001e57c869d0032024400781551c9202dc02582ff11b2038c06f8023016a0bbc0869571015a4084acf90cd0fae05640ce89270a9a035c0038e450a420592003c27b0d3a0244247811b085613fc0038e3682372be434e8243012249dc8b88dfa81af004c7028e571c8604fc08e40b782aa090c048801306bd003e7248e0f1c060da457c869d0486024c04880130a4a05740b08273028e437446382830ec21d643af8d9d0d5a19443a587710f0202d400782e7016e046c295818f06a60d5c1f483b507720be406b88cd053a497411d8d130d7216449f741478122004c00c8e271c221624231875927ce3884a28814682c3383c701869d00320244009804b05fe058471381a10eb2444c2749451231e38820d0c0910026389c2c48e0f0a4a380c00c877127ce487c71080b528a21a4c71b8101186d058629290dd0eb21d7c3b8878107b104c60b588fc800f097c00c813102c208fc1c2854d1ffa204c40d8763000e02720b0c58311d21d6472093e71c9104c60ee9344800f001c72440a78292004c0d093f51c91001e00394c88033029c00c81490d3a383c16780910a2d00660098e510262097c2598019013a1d7c808917d1c91006600c80071c92160c259848f248d006605380191c6e04c425980131cae0fec726825f118e383c0b0917d0fda1fdc3e98763109602741148e448033029c09884b30026006472b8e4d0082097c4638e0f02c21ee404e416187f6024428c4019814e0244009801907fe098400980191c960104013c4b307f9006612881310bfa12cc013804104be0064417809d1c2e3e3c3b0804b02c109860a4869d0a2e383a128c2cf027210e40a4869d1c1e1cdc96d816b2ada019c03280b107aa0f74a8e83288263029c25980910026388c1f38cff1b26389c7148583091e09440988e3709f600647088139029205340258e0f01763d740b581090f8a0982098c09107ce364c67f8131027205240a68e0f017601347ae92db02d60424032826187aa0482128c0911c46123c0098e270b061a74098c0911c46491c00383fc803313bc24785830856010400c94c92a461d8c3e3809d0b5610fa053c0a71c1e090c2598130814f029c0488e24814f42c416782430966029c71b951d1a96567c43781390d3a05ac1ea40a79caa004c05386011ca1029e167884b0486004c7288e411c9210b424484ef0d62029a0efd52d03be443a121c0910026095434d423d87be04b40bd42218c4e557a0eed01f0ca9024600980911ca104fe3bc84d081230b3c0488e49027e0b3c6868e531a1e390404c8613051e383c0ee823f0f1e099c2c494891c610776724813f1c82122421681dd09de00fc483407380e6096a0eec2cf0542090c0a4869d1c1e026468e81b8836b14dc24e413f9c9239042778583059e0bcc3fd85210ed24fc40734133829a14843cb40ff8d4e0d9a048c84b0121026614780b126f6184c04990b106f211f42f94091a7f638da009c0ff1c1e04cc04c8269012238941208013027e3932009d0dd0ec21d2c3ac9007002648d47244099813208fa099c099026608fa0a3d3f31c6d04fe27783a2826703fc70781331c4a04fc71b91ab0966236c724413f81fe4fcc7074133859e03fc70786190542403424d81331c6e0b84a40846f015a51a40ac821d027e380a099c0ff0c3251fc80685370122144c1508171065a46ac53386ad0d821cc436284b30b020b741b08223026610b40a3848b0b0203fc70781490f6a548c6858af9221a0b8a0a3c8a902ce3932099d2490b3e088207fc13301fe38dc0a38317072206d4858825127820a9a0dac14707f6) (ReplayFast.packedGroup 6 0x20f420780b70183379c0dc40b5801604dc35395648027001424e85370e6e001424e8537002618c40dc4013800a009405080ad004602d42838093107a127429b81b9002618942b240b5801612042a081370d4e1672050c00502d606d2046c0050a6e265c24f8579016a11ba012c00501261864806802502e605ac04680a10a6d02d6a408464812b049411e83b2811b0014005802502d605649ed900d0a3e18643d985130106025423794810182141c2768409025611948d285670b96172401a82410d5a00dc0468149016902360028083000202345308efe818300149ed8083012602542379481004a05ac0ac87b30a26120491d8465095a0e5c09c80b5800a020c00080b5018212e478540c1800a020c0c08000816b0604785843b1e050256002800b004a05ac0ac808300020a840b8809512ce12fc05a81392996476c8f881811ae102d60028619004a025442593db08820564806851f090e0764276929f0b9209043568005010600040468005010600047c784531f15025605d8005004a212c91c8513054205c40b593db0106433c005841923561114ad888ad0ab60302012c00501264f6c806861901060a8442280ad0046005c01280950a0a04bc09b846f02e202d45a580cd0abe2c4406140cd800a04dc2768481025e04e428f80830002172c2e482410d5a0202061c00b12ce113492580c1862a0c1c07680e0816b001427b84812b8614dc0d282f5089a492c82a80b71bcd0256002826b015a0194049900d0c32144c0508095265a411405a8536812b00140498619015a0194050826b201a02542e6859708f214da04ac00501261864056806501424034041826b0046144c06082dd25ca0252060c399075102d6002847914ce1472050c0050f66020c0f0911f2ac21b1420881c52aa50256a9885368127001414581750161023e08186d7160502360a68081807219b203fc55f045d01e6002828f096901d678793fb1e4d01be78393fb1e2d01ae24a806b26de1354547406b89ae136c5444063800a144c822859d0c6218fc892406193be274c15989cc80a703fc1da403f84aa2c52005c093000b001421c8053089e01aa002c00b0b3e0ebc14482cb00c2182c30c8615000a0894166846d08520dd429680c1096608fc01f82570f4e0f2c938831f0f7a0d6a030c00b0596167c030800500160b2c1ba823f007e0a241d7846d0182165c21484b328164f6c369849f044a0f2c28f84fc80c3002c029844f0b260184236800100aa033418f852127ca08543ea86d50fde2d042f240538016014c30582df0512018c165804d08ce4f5c92494510896147c11f84b3014200fc1e593d320264a5a031c43905120b7c029800b097225041e580630272052403782bb280e020400080790449018e25c831f00820ff2029c2df00c6501c02940638016167c002937100fe018c03a82ca80ff12940464075a34a502a030cfef0015017e12f8500808711ac0004021a2f25142005c00b038e010c00080530042556416f8f3b063d010e0058043038e017c2c493fb0616501c1808489085a148427793e708f61fb43ff832b0ed2187c1ac405f8086017c0054043838e0aec01080432816002c02693cb11e210a4259814905be0b442c18167063d010e15d80012452008416f800b2ab2014a010c2cb00ea002e06b8021018601fc0218001011e0ce41c6821101a6002a021c0eb008a0954021810b00c20c2c20383d107ae0a6419c838d060213bc290821f06b2055408d8143079e025405d8109016a4adc218916e823710b401f88e9119e096205ac1550216011405d87f32252042495b8169124645ba030c0eb00860954030811b016a0fe414f833500b20c1208dc2a9054a0e041468058816b12e408580450a9e49b44d187cf0272053405a88192ad602ec3f99417225216d40b681692a3a53ac491916f0362005429a8f9280870d741b18043056d03aea03835d0e920ada03fc0d70042030c12a807f28b20d7203fc02101860954075807f0002203c16540eb804203ac01080c304aa0004274811b09720c2c48f83588237046c0a6908306b1046e04e875d0ebe1f2c808928322fa0c2a075d40700d5030e01083f7011f12e406190828043071c010800101ae014c15d822504be44d43ac87d3011e03ac97d846705bd03ae02682df08ce514422584b3059a290418f408fa7ca0c7a010c021085212cca0582250a9a097c412831e8043502c21484c108da035c0758f7f06ee097c0859407215e3f04047918105ae4f4401084c702be258c33b81db25ae30ba075c0d7009a11b421482bb0216501c29a808f23024f445938af681af4fcc16582250186071c23880d7085212cc463831e81af0004029922905be0b3430793de819b13b427784f1072602541de40c384aa091c1f9400b84c600e49568fdf00161d7205bceef12c203a2030c0b700c215240fd90f3057502de0319371008212e405a83fd21020cda05ac143077a111c20d80590799029e33090d2811b0aec1e58661037d018e0318061040243cc9f982ba80c7018c21482ca80d70c7c14d82950596016416f406380c611ac236806b132e15da035c06308da08040308045010e033c10280c501aa029c18e8323011a15240bb846b210a0c44a1d8209046a01ac24a80b5023e05e40f3826d08aa1c4c155906106c502d62428a6900c2)))) (q (q (q (ReplayFast.packedGroup 6 0x186c24e85350106023484780170046009405482c5026e13dc24984af00ed02d6002808300020b7420890250946368c6ed8d7104a6273a03bcb270e7901d6002824100c6014401b884b0a26004c30d849d0a6a0a840b8808d004a024c0418075016a0b6c10780c32aa6000411f803b00ee1d4c87f95828187001404183150666099c11840b5882240946d18ddf1bb635c46df8c271b910256002808d0026186c01b849d0a6a023c058884b09a60a840b886ed004a144c5748ab9024604945718507012a409431786310b39025611082a105b62b945808aeb09ae2b9c06c908715c1023e00280830946423c16d4075800a018c01180371096144c2be80130c36127429a84d3054205c4376808d004a024c04180a9058201d4047813709ea13dc24980950226033c0a98315071209da04ac0b515ea2bc45798ac7012a2bba05ac2a1016a2b345658ac9158a030634b83c70c0d02d64ef89d913ba278c04ac5150baa3efa047c0050736141203ac6ed025e0f848e0873d038a0ca41a78ab715762afc55e8ac315820f14037c6910c0d018e00280370026186c1508171004a020c000902104f601bc282807500c60b04199800b000a090402780bb061218b4a7781b3026a472409c85070b024684ac14063800a02b4009861b093a14d41508171011a0094049821d062a358c0318507024a30244f44075800a01bc01b85130026186c1508171011a009413b8309037618c43148637217a409424982dd16021cf2037c153000a004c30d841100de0b7403a83ad2042470401b849d0e52024c7ee847f06d2212c289857d0a6a1bb408a808300020a8418495b1047e034c047809518e22f3463a8c6718e64ae43d893b6812b0efc67081c317d9023e04785d514be0efc6458ce30f7e3282047ca59077e326464187bf19bd01d60028013082202b430d8037093a14d41508171011a00940498513038a0ca4047850700ea3622047c005011a13dc11e8493076e0d0c39e406f800a004c2089021015a00dc30d849d0a6a023401282bf00de0ecc11e850700eb507c184406f800a02b404680250126144c041833f00c608c4283804f039e04ac3cf4037800a03040378069006e360431a8464806f00140378025011a004c06092b5108a51a403493370c36024c2899025065201d423292c5281218a431b8493006e0d3449182bf0e7a141c04a86d0806f001401b806f00d2211495a808d0026030403a846528124cdc0ac851328d240940498329258a18dc4cb861b05ba141c09282410926020c00080b50d5a063404740b58e7a0d0c1a780de806f00140378069108a4ad4012808d0026030403a846528124cdc2899469204a024c19491a5258a18dc4cb861b05ba02d4283812b0ace1e7c01b823d024a13b428f840104ee0be41db86ad14c102d600284930c361d0c85d874106860d3c1d880de811f02040c08f0881031484277808080eb00140469469004a01d426784590c5618f407581d480eb0014289931d2712558c267406f800a004c060808d011e020c03781830226105c30d8093069e46a428f908f05ba090426980250002033405a80c327e6060c03a84ef2652223c26b88a2819b001403780c7810648a4000406f8182004c30d8025277e01ba047c0050182004c01280830002031c037808f245202d2047c02500260304063806f011e030e002808300022eac7dd93fb1f35023e00280830002009400980c1018e01bc081886127e601d6247808f0b0613bc8ee929a80df01d406180cd00dd030e0618f1c819b0014041800100aa4f943ea87c9019a023c076c58301cd0336002808325060002063c00502d6115a060c0050026186c04184cc816b02847d74013800a004c14780b102d6184c0da40138026024c37480250182031c05a86250c5e1b240848dc9000a134c0418001019a03b2084c00502d602c4164867903f102d6002808d0a26004c10680930652031c26980c10dd200940418001016a03340dc80ed81da035c78a40ed9e4e3cec78c40cd830614dc0c18527019a4ddc7db40cd800a134c0418001225e034a05ac005018e020c00080b51e3648a47d640b5800a004c0b580b105864b6c01184150182024c374802501da125405a80cd035254c409386cf1f1e07d46478c1906da31ea066c005012605ac96d8023002602d427b849501620b0c00b80250682068c0978fbd107a51c4835844b019903b6002816b026206bc3678b091001031e00280c10026083404986e9011a0094289933728d2212c42292b506520b2416180ed099e14b406340c1800a004c10680930dd2023401285131f82030499b94691096211495a832905920b0c07684cf0a42031a076c00528d2083431586390c7a16740ea40c7800a002c29b806908ca4b14a0485672af618f431489970a0e258c599823d0682031c1bf40c1800a134c04986e9010600040768f25000a004c10680c081db3f040c185370a1e052400340eb800a01a491f846481af1b5c26381ff225d034e7df8f2317563eda066d3fb1f3d030e9fd8f0881434fec7ca408f9e1a3e845d58f98811b001403281730159004e00280930dd2144c04180010542004c18d830d049e36040b8823916462df40898dab1b7202340478db48027001424e85370e6e001405080ad093a004c00b80930a6e14742268025004602d427b930d27da) (ReplayFast.packedGroup 6 0x14150802d164601940398513000e020c9ed846f062a01d4972833f054200b4591800700ee16542cb8859012501de00280130a0e54b403b8093800a001c806804d01be03840cc945680ef001400580070a0e186404993da80eb00140058315054200b4591806500e6020c00393db08de542c30c801300ea141cae1952d00ee024e588880d10b101de00280070c320b6c13d8d7705ba020c9ed846f2a1601e400990cf0b8e02dc7e08f9300ee123c23a8ee680ef0014003950b0f66020c000803900260aba03ac005000e186416e82a1005a2c8c032807301064f6c23785950b2e16fc3ce4073800a002c00380130c32542c03c87b300d203349c592b5108a056c189841500e60e4c2328597099e18ac34289450d9a02dc7e48f93047e3eac1be8ee680cb0014150802d1646001c30c87b3002609a4032808f121a4e2a032c0050016001c13482a1005a2c8c30c93db010611bc8d5832d14ce0f0c2c08065231a542c3dd800500263ab404180011ad2064c6b3406580160014003900d0c32157c009826928fe03fc30b8537081e08da016c0050016144c003861927b640343d9801301060a840c1802d04d251fc07f808f08de15f41968fdd0a6e1bb436287311d56055c09e89ef13fe281406089fc805b08fc00280830002040c1268183000e403428f803900261984ac1875d0ebe39f43c090ed27e2062a015d1d70009001e04c800700ee00ac0168005054208e4289807927f601d4086919e805b001415080070472144c03c809900ee4fec0158075233e020c00080390026019401684cb1af60504237809d2a1a1d7c808809280eb00140098083000236b46db8d4f10ee23b2016c005000e01e40328075054208e49c5841501324fec015825528d2144c04180010072004c26581410d9e09dc819809d0ebe40444f4935303920dcc01680d9110d01d60028007054208e49c5841528d200ac03b80790a26186c29a92bb099612f2032c02b0132001c9fd80772a16019417d807480cb002c002950b0dc601e415082390a26020c0e5919f0bf219fc6d68db711da01946dd4075809610541118351203a1c3c44f83ec805700140038079054208e4289950b29a201d48cf913306261054015955329b100ae002800b0026001c03c82a1047201d4289913301fe467c20a950b29a201dc371802b004602f48108095219e130406580c912c60d441db82bf058e251a04ac005206a461c27c85068057002c00280070a26004c150823900ea01e4899802b01fe467c20a83132a16534402680770dc6026400a80350d9e095413b898d070e3e4c25b837313d20b4c16e80d90152112424a81ae80eb00140038077002601d2032c6d701ae226a003c005013201942c18013012a3ab40038083000202840668f148143064c78d4097800a004c756808300023c040c98f8e80cb001404a8007019a019478c80131d5a026404180010b12064c78f4065819a019204ac0070132025400280832202000204ac0cd00263b640028083000200e409d80970eba39f4061400781324fec0038095014e3c3a04ac005000e020c00080990026198475684f1012a10b401c848b120d025600280131d5a3c1c05a92b5108a160c13d81590129001e00280130cc202640418001018e0284003884481430014041800125361d7c3c080131d96435c05040c7818e001205ac0051e0e4dec7874099813202d47d380cd9096001205ac0b51f79030e0c093f121d902d605a806580ee019205acfc51f6a0014041800127ca1f5405a84f323b102d60098ee2814f001403b937b00c9026600980a7000a030c05a8403082a050c150824f0132144c6e6919e81870014150824f0872020c00080390026356c6ae8d591dbe016403c80f71db6144c76384cb271502d6002814309e20a8412784390106000401c80790a2602646e6928309724b7c970919f22661f1c437851f09961dc40d78f9102b20dec8a94099800a020c000803901ed02560028083000200e412a91130ec21d643a5877124b50196309806481273e7c7d395c71f55023e0028069108a4ad4402807301f63f3a03cc93f000901d631786310c6613e403a407781320012032c0050a26004c1479143016201943f340758b3a141a039c005258a1514037d52d0a0d018e1899220806f21cc38380370e161c0c64d40378e0e32743888ce6804b00e42394013800a018c04680130c3600dc24e8535051e023c1508171065e1184289902505b2024c03c8923000a450c012807280c70014009861b006e127429a884b004a020c000806300a201bc7908f1501a603b478d406f82920014009861b006e127429a82a102e202342898083000201bc08180751ae2409203ac005004a004c30d849d0a6a01bc0418001020601d40e28d731ad21ab412a808080eb001401b8063054205c404680930a260ca403a8101002e008c0a992d280eb001401b80630046004c30d82a102e2023401280930a0a01d40548077026e0b7427a84f704ee453c1c7407585b60b64aa9827680df01bc0a980050026186c03a8037093a14d4041808d0a260094150817108b602d2037c0050026186c01b849d0a6a020c0468513004a0a840b8884b0afa01d405a908f00c61bb4282807701620b6404a83e9204a1cc423b83c90c5e18c42ce8507024a432c55e8ac100de2b0a03bc0050026)) (q (ReplayFast.packedGroup 6 0x171448a842e81670014003801d0932119c24e80150c2a020c7bf8f7d1eda134c06b8f728107002c371401f801600140038015003a12741c286151156013ca05808301662244053801f0b8a019c40087a5073d029e0028007014d020e003801d093a005404c86151156013ca05886500ca020c491839f258202a62e28800812f095c50f4053800e329a00ac04d000e007404c84992816005424e861d08ce1134842805304e23d7c04b830f06c22bec0038f5f04e200049ca905b0e4e162c4e84097a8762bea029c005000e007404c849908ce1134842801500a6195c18880a880a70014003800b00ce007424c80150132119c84280bd061e0a5c058849d0c3a103417c8273012e1c9ca1f8052812f001c04b40bd800e02a6a1d8096802b0074027801501520bfc0594019800a002c00c40b3800a001c0f69217036e195a054c005000e0054027801d04ea029e0f590e30cad0266002800709910056003800b070a013c00e849d0c3a502c818806504660d1400a81ef000e00141c2801d093a187458284930e7d020e003800500ca007432b4065800a019c0fe9020802b0014003886506220d2c32b8023002a00140039487091900760058005000e502c00e8065052642c4057958501d2020c1178aed0ad622548148233009e0e14583834502d606c406480ff002a002c0038345086e09d440084b71f25020e0038005003a019424e820d2b0a020c02780a72b3e026417d9102814f0014003801d10965614a0580010126365a04cc0050016020c03290b1003a252424e820d2b0a0a4cacf82f70816485c0989019015a408407f81950bc60edc05581d2812736fc6ed88c31b91020e003801d2b0a1b6c0028065003a212c858940b000a134cac28083000a002c0039585052600049ca8b09122a4e840d7816b01fe162c13989d08107001c1398afa80eb001c188831d084901960058005003a502c4b295851096433c26094d10966258c0528065020255e4916880101063f02032c00b000a001c0529585219e13044b184b329a200040498099041e01d4400817f0f4a109419e8533007e0194068938f1115026600284d3000a001c03a880101321e94212834509ce13745f240a5801600141bc83e501610266002800710020a1c3d29380812700142698092812f09cc36d8afa812727844ed84db13b1023e193832102f5020e000852100ef24dc7dc401d800a024c29b90cf0106036409c940b00ee402c1fa801d016a090409280ad00a2485c10780b3000101de0028007012614dc376804d089602bc24a8467219e12cc04180d9019e174ca058001011e1cc439293bb012e02640a9840d074a01bc11981e9234e01dc052836b020635b204cc005000e1e9405790cf0966502c228841d006209d47af830d10b244e4053408f800a001c0498537009a112c05790cf08ce1254259808301b2502c04780990cf240c4394871f28760dac1878507234e077c09380a708020a8c13980a913a10266002800b2816013422580af011e119c86784c1097e020c05e83c30da2054c03781d310b2160404c40bd800a001ca05804d08961254057808f012614dc04190cf01b2033c0e2873d0e3a1b7c42c836b00de141c0a9808d024a09d419480ad25825062047c171011e02a2049c0050016001c026844b092a020c86780d9098205540d2829321620d8407494d10126258c13a89468153162c00040a5800e09cc36d823f159e2b7456c8adb2b52084c0544083a19e020c29a940b000212cc052804d261e01dc1b540a98c92208a052c0050a0e129c041860f21e24bf425985352816126c05793df0886077c04684f709824c3c05d86430152100405a80a5014d02d6002800707dd02a6003822f2052248c65840a7800a001c20086db00e50296002800721e202bc97e8443261e0ca426086ed0b3e029405392bd2052035420082730db602a4368836914960efc51c40a9800e167c36d82732271029e003859f01b60be425782751ebe2b7a052c0070b3e040406d82f9095e09d47af91388107020c050c4952379020e04190ce80df00142cc806e812f18dc2cd91a68107001404186370b36141c35586a314d2212c2bd408f800e023a041c0050016001c049940b009a12fc260853708961a141498467015e03a404b84f901fe0e4c2c08099218a0bbc17482ed01b602940d38082813300046e48bb91b7d025e0038005001e4bfc8e1409580160f4a049c00b000e00141fa8593094e4bfc2e48537001e074a047c30d046652a2041c007261a09cc1db894680f3402c3058593074e172203bcd71004a372203acfc1004a3c92039cf21118e3ef2032c007106500b6003827280270014003800b0f22012402e80f9281610a41928089200a07440624007800a00b400387b30106000401c801300ca01cc75680770cc213c403a8f1f1e2624ec0b74075800a001c806808300263ab403b85370c321ecc03c80751e323bac12581e1012d01e600280070f66020c0008bb927ca16042c787d50aa23bcc87f8f531e0901de00280070f66004c0474075800a001c3d9858f1e3101ce00282a1005a2c8c032800700f2144c8068073082a103c0d381a5033e467c05686250046005c8fc407380160014150802d1646019400387b32a161b8c30c80790a26020c03982310d1a467c16e86250c5e379c135811880e7) (ReplayFast.packedGroup 6 0x1cc0124095804a4fcc04f40739afa0342026c025047e1e4c0594025801e02fa00fc409034100560ac80ea802704ec0c9400f802a003c0098001004a56a42af801f0072153494c922901461d8415982ad103201cca2884b3009901ce7fd8fb4809b060c03993eb0e5d0096026801f002600049148095266a12cc0128096807f008c05c8168801f007c0098001007243643a990ff2531001e003803e800b0014003800e8347001c24b80048343001c24880048017002c3534193800e195c002418d89be00120c5c0072205061e00584b08303514c002417f8a3a00120bec00b03ed05ee269800482f3002c0e94177800e53320bac00b000e1ea20b9c00723f905c600394e5000905be0028007090500ce003803282db567c002416b8e6e00120b4c8050009058e005816282cf001c0be4165800e061a0b0c007043500c6003803082bf001c866415d800e26c20adc00716b1054600386da829f001c548414d8f4a00120a5c00b0869051e0058432827f001c6c9413da5b6001209dc3f5000904deaeb8004826b001c7ae4131800e3dfa093c291000904869638004823f55e4002411da712001208dd57100090466a348004822b001c97880048227467c002410da21a0012084d48100090416005932081ff4ad400240fd800e4e3a07cc3c1000903c69a9800481db002c1ed40eb908a0012057c0af000903a600390e681cf425400240d9800e187206bc0071d75019e033800481ab001c75c40d3800e3dd2068c0071df1033e0038ebc819b001c6cc40cb800e363a064c00b0725031e0038296818b001c21140c3800e1092060c007083d02fe0038f64817b001c13a40b1800e09ba056c00704f1027e0038ef6812b001c7b6407f800e363203bc007045901b6003823280d7001c115405d80ba0012034c007045d017e0038f2c806b002c01a405581620012027c0ad000901268108004804f05ac002402180d2001200fc013003e0002009c00500ba11b402480130115007e02a801f00e20054013855f2b520082013c0051096134c0388015004256a40278561004e110402f849d00d615b40368a8913ae1374543406d80da135426c89da80db2a5427189d880d701ac54a8a8709c22a6a02fc005001600544258071004256a4027802708821584269854d0a6a125480e80a512c601b402f8fb880db07e40d381a504fa01b443d405f80723f1c7e08de51bc2097c02f84c704b201b654385031539009e002884b09a6005424c84490a3e14d42598095203a0294434809f00ee3f02010c005000e212c26980150042009c5138065206e40a404f89d4804f0014003884b09a60054220806d00ca40dc8148233068a209c13e8281092a0ac454c4021800a212c269801500421104013806d945628a426a84d909ae28b44e68a310a6a2c22013c00700ca43f481b9029050900860038a2721fa28fa00fc0211e42001c02a80150abe56a4038807f003e091c002800b002a157c233931d271201a45de85bf02a212b403695b1009a00d200fc055002a009c2af95a9003d009e7908021804e015489a875d1cfa091c00a854d2b5202f47ff802102963baa010c0050b3e005423393890ae60082013c005017a013c01c80bf270e085ca288661004e3c6a05fc055226a1d643e98f1527ca3c6a05ec0150a9a015402f8f2280ab015400e8005000e212c7b6800b000a212c00a90b101e202cc0038f3b1ee502ce0038f7a80ab001c77d8055000e02cc5a58f7a81670014003884b01523dcc0038f7f1eda13bc31d40a9800e3df202ac00700aa3df2050c15526110156002884b002a153402a8535093a17e400280070b0600e44178f5d082604c404b84a109de2ee42908eb90286055446b80be812f001c7b94055800e167c7bf861d014a16b44098f730bf61774a64401f800e3bec1788f14803b001c77d4015800a015400f90fb003a212c1c293d10966005424a80972816000405480a1245200947d640a9800a002c02a801f21f60074425838527a2005424a804f2816000429a89490dc602a41c18fc91f7202cc2638fc081672a6453782b3097502a600280070a6a067c3d280ad2bae0e7a050c0d31e2a3c6c26384bb152e2a6415985ff0baa29bc7928725153d01560038f73000a001c6cb884b1eda007c1c284b3002a147ca05800127ca24dc3ea81030fde3bec00792971d7900ee002825b01b652dc056401f800a001c050801f1096005401d8f7b000e00747be8583281600047b6805501ce3dca01dc005000e502c000823f0076365c7b68d930a3e433c25f84c1096647bc8f892290482141c77d87a705ea3af2050c0a10029025e00294ed288615f200fc007000a502c00095a9045e212c11f801f012e3c5408189cd2af2044c86780cf0682052441a4097800a002c00e884b1f6e005429a86e31f5a286c7dc401fa816000411f805523a90056003940b0002126423380150cf2225400f80932b5203f2049c0071b2d007e00280072816005444a867b0cf20c94190849d003a013c00f86ed0c3a195c053839f0151007e00380151b2e1264a05801508ce12740008de70c2a024a00ac499003a1274233940b0002005430a80830166025c00f8fc9020a3f0204bc0070c2a000411795a9012e3ee47e48a2d01fa12ec26e93ed161213545684097800e000411795a90c2a08fc04b8a2d01fa))) (q (q (ReplayFast.packedGroup 6 0x4569ad881f00a903f629b80c5818a29e453b86f314e103160628ab50e162a92062c6f50dfe2a8a041c10b0dda03f40a680c50186007c0a783a706920d1c041811501c603c40064115807e32c2041c0c3068e0d240ad800f0a6e220c20240378dda14dc041935b0dce17a43138685006d042e087810b149d043e37680a482171b54087810b1492125451f410b8de21bdc37e810a8223009c35f813c821f291452786f90dfe1bcc085ca4b147a4e8c5264107801e3e9a082c00f1e1503fe00583ba81f72c24576805a81ef064c0d180f584061b92077c0ef2b3903b607680a681e70d2406140f1ab5207ca076c0b70d1901b6033805d2582438c19f806c81870534061401f829a007a065c0450195038e022805a80df038c5a580a500d60174027813d0056056403780ed097203c47e081bd1db903c625c852125563b647dc929724a6075a076cfbf25563eda071c4b9000e420a037c5930c1601bc8d340d98826035e04f81b08003011404f800081ab0ae4850827b00a20122035d44f0019014e03580530272422c007806b01aa014c09c803907fa36aa035c06b01ab017402280ec80d7003c0298d4b041a0c3418d82e905de01ac02580e10b5e5672035c00f1a960c3418d82e905de01acace80e1002e013c0ac84b901223592035c05302aa0c3418c806b027e003c25c8dab1af2367c29088af042228b429a8db880a7003c6a58319061a0ba406b956b01be005c02580450202013c035819b01aa12e409f820d151a014c51440d7801e352c186831b05d20bbc06f80e32b3a011206ac13f29ea35e2067c06500d9032e04f805a8153011c05440b589121624930916d0faa526a054c0b50099025e1aa86b7012e07c4198408781620136054805a800f09540038c0902a20904026805d014e064c0fe8f38809b091c0064007800e091c0694007801e1084277804d283a001a026c00f08420134043818d181101363378cf100b20132063c05d01620062005c00b030102fe18980f501de052c02d81cd02e902e606480130bc60362057c08d015e0ca2029c2b314d9006e00d804b00a5006e06f80db169e19a400d8053817a014c4f440b786220c3c06340a780ba012203fc15f014d01e602e8045009e0124038c0790eaa0002015c043005501b6038806c80d701c4035406980e201a2000c07f000101e603c800080b7016c00040b582220002059c107000102c608780008153089c0004085810a000204fc10b000101160228000808f011c000405d80ba000204bc14508bd022e0f18024807f02ec01f4089848e0092043c247027d01fe02e808880f30174045405b80ba021a026c1191b8100f68458420803f0d14061400d80e60034075815901220072006c05b00e6008408d80eb004a00f40068b4b093a02fc28f807f0d5a04a404b400d80e6008409e800d003e009421580a9009a02cc04b80cf246e1f1a02dc01f004a17e402d8581013e01e435685b902ce013499e80b280f301cc03c811d092a016c24080ff004202c405a80130c2a165c188807502623cbc3468800816b009403c80b1013e00f40b3843d0f9a1fa4039802108ca1314012801d020614bc27540b180e603ac006802100f2119407d84cf0c724a9c00f805b023a18ac10c84952676027c0388069247a18542dd8685016e065c15e80f2813f007c11f405b80e603ac02d8079801a05c4039405b804202e2006c07301fe09ec00f8021001a03ac23284090276009411f949101650036038801f00e601a40758119027e003401680b12b0a027c02d80b500f20eb442b853702da06741a8409f801a007c039802d015e008400980b101fe179c24d85ed0ae601c40758025087215a42e38b110cd6197404f9027074a037a04fc73d1dde04c203fcb4b033e027a006c07301fe179c2f5801f00fe009421c800d0b9501fe00f80250872109c0a88a470165007e039807f01d6032cac2801f00e601fc065849d2b0a008408d80ff002604140af81b70b7616dc88e40cb80fe01cc07580210236046401284390196035c057813b0a6e04f4078819d293a1692065c0d700fe2d2c0398119027e152c09d8593019620ec06a40d780e6012c0b740d580e601fc08c813f0a9604ec2c9805b019615748e440bf8d1a215c188811480ff01fc05780730042046c07f80eb00e2009421c813f017e12042f585e3093a1194a2080fb095a4674267833b00960bec96c80e1033227cc8478c651b12062a05fc07300fe02fc07580ff023200840128439027e041424e840908ca17b406a90b101e2067c098818d0e1e1b3c77740d580fe01cc07f802101d6041420484650bda32a405f849d00e2046409f80cb011a049c0ea812d09ea04ac09285370d060bf406a84a31961035609f873d0d7a04d405e836e819701cc05f849d0a3e041427680d5004a00f406540d580e603ac010816901ea01c463280250872012c48140cb804a04e496f40bf81fe03ac01085e7017311942048104816f1cfc4008130813f02dc098407f80e604540db80eb03421024010811b01fe057c0128439020a088403f804b014e07b417f80bc80ff15042b1407380e601fc065800501ae050c04f80d30196001406b81432a92009204fc0cb000a035c2788025007a2d2cadd8130812b009c0d5407f80e6009401e8d7d004a01fc00280f702860352039c0952452) (ReplayFast.packedGroup 6 0xb430a849b007e00d410180132996240c05980c7010a358c3c4402d8016007402e8045014e00040c1802d0c1e03da016c01d00a600241f4800b066601e40218f91026a09247c7817b017a290c2638f8a8013002c0078001001200cc00695a9005a17e430a929b02921d843ae879b1cfa035421084b9007900b6004803300d20034000818307d2012c024802d00a200e2016c017001200cc0348369005a0efc01b402d80660024034800d005a00cc00680092b5201a400083f106d2002c2cf86c5048a28cc38f86530f8628d43a68691109a0372028c2f907561e240c281890bee03bc030403980720032025c00d055a0ac45174049965e0032016c007005a2cba019c05d009e046c02280090002060c019804902a6012cab4805a80970174027806500c601da019c0a700a60be4019804b01c6019403b404b80ba013c08d95688093012402e804f02360114053800900a6003c0008183169e02c4ab48033808a017437284690065012602286250606012405d8153011a031c06d40498606002c361862700ba013c022800103060fa40c083b5017e05a201cca230566296a01bc00d14620acc555403380ba046c01b400987d2002c00482ff0096014c0008183003a017405380870236009c0198037815e0012019c04b02920174027811b000e003c0c1803f2ad20384259886f118e3e7a013c05d009e003ca8e944d011d0026007861502fe002200ec00125361d7473e8039012205649fb804e80130bfc3628a3702a60022005c001001e4fcc0c1808a8013002ca7b400580ba03d40c94001803a00240198017001e01bc6dd8fc1000a3b540a180370fa61f94024805d0002013c02180268093005c7e085211b76001476a814300724f944fc83fd1f3a12cc075819d01be272c41484e5140100de3ac87ed22fa12cc8a2805d013e032c02780df00ca0482019c017001e007403780091b76014c09c8155000a54e47c980330eb23d4cac18f4500ba032c054804f00ca039a019c017001e01bc76a8f932a7203e2013c1590e6a3e72004c01d07d20024013805d009e06540aa80298196017408d80a702be0004021817b01960194022805d009e14d45a58053001e183c19980e701520d340c38827118a1d12013c01d001214d41f480d68013007429a806f001e0fa401380330011008e2908f9e802314847d04009803a14d41f48009036204048a2802300f500261f4801d001e01bc5a58535005205640138025027205548a282470eb21dc401b80091da23e448a983710101002600e800f00de2d2c1f48535004e00a40ac813902aa00941238037007213bc00481331d85002600e800f00de2d2c1f48535004e00a40ac813902aa009412391450eb200dc3af90110eba39f401c8d9d0012004402485391f11012600e806f169604e48a2875d1cfa00940aa82470c1e02f452482b3214100de0128fa11d9a025c7c74029804e00e401280a1035e013c12381410202014443a809c804f009c3ec4023803a01bc012886700722d2c00783e9041e0ab43c4809d0c1e3e9c3ac8fa929923e7a00ec105289e007200fcf1b1ade35ac02c8f1480373c9400bc6ed0036090403f8007286a005c076801b00aa005c01180a6802f0034376801b014a01fc00b80550052007c07980f080531bb400d80a500fe015407e401780fe006c1208017000e50d40368049023600da011c07f003609043768007286a029405b80c303f1005e00d824100fe1bb400394350aba02940148023002e0794024804f032602dc02b807502ba065c09e80fe80af1bb4837805680531bb400d8007014a01fc120943500ca1a1c0c9805d019e0d140fc402380fe006c1208007286a026437680290326008c870882900ce053419e807d018219dc06140678dda029402bc07f03f100a600d80070aae15740338325036e00d40148057126a04da03fc01b0112010400d80570d5a01fc12384b91692034203fc6ad0a6201040a484b925d6455a02bc01b00ab01bc0444037809601fa019c1431d9d006e041810b0dda05340a7803700de003c05580550b3e4d3402b801b072a05ac01986790cf6353c0a1886c8067102c0a68053001e044c0328137033600b406f87d7009619a45a7401b829e03040198aa7068e00140a0801a80af0e9405e40558dda05340a780ab00de003c04a83a5032e057402a849d00ae05da04ac6ed029a053c0558053012a066c1a3811f009e04dc074802306520e9c1ca812f022d0256037800f01be025411a910f093a3e9c2dd80c8815705340d2819f02ca096c027408381061bb405281f9006e1bb4052808300de009405580b915da03142b78a33056629da062c6ed017202942b787090de229e205cc6270c561bb405280b915062a1437a8a6a8173003c084868d009204f418884f9017102ae376868481071bb49d086ed006e042c04181c120b20e7408880c5014e171405581790bc605f2062c0370dda042c04181c120b20e74088800f0b8a01bc7d380ab0bf21ab401281790b0216c440d87632269020e3768115070500de041810b0dda031429b852d023200dc006810f14e100de3768537006e03ec4004119a0b21272087c00f289e0582062c083018a042a07dc04501f5031608786ed0a6e003c43f80c50cb61a24414906d07620e7418980df04b605a425484c2806f0174053811b006d)) (q (ReplayFast.packedGroup 4 0x68278000803f008c00b801b048a147c0a4800121d21dfa00dc0171696041400b8009169600ac00f4017802e4fcc00d402382b2004a010c27b001d0056006811a80270034027400f8012029a006c05d00130034039800900d644d401a93e1007100360068015001e002452e8104801f005400d8021001201bc09e8039001e00bc27788d30286000c009401b803601bc00b4015801200543bf90ff226900562978103002a00ca007c00f0045004600780108097003c0a04049801e108201fc05300e100f602981628077014c0a340018002063a01cc00f1f3d00d60078f96806700040c8402f801e3b3a00bc00f002e3eaa00ec00f1b61004e0078f848017003c79e4009801a0394004800b0002003c0518f0a8017003c00b8b4b00de3eaa004c001020e01bc0518f20800300040c18009003a002c1f58013008a0174019802f007e00d2019c025019a0994a7d402f805e00740228009005a038c01c803301b500e600e802f005a038c05382030002060c004800b07d6004c02e804f02360114029800f02ae048c046810d1246013407080ad046a2c144274037805e00ec019d1fb23e900b602280b3018d004e02e804f008a029c007803f006a080c00994cb120602cc04980c68017007402e804f008a029c004800b001e00040c183e9026a) (q (ReplayFast.packedGroup 3 0x3bb2003c2470036001c00d8041013a1d7c80884b927fa1d4402f854f01a5004604680028017000c006813c8007002400b801d00de14d4001813901b2012a001c01d0026002c00d8009002e01bc00880028017002400b8013003a01bc010800b0a42000e00180cb013e019401140218042007403780250fe223a2011c1730051007600d801d0cc2007e02481050003008c29780010135007601594588027003c0098021001200cc00f802b008e0074017803f09e2010c01a842d016a00e2019c02b00de198447d402b8036001a00fc01b000e006c083801b00de081c47d401b802e008c00f80250036091428f814925da) (ReplayFast.packedGroup 2 0x540088003001e002400d800b002e000402380bb010e00ec01e86250c5e19e400280270da2183c018873c8003000409c80090006003402286e508d2000c008800d0012002c00a80450dca02ec016801901c64b4c01b40018002006c005801e8003001c00d800b25961d7c808800109724ff43a88f1d0a9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30108 : (runProg 6 (evenMask 217) (s30108,get4 s30108 0) p30108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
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
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h46 h52 h72 h74 h85 h102 h103 h104 h108 h110 h111 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s30108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),(R (R Z4765 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1636,Z5432,Z1636,Z1636⟩,⟨Z2874,(R Z6774 u111 111),Z2874,Z2874⟩⟩,⟨⟨Z181,(R (R Z4006 u8 8) u72 72),Z181,Z181⟩,⟨Z1158,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z5678,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z3074 u52 52),Z7109,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨Z1351,Z5026,Z1351,Z1351⟩,⟨(R u46 Z2345 46),Z5986,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3275,Z7435,Z3275,Z3275⟩⟩,⟨⟨(R Z776 u111 111),Z4594,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1512,Z5162,Z1512,Z1512⟩,⟨Z2700,(R (R Z6386 u52 52) u116 116),Z2700,Z2700⟩,⟨Z3472,Z7685,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,(R (R Z4785 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1655,Z5478,Z1655,Z1655⟩,⟨(R u57 Z2923 57),Z6820,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4038 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1201,(R (R Z4886 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u57 Z2067 57),Z5751,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3142 121),(R (R Z7167 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4352,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1389 91),Z5077,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6028,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3297,(R (R Z7483 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨Z815,Z4668,Z815,Z815⟩,⟨Z1538,Z5189,Z1538,Z1538⟩,⟨Z2754,(R (R Z6518 u52 52) u116 116),Z2754,Z2754⟩,⟨Z3568,(R Z7760 u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3868,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1095,(R (R Z4804 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1752,Z5507,Z1752,Z1752⟩,⟨(R u121 Z2944 121),(R (R Z6852 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1229,Z4919,Z1229,Z1229⟩,⟨(R u74 Z2163 74),Z5812,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z3195,Z7342,Z3195,Z3195⟩⟩,⟨⟨(R u6 Z679 6),Z4444,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1423 91),Z5097,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2519 121),(R (R Z6156 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3314,Z7528,Z3314,Z3314⟩⟩,⟨⟨Z896,Z4722,Z896,Z896⟩,⟨(R u27 Z1554 27),Z5326,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2790,Z6592,Z2790,Z2790⟩,⟨Z3616,(R (R (R Z7845 u52 52) u111 111) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3975 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u6 Z1112 6),(R (R Z4838 u8 8) u72 72),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R Z1813 u103 103),Z5584,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2976 121),Z7059,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4180,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4966,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2235 44),Z5857,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3252,(R Z7390 u111 111),Z3252,Z3252⟩⟩,⟨⟨Z733,Z4538,Z733,Z733⟩,⟨(R Z1495 u85 85),Z5127,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2587,Z6306,Z2587,Z2587⟩,⟨Z3378,Z7643,Z3378,Z3378⟩⟩,⟨⟨Z926,(R (R Z4748 u8 8) u72 72),Z926,Z926⟩,⟨(R u91 Z1592 91),Z5388,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2831,(R (R Z6697 u52 52) u116 116),Z2831,Z2831⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),(R (R Z4769 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1643,Z5443,Z1643,Z1643⟩,⟨Z2887,Z6778,Z2887,Z2887⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4014 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1181,(R (R Z4869 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u37 Z1969 37),Z5705,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z3101 u108 108),Z7117,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z596,Z4304,Z596,Z596⟩,⟨(R u27 Z1371 27),Z5035,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6010 u111 111),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3279,(R Z7448 u111 111),Z3279,Z3279⟩⟩,⟨⟨Z789,Z4614,Z789,Z789⟩,⟨Z1517,Z5171,Z1517,Z1517⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6392,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3512,Z7695,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z4790 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1659,Z5483,Z1659,Z1659⟩,⟨(R u121 Z2932 121),Z6827,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z343,(R (R Z4044 u8 8) u72 72),Z343,Z343⟩,⟨Z1208,(R (R Z4896 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u121 Z2100 121),(R Z5765 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3150 121),Z7295,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z656,Z4362,Z656,Z656⟩,⟨(R u91 Z1393 91),Z5083,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),Z6113,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3302,Z7502,Z3302,Z3302⟩⟩,⟨⟨(R Z824 u72 72),Z4684,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1542,Z5214,Z1542,Z1542⟩,⟨Z2768,Z6536,Z2768,Z2768⟩,⟨Z3575,(R (R Z7764 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1099 21),(R (R Z4809 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1760 u102 102),Z5518,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2948 57),(R (R (R Z6874 u52 52) u111 111) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4150 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1236,Z4932,Z1236,Z1236⟩,⟨(R u44 Z2179 44),Z5816,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z3205 u110 110),Z7351,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u46 (R u6 Z686 6) 46),Z4464,(R u46 (R u6 Z686 6) 46),(R u46 (R u6 Z686 6) 46)⟩,⟨(R u91 Z1427 91),Z5101,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2532 121),Z6248,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3322,Z7536,Z3322,Z3322⟩⟩,⟨⟨Z906,Z4732,Z906,Z906⟩,⟨(R u27 Z1564 27),Z5338,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2800 u102 102),(R (R (R Z6676 u52 52) u111 111) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3633,(R (R Z7851 u52 52) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3980 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R (R Z4847 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨(R u121 Z2980 121),Z7070,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4222,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4971,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5870,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R Z3262 u111 111),Z7397,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z751,Z4546,Z751,Z751⟩,⟨Z1500,Z5132,Z1500,Z1500⟩,⟨(R Z2591 u116 116),(R Z6332 u111 111),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3385,Z7650,Z3385,Z3385⟩⟩,⟨⟨Z931,(R (R Z4753 u8 8) u72 72),Z931,Z931⟩,⟨Z1606,Z5401,Z1606,Z1606⟩,⟨Z2841,Z6734,Z2841,Z2841⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1001,(R (R Z4775 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1647,Z5458,Z1647,Z1647⟩,⟨Z2894,Z6794,Z2894,Z2894⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4020 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1193,(R (R Z4874 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z5734,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z3106 57),(R Z7132 u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z608,Z4316,Z608,Z608⟩,⟨(R u91 Z1380 91),Z5065,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,Z6018,Z2389,Z2389⟩,⟨Z3283,Z7452,Z3283,Z3283⟩⟩,⟨⟨(R Z802 u8 8),Z4634,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1524,Z5177,Z1524,Z1524⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6477 u52 52) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3522,(R (R Z7727 u52 52) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u116 116),(R (R Z4796 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5487,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2936 121),(R (R Z6835 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4084 u36 36),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1216,(R (R Z4901 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2112,Z5789,Z2112,Z2112⟩,⟨(R u46 Z3172 46),Z7308,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z666,Z4380,Z666,Z666⟩,⟨(R u27 Z1398 27),Z5088,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2451 46),Z6126,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3306,Z7509,Z3306,Z3306⟩⟩,⟨⟨(R Z829 u72 72),Z4704,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1546,Z5281,Z1546,Z1546⟩,⟨(R Z2777 u38 38),(R (R Z6556 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3593,(R Z7789 u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4815 u8 8) u72 72),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R Z1786 u36 36),Z5530,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u57 Z2952 57),(R (R Z6878 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4158,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1245,Z4943,Z1245,Z1245⟩,⟨(R Z2220 u108 108),Z5837,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3209 u110 110),Z7359,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z700,Z4500,Z700,Z700⟩,⟨Z1446,Z5108,Z1446,Z1446⟩,⟨(R Z2562 u52 52),Z6258,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3351,(R Z7559 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z913,(R (R Z4738 u8 8) u72 72),Z913,Z913⟩,⟨(R u27 Z1571 27),Z5361,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2805 u102 102),(R Z6684 u111 111),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3641⟩⟩,⟨⟨⟨Z141,(R (R Z3990 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1143 u85 85),(R (R Z4852 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1879 37),Z5639,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7081,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4254,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5942,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3266,Z7408,Z3266,Z3266⟩⟩,⟨⟨Z758,(R Z4560 u36 36),Z758,Z758⟩,⟨Z1504,Z5137,Z1504,Z1504⟩,⟨(R Z2616 u52 52),(R (R Z6336 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3441,Z7658,Z3441,Z3441⟩⟩,⟨⟨Z935,(R (R Z4757 u8 8) u72 72),Z935,Z935⟩,⟨Z1623,Z5415,Z1623,Z1623⟩,⟨(R Z2855 u103 103),(R (R Z6744 u52 52) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1014 u52 52),(R (R Z4781 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1651,(R Z5471 u36 36),Z1651,Z1651⟩,⟨(R u104 Z2901 104),(R (R Z6802 u52 52) u116 116),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),(R (R Z4879 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5744,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z3132 121),(R Z7140 u111 111),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z631,Z4328,Z631,Z631⟩,⟨(R u91 Z1384 91),Z5072,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z6022,Z2404,Z2404⟩,⟨Z3292,Z7459,Z3292,Z3292⟩⟩,⟨⟨Z807,Z4652,Z807,Z807⟩,⟨Z1530,Z5184,Z1530,Z1530⟩,⟨(R u101 Z2738 101),Z6484,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3546,Z7738,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3860,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4800 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R u121 Z2940 121),Z6845,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4108,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1224 u8 8),Z4907,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 (R u44 Z2128 44) 46),Z5805,(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,⟨Z3180,Z7334,Z3180,Z3180⟩⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨(R u27 Z1403 27),(R Z5092 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2490 57),Z6132,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3310,Z7519,Z3310,Z3310⟩⟩,⟨⟨(R u65 Z866 65),Z4714,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,Z5312,Z1550,Z1550⟩,⟨Z2781,Z6566,Z2781,Z2781⟩,⟨Z3604,(R (R Z7793 u52 52) u116 116),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,(R (R Z4833 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1799,Z5574,Z1799,Z1799⟩,⟨(R u57 Z2956 57),Z6882,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4164,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1251 u72 72),Z4960,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2227 44),Z5850,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3233,(R (R Z7366 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨Z724,Z4518,Z724,Z724⟩,⟨Z1470,Z5113,Z1470,Z1470⟩,⟨Z2577,Z6281,Z2577,Z2577⟩,⟨Z3372,Z7633,Z3372,Z3372⟩⟩,⟨⟨Z920,(R (R Z4743 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1585 91),Z5383,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2815,(R (R Z6691 u52 52) u116 116),Z2815,Z2815⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z3998 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1147 u70 70),(R (R Z4858 u8 8) u72 72),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1885 37),(R Z5663 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7091 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4264,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1345 74),(R Z5014 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2325 u110 110) u111 111),Z5972,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨Z3270,(R Z7429 u111 111),Z3270,Z3270⟩⟩,⟨⟨(R Z772 u111 111),(R Z4580 u36 36),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1508,(R Z5151 u36 36),Z1508,Z1508⟩,⟨(R Z2642 u116 116),Z6362,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3449,(R Z7681 u111 111),Z3449,Z3449⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4761 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1629,Z5425,Z1629,Z1629⟩,⟨Z2859,Z6764,Z2859,Z2859⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z973 91),(R (R Z4766 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1640,Z5436,Z1640,Z1640⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z6775 u52 52) u116 116),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z183,(R (R Z4008 u8 8) u72 72),Z183,Z183⟩,⟨(R u21 Z1164 21),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1902 101),Z5699,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3091,(R Z7113 u111 111),Z3091,Z3091⟩⟩,⟨⟨(R u44 Z583 44),Z4296,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u74 Z1352 74),Z5028,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 Z2348 46),Z5990,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3276,(R (R Z7440 u52 52) u116 116),Z3276,Z3276⟩⟩,⟨⟨Z777,Z4596,Z777,Z777⟩,⟨Z1513,Z5163,Z1513,Z1513⟩,⟨(R u37 Z2703 37),(R (R Z6387 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3491,Z7688,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,(R (R Z4786 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1656,Z5479,Z1656,Z1656⟩,⟨(R u57 Z2929 57),(R Z6824 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4039 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1202,(R (R Z4887 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2086,Z5752,Z2086,Z2086⟩,⟨(R u121 Z3143 121),(R (R Z7168 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,Z4354,Z647,Z647⟩,⟨(R u91 Z1390 91),Z5079,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 Z2438 46),Z6105,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3299,(R (R Z7484 u52 52) u116 116),Z3299,Z3299⟩⟩,⟨⟨Z816,Z4670,Z816,Z816⟩,⟨Z1539,Z5190,Z1539,Z1539⟩,⟨Z2755,(R (R Z6520 u52 52) u116 116),Z2755,Z2755⟩,⟨Z3570,(R Z7761 u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1096 21),(R (R Z4805 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1753,Z5508,Z1753,Z1753⟩,⟨(R u121 Z2945 121),Z6853,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4132,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1231,Z4920,Z1231,Z1231⟩,⟨(R (R Z2164 u108 108) u110 110),Z5813,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨Z3197,Z7343,Z3197,Z3197⟩⟩,⟨⟨(R u46 (R u6 Z680 6) 46),Z4448,(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,⟨(R u91 Z1424 91),Z5098,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2523 121),Z6166,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3315,Z7529,Z3315,Z3315⟩⟩,⟨⟨Z898,Z4724,Z898,Z898⟩,⟨(R u27 Z1558 27),Z5327,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2792,Z6594,Z2792,Z2792⟩,⟨Z3619,(R Z7846 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3976 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u6 Z1114 6),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R Z1814 u103 103),Z5586,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2977 121),(R Z7063 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4182,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4967,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2236 44),Z5861,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3258 u111 111),(R (R Z7392 u52 52) u116 116),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z737,Z4540,Z737,Z737⟩,⟨Z1496,(R Z5128 u36 36),Z1496,Z1496⟩,⟨(R Z2588 u116 116),Z6308,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3380,(R Z7647 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z927,(R (R Z4750 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1596 91),Z5389,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2836,(R (R Z6698 u52 52) u116 116),Z2836,Z2836⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R (R Z4770 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1644,Z5445,Z1644,Z1644⟩,⟨(R u104 Z2888 104),Z6779,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4016 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1182,(R (R Z4871 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z5706,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7118,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z602 74),Z4308,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1377 27),Z5039,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6012 u111 111),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3280,(R (R Z7449 u52 52) u116 116),Z3280,Z3280⟩⟩,⟨⟨(R Z799 u8 8),Z4616,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1518,Z5172,Z1518,Z1518⟩,⟨(R u37 Z2712 37),Z6456,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3517,(R (R Z7701 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1036,(R (R Z4791 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5484,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2933 121),Z6829,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4046 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1210,(R (R Z4898 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u121 Z2102 121),(R Z5767 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3155,Z7296,Z3155,Z3155⟩⟩,⟨⟨Z657,Z4364,Z657,Z657⟩,⟨Z1394,Z5084,Z1394,Z1394⟩,⟨Z2445,Z6115,Z2445,Z2445⟩,⟨Z3303,Z7503,Z3303,Z3303⟩⟩,⟨⟨(R Z825 u72 72),Z4688,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1543,Z5215,Z1543,Z1543⟩,⟨Z2771,(R Z6550 u111 111),Z2771,Z2771⟩,⟨Z3579,(R (R Z7765 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3877,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1100 21),(R (R Z4810 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1761 u102 102),Z5519,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2949 57),(R Z6875 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4152 u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1238,Z4933,Z1238,Z1238⟩,⟨Z2211,Z5820,Z2211,Z2211⟩,⟨Z3206,Z7353,Z3206,Z3206⟩⟩,⟨⟨(R u46 Z687 46),Z4468,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1428 91),Z5103,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2537,Z6252,Z2537,Z2537⟩,⟨Z3326,Z7537,Z3326,Z3326⟩⟩,⟨⟨Z908,(R (R Z4733 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1565 27),Z5339,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2802 u102 102),(R Z6677 u111 111),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3982 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1136,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1136,Z1136⟩,⟨(R u104 Z1851 104),Z5601,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2981 121),Z7071,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4226,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4976,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5871,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R Z3263 u111 111),Z7402,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z752,Z4548,Z752,Z752⟩,⟨Z1501,Z5134,Z1501,Z1501⟩,⟨Z2592,(R (R Z6333 u52 52) u116 116),Z2592,Z2592⟩,⟨Z3386,(R Z7655 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z932,(R (R Z4754 u8 8) u72 72),Z932,Z932⟩,⟨Z1620,Z5402,Z1620,Z1620⟩,⟨Z2845,Z6736,Z2845,Z2845⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3810,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1003,(R (R Z4776 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1648,Z5461,Z1648,Z1648⟩,⟨(R u104 Z2895 104),Z6795,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4022 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,(R (R Z4875 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z5735,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z3112 57),(R (R Z7133 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4320,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1381 91),Z5066,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,Z6019,Z2392,Z2392⟩,⟨Z3284,(R Z7456 u111 111),Z3284,Z3284⟩⟩,⟨⟨(R Z803 u8 8),Z4636,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1527,Z5180,Z1527,Z1527⟩,⟨(R u101 Z2729 101),(R (R Z6478 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3524,(R (R Z7729 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1040 u116 116),(R (R Z4797 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5491,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2937 121),Z6837,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4088,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1219,(R (R Z4902 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2117,Z5793,Z2117,Z2117⟩,⟨Z3173,(R (R Z7316 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z668,Z4406,Z668,Z668⟩,⟨(R u27 Z1399 27),Z5089,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2454 44),Z6129,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3307,Z7510,Z3307,Z3307⟩⟩,⟨⟨Z830,Z4708,Z830,Z830⟩,⟨Z1547,Z5283,Z1547,Z1547⟩,⟨(R Z2778 u38 38),Z6558,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3596,(R Z7790 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),(R (R Z4822 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1787 u36 36),Z5536,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2953 57),(R (R Z6879 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z500 74),Z4160,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1248 u72 72),Z4957,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2221 u108 108) u111 111),Z5841,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R Z3210 u110 110),Z7360,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u74 Z703 74),Z4506,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨(R Z2563 u52 52),(R Z6274 u111 111),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3352,(R (R Z7561 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z914,(R (R Z4740 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1572 27),Z5366,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2806,(R Z6688 u111 111),Z2806,Z2806⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3992 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z4855 u8 8) u72 72),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1880 37),Z5647,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7085,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4256,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1329,Z5008,Z1329,Z1329⟩,⟨(R u37 Z2291 37),Z5958,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3267,Z7409,Z3267,Z3267⟩⟩,⟨⟨Z761,(R Z4568 u36 36),Z761,Z761⟩,⟨Z1505,Z5144,Z1505,Z1505⟩,⟨Z2632,Z6340,Z2632,Z2632⟩,⟨Z3443,(R (R (R Z7678 u52 52) u111 111) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z936,(R (R (R Z4758 u8 8) u36 36) u72 72),Z936,Z936⟩,⟨Z1626,Z5417,Z1626,Z1626⟩,⟨(R Z2856 u103 103),Z6745,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1015 u52 52),(R (R Z4782 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1652,Z5473,Z1652,Z1652⟩,⟨(R u104 Z2905 104),Z6804,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z4032 u8 8) u72 72),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z4880 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5747,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z3136 121),(R (R Z7141 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4330 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1385 91),Z5073,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2405,Z6023,Z2405,Z2405⟩,⟨Z3293,(R (R (R Z7479 u52 52) u111 111) u116 116),Z3293,Z3293⟩⟩,⟨⟨Z809,Z4660,Z809,Z809⟩,⟨Z1534,Z5185,Z1534,Z1534⟩,⟨(R u101 Z2740 101),Z6488,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3550,Z7739,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4801 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5496,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2941 121),Z6846,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4112,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1225 u8 8),Z4910,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 (R u44 Z2129 44) 46),Z5808,(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨Z3186,(R Z7338 u111 111),Z3186,Z3186⟩⟩,⟨⟨(R u6 Z673 6),Z4420,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u27 Z1404 27),Z5093,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2499 57),(R (R Z6153 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3311,Z7522,Z3311,Z3311⟩⟩,⟨⟨(R Z878 u85 85),Z4716,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1551,Z5313,Z1551,Z1551⟩,⟨Z2783,Z6568,Z2783,Z2783⟩,⟨Z3613,Z7794,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3891,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u6 Z1109 6),(R (R Z4834 u8 8) u72 72),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1801,Z5576,Z1801,Z1801⟩,⟨(R u121 Z2973 121),Z6883,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4174,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1252 u72 72),Z4962,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2229 44),Z5851,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3234,Z7367,Z3234,Z3234⟩⟩,⟨⟨Z726,Z4528,Z726,Z726⟩,⟨Z1476,Z5115,Z1476,Z1476⟩,⟨Z2584,Z6283,Z2584,Z2584⟩,⟨Z3373,(R Z7638 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z922,(R (R Z4744 u8 8) u72 72),Z922,Z922⟩,⟨(R u91 Z1586 91),Z5385,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2824,(R (R Z6692 u52 52) u116 116),Z2824,Z2824⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4000 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1148,Z1148⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5670 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7094,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4272,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1347 74),(R Z5018 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u46 Z2339 46),Z5973,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3271,(R (R Z7430 u52 52) u116 116),Z3271,Z3271⟩⟩,⟨⟨(R Z773 u111 111),(R Z4584 u36 36),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1509,(R Z5153 u36 36),Z1509,Z1509⟩,⟨(R Z2644 u116 116),(R Z6382 u111 111),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3463,(R (R Z7682 u52 52) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4762 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1631,Z5428,Z1631,Z1631⟩,⟨Z2861,Z6767,Z2861,Z2861⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z977 91),(R (R Z4767 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1641,Z5441,Z1641,Z1641⟩,⟨(R Z2881 u52 52),Z6776,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z187,(R (R (R Z4010 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨Z1167,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1903 101),Z5700,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7114 u52 52) u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z592 74),Z4298,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u74 Z1353 74),Z5029,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z5994,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3277,Z7442,Z3277,Z3277⟩⟩,⟨⟨Z780,Z4608,Z780,Z780⟩,⟨Z1514,Z5165,Z1514,Z1514⟩,⟨(R u37 Z2706 37),(R (R Z6388 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3495,(R (R Z7693 u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,(R (R Z4788 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1657,Z5480,Z1657,Z1657⟩,⟨(R u121 Z2930 121),(R (R Z6825 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4040 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1205,(R (R Z4888 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u121 Z2093 121),(R Z5757 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3144 121),(R (R Z7169 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z648,Z4356,Z648,Z648⟩,⟨(R u91 Z1391 91),Z5081,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2439 46),Z6107,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3300,(R (R Z7485 u52 52) u116 116),Z3300,Z3300⟩⟩,⟨⟨Z819,Z4672,Z819,Z819⟩,⟨Z1540,Z5191,Z1540,Z1540⟩,⟨Z2764,Z6524,Z2764,Z2764⟩,⟨Z3572,(R Z7762 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3874,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1097 21),(R (R Z4806 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1754,Z5509,Z1754,Z1754⟩,⟨Z2946,Z6854,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z489 74),Z4142,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1232,Z4925,Z1232,Z1232⟩,⟨Z2170,Z5814,Z2170,Z2170⟩,⟨Z3199,(R (R Z7349 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u46 Z681 46),Z4456,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1425 91),Z5099,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2525 121),Z6238,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3316,Z7530,Z3316,Z3316⟩⟩,⟨⟨Z901,Z4728,Z901,Z901⟩,⟨(R u27 Z1559 27),Z5331,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2794,Z6596,Z2794,Z2794⟩,⟨Z3620,(R (R Z7849 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3978 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u6 Z1115 6),(R (R Z4842 u8 8) u72 72),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R Z1817 u103 103),Z5587,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2978 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4184,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4968,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2239 44),Z5866,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3259,(R (R Z7393 u52 52) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z739,Z4542,Z739,Z739⟩,⟨(R Z1498 u85 85),Z5129,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2589 u116 116),Z6310,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3382,(R (R Z7648 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z929,(R (R Z4751 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1597 91),Z5394,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2837,(R (R Z6699 u52 52) u116 116),Z2837,Z2837⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z985,(R (R Z4773 u8 8) u72 72),Z985,Z985⟩,⟨Z1645,Z5452,Z1645,Z1645⟩,⟨Z2889,Z6784,Z2889,Z2889⟩⟩,⟨⟨Z191,(R (R Z4018 u8 8) u72 72),Z191,Z191⟩,⟨Z1183,(R (R Z4872 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z5707,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7124 u52 52) u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z603 74),Z4312,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1378 91),Z5055,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6014 u52 52) u116 116),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3281,Z7450,Z3281,Z3281⟩⟩,⟨⟨Z800,Z4622,Z800,Z800⟩,⟨Z1519,Z5175,Z1519,Z1519⟩,⟨(R u37 Z2714 37),Z6460,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3519,Z7703,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1037 u116 116),(R (R Z4792 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5485,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2934 121),Z6830,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4048 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1212,(R (R Z4899 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u121 Z2106 121),(R Z5771 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3158,(R (R Z7303 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z660,Z4368,Z660,Z660⟩,⟨(R u27 Z1395 27),Z5086,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6121,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3304,(R Z7507 u111 111),Z3304,Z3304⟩⟩,⟨⟨(R Z827 u72 72),Z4696,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1544,Z5221,Z1544,Z1544⟩,⟨(R Z2774 u38 38),(R Z6552 u111 111),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,(R (R (R Z7787 u52 52) u111 111) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3879,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 (R u6 Z1101 6) 21),(R (R Z4811 u8 8) u72 72),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R Z1763 u102 102),Z5521,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2950 57),(R Z6876 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4154,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1240,Z4936,Z1240,Z1240⟩,⟨(R (R Z2217 u108 108) u111 111),Z5822,(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨(R Z3207 u110 110),(R Z7357 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u46 (R u6 Z691 6) 46),(R Z4476 u36 36),(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨(R u91 Z1429 91),Z5104,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,Z6254,Z2541,Z2541⟩,⟨Z3339,(R (R (R Z7557 u52 52) u111 111) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z910,(R (R Z4735 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1566 27),Z5348,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2803 u102 102),(R Z6680 u111 111),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3986 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R Z4850 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u104 Z1857 104),Z5606,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2982 121),Z7072,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4240,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5001,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,Z5872,Z2276,Z2276⟩,⟨Z3264,(R Z7406 u111 111),Z3264,Z3264⟩⟩,⟨⟨Z753,Z4552,Z753,Z753⟩,⟨Z1502,Z5135,Z1502,Z1502⟩,⟨(R Z2593 u116 116),(R (R Z6334 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3388,(R (R Z7656 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z933,(R (R Z4755 u8 8) u72 72),Z933,Z933⟩,⟨Z1621,Z5412,Z1621,Z1621⟩,⟨Z2850,Z6737,Z2850,Z2850⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3813,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1011 u52 52),(R (R Z4777 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1649,Z5462,Z1649,Z1649⟩,⟨(R u104 Z2899 104),Z6797,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4024 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),(R (R Z4876 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u104 Z2054 104),Z5736,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 Z3117 57),Z7134,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z618,Z4322,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5067,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2401,Z6020,Z2401,Z2401⟩,⟨Z3288,(R (R Z7457 u52 52) u116 116),Z3288,Z3288⟩⟩,⟨⟨Z804,Z4640,Z804,Z804⟩,⟨Z1528,Z5181,Z1528,Z1528⟩,⟨(R u101 Z2732 101),(R (R Z6479 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3525,(R Z7736 u111 111),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1041 u116 116),(R (R Z4798 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5492,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2938 121),(R Z6843 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,⟨(R Z1222 u8 8),(R (R Z4903 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 (R u44 Z2118 44) 46),Z5796,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u46 Z3174 46),Z7332,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z669,Z4408,Z669,Z669⟩,⟨(R u27 Z1401 27),Z5090,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2481 104),Z6130,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3308,Z7512,Z3308,Z3308⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4710,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1548,Z5305,Z1548,Z1548⟩,⟨(R Z2779 u38 38),Z6562,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3598,(R (R Z7791 u52 52) u116 116),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4826 u8 8) u72 72),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R Z1788 u36 36),Z5540,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2954 57),(R (R Z6880 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4162,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1249,Z4958,Z1249,Z1249⟩,⟨(R u44 Z2224 44),Z5847,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3211,Z7361,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z709 74),Z4512,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u21 Z1455 21),Z5111,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2573,(R Z6276 u111 111),Z2573,Z2573⟩,⟨Z3353,(R (R Z7562 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z916,(R (R (R Z4741 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨(R u91 Z1580 91),Z5371,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2811,(R (R Z6689 u52 52) u116 116),Z2811,Z2811⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z3994 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4856 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1882 37),Z5649,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7086,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4258,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1330 u10 10),Z5011,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2320 101),Z5966,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3268,Z7424,Z3268,Z3268⟩⟩,⟨⟨Z764,(R Z4572 u36 36),Z764,Z764⟩,⟨Z1506,Z5146,Z1506,Z1506⟩,⟨Z2639,Z6358,Z2639,Z2639⟩,⟨Z3446,(R Z7679 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4759 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1627,Z5420,Z1627,Z1627⟩,⟨(R Z2857 u103 103),Z6746,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R (R Z4783 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1653,Z5474,Z1653,Z1653⟩,⟨(R Z2907 u116 116),Z6805,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R Z4034 u8 8) u72 72),(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1199,(R (R Z4881 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5748,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z3137 121),Z7144,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4344,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1387 91),Z5074,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z6024,Z2406,Z2406⟩,⟨Z3294,(R Z7480 u111 111),Z3294,Z3294⟩⟩,⟨⟨Z810,Z4664,Z810,Z810⟩,⟨Z1535,Z5187,Z1535,Z1535⟩,⟨(R Z2748 u85 85),Z6492,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3563,Z7740,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4802 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5498,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2942 121),Z6847,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4122,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1227 u8 8),Z4916,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2131 44),Z5809,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z3188,(R (R Z7339 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z674,Z4428,Z674,Z674⟩,⟨(R u91 Z1421 91),Z5095,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2503 57),(R (R Z6154 u52 52) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3312,(R Z7526 u111 111),Z3312,Z3312⟩⟩,⟨⟨Z883,Z4719,Z883,Z883⟩,⟨Z1552,(R Z5317 u36 36),Z1552,Z1552⟩,⟨Z2784,(R (R Z6586 u52 52) u116 116),Z2784,Z2784⟩,⟨Z3614,(R (R (R Z7843 u52 52) u111 111) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3935 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1110,(R (R Z4836 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1811,Z5578,Z1811,Z1811⟩,⟨(R u121 Z2974 121),Z7056,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4176,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1253 u72 72),Z4963,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2230 44),Z5852,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3239,(R (R (R Z7388 u52 52) u111 111) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z728,Z4532,Z728,Z728⟩,⟨Z1483,Z5116,Z1483,Z1483⟩,⟨Z2585,Z6284,Z2585,Z2585⟩,⟨Z3375,(R (R Z7639 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z924,(R (R Z4746 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1590 91),Z5386,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2829,(R (R Z6694 u52 52) u116 116),Z2829,Z2829⟩,Z3661⟩⟩,⟨⟨⟨Z175,(R (R Z4002 u8 8) u72 72),Z175,Z175⟩,⟨(R u21 Z1151 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1898 101),Z5676,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7107,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4276 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1348,Z5021,Z1348,Z1348⟩,⟨(R u46 Z2341 46),Z5975,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3273,Z7431,Z3273,Z3273⟩⟩,⟨⟨(R Z774 u111 111),(R Z4588 u36 36),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1510,(R Z5155 u36 36),Z1510,Z1510⟩,⟨(R Z2645 u116 116),(R Z6384 u111 111),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3469,(R (R Z7683 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4763 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,Z5430,Z1634,Z1634⟩,⟨Z2863,Z6769,Z2863,Z2863⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z979 91),(R (R Z4768 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1642,Z5442,Z1642,Z1642⟩,⟨(R (R Z2884 u40 40) u52 52),Z6777,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1180,(R (R Z4868 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5703,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R Z3100 u116 116),Z7115,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z593 74),Z4300,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1355,Z5033,Z1355,Z1355⟩,⟨(R u46 (R Z2351 u38 38) 46),Z5996,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3278,Z7444,Z3278,Z3278⟩⟩,⟨⟨Z783,Z4610,Z783,Z783⟩,⟨Z1515,Z5169,Z1515,Z1515⟩,⟨(R u37 Z2708 37),Z6390,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3508,Z7694,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨Z1658,Z5481,Z1658,Z1658⟩,⟨(R u121 Z2931 121),Z6826,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4042 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1206,(R (R Z4895 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R Z5761 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3149 121),Z7293,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z654,Z4360,Z654,Z654⟩,⟨(R u91 Z1392 91),Z5082,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),Z6110,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3301,Z7486,Z3301,Z3301⟩⟩,⟨⟨Z822,Z4680,Z822,Z822⟩,⟨Z1541,Z5192,Z1541,Z1541⟩,⟨Z2766,Z6534,Z2766,Z2766⟩,⟨Z3574,(R (R Z7763 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R (R Z4807 u8 8) u72 72),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R Z1759 u102 102),Z5510,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2947 57),Z6855,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4144,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1234,Z4926,Z1234,Z1234⟩,⟨(R u44 Z2175 44),Z5815,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3202,Z7350,Z3202,Z3202⟩⟩,⟨⟨(R u6 Z685 6),Z4460,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u91 Z1426 91),Z5100,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2529 121),Z6240,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,(R (R Z7535 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z904,Z4730,Z904,Z904⟩,⟨(R u27 Z1560 27),Z5337,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2797,(R (R (R Z6674 u52 52) u111 111) u116 116),Z2797,Z2797⟩,⟨Z3632,(R (R Z7850 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3979 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,(R (R Z4846 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u104 Z1845 104),Z5594,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2979 121),Z7068,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4188,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4970,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2242 44),Z5869,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z3260 u111 111),(R (R Z7394 u52 52) u116 116),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z747,Z4544,Z747,Z747⟩,⟨(R Z1499 u85 85),Z5131,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2590 u116 116),Z6316,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3384,Z7649,Z3384,Z3384⟩⟩,⟨⟨Z930,(R (R Z4752 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1598 91),Z5400,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2839,(R (R Z6700 u52 52) u116 116),Z2839,Z2839⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R (R (R Z4774 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨Z1646,Z5457,Z1646,Z1646⟩,⟨(R u104 Z2893 104),(R (R Z6789 u52 52) u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4019 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1184,(R (R Z4873 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u37 Z1972 37),(R Z5715 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3105,Z7128,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z605 74),Z4314,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1379 91),Z5061,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R (R Z6016 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3282,Z7451,Z3282,Z3282⟩⟩,⟨⟨(R Z801 u8 8),Z4624,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1520,Z5176,Z1520,Z1520⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6476 u111 111),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3521,(R (R (R Z7723 u52 52) u111 111) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u116 116),(R (R Z4795 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5486,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2935 121),(R Z6834 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4050,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1214,(R (R Z4900 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u121 Z2109 121),(R Z5784 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3160,Z7304,Z3160,Z3160⟩⟩,⟨⟨Z665,Z4376,Z665,Z665⟩,⟨(R u27 Z1396 27),Z5087,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6123,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3305,(R (R Z7508 u52 52) u116 116),Z3305,Z3305⟩⟩,⟨⟨(R Z828 u72 72),Z4700,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1545,Z5233,Z1545,Z1545⟩,⟨(R Z2776 u38 38),(R (R Z6554 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3591,(R Z7788 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1102 21),(R (R Z4812 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨(R u57 Z2951 57),(R Z6877 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4156,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1242,Z4937,Z1242,Z1242⟩,⟨(R (R Z2219 u108 108) u111 111),Z5834,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R Z3208 u110 110),(R (R Z7358 u52 52) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u74 Z698 74),Z4478,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1430 91),Z5106,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2560,Z6256,Z2560,Z2560⟩,⟨Z3341,(R Z7558 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z911,(R (R Z4736 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1570 27),Z5354,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2804 u102 102),(R Z6682 u111 111),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3639⟩⟩,⟨⟨⟨Z139,(R (R Z3988 u8 8) u72 72),Z139,Z139⟩,⟨(R (R Z1142 u70 70) u85 85),(R (R Z4851 u8 8) u72 72),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5636,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2999,(R (R Z7078 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z544 91),Z4250,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5004,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z5939 u52 52) u116 116),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3265,(R (R Z7407 u52 52) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z755,(R Z4556 u36 36),Z755,Z755⟩,⟨Z1503,Z5136,Z1503,Z1503⟩,⟨Z2594,(R (R Z6335 u52 52) u116 116),Z2594,Z2594⟩,⟨Z3390,Z7657,Z3390,Z3390⟩⟩,⟨⟨Z934,(R (R Z4756 u8 8) u72 72),Z934,Z934⟩,⟨Z1622,Z5413,Z1622,Z1622⟩,⟨(R Z2853 u103 103),(R Z6743 u111 111),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1013 u52 52),(R (R Z4780 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1650,Z5463,Z1650,Z1650⟩,⟨Z2900,(R Z6801 u111 111),Z2900,Z2900⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R Z4026 u8 8) u72 72),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1196 u85 85),(R (R Z4878 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5737,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u57 Z3118 57),Z7135,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4324,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5069,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,Z6021,Z2403,Z2403⟩,⟨Z3291,Z7458,Z3291,Z3291⟩⟩,⟨⟨Z806,Z4646,Z806,Z806⟩,⟨Z1529,Z5182,Z1529,Z1529⟩,⟨(R u101 Z2734 101),(R (R Z6480 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3545,(R (R Z7737 u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R u21 Z1044 21),(R (R Z4799 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5493,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2939 121),(R (R Z6844 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4096,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1223,Z4904,Z1223,Z1223⟩,⟨(R u44 Z2119 44),Z5799,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u46 Z3178 46),Z7333,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z670,Z4412,Z670,Z670⟩,⟨(R u27 Z1402 27),Z5091,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2484 u108 108) u110 110) u111 111),Z6131,(R (R (R Z2484 u108 108) u110 110) u111 111),(R (R (R Z2484 u108 108) u110 110) u111 111)⟩,⟨Z3309,(R (R Z7518 u52 52) u116 116),Z3309,Z3309⟩⟩,⟨⟨(R u65 Z859 65),Z4712,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z5308,Z1549,Z1549⟩,⟨Z2780,Z6564,Z2780,Z2780⟩,⟨Z3603,(R (R Z7792 u52 52) u116 116),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u6 Z1107 6),(R (R Z4827 u8 8) u72 72),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1791,Z5556,Z1791,Z1791⟩,⟨(R u57 Z2955 57),Z6881,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4163,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1250 u72 72),Z4959,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2226 44),Z5848,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3219,(R Z7365 u111 111),Z3219,Z3219⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4516 u36 36),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u21 Z1467 21),Z5112,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2574,(R (R Z6280 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3359,(R (R Z7563 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z918,(R (R Z4742 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1584 91),Z5372,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2813,(R (R Z6690 u52 52) u116 116),Z2813,Z2813⟩,Z3645⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z3996 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1146 u70 70) u85 85),(R (R Z4857 u8 8) u72 72),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1883 37),Z5661,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7090 u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4260,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,(R Z5013 u36 36),Z1344,Z1344⟩,⟨(R u101 Z2322 101),Z5970,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3269,Z7425,Z3269,Z3269⟩⟩,⟨⟨Z771,(R Z4576 u36 36),Z771,Z771⟩,⟨Z1507,(R Z5150 u36 36),Z1507,Z1507⟩,⟨(R Z2641 u116 116),Z6360,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3447,(R Z7680 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4760 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1628,(R Z5421 u36 36),Z1628,Z1628⟩,⟨(R Z2858 u103 103),Z6747,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R (R Z4784 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1654,Z5476,Z1654,Z1654⟩,⟨(R u57 Z2915 57),Z6819,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z300,(R (R Z4036 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1200 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5750,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z3138 121),(R (R (R Z7163 u52 52) u111 111) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4348,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1388 91),Z5076,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z6026,Z2435,Z2435⟩,⟨Z3296,(R Z7481 u111 111),Z3296,Z3296⟩⟩,⟨⟨Z813,Z4666,Z813,Z813⟩,⟨Z1537,Z5188,Z1537,Z1537⟩,⟨Z2753,Z6494,Z2753,Z2753⟩,⟨Z3564,(R (R (R Z7759 u52 52) u111 111) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3866,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1737 u38 38),Z5506,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2943 121),(R Z6851 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1228,Z4917,Z1228,Z1228⟩,⟨(R u74 Z2152 74),Z5811,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z3193,Z7340,Z3193,Z3193⟩⟩,⟨⟨(R u46 Z675 46),(R Z4432 u36 36),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1422 91),Z5096,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2516 121),(R (R Z6155 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3313,(R (R Z7527 u52 52) u116 116),Z3313,Z3313⟩⟩,⟨⟨Z894,Z4720,Z894,Z894⟩,⟨Z1553,Z5318,Z1553,Z1553⟩,⟨Z2786,(R (R Z6588 u52 52) u116 116),Z2786,Z2786⟩,⟨Z3615,(R (R (R Z7844 u52 52) u111 111) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3974 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u6 Z1111 6),(R (R Z4837 u8 8) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R Z1812 u103 103),Z5579,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u121 Z2975 121),Z7058,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4178,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1254,Z4964,Z1254,Z1254⟩,⟨(R u44 Z2233 44),Z5854,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3246,(R Z7389 u111 111),Z3246,Z3246⟩⟩,⟨⟨Z731,Z4536,Z731,Z731⟩,⟨(R Z1494 u85 85),Z5125,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2586,Z6286,Z2586,Z2586⟩,⟨Z3376,Z7640,Z3376,Z3376⟩⟩,⟨⟨Z925,(R (R Z4747 u8 8) u72 72),Z925,Z925⟩,⟨(R u91 Z1591 91),Z5387,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2830,(R (R Z6696 u52 52) u116 116),Z2830,Z2830⟩,Z3663⟩⟩,⟨⟨⟨Z176,(R (R Z4004 u8 8) u72 72),Z176,Z176⟩,⟨(R u21 Z1152 21),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1899 101),Z5677,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7108,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z560,Z4288,Z560,Z560⟩,⟨(R u74 Z1350 74),Z5022,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 Z2342 46),Z5984,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3274,Z7434,Z3274,Z3274⟩⟩,⟨⟨(R Z775 u111 111),Z4592,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1511,Z5159,Z1511,Z1511⟩,⟨Z2646,(R (R Z6385 u52 52) u116 116),Z2646,Z2646⟩,⟨Z3470,(R (R Z7684 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4764 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1635,Z5431,Z1635,Z1635⟩,⟨Z2868,Z6770,Z2868,Z2868⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30108 ok30108)
