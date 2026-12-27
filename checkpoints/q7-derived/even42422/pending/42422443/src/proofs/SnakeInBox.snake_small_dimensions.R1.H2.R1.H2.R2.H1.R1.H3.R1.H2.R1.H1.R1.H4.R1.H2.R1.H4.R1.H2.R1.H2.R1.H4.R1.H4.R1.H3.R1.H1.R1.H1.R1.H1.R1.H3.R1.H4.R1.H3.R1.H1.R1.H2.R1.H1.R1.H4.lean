import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 57349) (lf 57349)) (node (lf 125905424130211) (lf 9298276000423524368428) (lf 125905424130211) (lf 125905424130211)) (node (lf 128657491771530) (lf 9445426597056309575692) (lf 128657491771530) (lf 128657491771530)) (lf 8523833403)) (node (node (lf 110511187370117) (lf 117658213859356) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 806232303625043980) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709890977949) (lf 96766553096206) (lf 123709890977949) (lf 123709890977949)) (lf 17249050849)) (node (node (lf 14429708439) (lf 16644636792) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 1112518861339328548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 7315693605) (lf 9445525687243228184608) (lf 7315693605) (lf 7315693605)) (lf 3522875)) (node (node (lf 88521357615247) (lf 9371720695450234617886) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 7231763262812585050120) (lf 1564735) (lf 1564735)) (node (lf 17114718439) (lf 9445723865418042146884) (lf 17114718439) (lf 17114718439)) (lf 10201686040))) (node (node (node (lf 1138823) (lf 125357748936804) (lf 1138823) (lf 1138823)) (node (lf 6912598055) (lf 9150611976940543574062) (lf 6912598055) (lf 6912598055)) (node (lf 14832804051) (lf 8781388846397831544844) (lf 14832804051) (lf 14832804051)) (lf 14020102025499227619420)) (node (node (lf 85771370446980) (lf 138549069316126) (lf 85771370446980) (lf 85771370446980)) (node (lf 7449468943) (lf 1153057303689166860) (lf 7449468943) (lf 7449468943)) (node (lf 105785658228184424664186958) (lf 8707854072781503954958) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3260681)) (node (node (lf 32437673631771) (lf 136354743648356) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 1071953475719815216) (lf 1515577) (lf 1515577)) (node (lf 135255904018658) (lf 8781713116566119088160) (lf 135255904018658) (lf 135255904018658)) (lf 3260747)) (node (node (lf 8191210140627843104918) (lf 8265006128515753967656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 87970057289736) (lf 17114325167) (lf 17114325167)) (node (lf 2007267) (lf 8707863122861712195676) (lf 2007267) (lf 2007267)) (lf 14362894422))) (node (node (node (lf 4630618117) (lf 1117015862219309152) (lf 4630618117) (lf 4630618117)) (node (lf 3825541129) (lf 9371954913417183887446) (lf 3825541129) (lf 3825541129)) (node (lf 6510272537) (lf 122055186694156) (lf 6510272537) (lf 6510272537)) (lf 115457138711704186634616894)) (node (node (lf 1269907) (lf 98967589650476) (lf 1269907) (lf 1269907)) (node (lf 35737416605737) (lf 1062947927880466446) (lf 35737416605737) (lf 35737416605737)) (node (lf 1144036915530088606) (lf 8781442897289941483546) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3195163)) (node (node (lf 51129505521677) (lf 8265096191712208519192) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622825) (lf 16577822828) (lf 16711622825) (lf 16711622825)) (node (lf 8255299691) (lf 140748495257636) (lf 8255299691) (lf 8255299691)) (lf 3228009)) (node (node (lf 10625756967207516225560) (lf 9371972902526925963304) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17248559281) (lf 107761266884616) (lf 17248559281) (lf 17248559281)) (lf 8121131093) (lf 954870333587488792))) (node (node (node (lf 9597689991) (lf 92369177608216) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966160048162) (lf 1112485874110955528) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16846151899) (lf 7231817309306648477710) (lf 16846151899) (lf 16846151899)) (lf 70927023611969)) (node (node (lf 810733705035399300) (lf 102266661453876) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 483379) (lf 1112496870838009888) (lf 483379) (lf 483379)) (node (lf 15101321377) (lf 8781650062872800903194) (lf 15101321377) (lf 15101321377)) (lf 3440943)) (node (node (lf 14832378013) (lf 8265006121918684200988) (lf 14832378013) (lf 14832378013)) (node (lf 16980074669) (lf 1112519965682810988) (lf 16980074669) (lf 16980074669)) (node (lf 15906726117) (lf 140749300564016) (lf 15906726117) (lf 15906726117)) (lf 3252619)) (node (node (lf 1008911880453062808) (lf 1026930677746794540) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 954873085387358340) (lf 8781650052977196253192) (lf 954873085387358340) (lf 954873085387358340)) (lf 974951) (lf 864777999202385950)))) (node (node (node (node (lf 155655) (lf 1116999922052169780) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 900825490267832366) (lf 125905692598437) (lf 125905692598437)) (node (lf 1843401) (lf 87970325725196) (lf 1843401) (lf 1843401)) (lf 16980598971)) (node (node (lf 900812293645844612) (lf 136349911810076) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304007577741) (lf 1112485874379390988) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709890928797) (lf 8781442890692871716878) (lf 123709890928797) (lf 123709890928797)) (lf 17249018049)) (node (node (lf 1677910025) (lf 123159530176596) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 1112496871911751728) (lf 1515671) (lf 1515671)) (node (lf 130307497681061) (lf 8707745996286051516448) (lf 130307497681061) (lf 130307497681061)) (lf 3440961)) (node (node (lf 122606352326807) (lf 7822194198753371848744) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 8707502788712033533960) (lf 8523358271) (lf 8523358271)) (node (lf 1144045712696983726) (lf 9445795923012080205892) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 11543863340))) (node (node (node (lf 1204363) (lf 138551888470140) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 1117015866312949856) (lf 15503532199) (lf 15503532199)) (node (lf 16443482325) (lf 8117360102938608271372) (lf 16443482325) (lf 16443482325)) (lf 17249050869)) (node (node (lf 1215997190170861574) (lf 98967321215016) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403519221903) (lf 806234502782550030) (lf 131403519221903) (lf 131403519221903)) (node (lf 123710025195679) (lf 6051252716781923729434) (lf 123710025195679) (lf 123710025195679)) (lf 3195149)) (node (node (lf 10404369013426366930962) (lf 139654889193596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543129) (lf 1153018270221000752) (lf 4362543129) (lf 4362543129)) (node (lf 8121016421) (lf 8191147092427720228900) (lf 8121016421) (lf 8121016421)) (lf 3277145)) (node (node (lf 1318945) (lf 1035937876733116456) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568816) (lf 7231862342004387381256) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 2023651) (lf 9445804943405474496604) (lf 2023651) (lf 2023651)) (lf 15302418532))) (node (node (node (lf 11074084997) (lf 1144037459983581280) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 9298276029010826690656) (lf 101716705222821) (lf 101716705222821)) (node (lf 8120868889) (lf 8191345237617185357836) (lf 8120868889) (lf 8120868889)) (lf 140203773386943)) (node (node (lf 12147957907) (lf 116559775957036) (lf 12147957907) (lf 12147957907)) (node (lf 1369129474381430824) (lf 806234503587856410) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53332690051105) (lf 8191237158922709663770) (lf 53332690051105) (lf 53332690051105)) (lf 3178785)) (node (node (lf 121506840682651) (lf 8486511163792654336024) (lf 121506840682651) (lf 121506840682651)) (node (lf 8254873627) (lf 16577839214) (lf 8254873627) (lf 8254873627)) (node (lf 15906726115) (lf 9445723847825856102436) (lf 15906726115) (lf 15906726115)) (lf 3244397)) (node (node (lf 123705863954589) (lf 900815594528817196) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933327044768) (lf 8781532959386884407304) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7852564533) (lf 1008913529116033048))) (node (node (node (lf 11208351879) (lf 116558433779736) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 1112510063367127048) (lf 1417261) (lf 1417261)) (node (lf 9224371956933029675162) (lf 6493974567954688507918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926620958785)) (node (node (lf 954862087519223940) (lf 136351925076026) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1532083) (lf 1153009474127978528) (lf 1532083) (lf 1532083)) (node (lf 141302345474209) (lf 6493992592248802672672) (lf 141302345474209) (lf 141302345474209)) (lf 3309873)) (node (node (lf 14832345229) (lf 8412724189696705167388) (lf 14832345229) (lf 14832345229)) (node (lf 12953428125) (lf 5682227753418909384712) (lf 12953428125) (lf 12953428125)) (node (lf 130307900350637) (lf 9445723854422925869104) (lf 130307900350637) (lf 130307900350637)) (lf 3375485)) (node (node (lf 15235063971) (lf 9150539918246993887276) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 6493893502061884063756) (lf 13490495625) (lf 13490495625)) (lf 2023639) (lf 1116979578335592478)))) (node (node (node (node (lf 548883) (lf 1008913531800387648) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 1035937877135769646) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916691) (lf 8781370831999322030092) (lf 14295916691) (lf 14295916691)) (lf 16846250171)) (node (node (lf 1171595) (lf 94568603549726) (lf 1171595) (lf 1171595)) (node (lf 15906218125) (lf 16577036300) (lf 15906218125) (lf 15906218125)) (node (lf 1135030266232520860) (lf 8707745986390446866446) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3252619)) (node (node (lf 10268893321) (lf 123159664394326) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 16577331248) (lf 1466519) (lf 1466519)) (node (lf 130307497435301) (lf 129753110380576) (lf 130307497435301) (lf 130307497435301)) (lf 3195205)) (node (node (lf 87421577519247) (lf 9297933724652820332584) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 7231817306008113594376) (lf 12953575611) (lf 12953575611)) (node (lf 1958065) (lf 130856648556636) (lf 1958065) (lf 1958065)) (lf 12483387450))) (node (node (node (lf 1597587) (lf 1135023663659057236) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 1135043458961997944) (lf 15503581351) (lf 15503581351)) (node (lf 135254830145746) (lf 9445525676248111906828) (lf 135254830145746) (lf 135254830145746)) (lf 139104664527069)) (node (node (lf 9961593105864873598982) (lf 117659019165736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176731410598) (lf 1112485874513608718) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 140202699612375) (lf 90170288537626) (lf 140202699612375) (lf 140202699612375)) (lf 3326221)) (node (node (lf 8043492070650799079562) (lf 7895963151853741735960) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 990899682174271556) (lf 12953526453) (lf 12953526453)) (node (lf 197920146899044) (lf 8117450188125295378468) (lf 197920146899044) (lf 197920146899044)) (lf 3277149)) (node (node (lf 35736342749209) (lf 9150539916047970631720) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575585) (lf 8781388844198808289288) (lf 12953575585) (lf 12953575585)) (lf 2056403) (lf 16644595832))) (node (node (node (lf 13221601413) (lf 1135043454868357240) (lf 13221601413) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 135800021213210) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6376104027) (lf 8707863078881247084556) (lf 6376104027) (lf 6376104027)) (lf 9445881518900173848766)) (node (node (lf 14295670931) (lf 136350985551916) (lf 14295670931) (lf 14295670931)) (node (lf 11879702697) (lf 16577151002) (lf 11879702697) (lf 11879702697)) (node (lf 8657838173) (lf 129752707727386) (lf 8657838173) (lf 8657838173)) (lf 3227941)) (node (node (lf 10537361549) (lf 900812294920142876) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 1062970470351863900) (lf 16845856923) (lf 16845856923)) (node (lf 1126030764565946594) (lf 107763951239216) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3162479)) (node (node (lf 106113677893785) (lf 9371729710346070769708) (lf 106113677893785) (lf 106113677893785)) (node (lf 1859779) (lf 129751499767816) (lf 1859779) (lf 1859779)) (lf 16712114357) (lf 711654512359882780))) (node (node (node (lf 1188972292462395396) (lf 136349643374616) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3020201997) (lf 1062924286836965384) (lf 3020201997) (lf 3020201997)) (node (lf 53332555767837) (lf 8191075022739054264334) (lf 53332555767837) (lf 53332555767837)) (lf 17249067257)) (node (node (lf 5838725143) (lf 125357211287616) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460663054386) (lf 1112485875990003748) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 15772459235) (lf 8191093047033168429088) (lf 15772459235) (lf 15772459235)) (lf 3506485)) (node (node (lf 52229017165839) (lf 9298185919634883772444) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980025517) (lf 76974940848136) (lf 16980025517) (lf 16980025517)) (node (lf 1135037413930598572) (lf 9445795912016963928112) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3383707)) (node (node (lf 55528357437477) (lf 9371909854331165917228) (lf 55528357437477) (lf 55528357437477)) (node (lf 876611) (lf 6051225687487578062860) (lf 876611) (lf 876611)) (lf 991289) (lf 783718703467708456)))) (node (node (node (node (lf 1138821) (lf 1135014321366990912) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 9150593962542034059310) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8043744303020015894674) (lf 90169349013516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727732019293)) (node (node (lf 147337511018500) (lf 13423067166) (lf 147337511018500) (lf 147337511018500)) (node (lf 7449485359) (lf 1112518859728715788) (lf 7449485359) (lf 7449485359)) (node (lf 69825498701911) (lf 122055320911886) (lf 69825498701911) (lf 69825498701911)) (lf 3383707)) (node (node (lf 12416393353) (lf 136354475212896) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 999895880608145456) (lf 1368215) (lf 1368215)) (node (lf 1062975421309026468) (lf 8707854082677108604960) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342661)) (node (node (lf 122606218043535) (lf 8412499016312405999656) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 8707556831907562078216) (lf 12819325103) (lf 12819325103)) (node (lf 140753462198448) (lf 140752387571806) (lf 140753462198448) (lf 140753462198448)) (lf 1638595))) (node (node (node (lf 872488965) (lf 1117010368419266646) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 8412724220483030745172) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510272597) (lf 8707745985290935238668) (lf 6510272597) (lf 6510272597)) (lf 9445872513900345131228)) (node (node (lf 783713206178758790) (lf 136350717116456) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1450033) (lf 12013649934) (lf 1450033) (lf 1450033)) (node (lf 1144037465621479638) (lf 96767358402586) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260687)) (node (node (lf 1286173) (lf 963880281621315608) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 1071964475467087940) (lf 12953526441) (lf 12953526441)) (node (lf 1925227) (lf 120957285662756) (lf 1925227) (lf 1925227)) (lf 3277151)) (node (node (lf 53330676293661) (lf 9150593959243499175976) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526449) (lf 8117360100739585015816) (lf 12953526449) (lf 12953526449)) (lf 1728691) (lf 17047249022))) (node (node (node (lf 1105927) (lf 1144052853146370172) (lf 1105927) (lf 1105927)) (node (lf 828759099802173576) (lf 806222407751811080) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14832853203) (lf 9445795892225754628108) (lf 14832853203) (lf 14832853203)) (lf 70927023841377)) (node (node (lf 12147957893) (lf 13423198254) (lf 12147957893) (lf 12147957893)) (node (lf 12953460905) (lf 792721498770374688) (lf 12953460905) (lf 12953460905)) (node (lf 15101321437) (lf 8707854079378573721626) (lf 15101321437) (lf 15101321437)) (lf 3195179)) (node (node (lf 1319069) (lf 7822194192156302082076) (lf 1319069) (lf 1319069)) (node (lf 12953542813) (lf 1062971569863491678) (lf 12953542813) (lf 12953542813)) (node (lf 1639370194860933164) (lf 120958090969136) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3309935)) (node (node (lf 864779649745649816) (lf 9150449846254446313516) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1459221259480481796) (lf 8707854069482969071624) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443547829) (lf 1116978478823964700))) (node (node (node (lf 92919001325703) (lf 94568469331996) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416805) (lf 1153019920025387016) (lf 59926672416805) (lf 59926672416805)) (node (lf 12839366271999406669852) (lf 90169483231246) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358772929)) (node (node (lf 14429659287) (lf 14362935382) (lf 14429659287) (lf 14429659287)) (node (lf 12416622757) (lf 990882084149420068) (lf 12416622757) (lf 12416622757)) (node (lf 15772442787) (lf 96767761055776) (lf 15772442787) (lf 15772442787)) (lf 3424567)) (node (node (lf 52228882882575) (lf 900814494077648926) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135012671697354908) (lf 8781280757807751200776) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 13503516619794991923246) (lf 130855037943876) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3178881)) (node (node (lf 88255274414891845003001860) (lf 8486529189186280128556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1925315) (lf 8117261023746805940236) (lf 1925315) (lf 1925315)) (lf 136905708437688) (lf 783720902490964012))))) (node (node (node (node (node (lf 155653) (lf 864786795295408174) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 9372062976718496792620) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449862223) (lf 6051252709085342334988) (lf 7449862223) (lf 7449862223)) (lf 17114833147)) (node (node (lf 110512261243017) (lf 123155772080156) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577765) (lf 806234502648332300) (lf 130304007577765) (lf 130304007577765)) (node (lf 139103053766869) (lf 8117360104038119899150) (lf 139103053766869) (lf 139103053766869)) (lf 17249050817)) (node (node (lf 14429642887) (lf 16913072252) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 1071955128611618852) (lf 1515699) (lf 1515699)) (node (lf 6778560549) (lf 107762877497376) (lf 6778560549) (lf 6778560549)) (lf 3350935)) (node (node (lf 105014166282395) (lf 8412670147600688250910) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 78074452492296) (lf 4362592315) (lf 4362592315)) (node (lf 16040911023) (lf 8707863109667572662340) (lf 16040911023) (lf 16040911023)) (lf 13087473688))) (node (node (node (lf 1204359) (lf 126457260564582) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 8412670162993851039802) (lf 11342766243) (lf 11342766243)) (node (lf 14295916741) (lf 9445471633052583362572) (lf 14295916741) (lf 14295916741)) (lf 139105067180253)) (node (node (lf 94567463469188) (lf 139648580960286) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943850287122137102) (lf 806232303759261710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 105784551419033653416149022) (lf 8707863079980758712334) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293449)) (node (node (lf 10404224882845128286226) (lf 136354877866086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 1071955129416925232) (lf 4362543157) (lf 4362543157)) (node (lf 1108016365720846502) (lf 7231916400593078714404) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293515)) (node (node (lf 8191210140627843104910) (lf 9150449844055423057960) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 8117288043145546956808) (lf 17114325151) (lf 17114325151)) (node (lf 2007251) (lf 8781650099156684619868) (lf 2007251) (lf 2007251)) (lf 15033524320))) (node (node (node (lf 4630814725) (lf 1117015865977405536) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 9150612004428334268512) (lf 97318121824421) (lf 97318121824421)) (node (lf 8120885273) (lf 129751768203276) (lf 8120885273) (lf 8120885273)) (lf 115457138711701987074490430)) (node (node (lf 1728659) (lf 102266124582956) (lf 1728659) (lf 1728659)) (node (lf 11215908654132681343016) (lf 1071955127135223822) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1843297) (lf 9445525683944693301274) (lf 1843297) (lf 1843297)) (lf 3277083)) (node (node (lf 1279072873855819802) (lf 9150539907251877609496) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 16711622809) (lf 15972810803) (lf 16711622809) (lf 16711622809)) (node (lf 909419) (lf 8191345250811324891172) (lf 909419) (lf 909419)) (lf 3309929)) (node (node (lf 10625756967207516209176) (lf 9298275998224501112872) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17248559265) (lf 8117450172732132589576) (lf 17248559265) (lf 17248559265)) (lf 8121131061) (lf 963853892469833752))) (node (node (node (lf 10134560903) (lf 94568200896536) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965370924) (lf 882803942382665736) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14967070875) (lf 84671925010446) (lf 14967070875) (lf 14967070875)) (lf 70926889590881)) (node (node (lf 954848893111255172) (lf 13423247412) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 417827) (lf 1062937480237834272) (lf 417827) (lf 417827)) (node (lf 141302345490593) (lf 8781713113267584204826) (lf 141302345490593) (lf 141302345490593)) (lf 3178801)) (node (node (lf 1286285) (lf 1035937875927810076) (lf 1286285) (lf 1286285)) (node (lf 12953493677) (lf 1153051258992459884) (lf 12953493677) (lf 12953493677)) (node (lf 16980484331) (lf 8191345257408394657840) (lf 16980484331) (lf 16980484331)) (lf 3449251)) (node (node (lf 1335331) (lf 1144024268058640428) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 9445732839631948070920) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2040055) (lf 954849991749959710)))) (node (node (node (node (lf 286727) (lf 109964250579008) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 8265006131814288850990) (lf 125906229469349) (lf 125906229469349)) (node (lf 1835208) (lf 8117288045344570212364) (lf 1835208) (lf 1835208)) (lf 17114816747)) (node (node (lf 900812294652502150) (lf 138548935098396) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611185293) (lf 882803942651101196) (lf 11611185293) (lf 11611185293)) (node (lf 139103053717661) (lf 9445525677347623534606) (lf 139103053717661) (lf 139103053717661)) (lf 17248821441)) (node (node (lf 2214797321) (lf 125358553464916) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 11811577904) (lf 2023609) (lf 2023609)) (node (lf 125909316706469) (lf 8781532972581023940640) (lf 125909316706469) (lf 125909316706469)) (lf 3522881)) (node (node (lf 105014166282383) (lf 8264916056523206393896) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 8781289765007005958152) (lf 4228341807) (lf 4228341807)) (node (lf 17248936173) (lf 9445804930211334963268) (lf 17248936173) (lf 17248936173)) (lf 11678081070))) (node (node (node (lf 1335435) (lf 963886881576763476) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 1035953272043389028) (lf 11745419427) (lf 11745419427)) (node (lf 16443416773) (lf 8191147079233580695564) (lf 16443416773) (lf 16443416773)) (lf 141304224653533)) (node (node (lf 1216014782356905990) (lf 105564391079976) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 792711603165724686) (lf 131403384938639) (lf 131403384938639)) (node (lf 140202833862871) (lf 87971265249306) (lf 140202833862871) (lf 140202833862871)) (lf 3244301)) (node (node (lf 10404369013426501148690) (lf 7084252369413516525592) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120705081) (lf 1153057306105086000) (lf 8120705081) (lf 8120705081)) (node (lf 6913040425) (lf 8707655926492527198244) (lf 6913040425) (lf 6913040425)) (lf 3178845)) (node (node (lf 18144022470681) (lf 1117002670025932840) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705568800) (lf 90169080578056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2023635) (lf 9445804944504986124382) (lf 2023635) (lf 2023635)) (lf 15436636262))) (node (node (node (lf 13221568645) (lf 1144037459110920259) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 9372063005305799114848) (lf 97318121808009) (lf 97318121808009)) (node (lf 8120967193) (lf 8707854071681992327180) (lf 8120967193) (lf 8120967193)) (lf 9445881521099734106334)) (node (node (lf 14295441555) (lf 117659287601196) (lf 14295441555) (lf 14295441555)) (node (lf 1369129474381414440) (lf 792718200235491354) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8657838175) (lf 8781532969282489057306) (lf 8657838175) (lf 8657838175)) (lf 3211553)) (node (node (lf 10537361549) (lf 9150593950447406153752) (lf 10537361549) (lf 10537361549)) (node (lf 11585104751532957909018) (lf 17181335680) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846266603) (lf 8707863092075386617892) (lf 16846266603) (lf 16846266603)) (lf 3260781)) (node (node (lf 106113677910169) (lf 7895990184446622285868) (lf 106113677910169) (lf 106113677910169)) (node (lf 565315) (lf 9445615746041636225032) (lf 565315) (lf 565315)) (lf 16980582645) (lf 1116976279800709144))) (node (node (node (lf 747680011046158471) (lf 117657945423896) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3288703013) (lf 999897532694511624) (lf 3288703013) (lf 3288703013)) (node (lf 1810525) (lf 7231844330904412749838) (lf 1810525) (lf 1810525)) (lf 14167680482238421467232)) (node (node (lf 954862087519273092) (lf 138550948364346) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466531) (lf 1153057305031344160) (lf 1466531) (lf 1466531)) (node (lf 17248821409) (lf 7231862355198526914592) (lf 17248821409) (lf 17248821409)) (lf 3326257)) (node (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 16980123821) (lf 6051162634893771505672) (lf 16980123821) (lf 16980123821)) (node (lf 16980484325) (lf 8707863098672456384560) (lf 16980484325) (lf 16980484325)) (lf 3416479)) (node (node (lf 15235080355) (lf 9298113870836938735660) (lf 15235080355) (lf 15235080355)) (node (lf 13490487432) (lf 7231763265011608305676) (lf 13490487432) (lf 13490487432)) (lf 2039929) (lf 1134993976845107230)))) (node (node (node (node (lf 548899) (lf 1116998270033264704) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 1117002670428586030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698602707) (lf 9445453618654073847820) (lf 14698602707) (lf 14698602707)) (lf 16846119099)) (node (node (lf 1269899) (lf 95668115193886) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 999897532962947084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1135028616763703452) (lf 8781532962685419290638) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3318163)) (node (node (lf 88520954929289) (lf 136353804124246) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 990888681219186736) (lf 1564839) (lf 1564839)) (node (lf 134705543946405) (lf 130852622024736) (lf 134705543946405) (lf 134705543946405)) (lf 3227973)) (node (node (lf 122606218076311) (lf 9371720700947792756776) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575599) (lf 84671522357256) (lf 12953575599) (lf 12953575599)) (node (lf 2105581) (lf 140752253354076) (lf 2105581) (lf 2105581)) (lf 12886040640))) (node (node (node (lf 1597603) (lf 1008923973604081750) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 1144050658216755320) (lf 15503515783) (lf 15503515783)) (node (lf 1108007568553951382) (lf 107761535320076) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549869)) (node (node (lf 86871016292486) (lf 123156577386536) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071953480082833550) (lf 882783596854009870) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122610245099679) (lf 8707601877799440515098) (lf 122610245099679) (lf 122610245099679)) (lf 3162383)) (node (node (lf 8043618172539944263818) (lf 8264898033328603856920) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 1112510067393658948) (lf 12416622761) (lf 12416622761)) (node (lf 197918938923048) (lf 8191237164420267802660) (lf 197918938923048) (lf 197918938923048)) (lf 3293533)) (node (node (lf 53328528793625) (lf 8265105207707556298792) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559295) (lf 9445471630853560107016) (lf 17248559295) (lf 17248559295)) (lf 2056371) (lf 16912572540))) (node (node (node (lf 1351813) (lf 1135043458626453624) (lf 1351813) (lf 1351813)) (node (lf 828759099802173604) (lf 135801497608240) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6241869851) (lf 8781650055176219508748) (lf 6241869851) (lf 6241869851)) (lf 9408965512754617893054)) (node (node (lf 10537345157) (lf 138550008840236) (lf 10537345157) (lf 10537345157)) (node (lf 12953460911) (lf 1112511164086730778) (lf 12953460911) (lf 12953460911)) (node (lf 6510321697) (lf 130852219371546) (lf 6510321697) (lf 6510321697)) (lf 3309861)) (node (node (lf 121506572230797) (lf 8264898035527627112476) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 1112518865097424988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1941613) (lf 8117450194722365145136) (lf 1941613) (lf 1941613)) (lf 3211631)) (node (node (lf 123705863938201) (lf 7822257251347178405932) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 130851011411976) (lf 1613893) (lf 1613893)) (lf 16980549861) (lf 954848892238331932))) (node (node (node (lf 9740061028098481635332) (lf 139648178307096) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234853) (lf 1112518859460280328) (lf 7315234853) (lf 7315234853)) (node (lf 68725987057693) (lf 8707583856803861233678) (lf 68725987057693) (lf 68725987057693)) (lf 141304358969537)) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530148) (lf 882803944261713956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15369789603) (lf 8707601881097975398432) (lf 15369789603) (lf 15369789603)) (lf 3522869)) (node (node (lf 17044242358287) (lf 9298275991627431346204) (lf 17044242358287) (lf 17044242358287)) (node (lf 16979959965) (lf 8117197971152999383048) (lf 16979959965) (lf 16979959965)) (node (lf 1957999) (lf 120959433146436) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 55528894341157) (lf 9150593961442522431532) (lf 55528894341157) (lf 55528894341157)) (node (lf 876635) (lf 6493947545257412608012) (lf 876635) (lf 876635)) (lf 140754200477940) (lf 864783496760524840)))) (node (node (node (node (lf 1204357) (lf 1144019867797536832) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 9298167915131978907694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1744981) (lf 8117306059743079727116) (lf 1744981) (lf 1744981)) (lf 70926889492573)) (node (node (lf 147337511141389) (lf 117658348077086) (lf 147337511141389) (lf 147337511141389)) (node (lf 61026184060943) (lf 1071955127001006092) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332690001951) (lf 129751902421006) (lf 53332690001951) (lf 53332690001951)) (lf 3178761)) (node (node (lf 101715631349897) (lf 138553498501216) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 1112511165563125808) (lf 2023591) (lf 2023591)) (node (lf 1099004218327990436) (lf 8781641058972081029152) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162443)) (node (node (lf 122608365592719) (lf 9150368779262130241576) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 8781343808202534502408) (lf 12819325087) (lf 12819325087)) (node (lf 111830139851395718072385586) (lf 130857722298476) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14228217940))) (node (node (node (lf 2483101701) (lf 1144031962425442390) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 9150593983432754987092) (lf 3288670245) (lf 3288670245)) (node (lf 8120885333) (lf 8781532961585907662860) (lf 8120885333) (lf 8120885333)) (lf 2089087)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 9530433550) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008928926708973726) (lf 8117360110635189665818) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3293455)) (node (node (lf 18143888236557) (lf 1008916277895102488) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 1153029268759904324) (lf 12953526425) (lf 12953526425)) (node (lf 7449976939) (lf 122056797306916) (lf 7449976939) (lf 7449976939)) (lf 3318163)) (node (node (lf 53330676293657) (lf 9298167911833444024360) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526433) (lf 8191147077034557440008) (lf 12953526433) (lf 12953526433)) (lf 9224480056518695862450) (lf 711652313336627224))) (node (node (node (lf 1006706695) (lf 1144052852273938499) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802157192) (lf 806234502379896840) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16846135515) (lf 9445804899425009385484) (lf 16846135515) (lf 16846135515)) (lf 70927023841345)) (node (node (lf 14295441541) (lf 123156980039726) (lf 14295441541) (lf 14295441541)) (node (lf 864788446912544936) (lf 882793492458659872) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 141302345490653) (lf 8781641055673546145818) (lf 141302345490653) (lf 141302345490653)) (lf 3244331)) (node (node (lf 14832378013) (lf 8264916049926136627228) (lf 14832378013) (lf 14832378013)) (node (lf 16980123835) (lf 1112518865231642718) (lf 16980123835) (lf 16980123835)) (node (lf 1639378441399517228) (lf 122057602613296) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3342703)) (node (node (lf 1008894837821505688) (lf 9298023798844391161900) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11953940565910645915652) (lf 8781641045777941495816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16443416757) (lf 1134992877333479452))) (node (node (node (lf 110511187370119) (lf 95667980976156) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 1153057303420731400) (lf 59926672416781) (lf 59926672416781)) (node (lf 12839492374438441861148) (lf 8117306060842591354894) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249050873)) (node (node (lf 10671546515) (lf 15034024032) (lf 10671546515) (lf 10671546515)) (node (lf 1482917) (lf 990890335318802468) (lf 1482917) (lf 1482917)) (node (lf 8634112179769926238370) (lf 8117360113933724549152) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359035)) (node (node (lf 52231030431759) (lf 7822194193255813709854) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135012671697289372) (lf 9445363544462503018504) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 13503584176538449985582) (lf 140750642741316) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3211649)) (node (node (lf 88255274414894044026257412) (lf 9150611975841031946284) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925339) (lf 8191048000041778364428) (lf 1925339) (lf 1925339)) (lf 140754200477880) (lf 864785695783780396))))) (node (node (node (node (node (lf 286725) (lf 1116988374428614702) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 9372080991117006307372) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989263) (lf 6493974566855176880140) (lf 6375989263) (lf 6375989263)) (lf 16980599019)) (node (node (lf 756688309476966532) (lf 125354795368476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879686285) (lf 1112479277309526028) (lf 11879686285) (lf 11879686285)) (node (lf 121510733455517) (lf 8191147080333092323342) (lf 121510733455517) (lf 121510733455517)) (lf 141304224555201)) (node (node (lf 7895918115861830975622) (lf 17047289982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 1153019921904435236) (lf 1564857) (lf 1564857)) (node (lf 59930162274341) (lf 8117450185926272122912) (lf 59930162274341) (lf 59930162274341)) (lf 3375425)) (node (node (lf 122606352326811) (lf 6420241649148895789096) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 8117206978352254140424) (lf 4362592303) (lf 4362592303)) (node (lf 17114718383) (lf 8781650085962545086532) (lf 17114718383) (lf 17114718383)) (lf 10470121500))) (node (node (node (lf 1335431) (lf 136352864755832) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 1008923977697722454) (lf 11745435815) (lf 11745435815)) (node (lf 134705007206597) (lf 7231916387398939181068) (lf 134705007206597) (lf 134705007206597)) (lf 16980599021)) (node (node (lf 94568470126730) (lf 94569274638376) (lf 94568470126730) (lf 94568470126730)) (node (lf 97318524477583) (lf 1112477078420455438) (lf 97318524477583) (lf 97318524477583)) (node (lf 105785658228184424664121374) (lf 8781713106670514438158) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326217)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 1112519961656279088) (lf 3825639449) (lf 3825639449)) (node (lf 135255434215590) (lf 96768029491236) (lf 135255434215590) (lf 135255434215590)) (lf 3342667)) (node (node (lf 8191210140627843072142) (lf 9371810772940340330536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 8707583853505326350344) (lf 1581121) (lf 1581121)) (node (lf 2007219) (lf 8781713149551467921500) (lf 2007219) (lf 2007219)) (lf 15033983072))) (node (node (node (lf 9463472261) (lf 1135030260728823904) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 9298185957018279116896) (lf 92919941079177) (lf 92919941079177)) (node (lf 8120967253) (lf 130851279847436) (lf 8120967253) (lf 8120967253)) (lf 141304358887647)) (node (node (lf 10403111059) (lf 105564659515436) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879528) (lf 1153019920428040206) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6510338141) (lf 107762474844186) (lf 6510338141) (lf 6510338141)) (lf 3490077)) (node (node (lf 10805813403) (lf 8265105198911463276568) (lf 10805813403) (lf 10805813403)) (node (lf 9150449853405299277976) (lf 15973376110) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 876643) (lf 8707854084876131860516) (lf 876643) (lf 876643)) (lf 3178861)) (node (node (lf 88521357631641) (lf 9372080988917983051816) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288670369) (lf 8191237149027105013768) (lf 106115288670369) (lf 106115288670369)) (lf 8389566549) (lf 963877532842246168))) (node (node (node (lf 11208302727) (lf 95667712540696) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966965354530) (lf 12013600776) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698569883) (lf 8707556835206096961550) (lf 14698569883) (lf 14698569883)) (lf 70926889590849)) (node (node (lf 954862087519273106) (lf 123157382692916) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 417811) (lf 1071944679626792992) (lf 417811) (lf 417811)) (node (lf 17248821469) (lf 9445795899922336022554) (lf 17248821469) (lf 17248821469)) (lf 3211569)) (node (node (lf 14832345229) (lf 1117002669220626460) (lf 14832345229) (lf 14832345229)) (node (lf 12953493661) (lf 1153057310131617900) (lf 12953493661) (lf 12953493661)) (node (lf 15906726061) (lf 8707854091473201627184) (lf 15906726061) (lf 15906726061)) (lf 3187075)) (node (node (lf 303139) (lf 7896161321232462676012) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 9445795890026731372552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2089207) (lf 963857191004717086)))) (node (node (node (node (lf 548871) (lf 963875882702389312) (lf 548871) (lf 548871)) (node (lf 125905424130181) (lf 1008916279371497518) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430150867) (lf 8191075021639542636556) (lf 14430150867) (lf 14430150867)) (lf 17114816731)) (node (node (lf 900812294652502148) (lf 139648446742556) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906218149) (lf 1112496869495832588) (lf 15906218149) (lf 15906218149)) (node (lf 1135030266232520916) (lf 107761669537806) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9482770506747171569856)) (node (node (lf 3825410057) (lf 136353669906516) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 12013928496) (lf 1564851) (lf 1564851)) (node (lf 134706081079493) (lf 120957017227296) (lf 134706081079493) (lf 134706081079493)) (lf 3547567)) (node (node (lf 122606352326799) (lf 8412490009113151242280) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 9445372551661757775880) (lf 4228341791) (lf 4228341791)) (node (lf 1958125) (lf 122060555403356) (lf 1958125) (lf 1958125)) (lf 13087653934))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 1117018065336205412) (lf 15503515811) (lf 15503515811)) (node (lf 1098999269653364932) (lf 8707655913298387664908) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249050861)) (node (node (lf 1216014783430647814) (lf 13423149096) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 806241099852414990) (lf 131404458745999) (lf 131404458745999)) (node (lf 123710025162911) (lf 8707583863400931000346) (lf 123710025162911) (lf 123710025162911)) (lf 3260685)) (node (node (lf 102815008792731) (lf 8264843990133075312664) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 13154803780) (lf 8120639529) (lf 8120639529)) (node (lf 8121016361) (lf 8781442902787499622436) (lf 8121016361) (lf 8121016361)) (lf 3195229)) (node (node (lf 35736342749213) (lf 7896161319033439420456) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268019740704) (lf 8191093033839028895752) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2023603) (lf 16644137080))) (node (node (node (lf 1155205) (lf 1144037463741677664) (lf 1155205) (lf 1155205)) (node (lf 101716168319113) (lf 9298276031209849946212) (lf 101716168319113) (lf 101716168319113)) (node (lf 1549304248956256280) (lf 8781641047976964751372) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9445881521099734106302)) (node (node (lf 12147990675) (lf 123156845821996) (lf 12147990675) (lf 12147990675)) (node (lf 97318524526761) (lf 1112485875318915098) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510338081) (lf 120956614574106) (lf 6510338081) (lf 6510338081)) (lf 3277089)) (node (node (lf 1286299) (lf 9371954879332323426328) (lf 1286299) (lf 1286299)) (node (lf 12819325083) (lf 17181892736) (lf 12819325083) (lf 12819325083)) (node (lf 16040943843) (lf 9445795905419894161444) (lf 16040943843) (lf 16040943843)) (lf 3309933)) (node (node (lf 123705863954585) (lf 8412499018511429255212) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 120955406614536) (lf 1614019) (lf 1614019)) (lf 16712114405) (lf 1116999920173121560))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (node (lf 3288702989) (lf 1112511162878771208) (lf 3288702989) (lf 3288702989)) (node (lf 68725718605853) (lf 87970459942926) (lf 68725718605853) (lf 68725718605853)) (lf 14167680482238152835136)) (node (node (lf 2080579607) (lf 13423345728) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 792723697793630244) (lf 1466515) (lf 1466515)) (node (lf 1153045214564941984) (lf 90170691190816) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375413)) (node (node (lf 18144022454287) (lf 9298167905236374257692) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123805) (lf 6493884492663606050824) (lf 16980123805) (lf 16980123805)) (node (lf 15906676909) (lf 8781650074967428808752) (lf 15906676909) (lf 15906676909)) (lf 3539325)) (node (node (lf 1017911383462019235) (lf 9371900847131911159852) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 745551) (lf 78074720927756) (lf 745551) (lf 745551)) (lf 991349) (lf 1144001176099864606)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116999922857476160) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855906) (lf 1135017068938100782) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430134419) (lf 6493992581253686394892) (lf 14430134419) (lf 14430134419)) (lf 9372081034554964132026)) (node (node (lf 1155085) (lf 102265185058846) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1112511163147206668) (lf 1433647) (lf 1433647)) (node (lf 1135030266232471708) (lf 9445615749340171108366) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326211)) (node (node (lf 10805780617) (lf 139652339056726) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 990890336124108848) (lf 1564823) (lf 1564823)) (node (lf 1099008066820260036) (lf 140748226822176) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260741)) (node (node (lf 105014032031887) (lf 6641611585233067819048) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 8117261021547782684680) (lf 12953575583) (lf 12953575583)) (node (lf 1941681) (lf 129757271130206) (lf 1941681) (lf 1941681)) (lf 13087801408))) (node (node (node (lf 7158066364012550996100) (lf 1008923977362178134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 8265105231896812109908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135254360342678) (lf 8117450174931155845132) (lf 135254360342678) (lf 135254360342678)) (lf 16980549853)) (node (node (lf 95667109314694) (lf 125355600674856) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176731410574) (lf 882803942785318926) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 140202699612319) (lf 8781388854094412939290) (lf 140202699612319) (lf 140202699612319)) (lf 3211535)) (node (node (lf 8043618171440365453450) (lf 6420241640352802766872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 1062957276212330564) (lf 12416622745) (lf 12416622745)) (node (lf 197920146898984) (lf 8781532974780047196196) (lf 197920146898984) (lf 197920146898984)) (lf 3342685)) (node (node (lf 53330676293663) (lf 9150548923247225389096) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 7231916385199915925512) (lf 106115691323553) (lf 106115691323553)) (lf 1859795) (lf 16913031292))) (node (node (node (lf 1613957) (lf 1144050654123114616) (lf 1613957) (lf 1613957)) (node (lf 792726454291169416) (lf 806221308240166920) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376087579) (lf 9445732841830971326476) (lf 6376087579) (lf 6376087579)) (lf 2105473)) (node (node (lf 12147990681) (lf 139649520484396) (lf 12147990681) (lf 12147990681)) (node (lf 11879686313) (lf 1071941381091909658) (lf 11879686313) (lf 11879686313)) (node (lf 70925010313249) (lf 140747824168986) (lf 70925010313249) (lf 70925010313249)) (lf 3326245)) (node (node (lf 14832345243) (lf 8412471988117571960860) (lf 14832345243) (lf 14832345243)) (node (lf 12953542837) (lf 1071977664975962163) (lf 12953542837) (lf 12953542837)) (node (lf 68726792429613) (lf 8707746005082144538672) (lf 68726792429613) (lf 68726792429613)) (lf 3260783)) (node (node (lf 123708011454621) (lf 7896071249239915102252) (lf 123708011454621) (lf 123708011454621)) (node (lf 1459221260487139394) (lf 140746616209416) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16980549845) (lf 1008892087766876188))) (node (node (node (lf 1188972293469052934) (lf 86871887822876) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7315234829) (lf 1071955126732570632) (lf 7315234829) (lf 7315234829)) (node (lf 68725718556701) (lf 6493992582353198022670) (lf 68725718556701) (lf 68725718556701)) (lf 17249067233)) (node (node (lf 10671562903) (lf 138551351017536) (lf 10671562903) (lf 10671562903)) (node (lf 12416622757) (lf 12013830180) (lf 12416622757) (lf 12416622757)) (node (lf 15772475619) (lf 9445471644047699640352) (lf 15772475619) (lf 15772475619)) (lf 3359031)) (node (node (lf 34636696870927) (lf 9372062967922403770396) (lf 34636696870927) (lf 34636696870927)) (node (lf 864793395117523100) (lf 8190984947447971807240) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 69826438324327) (lf 122058944790596) (lf 69826438324327) (lf 69826438324327)) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 9298167914032467279916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1486246157188972610) (lf 7231817308207136849932) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1153058410315284664) (lf 109964250382376)))) (node (node (node (node (lf 1335429) (lf 116561655914580) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 9371954891426951331886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6241820741) (lf 8191093036038052151308) (lf 6241820741) (lf 6241820741)) (lf 68727329366109)) (node (node (lf 1206988891270258692) (lf 123155906297886) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3154436111) (lf 1112519959240359948) (lf 3154436111) (lf 3154436111)) (node (lf 69825498701855) (lf 130851414065166) (lf 69825498701855) (lf 69825498701855)) (lf 3211529)) (node (node (lf 828750302635278472) (lf 139653010145376) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 1062947930162167856) (lf 2023575) (lf 2023575)) (node (lf 1099008066820014244) (lf 9445723845626832846880) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195211)) (node (node (lf 7010483411371519295630) (lf 9297942731852075089960) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 6051252706886319079432) (lf 17114325179) (lf 17114325179)) (node (lf 2023669) (lf 140753327095916) (lf 2023669) (lf 2023669)) (lf 14228676692))) (node (node (node (lf 4630585349) (lf 1026943873429831776) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 9298185950421209350228) (lf 2751766537) (lf 2751766537)) (node (lf 5839167513) (lf 9445615748240659480588) (lf 5839167513) (lf 5839167513)) (lf 70927023726687)) (node (node (lf 5570256915) (lf 139649252048936) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622125) (lf 16577052686) (lf 35737416622125) (lf 35737416622125)) (node (lf 1144037465621479582) (lf 8191147086930162090010) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3326223)) (node (node (lf 51129505521691) (lf 1117002668952191000) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 16577708126) (lf 16711688377) (lf 16711688377)) (node (lf 893035) (lf 129753378816036) (lf 893035) (lf 893035)) (lf 3514795)) (node (node (lf 10625756950164884652056) (lf 9371954888128416448552) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17248559289) (lf 8707655911099364409352) (lf 17248559289) (lf 17248559289)) (lf 2007157) (lf 774702708119928856))) (node (node (node (lf 1543577607) (lf 1144052856904466556) (lf 1543577607) (lf 1543577607)) (node (lf 3959808045) (lf 1112479277041090568) (lf 3959808045) (lf 3959808045)) (node (lf 14832853147) (lf 6051225688587089690638) (lf 14832853147) (lf 14832853147)) (lf 70927023808609)) (node (node (lf 14295670937) (lf 136351119769646) (lf 14295670937) (lf 14295670937)) (node (lf 1466419) (lf 882803943993278496) (lf 1466419) (lf 1466419)) (node (lf 123710025212065) (lf 9445723842328297963546) (lf 123710025212065) (lf 123710025212065)) (lf 3309867)) (node (node (lf 10805813389) (lf 9150359765465805717532) (lf 10805813389) (lf 10805813389)) (node (lf 16980074677) (lf 1153057309192093790) (lf 16980074677) (lf 16980074677)) (node (lf 13429788191944845590572) (lf 129754184122416) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359091)) (node (node (lf 1008911880453079196) (lf 9371810775139363586092) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377215173) (lf 9445723832432693313544) (lf 125908377215173) (lf 125908377215173)) (lf 991351) (lf 810734803673841694))) (node (node (node (lf 110512261111943) (lf 13423050780) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403915789) (lf 806222408020246540) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492372788973043740) (lf 8707601871202370748430) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224751841)) (node (node (lf 14429642899) (lf 15302459492) (lf 14429642899) (lf 14429642899)) (node (lf 16443154597) (lf 999897534573559844) (lf 16443154597) (lf 16443154597)) (node (lf 1876069) (lf 8191147090228696973344) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 86441664369572614550765582) (lf 7895981169550786134046) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135009372759752860) (lf 6051171642093026263048) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 17114718443) (lf 8707854102468317904964) (lf 17114718443) (lf 17114718443)) (lf 3277185)) (node (node (lf 95119098552483) (lf 9371972904725949218860) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794187) (lf 8707556834106585333772) (lf 1794187) (lf 1794187)) (lf 8523849851) (lf 963864887586111532))))) (node (node (node (node (node (lf 548869) (lf 1135002772938129454) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 900818893197967406) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731087) (lf 7231844329804901122060) (lf 7449731087) (lf 7449731087)) (lf 16980599003)) (node (node (lf 900803497552822404) (lf 126454307012636) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906250925) (lf 806241099718197260) (lf 15906250925) (lf 15906250925)) (node (lf 139103322218709) (lf 8707655914397899292686) (lf 139103322218709) (lf 139103322218709)) (lf 17249018081)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 882803945067020336) (lf 1515687) (lf 1515687)) (node (lf 130307497681093) (lf 8191237162221244547104) (lf 130307497681093) (lf 130307497681093)) (lf 3408193)) (node (node (lf 88521357582479) (lf 900814494748737576) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 8190993954647226564616) (lf 4362592287) (lf 4362592287)) (node (lf 140203773485231) (lf 9445732872617296904260) (lf 140203773485231) (lf 140203773485231)) (lf 10604339230))) (node (node (node (lf 1597575) (lf 136352865214584) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 1117010368754810966) (lf 11342766215) (lf 11342766215)) (node (lf 14832804037) (lf 96766418878476) (lf 14832804037) (lf 14832804037)) (lf 16980599005)) (node (node (lf 1171471) (lf 95668786282536) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 738668407637180430) (lf 105015240155279) (lf 105015240155279)) (node (lf 140202833862875) (lf 9445795893325266255886) (lf 140202833862875) (lf 140202833862875)) (lf 3178765)) (node (node (lf 10404369013426501156891) (lf 139654620758136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639541) (lf 1153018270220443696) (lf 8120639541) (lf 8120639541)) (node (lf 135255904018598) (lf 8117360116132747804708) (lf 135255904018598) (lf 135255904018598)) (lf 3227993)) (node (node (lf 8191210140077751713934) (lf 1026930677478359080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862469153) (lf 6493992579054663139336) (lf 70922862469153) (lf 70922862469153)) (node (lf 2056439) (lf 9445795936206219739228) (lf 2056439) (lf 2056439)) (lf 15301959780))) (node (node (node (lf 1122437) (lf 1135030264486920288) (lf 1122437) (lf 1122437)) (node (lf 97318121824393) (lf 9150621011627589025888) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510256153) (lf 140746884644876) (lf 6510256153) (lf 6510256153)) (lf 141304358756543)) (node (node (lf 10537345171) (lf 13423181868) (lf 10537345171) (lf 10537345171)) (node (lf 1369129474381430828) (lf 738675004706947098) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 70925010329693) (lf 8117450182627737239578) (lf 70925010329693) (lf 70925010329693)) (lf 3440927)) (node (node (lf 10805813403) (lf 9150548914451132366872) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 15972884590) (lf 1531963) (lf 1531963)) (node (lf 16040960235) (lf 8781641061171104284708) (lf 16040960235) (lf 16040960235)) (lf 3195245)) (node (node (lf 106113677910173) (lf 7084333445201925619756) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 8707745983091911983112) (lf 141300197695649) (lf 141300197695649)) (lf 8389566517) (lf 1008889888743620632))) (node (node (node (lf 10134610055) (lf 13423018008) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966965370914) (lf 16577003528) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16846119067) (lf 6051252710184853962766) (lf 16846119067) (lf 16846119067)) (lf 70926889394241)) (node (node (lf 954862087250788484) (lf 123157785346106) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1482931) (lf 1153009474127421472) (lf 1482931) (lf 1482931)) (node (lf 15101304993) (lf 9445804907121590779930) (lf 15101304993) (lf 15101304993)) (lf 3244337)) (node (node (lf 1810589) (lf 8412670146501176623132) (lf 1810589) (lf 1810589)) (node (lf 16980123829) (lf 1153052358504087662) (lf 16980123829) (lf 16980123829)) (node (lf 139104127639781) (lf 8781641067768174051376) (lf 139104127639781) (lf 139104127639781)) (lf 3219847)) (node (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 9445804897225986129928) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023655) (lf 1008893187278503966)))) (node (node (node (node (lf 286739) (lf 1008911878976176192) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 1026930677881012270) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698586323) (lf 8707583855704349605900) (lf 14698586323) (lf 14698586323)) (lf 17114816699)) (node (node (lf 1155211) (lf 92369580261406) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 12013633548) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008927827197329564) (lf 8191237152325639897102) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3162371)) (node (node (lf 10805780631) (lf 138552693194836) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 11812134960) (lf 1466535) (lf 1466535)) (node (lf 134706081079461) (lf 122056528871456) (lf 134706081079461) (lf 134706081079461)) (lf 3178821)) (node (node (lf 122608365609119) (lf 9150359772062875484200) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 6493947543058389352456) (lf 8523341883) (lf 8523341883)) (node (lf 2105583) (lf 129757136912476) (lf 2105583) (lf 2105583)) (lf 12080734260))) (node (node (node (lf 1335443) (lf 1008922877850550356) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 1117019164847833190) (lf 11745419399) (lf 11745419399)) (node (lf 6376054867) (lf 8781442889593360089100) (lf 6376054867) (lf 6376054867)) (lf 17249050845)) (node (node (lf 1216014783430770703) (lf 116559507521576) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 855780697969049742) (lf 792711607729127438) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 140202833862815) (lf 6493992588950267789338) (lf 140202833862815) (lf 140202833862815)) (lf 3293453)) (node (node (lf 6862900449933387776138) (lf 7822176175558769311768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 16577495108) (lf 8120639513) (lf 8120639513)) (node (lf 8120999977) (lf 107763145932836) (lf 8120999977) (lf 8120999977)) (lf 3244381)) (node (node (lf 53328528793629) (lf 8265096200508301541416) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575601) (lf 8707601867903835865096) (lf 12953575601) (lf 12953575601)) (lf 2056419) (lf 16643981379))) (node (node (node (lf 11074117765) (lf 1117018065000661092) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222793) (lf 9372063007504822370404) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794139) (lf 9445723834631716569100) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230)) (node (node (lf 14295474323) (lf 125355869110316) (lf 14295474323) (lf 14295474323)) (node (lf 11879702701) (lf 1112496870435356698) (lf 11879702701) (lf 11879702701)) (node (lf 70925010329633) (lf 122056126218266) (lf 70925010329633) (lf 70925010329633)) (lf 3195173)) (node (node (lf 14832345243) (lf 8412426952121298173980) (lf 14832345243) (lf 14832345243)) (node (lf 16845889723) (lf 1112511168515915868) (lf 16845889723) (lf 16845889723)) (node (lf 16846282987) (lf 9445804912619148918820) (lf 16846282987) (lf 16846282987)) (lf 3342701)) (node (node (lf 123708011454623) (lf 9150368781461153497132) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 122054918258696) (lf 1728707) (lf 1728707)) (lf 16712114389) (lf 1134990678310223896))) (node (node (node (lf 1188963496369373188) (lf 126454038577176) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7315267629) (lf 1062947927477813256) (lf 7315267629) (lf 7315267629)) (node (lf 68725987057749) (lf 8117288046444081840142) (lf 68725987057749) (lf 68725987057749)) (lf 17249067261)) (node (node (lf 5838675991) (lf 123158187999296) (lf 5838675991) (lf 5838675991)) (node (lf 1387139475112869924) (lf 806241101328810020) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15504023779) (lf 8117306070738196004896) (lf 15504023779) (lf 15504023779)) (lf 3391797)) (node (node (lf 52229017165851) (lf 9371954881531346681884) (lf 52229017165851) (lf 52229017165851)) (node (lf 12148121757) (lf 7231754255613330292744) (lf 12148121757) (lf 12148121757)) (node (lf 16980484269) (lf 9445732861622180626480) (lf 16980484269) (lf 16980484269)) (lf 3359103)) (node (node (lf 1351717) (lf 8265105209906579554348) (lf 1351717) (lf 1351717)) (node (lf 876623) (lf 5903651734897633214476) (lf 876623) (lf 876623)) (lf 1056889) (lf 774711504212951080)))) (node (node (node (node (lf 1106053) (lf 1135012668542779456) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1144024268192858158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698569875) (lf 7231862344203410636812) (lf 14698569875) (lf 14698569875)) (lf 2072701)) (node (node (lf 147336437276676) (lf 105563719991326) (lf 147336437276676) (lf 147336437276676)) (node (lf 3288719375) (lf 1062947927746248716) (lf 3288719375) (lf 3288719375)) (node (lf 1826911) (lf 120955809267726) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 12416458905) (lf 125359358771296) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 1112510066051481648) (lf 2023615) (lf 2023615)) (node (lf 1099008066820260004) (lf 8191345248612301635616) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293509)) (node (node (lf 122606218076303) (lf 8264925063722461151272) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 8191047997842755108872) (lf 17114341567) (lf 17114341567)) (node (lf 2105521) (lf 130856782774366) (lf 2105521) (lf 2105521)) (lf 1638539))) (node (node (node (lf 1089541) (lf 1117010364661170262) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 9150548947436481200212) (lf 1384489) (lf 1384489)) (node (lf 135254830145686) (lf 8191237151226128269324) (lf 135254830145686) (lf 135254830145686)) (lf 16980484317)) (node (node (lf 95668115988618) (lf 126455112319016) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959783715618958) (lf 9529876494) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 140202699579551) (lf 7231916395095520575514) (lf 140202699579551) (lf 140202699579551)) (lf 3244303)) (node (node (lf 8043618172539877081226) (lf 8265006119719660945432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 1112518863486812228) (lf 16711622837) (lf 16711622837)) (node (lf 197920146882600) (lf 9445615761434799013924) (lf 197920146882600) (lf 197920146882600)) (lf 3162463)) (node (node (lf 35736342732825) (lf 8412724196293774934056) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744801) (lf 96766150443016) (lf 141300197744801) (lf 141300197744801)) (lf 1859763) (lf 17046790270))) (node (node (node (lf 13221798021) (lf 1144050653250650179) (lf 13221798021) (lf 13221798021)) (node (lf 828755251310133384) (lf 1112466082901360648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14967087323) (lf 8781713105571002810380) (lf 14967087323) (lf 14967087323)) (lf 70927023841401)) (node (node (lf 14295474329) (lf 105564793733166) (lf 14295474329) (lf 14295474329)) (node (lf 12953460909) (lf 806234503990509600) (lf 12953460909) (lf 12953460909)) (node (lf 8657838113) (lf 8191345245313766752282) (lf 8657838113) (lf 8657838113)) (lf 3162411)) (node (node (lf 10805813389) (lf 6420241642551826022428) (lf 10805813389) (lf 10805813389)) (node (lf 12953542829) (lf 1153057309057876060) (lf 12953542829) (lf 12953542829)) (node (lf 1639378441399517284) (lf 9445615768031868780592) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3285391)) (node (node (lf 123708011454617) (lf 8412580083304722071596) (lf 123708011454617) (lf 123708011454617)) (node (lf 1459212463387459588) (lf 8191345235418162102280) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16443547861) (lf 1008892084880957468))) (node (node (node (lf 1188972293469052932) (lf 92369446043676) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 26941055082509) (lf 1112519958971924488) (lf 26941055082509) (lf 26941055082509)) (node (lf 12839492374438441861204) (lf 7231862345302922264590) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249067201)) (node (node (lf 10268893319) (lf 139650862661696) (lf 10268893319) (lf 10268893319)) (node (lf 1515701) (lf 16577232932) (lf 1515701) (lf 1515701)) (node (lf 15504007331) (lf 7231916398394055458848) (lf 15504007331) (lf 15504007331)) (lf 3408183)) (node (node (lf 52228882915343) (lf 9372080982320913285148) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671697354924) (lf 8707493781512778776584) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 69826438291503) (lf 129755526299716) (lf 69826438291503) (lf 69826438291503)) (lf 3539327)) (node (node (lf 88255274378863047984037892) (lf 9371954890327439704108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794243) (lf 84671790792716) (lf 1794243) (lf 1794243)) (lf 1153058410315284664) (lf 1008913530189774888)))) (node (node (node (node (lf 1597573) (lf 117661167542358) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8486529190285791756334) (lf 1368103) (lf 1368103)) (node (lf 121510330785989) (lf 8707601870102859120652) (lf 121510330785989) (lf 121510330785989)) (lf 14020102025499227619436)) (node (node (lf 774704907278172292) (lf 136350046027806) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243471) (lf 1153019920293822476) (lf 4228243471) (lf 4228243471)) (node (lf 69825364418591) (lf 140747018862606) (lf 69825364418591) (lf 69825364418591)) (lf 3227913)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 1112518862144634928) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7449927719) (lf 8707863089876363362336) (lf 7449927719) (lf 7449927719)) (lf 3244363)) (node (node (lf 8191075032088930599054) (lf 9371729708147047514152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 7231844327605877866504) (lf 12819226783) (lf 12819226783)) (node (lf 2056437) (lf 140753461313646) (lf 2056437) (lf 2056437)) (lf 14362435670))) (node (node (node (lf 2483134469) (lf 1035951072684589152) (lf 2483134469) (lf 2483134469)) (node (lf 3288670217) (lf 9150593984532266614870) (lf 3288670217) (lf 3288670217)) (node (lf 8120967255) (lf 120955675049996) (lf 8120967255) (lf 8120967255)) (lf 115457138711704186634747998)) (node (node (lf 1237139) (lf 95669054717996) (lf 1237139) (lf 1237139)) (node (lf 35737416622121) (lf 990890333842407438) (lf 35737416622121) (lf 35737416622121)) (node (lf 1144037465621446814) (lf 8707655920994969059354) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162395)) (node (node (lf 51129237069837) (lf 7896161310237346398232) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 15839158380) (lf 12416524441) (lf 12416524441)) (node (lf 7449960547) (lf 130852890460196) (lf 7449960547) (lf 7449960547)) (lf 3211625)) (node (node (lf 10625756967207516225564) (lf 8486529186987256873000) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953460897) (lf 8781442887394336833544) (lf 12953460897) (lf 12953460897)) (lf 8389599349) (lf 864774700667502616))) (node (node (node (lf 2617319431) (lf 86871619387416) (lf 2617319431) (lf 2617319431)) (node (lf 1342104577880981538) (lf 806241099449761800) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14967070931) (lf 6493947546356924235790) (lf 14967070931) (lf 14967070931)) (lf 70927023808577)) (node (node (lf 12147990661) (lf 139649654702126) (lf 12147990661) (lf 12147990661)) (node (lf 434227) (lf 882793495881351200) (lf 434227) (lf 434227)) (node (lf 17248821471) (lf 8707863086577828479002) (lf 17248821471) (lf 17248821471)) (lf 3326251)) (node (node (lf 121506840682637) (lf 9297933718055750565916) (lf 121506840682637) (lf 121506840682637)) (node (lf 12550774941) (lf 1071986465699643500) (lf 12550774941) (lf 12550774941)) (node (lf 1639378441399468076) (lf 130853695766576) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3391859)) (node (node (lf 1008911880453079192) (lf 963880282963492908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111478853765) (lf 8707863076682223829000) (lf 117111478853765) (lf 117111478853765)) (lf 1040503) (lf 837756401438113822))) (node (node (node (lf 92919001325701) (lf 116558702215196) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686309) (lf 806229005090111500) (lf 11879686309) (lf 11879686309)) (node (lf 12839492374438441811996) (lf 7231916388498450808846) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224751809)) (node (node (lf 10671546503) (lf 15436677222) (lf 10671546503) (lf 10671546503)) (node (lf 2007221) (lf 1062947929356861476) (lf 2007221) (lf 2007221)) (node (lf 7315693637) (lf 8707655924293503942688) (lf 7315693637) (lf 7315693637)) (lf 3440955)) (node (node (lf 88521357615255) (lf 8264916051025648255006) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671294636188) (lf 6493893499862860808200) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16040943791) (lf 8781641078763290329156) (lf 16040943791) (lf 16040943791)) (lf 3309953)) (node (node (lf 99517145063587) (lf 9150620983040286703660) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925259) (lf 8781343810401557757964) (lf 1925259) (lf 1925259)) (lf 8389615675) (lf 1008900883859898412))))))
set_option maxRecDepth 524288 in
private def p28822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a41fe80930122322c25c819f0f770a7c3f287e708821eea645cd6f065e06a41fe8e43097a322a721c09301220e54080819c9adf0cbc30b81a907fa024c00c8029012235a40cf87df097217a46b7868d0bf2173c2e880e69adf17a407785fb1c0535a66b4880f1ca21f1a6b4cd691ca61efa6b4c1bb1c85322e0d480930122067c6454d01865e06a41fe80ef0eea12f414f87e70cb21fb24a1c4910c8500b6016802b0032008407c89428f3f110c3cf4cc38fc2137c14f4c8b853e1e1a321c093011e190c5f98b2b828232ea1a5c2e102420d2a594c2e106951f7e04980910f170c24182819c8eeb024c0488e6c8e23024c04884df033e0c8c19583290fba1fa43dd85d10a391bce1c183890fbe1bcc3f64643827604f461445f58ee21dba197c4090f2d0a7e0498091053e32f40b68c84853f024c048816f02e2317a14ec5e3068217d20e4c45502ee04920bac315079105ce731809881df02446458b29164e024c0b98787165605d43c5829f053a0a843888785039239240cf87b7092e12b4321879f0ede1dd43b887630e0a1be4618878101de0c0419783250f5a1d743c74c318126024407a80d5033a1e3c1ca8dad0f251c460b987871656024c661808f186204ec09f8d0109ce35a21d6c7670e2105d60b987871656024c661808f186202441cf82af063206740d381c909ba39643c241738126330c0488c8b02ee35bc0b68d0102e605d4594808f18622c9c72d84dd1ad204fc3c281d303aa1e043c98329075a1c2438287630ee21be43b78301043e0a743c582b3055e15cc1d086430f6d396e0498cc30122322c0b68d0102b2396a6abc63709212cae04880931656355c3c98e6d872a0f24184819c9aaf355c0488c8b165634043c28093033e125c5948cc307fa12dc3db84b9071204040ce839b073e1e443c583490542097431f87890ede0dbc3b8878f0e0a36b2595ce5b038a2caa735cdb70d4d2cae59587a30f02112c22387ad0f36173c2f94e69879639960208e65012d39860808d709cb7355c3c24d71881a10d26abc0931986023c61883fd027204ec09f8e5b1a0235a431b8e23091e39846b88d57083609d4733c3cb013239961eb8e638d621c0c38c47bd8ffe200422587bc9cc3023c61883fd0082388c6ab4e5f8632067272ecdbd015d396e0498cc3011e30c41fe81390922396609f8d689c7f024471f44b78352024c016802b003200840488e57033e12dc1d1819d12861e8c0dd87809caf1e1c0da87a29cab1e1c0d887808df71dc437d4e53836a1eea728c1b103761f9a3e7c84503761f3a12dc5e50b02096a727c7930f5a197c3db4e4d84521492723c5e30be939162f185f69c83174c2b586389c130e541e44e039c82380a363c3011c121b1a720ce411c89201e33288068de70e7472346978d2e1bca178c2df05e1392e2f286030c9539260498091095e067a723c09305d2183c1a94e45903619a44244e4383661f82720c65d0cbe203a71fc585056538f607a83a30339068e07a83950339067e0cf8315034538ee0de8e398d5238de3b386ca9c5b0e8c716470b8d2e1c2a716c09301220404716475d8bc6174419b85f48d331a643ae859a9c6b13bc2924e338e0e1bbe3b586ee9c63183c32746f58d321bd418042318462160c2934e2f8b660c7a716c4b7034d30b6304863890ab0ba42f2860f0b75214613882731859204e42888550cb6204a715cd2b04ea3052714c2750a7a156a15ac6030c990ace15983130569389e0ad81e09c4b117409849478bc617344a34dfb8b5e145a4d2c5e31c4914762f18dfa8a3314642d0851c934726944d0865d134538961a085cf0bf1388e0ad8427091d38862eb85149c3f19e41cb864e9c3b0cfc12c4e1b809e37b20abc1571c2d386606b8e17811e01340504e15823a063c18f47438676072c08e45338e2e14cc349c6930e85028e047828f009e028a709cde71c2337a4707c7490e271d843894e0d809a05940504e0b867a17ea370c05107c50a8e15183010dc238263b186f89c0b178c7024e07811e01440514e05868217ea701c85510821984409473f8a6e1d1c3b3873e896317a42be8401082612c43068433062a193a700c59f0b6210b2140c281014537fe19f80f90239096e114852684ab0954183825a928f0d042fc494381ea03cc25d83fd006925064a08943128e10e44a54dfd868617ea6fdc3430bf126c64a289b5137210e44d84945928a26cc21d89ae928b10fc22289ac928324fc4a2843b128124fe21f8445127d37e604880b49bef17342f94df5807e09dc6f9c0991be30b146f7c6a90ece1b926f6c08f014537ae3b286d69bd30f2c27f803d07b11a4604c86ab0d221c4c1ec4de789fe15626f2c6ad1bc71d5c3984de18796141402183d89bbf00ec11e80708dbb1a4c36e4ddd8a8e10026edc11501c1376638b86d38e761b4a36cc7670db1375e14d80ac9bab02b46dacdb50db1374e23184009b6300fc6d880989ba3150c14c82608bef172c2fb4dcf808608ec28181f69b9b02240438dcb867e094a6e4c33b07911d7e3b5875e9b8f14f42ac4dc5849602226e1c6d70eca1a9a6e0c0ad1b7f0fbc1304dbd8d4e36ee3b286b29b73044c18f4db78eca1afa6dac7670d6936ce3a6873b0d5d36c60fb86ab0da31d8436840d3818e034c01a420d8402083401a4daf81f210ca6d6c3230751) (ReplayFast.packedGroup 6 0x29604780a4813f023c04f45f38bc617ca328c5e50ca114962f385248a43179c29045238bce148a293c5e70a4d13ee1e884fa87cb0f341f243e3879a0f8a0f6c2eb03d902de04880b68167024405940a1811e02826d7c5e91b5d10c62f48430886717a421944378bd210da1f3c3cd07cd1f762d687dc8dc30f3437047558836123a39cc57b094a1d543ab87389d8717bc29b4ec1863e045c17c80e09d7f0eb434e43e780ae109428983e69d57116c75547eb81221faa75ec2a5063d1d6639d87589d7718f42bd4eb982b604540f04eb7878a3aca348c04104fa14143484eb380c63aca75ac27501313ace032831e9d6309d404e479f87b21d7e70785588d4b023c0af80450141166e1e6879e811b1c0c352408b8116005c046421d8602166c3af86f6842b087400e8214816b024403482ab01693abe20784689d5b064418f4eab88b216ea741c0410d211b063b386c08d9b3a0c3664e37805e039a396ce370e590f861e683e09d3b024423181971d393aa611f80749d4f1a74354c7670d513a961d388ec9d4739ec4774ea1879a015c1f147318e621d5c38a4e9f88ae123a74ec131004602ca3f5c1810fd5395e306864e9bdf00e411f8099138b37bc16547d180721f424e1c9c3137619744e246d79cae1b5a74dc0611d33011c0424e978d521d9c34e8e95821601ba749c8f711de19744794e9189aa11ea747c5bb1ca20f4420044358bd20f3c21a4e8d800a0982375c7030dd53a2e17c82129d0f005c7434e89804a085a743c02504253a1627e85589d071d5c3504e81808213fc3484e7f879a0f9a73ec4d308f139ee20488ec9cf308fc73bc10b00e939d60b784cd0d3f042c0de40778ec21a7c03ac077000201d2739c41d1cd138360478e0c9ce3109420f8e509cc30f34730474381ea1d0a737c6ad1862070a736cdb30139398602a83e69cb717a47304e59897217a408084349caf1d943874e55844a0ac241bc091098212ec059840d106d1afe35f87650d91394e0308df88e17115c3854d718bd235c2728c54f0a9a16ea727c6171c93115c26e815b0921390e10c82f9063d38f614b80a89c6309bc2ad4e2d89a211da705c4e70815380e26e8e229be70f442dd4d6f9bd61d12680c115010d330e1e683e90f3d1ac638186b099170e9c0df4c318eae1b324a1c6e5058d216636b87650dc520de03384349037117c40bc5e90869204e22b84bc901f115c32284db09791f8e04787e2901b024c3f5c0c11c491fa604887e380c202ca3f0c03901310fbe1f787c6898317a42f284c08fbf17a42f284b88fbb0c3c2db85228fa3025c35386a90eca1d9c35f869d024a002403847cf807201c2361c7570d851f2e11d8df48f8f1eec04c47c38e9a1cca1dbc3b7078e0c7a3dfc2ed05d600d23ddcdb30ab51ede01c823f1be51ba639d86e88f3f015421383e08f0f061c0c5831e8e9b1cec3a64785867e047233ac3fb0975129e30685e50cea129c325457d8afa10023c0c0fd08651dde2f2839d1c61193e2f2864e8eeb204c3ba88170cae206a3bac65f0cca21623b8c1e51b6117e62f185f88edf02ac3a3c06f0d671acc3b2869a8e4b301409f8cfa8e230c2418281a68e17137424846f380b619f604c86a90ece1a7403746778e4a0fd2339c4e70921190e35585fb80e217063b0869e87031eb433187a286db178c705432f8bde1eb20d1c5e30bf503be0d187b3065e0db4077432f865e03bc0d485c107021a0c07745c18b82068c1fe89430fb517060d187b3065e03bc0d4868507031dd43c3432f81de068c00c8029065e1e140d786430f661e8c243836701d10cbe07781a306da1eca14fc3fd097a390c25c40ef834603bc3d941bb8ece1d1a077c32f03520a7c3ef80ef0b8206a4049809107fa067c25c8101033a0e6c1c084970f461e4c3db8791037206ec2ef86010f0a1e0432087770e1630c22e0c6551c8a380a077c1a30f66170414f8093035202440cf84ad0fbe0cbc33980ef0cfa1eb43cf87808ce719547228e4e8b830cbc3db829f0352024c04880f5033a0e6c3c886010bbe068c3d98381062e067c24b85c101de190426d876f0c861dc43c287051861170632a85f71c9d0a7e19785c10f2603bc0d183fd0ce60a7c26087b70cbe17a472a87ad0bee1eca339c7ed0fd6197c3f485e30bee39522e0c32f07fa170425e829f1cae1f822e0ccc31caa19540d181a909be139414f86430e221fac37987d10cfa1fa406b80d50fc61f741d485c1096f38cc178432f834606a40498091065e19bc33a8817108a06d43e78e3d0fd50cbe19780ef09ae12dc40745f7868617da0d1c32f0f76068c40784b70f760cbc0d1880f035219cc30b83fd0126024442487c70cb6067c3ef80f5033a03bc25c83170f85068e0d48673012602443df867703461f1e3dd832f07fa1f9c25e829e8f7f19cc19d81a907920e5c68047bb8f7e19cc197861703520ff404980910f76067c3ef80f5033a0c5c323839509721f0e34685f90b4610d23ddc787065e0ff414f84bd036a19dc3c94673865e322c3398e2d1ad219dc3dd87bf89ae03ba3ddc32f0f4519ce645832f03521eec3df87c710661f0c40787750ce6110c42047c3865e12dc64547bf99161eec0d4832f101a1f0c25b87bf0eea19cc21f87ca901b322c0dd84d70896110407788370ce620323ddc32f07fa12ec3dd4c8b865e)) (q (ReplayFast.packedGroup 6 0x404e6f18476a02305140c28ecca01f06340594fc79df611447e3500d852a02da36ac6d50e9d402e11e82711b6140260f281f6a00f00e4802c559200736cc04c500188a61c6a7ffcdbb0dc53ff626d84909bb337641ec479f879613fc3cf4ffb88c60692131c26f00b6098c14b86dd0d7602a27fcc03d1dc13fde05f831e9daf3ee416680f51d351be676b86f89feb002c0384ff3820e039a7f8cdd903ed3ec61378fb09fdf00f420e8e7d0e620f5a7f6c08d00e106660cc80b29fd7118422f8fc89fd33bcc2ac4fe7808614141ed4fe588a639f27f1ce7d0e561cbc6db8713024a000c1eb4f8b82163e2a7f0c53d0e353f7e14d80ae9fbb0a5c12f4fdb8a7a09bc1304fd9852e3f5e29e82609fab3f541eb4dd7880e375a7eac7311e213f4e30d84d508fd3f4618c82b09f9f124424785d50c0a16ea00ac0150e320f62307c60f073a19327e6c16b127d3f2e1cd81349f93141c28685ba9f8f378c1fa4fc59e223e1c7e1c6bd0e693f063ac86ba9f7f05b449f4f8b80b63e2a73ec41d1cf93ef62828fb49f73018475e82471f713eee18f8fb982323a6a7dbc101086d3ed629d85589f67174c28b4fb18a7a379a7d7c4551f47100c37b4ecf80c23e8c7674ebd81663af46fc4fad9ec602727d5c2ab055a0c7a7d4c4211ec13b3e0308ece9f4f10f40de4fa58332066c18f4fa3816637e408c81111d7b0e7c75e4dc5809201846e24415882a205a788c4c91e213e860a780c102693e7e22b848c9f3b0c140d04f9b82de11540924f998a8609827cbc06700d20c7a756c1951d593e567b084008d7f114c0b681250d7e06f274bc05b1d2d1b0e229816d0d8604927c9c1191d653b5676a86b49f23009410c4f8f9ca2374a7c6cdb5015d3e2e0b884cd1f0e1ae60de8c310d713e2634d8dbb1f0d1d9e0a787669f0f10140b880aa9b7b02ac6de80969f0b18c421484929f07151c6e9c0931ba53e0619a811c9eff042c7684f7d808213fc7bdcf63012d3de613a87409eef131c23b4dc1852e07946e04f75808a02827b9c27701313dc602380869edf0ce41294f6d880a05dc05741ff83fe00d27b5c0e10bb6038a3b8c27704761dc27b4c0b50f0e1fa27b3c04104ee3d9628180991ec7398c1ec4f618a9615242dd4f5f8e321ac47a34f5d8d2614da7adc2711dcf150c0f28ee69eb309b42a187e11eaf1ac433b4f559d5616ec2a584009e5f00e47974f53879a10027a8c05507c53d3e06184189e9b14447504f2f883a0f5c38c80eb8d623cba072c0eb003603927a5c27704721f8475387ce9e931aa47a3c26d01313d1613880989e8700e411e8f0d1d7e1f3a7a0c2990f6d3cfe283850d07ba3aac24985678ace100279ec2710fc13cee23285ba9e7301c434e8f378d523cba79acea701313cce0c08ee89e63150c37b4f2f84da1f82796c2711e571f84794c6a71e4f36ec3be4f258a223b2a791c24701091d8635786a70dba36ec3b04f219b863742144c2891c0d3c7e353809c9e3b015c2888e7e9e370e7430786528efb101c3be4f198166019c18f4f17881a10ca775c4071dd53c5611f80711d7e0f5a789ced30e5504a622981289e23114423c4db9823636e277dc4511df53c3e35880969e1b140c1ec4f0b807a1c4c7704f09801602a2322c64509713c1e07d80ff00691b0e36186b901553c1620d83d69e07185c2ae4f018c36157a77fc023010d3bf60f282609df7131423c4ef987c23bde2eb85169deb186c2ad4dad852e36b435a80ac9b5b1b6429e82971b5a1c6a779c6f70e893bbe77782609de33acc0424eef8dbe19da776c05101413bae02d8dd69dd305147664ee785420982772c4510ced3b8e0208ee1883a0f5a76fc4230b753b761f9847a9db705143b34ed98a16144c2dd41138226091a760c0531d813b5e3ac85789da736dc2298ed302493b56228871a9da7004437b4ecf80923b3a768c05b00dd3b3e12580849d9b03040984eb7876a3ada74cc1151d313b2e02a84271cfd3b261548df89d0301041eb4e158a7a1bda6d6c01304c124fe02d80aa8fd709ec3f0477f821e045c18f477d80b61dae15080ac8ecf0304071476588b2116c28585ba84c714f414b8262839305dc0e480090155093e01780e0848f091c127831e8ec7016c3538dbb01591d86056800b04c11d5e14b80ac8ea303d470a474187963a02348c3cb0d211cf613588508503023c1404641889624fa1ebc3cb07ad0f6e1e583da87ab0f2c1ea43d987960f622efc5df0c8118fe2ef863e85df0b7c17742f385be0bca386c3831b591c0e0a287ea8e031c3438043018ec60c0200ac70300291b7e38186de8dab1c0c36a46bd8e061af238dc7670e351b3e3b386ce8d8b1cf436246fd8ed61bf239dc73b0efd1cde3ab877c8e531d5c39447278ec21d02391c7610e4d1bde3b286f68d1f1d9434747218eca1d4238fc7650e6d0fd639083f48e3b1c7c1fa471b8e3a0fd237cc72307e91bde38d83f486031be418046958dee0c0200ac69500291a3e34780149d8f012c1f145f78bc617da762c68906d939362f38e4c8f0310543c042b58bca0ad2118c5e7046138d62f38e349c3f179470f4e25812638926fec5e31bf937de2f18df68267024c099412f812604ba09ac093026904de04981368173024405c464b8bca192a1a9c2e906a5194e2f286528c9b17943264131812604c220cc3cf0831) (ReplayFast.packedGroup 6 0x3c2c35551478836399a8a2c05b1f0d450e02c8e94a2830504739513f80da0faa805c1e50a06402a89ec27b0e8144ee2008df3879e37ca873d0e70d5544e601e827501321aac3898de89f13016c7c48e949fdb08fc7f68de8a26f01640b580b28d331a643b451358b9e17ca899c4fd1ea1404623190109fe33fc41ec4dc1847209ac02d803b1b8144c60608136815710140554dc180e21a6c6dd869d0db23702897c2971b7e1d5a7f6cfed0e3144b62068430a25711447d14ec980c23b22894c2770139415e03087e920ae394a893c0c1025d18863288777072e0dea2c3c587080117262ff862085e31724178512585f6086a891c5c705e1448633f833d1c89447e07a819ca18309cc6074f8d82c2180271fc24b042d38ce2e585f2908b0e84328470786f20e641a946979c660eaa015c02b00321d7470282188bfb06240c78f228bbf173428e43898bfa0e2437686ef0d2e17d4383876d0bbe0eac2648620900f101c7c68ee68eeb1dd471f8803100e2012416c453218239ac04d46018c5e12422e8c6010bbd0cde2e88336824b20b40924337866e17e2416c3ed01551f6e3ed884508ea20b288ec3fd09ce123a6abc5b10c9920c60b08d568fb71f6c238847310611f6e3e9846f0fb5446e389871c8fcb126424e87e4a2330f3c84c51178f4a1e8c01a5115820635c2889c8ef1d8a246282bc39f010e022482b8119044a0c7a888c919088221c2887c5ef09a22462886c5cf0a39442e323818f097944264808dfd1c0a022a883ce051bfa02127ffc0af1ffe0b1a882c1410135440e0f28dd0a20300fc7b950ff8c6a16ea87cc45721f143f609d8096a1f706040a3812f016e0d3415850a380ba428a87cc4d9097943de0f28264a1e73bac14d90f2927f101449f50f58eae43ce7ff82c4a1e3058c70b4e3d80b638f2877c04f051637b2876c04f014143ae19c83c8a1d301a415850e78b8239da872c4e10815438e34181e09dd310244594e89822a022a712c0c11dd211947128f6b085a038a3adc0171d111b7e36f875aa1c3240486fc409123143762778520a1b701346f650d98bde240286bc45302da049a86ac0451bd9434e34d876b9b761daa868cdf10135433e1368c38a19b0efc71350cb830607620a9c1531ee902a60b681bf0d961b243608dbb015e02a41f680090249432617d8212a18f053474e50c582b20f0c1bf50c3848a079c10950c1827e049285fc50f0a1216ea298c5eb0eba14d4298823709fa085239cc0b31bf205ac14a8738864f0c9c1794ec180a60bec10c802f05d6079c76050bd8a7a384a17ec217042a07a417e85ba85230a4405250bb88a604f4092500d82d640327a1c05b1e8542e61fd8563092542de11c8070a16b136420550b384f602623aac1390ea911de1eb873108ed0ede05981df00ce01a41db4433820210ca858c47b1e1f3c3c39a505fa0be0272857c13f1ce542b639790ab8e260f52854ce6b012d429e0a090a5a0be026a851c05f0de94286017801d01cd38de0298e370435427e01e8f7ea13b135c2658d1e8387135c0e1509b827640d284cc0f9102d425e18a830502394256444887f087622027c8c0171f2119f602d80390cf9424e02980e7212300bc10c508f9f220212846c04b1cfd422e03b86aa927f05dc49f5089846e01d20afc15f0149421e0b380e4a10b121c2ea8638a1070e8c3285081a10231dc27f8c7ca103140c2808c9081b7036c0658034a0ff10cc4a0507d83ce0fdc1fe804900ca00d283dced920f3015c73f507782c20dea079c0f701e600d283ac52d11fd41ce0ad842700aa03a2838c04101311d1e02d8747015941be554805b14b541b60b0906b8c5e12520e4cdb71b7610140e44f7b89fe0f62514c05b16e1289e0208f7a944b03f401a493d8a5a240249dc8cd119610fc46849399272289449d843f127928962218441145124e651289390896289a834c23f04762eba733c0411ccd419e02d8070a0cb014c0704f15817e03825f4c03d1e2928fe5f4874118fd28ee1fb83fd062201ac3df4a3789fe140457949419282190451aca35088210f451d4a35946e111c51f4641889219042218a349fef014c07280e305ce3fda831c1970fd1418613d855aa0bf379423c505d873e0ac2784c26f052e0b1c37286e30db236ec7848fdaa0b70b1c37286e30d5236ec04c80010151416609d827b0135415e07f80f5010d415609c80e0a0a7010480e4dcb810e02241128dcaa0a330c40de504f9bc611fa826c63d0949412e0b49049850a02923ddc7bb0139411e23181850975411608b83c503c1410e20e904187ae1cc423c503f830202ca81ec11920770bdc07050398a7a099281bc13f206b010404b4e1f8eba084a255c4ab1c3e16c46d74607806a1efc115831e8c0b18143038400a067005c012821a855b0ab4818c18b016d40be01f850120093a0e1e58e82965318045944a2f8b8a11d43104a2d9a0a186c684466f8cde0e842c282b494570e1c1d549ab8afa19324d4ca2b135626a429489a6945728b4297852d145528b6517852b145940b622b8400a05700fc13e8098a0530e8c3294281809e0a0233ac67509720e8c3264fcb9f963b32813c14908ba123a812c3fb091d05960268165013d3b7e2158edea047118c810c14b1d99407e01c901d8282025a80dc6170921406620d9017827e114c23c501587ea))) (q (q (ReplayFast.packedGroup 6 0xbc8324ff5807a3784282827904721c64725808d1fe9470609e84531fdd413e8278714a37f03040d051bd875a3fe229ac4490a6946ee0f484faa373185c718c53d1c6146de11b82189ffb115c7fe51b58a76156a8d9c219005e03a28d8c4fd07a946be074802f043546b620e8bd8a3570be48494ff3837a02ec7f951a9a1f61c5a8c7c119231d3f966f18fe4a177000c6db90ba9f631c5c3a68fb09fa30c547e851a78e2e1d342af51a58db23f5a062c0c500691d7e021850504f21d7a8d1c2e705d608628d0c0032175467e27f87a8a33b0a548bd519b85ce0bac2d285b70a2a08628ccc24d048a0c7a8cbc4290b7546560a68134a32713f46e3519185820af44cb518f85f241928c6c39b06f1041608880bf0209462e0b3848ea313378438b91878dba461629e82731df945ee27f853d04de45ec002875ea2fb3ab44064fe3883a114c09e8fe2a2f73ec46b78fdaa2db0e641584e8b80920934745516b805e084a898c2fb210d43ee3a68dc784de371a829c45320a542e629e90090daa1572829c13d08f13f761d384cf037d3e8614c826f1f41128e0b7845509453ef60dd86e48d2b1bf434a4fa3818205348324fa1958e35bc7de4f9988c644c27b9c50504f215627afcfcf0801373e13981e50a7a379c36a8dce85970e9c1654f1188ba3e82735c09100c201243df4e6380c20faa71bc2e705d6086a0ccc0670331370e229813f08f532a617d815916ab0efc1bf4b2780d23af2590c2a7016d2c4e85c857095f3027473183d695db114c2288b9695cb045474d4ad98a062b2e0f28e4a958f07947cc4aa782823c42529c2fb1c6e0854083908894a3085481982d11bf1238e22885431f452386124917c90130bb417481348d1f03ec07a9064850f33bc09f8ca8802b3f743478015051a2a9c8b5868f002a3f741438aaa8d1f005413482e505c20b8c02083cb01321abc35386dd0d1e01648bd8df88db709a416fc41d1ccd0b760cb80b2802b3f7400a8ab68257093404240158db6165417282e105c601041e5801509ce18dc0b084950922106c20783fb089e117422d83d71cce15c43878db70d1e0164059816b02562b2c13b8a50802b20242ca86db05ba13f47b98015158e0b7c17d826d1181005640484fd0db60b9417180410796060400a48098b2a1b6c16e880914a62b1c47185710c4a0b8416f82fb2066238456ac353073237e2563caf91cd62b1a529c6db0b2a060405980c100d2163487d480985c20b7c13b8b2111820d7446142dd85ba294c8c28147030203040598db900d23c643bf83bb03b11b6e2ca86db09fa2c4c4048a2715b2370c2a1858d15aa04ec5724ad989fa18dc7af48098c6e13f404882dd14a62b645aa8aed0a1e1424755916d14a618dc16e82df02aa454c24884e5164e44d417d84210bde20247ca4b5595b245b417182df0082454c20d83db0e2e1b4c13881fa96271b6c27e8595230e2c4a58cc2951ca52c4e56c8b13230a0504829814d0d5a3a746f1914b16311b6e36d8b550c6e2c825aac6db0082453c35786ab0dba1c4c1eb841d05c609b46e8858d16a945fe060814d00a60bec0744b218ae2238e29c8dc28db7165456c91890c6e15c42c683fb16421b6c5768ad90796238c565813b22fe39940b7841b1632136424648e385be0554248840905f6238a8c4c59507962c4c8c290530282053474e86a70d5a2c646f18451099211ec30b85710b1a14e47d18b209e77119c79d51878082461a7afc04122a6106c7af83daa2db45b456551879ec6453a8c2cacb1cd62c4a6e1c2e105c601041368dc31e8d460e1fd8570889b17bc2265181831a02da8bfc2e505c2010409d90a9024545f617a82149e331e1c78c40158166016400a412d86ee04b41bf517b852a097a8bcc1590efe07628b6c13b144d07e617182df03f11b6e17182df008209c428186db22d9376631b8e4883f337640fc4ebb88063aea36dc6db0da207ea7f8c1111d35392e0218ff09c4b051471243898cb20e22361c13d0d851afe09e86be8c43392c31048078542201a416c13f105940be13e902ea21700f474a50d7827a435a3edc1390fb500ae6fb802aa197138c88550c384de42f2320c1070c8140f6023903c94770c3c51d4f0d80863c322e8c4f92195170e02490c2871f0e3c2e843278b860c9a8bbc5cf0bf141b6274906c96530e3c594475f8ebe0f628bac05107c145ce07c8d708f0317a43c051718b9a0a727eec5951fb945be17d8214a2db0b84171854304c9294616e8ac714a242fa8b5c5031ee701047b95169924e23dc33289289fbb3f745854dc39b8609928b3c0f50349052622e814909213f760208fdd1b863d1a8b2c3a7058d458e1368e66a2b318dc8a94f739ee609dc35786d322b1457e22884a2a19718442a8504d898e413281bc26d228d39ae09f90371cd6457a75bc0471a0204540a281131d6e432a8b0c047022a3b6a8afc2e505c204a271fc0491c7d457626e848ea2b7014c864515985c60b7c01f81fa9fbb09b47ee47559d021d5481a515780a2027a406c14f101945561f48ec69fbb0b841718fdc9f7b09e47de515388ba05542494db9828e0d340c1812e822736e40438113011136e603280631b72091c045515184fa0272680c0471a0141763f4905d1ca5453e0208f469e9301047a4514d8e0a0eaa8a5c41d1df5452606480349e17) (ReplayFast.packedGroup 6 0x3ee40238e9b046e2bda725c27320112bde0f28e4b04d237b2166c2cd16022bd457b8ed71f713a6e0308e9b1fe2046475e4ed79ca61fa486a82a71dad2c068eb8e52859b3ee42ca8e5321aa0a9415382cd23be2c0457f8ac6a3bf09a414a90fea0c7475c6fc4fb99f72394c14a86d7231230627dcc5950dae310a767c04924712d462d481ec95cb1c4c1ed46d78dae394c1688ae4909f27e44c6852d13f51b5e1e985950dae213c1348ece909f1b5c125859523ed1b5e2ca8e53054e3de45a881990dae47a49258fb88daf3de442785951d92394c14a86d716a2418c9038199054e01048f24b519d923de472982950b2a1b5c4278b51248e050413891de96a31fa472982a7237e3b247bc82950b2a1b5c4278041244206445a891e5813a479457f8b011f712d460308139028240f45a88b531d7948860209207013a47948ef520782824942143c141050d2d9609d8cda909f0f4c5b282690b2a3b3c4274b658b2a481c427c5971ca60a9c15287e91d92059c91080f5023238bc326884f08ae136425c8d71091d213e1e98597244237f43f480f502ce165428c80471ca60a9c1528f7900c202448df81a108ba20247dc85a916022d940f685030bde213c01a52219ca60b4474d51e5a3ca1aaa90ccb5f16c20c7a7ddc18124412b1e7f88fba8daf490c67986d7158d47a61388afe958f33cc5638d209627010435483ad012e0f641eb813916251b5e36b8f0ca35f03d40d051ad828e04c287fd2191e193d9631b91f89ccb18bc8fc4e3f8c4e43fa717c5a71c5d32a62d085508d1f056417d83748737108406180e2824f0bec02991ae8247048c093800f07e6099206ac0d51952481c71f8ca904fe1a3c71f8ca904fe0e6a71fcca901aa481c7bc80d5195209fc5c480410132399c355841b0b821c4c8f483d8995303540208f6524c1294e7fd8134910f0dbc07348778492090c18f40d5a48a014c1348a53049632a451384fd1c7e1d6c10a81e903ce021429280d510ee14ac4434ca984d20f4c09c925a94a709a492e924519521a3e7bc804107961a3c9168a27012e399427e86ab0836170452991aca45b0bec0298f79008204e4919922d0d3a0eb48d7c3d907ae13f420d91aea4672e940a08bd88d1f0bec7bc804107a6059c919922b0e3208dc12486b1011a419c04b8ba502762e64406868f1f4532a6134925d248a0e6e1e98159077e32a417d925b24560dd412186090736014c932802f0436174c931526581d21754931c5970c710e6e0ac83bf05f60dd49078f79008248cc38c808d245a29cc27381dd219a0e6c3bf51df9a8a352c8ef8ee2a4c33de469e52459ef2491292fc5ef124149767bc8c9aa4b7092c9154b1389fa106c589422f8c0e08bc18f515d88ae056c8ae525982b20efc0f04a41899618f4520525787f6124a900c5432401495674b8096a4a710143b74e9f89b23a7a928c13b19b1493e060924d828a0382925c271160132b668c813f195949261ae80e8a48f09c46a2524584e234f2921c27119e5490638c808d1d2948b6020922d046e419a91fc6370ae148f62d5842ca47718dc5894f93808e02247c9808aa40f092c8fbc27f00820f4c9159207027247da766c14d1d9948d60b5814d089e3b32900c04124013b3e024824b2472481c8ad8ecf09e648d291cc2e705d6084a91bc1111de11a3e347811ca46b167428a523387b20f5c27e841b00a609fc17d8167235d48c626c8bcea45f08f480445cf9c8a391c2e784929c87014c8d1802500ce390a8f3c2e723cd48b6020920705f6456c27e802f07b2419438c8107011a3b42529c27f14a548ae02982fb240e456c01781e91c4203a2914c10b09ae04ec913c1bd244b38e404b5223820e3e8a31dc63b1d26197c3308918a443051c0ec521f8082487629d879ea3c344ac8f0521b91c6478290cc6d7158d0b6e11b82daa36b09fc470447d8c3646d21fac3f51bc611f290bc5b10c71469e8d383d8a42b185c33952138a76155a3b7c05b0edd483617d920ca42300bc00e80e8a41f0b9c1748374a41b470c8ad520b8a0a469c6f052098e9a38a2903c27f22dd47268fd86172391379e0208de6a00709d43f04de7a006379a902c53b1c25480e13f8ca888db1c5c38787190e9a1bdc358855d08da0272900c40723ff0a843b0c7610131477604c86af0d4e1b746dd91dd015947f60b581dc8eab1aa41d687549fe705047484fdd827605bc7ee4e918c363a427cdcf9b02de3fca8fdc041091a124420d813915f147e622e815509213e8e17d8fa29f3f13647cf51f7813a13f47b14ec182b23b02845c23921164402251c40309453e9e21c8fa69ed304ec0de412b80c204ac7b451f582ce1252835c16720d547ce29d8de69ef701047bd51bf817e46fa3ddc61b0f7542a609d90a91f3547c61e881e900693e6e09d8f9aa3df185c7144df19be242ca8f6c161092947ae13b8d3ca3d313f452951e786620c7a725c5031c9547963898f0ca3c709b446351e18e1e3fe28efc731229547760058fd6a3b7030c21646f98a761be28ecc0b30046038419881d885f30be407251d7852a46228eac2f90689474e2f485e5097d474614c854303ca3bba798cf310e1d2b2e281826b15951d4e38d8752a39f40445f9412b8092046c09551cd844a094a8e5c393056147261ec8e0f0ab9471e29d912aa38b10346d780e0a387)) (q (ReplayFast.packedGroup 6 0x67c0d28e5701f604d270cce1922e94b8e1e683ea9bf7167c6fd52e189e607b2256c4ad1f6d48be2da85af08d135be01d922e8abb14f40f2855d1ade0992856c41d215a11fa96fc5b50b4210b2954c781006a040c21b513b80da04727f6c4ef1c993fae2cb81a2909300f47f646cd9c961b546e346bf82c60282001c13d0d7e05b400181bd0d9a3dfa311c6230ac618c489d483b89c206340cc80b71076212440b45478a8e3d4a7cac055079a0fa48aa83e10bae3fac2118f94a207115c213918a9f9301547e483e29dcf067c44c49f1827627c2715d097235d27c60e486a7213527be0b7813b1c76426a4c0c2731dcd25fe13e8ae4882310442078134909316c422f92a9097920ee25d84bf08c24aa2419c2e706660c7a3f6c395039e06923f2c7e5109220cc24f87e68fcb1f9441d849b0fd921464288e2a92fb25f44f7897f093e27da4bec9f112fa12644c049f1893612744f84a35860e0c6408e46418c8228d27e5c26b220510560608fca820b018c08240fd81fa105239cc4030e713cfe1e68f3e85fb468c17e4fcf87f63f3a6d6c26f1b594b763058400a1771a4c3514077847e01da73ec4d321491cae0b684d3083a114c73e904121761caa96dc0c11f9649ea96cc3d307d54b5e71c9034a5ab0fac85a4e979d2e407a969c5ef257e2402968c0c90425073622e8055084e203471181cd1db54b3e2028dbb0dee00347c352cd816a0ab478c4ed3874e39ea361c13f080e05b476986a7203a000400186c292bb17bc4ae512f8002001489750b7807642da779c53b1de63ed2965c5b50a2d4b2613c81f6a37b3bac8de86b4a0c314ec83052c785361f2a962c6af25871b747ad52c18b2e13b295fcdf7226a398295eceeb25771acc75452b9847e016c7a4869d0f9d3f7e2038fdea56f165406a41c3874e042c0e152b587d2102a379c03904ea1bca8ffc27523fd47ae13d91ea9dff006c77f52b385ce0ccc3c352b186ea0dfc957c60906a54ab608a815903b1461e8c386aea55710748b152a98b0a0e84326401d804a007404452a784ee09ec6a252a5a4de0ac2951c5b9102d4a861688e5495cb0104572809ca53f09f413d8d22a53b4a646bb929b8a02305a94cc4ff0a06307a8e6c2d123994a5e0238e248523058c14851d7a3ae1ada94ac45d029e123a7e2caa702823f1439a80010d624072854c46721514a4e0259291884e49269249152a51f106c8a9528d80963b1c1f085d709e2145a8eec27b052e4772945cdb504cd380e22b8e02a51336ec6eb518b89b2462a943c3e921c94a1616e81971f3201a48b680b6a507065c25e52419ff200f402d9240a4e313f47304e719ce249c27f9c27b220a1abc356874d1bc63bd41f98ff2a2cb09bc14b8ef51f7a4592784c3a71e1110d626c84570332024472985850afe12e421a902ca503136422b863702ce124293fc039013949f60a890ec845b08b427b8524a493059c06092491e21474613591d0a4f703048c78093247a49e470080491d663e8c06e8111063e46640f38219006a175c6f9523d8b3a48f293cc5b90b4a10b293bc51122a94496029912481ef03d407b80b2a4eb195c47a52738c7624728d2c54909f5396e8d286b4901f09d4900464588ae191472d880ea4e30f34816526f9bf20e7c059526d8a22015c10b526b827e025a055c05b015549a61369104a4cf0ac46fc524d808e4932932c2e905da06040a2812ea49b0b9c17681152499498e2d285b905ce0bb421680e8a4c300146e84ddb808e376a92ec63723d92b2e11d8acaa4b708f411d8a5e851f0bac173804f051e084a8f4c28d23d149460ae8290a49709b49005243a1461c128f4c2e905ce18dc0b0837c94ff374414c885990b20b12386c0910e19171e53e816d14fd0bce2e3838905e524de14c89369fcb0a341bb407f80fe01e401a496184762bd249bc297158524ae02b828d1fc906ce02285b70b4a0bac173828b0a2a086a0d7c30306220b9c1769242835706bc0d981ab12c106be49b81af12553fee14b88a680a3023c1e680510f7d2a4e13e91e894ff05ac17482ed14fa29fc0b8813708c62a4a404c30d06220ba4176812f1ff620227f2c2eb05ce144410d4ecf84963b3a74dcfe50d591c360308e9a896f0c8c25b870ca4670554919524586060c4408e5243823a0382919c45d101148b6071833501d1488619b907e9e0713f4781848ca32b1b240de44798e8a1cac2ac847909fa106c1f250a981820d448ca4f578276004622a90a90806025c0088f569e2f106c8bf45239e2e124a27ac4f50a4547de0b38492998f04ec66351e5879a059c2cd8f3f1d95093e127915aa3bf0cec08e4b01809a2c028ebc5c12215418e39b874a95cb2b9435550098c6e2c4a7ccc1971f313fc606091949f73114c09e8e909b8b186c9094ac789e21542166cac71b8a0fa41664ed79ec248fa141d2390506466a563c2cd158e16a42ce91550b2a145a166cac7059a2cba764c14b1dd93af636a8558958f0b340308091158e2cb474dc3cd00961efa563ce53054a0a9c1688ac6948f37f45234b6189e215442cf851696bf292c6fe894c95ef09cc13a8c1693c314044f046d78a02213a07cc0f9086d0b36166824b008e165436b83d30502466c5488e9a859b3b241668af71a7d2c061428dec95ef0b342ca80611d922c0457b906316c12c065808b5e95ef) (ReplayFast.packedGroup 6 0xe3e37e8773071e125c27645bf81ba0d541b189d305c20cdc4f485dd0d164bfc25588a3043e27944bd838d069603c434a41ff83ae03741aa836313a617fc19b89e90b7e1a2c1b283350b921da437d834b023a25ec06481ff03d6431c3ec48a3872e12bc32790a912dd2226594838f023e125c4b7446f87c2146a1f2c97704da09c469342fd91d630d2143c49712fa07b61cb864e8243037409041658a7a4592090c0d906c60d9404f816505fa0f9417d828703da0d9c090846f1112075c24e4889981e301c2828c0288df0d940b28367093a1a2c19a836706aa0d941b181ed05fa0a1c17d80d907ca059404f812108de06a417380c9111622241d78f929113222460b8bf5187230f4612813d04f2186c4af488990fa04f45fe850517e111be54c8a850a0a2a32090c36706ca059423781d701b20d8c04f82fd07ca0bec064828706aa0cd408e88890fb2449c4518c0717de10744b389830242288a451c90b083a2fd45f5813d02da253a0b2c2fd02ca23f2445d1271fe21f6475683f711cd059617e80d907ca0bec143816503da0d8c1b2809f189630d42828c1a90a309bc4284679808a027a239d20719590a1e19a867903ae047417e836706ca0d8c239888b0cf2075c0b281ed06aa036406482fb11121f64893887d02820a1c13e8cac9117234c43c84751191222616680611b9637e2239c2fd11fa0d9c1b182fd118e222417e836308e6231a33cc33706c6148c1b28367093a19e2444c555120519e619b82fd06ce23ec48184730aaa228c490447382ca07b417d924685fb0cdc17e836311110bf6445867902ca07b41b1836506ce102423989170106020417e809f12b2313c6148c4b077e155460582fb09ae306c0f889ba92b305940f682fb12b209f4923495984ea351248bc16503da0d8c1b28335023a036417d83bf013e349c6b2827d18510bf6445840908e605940f6836306ca020404f82fd1aca09d461442fd86ca07b42048083077e0ebc06482fb06aa0b343ec8a5306ce0bf448b88a3888a242a239c36506ce1272237c8a308dd11c64ac847308e227d2239c47508e6279a44fc6630cb2280a445c16503da0d8c1b2836701b20bec04f888911161fb695387ec9117102424e48898812148a33cc16503da0d8c1b283670782036417d868b0cf2148c04f84f7093a1fb66258279183519e61b18365013e0bec428852288e311c44f54523919a234422288c888330ff41fb803483d70e540f5819c8767430460142fd924a22e449088890aaa07c46594165819205920ffc3950fda07ae16683c882cb0ffc1b2836702ca13646d784130a4505961ff833502ca0c5c0eb84e5079210242f185e705b226a20b2c3ff01ba0d941b38165072e19e426c8e570925059617f836706ca037444f888b211a495c0f6836306aa0cd4173841903fe03640b281eb07260ecc1d782fd00f6231c27b929d11f913de136885085fb0f4401a84f70b1216620f5c3d105ce479c75981eb006907fe2d783d10b6a012417e81ff113f0ff4249488b87fe075c7c044199d56106227ad1d311150ffe1b2836701ba12520ffc04900f207fa0f6c36706c6227c27a896907fe28f42b8840b0a9201ec17d81ed229113d619a836706c6227c345875d05f616342ca840904a615c427a89a892d3227c97f836706c6460c1b283551f02075c0e583b1078604cc4e291e71117178c2f4849915a62d74445888892b70c6c593489f8b2a227a475ccc71a09239e0348a3891432db411e8c14893b12744ad489f81ba25a2445c89f11420484441866311152286475866311cd227e44e86631141222644488e90242227a4bbcc2904d6306a4b4c36706c60cd4189836512d24c044bb859307910ffe1ff857094730c4c18d8a38948b345c624813b19ad25de91d8313147a072c1e1857107fe0fec2a589ab097a25dc07c9095093a363251ec3f90ae128e604886071bf127168c184bc92e33d1c13689c492d3075c34583c888df25c44b3846f12d11e6e88b87ad088a1e6a4bbc49701f212624bac4450f610d2e1c6834a92cb264c29789fc92c7198c32c89748c2b18544b249158a4a26a2487c3fd091d228e451847108e628f2451ca3908ea291244dc1e90b75127609c92f9121d126e2f78cdc8933258c24d88a30932226a24dc49b093a24524b7c1cb072a06824a8c2cd07d51f660e589508fa71f4c3ec496d8cba25da3eac96b12da195c4b747d38fa611143ea530581b2027a981c1e7042d4c06344875ca5fb101c8ffc53b23fd3e4e08e8247848e3e4a4b1c91d1222127c44e4951872a4bf230ac9510a5a258a20cc4190c2a16ea97fc5e5072e479a97eca5303394bee32b89bc949f262c29789f2949b293c52686591485294e529812ea5f311d42398908a5ef01a405942a580d20a9405c52f188721e824adc90f110611bc43f490f9116243c238891a92b3256c4af846f12b1452606c9148844f089c9785297822a4a5a8cac16d0392465274bc0391d2d4bd62a784009b87134430d8dc2a4a710ac83d483782e2494a337c4d908ae06348c090f9106e19bc7cf4f63807a3d8c3f04e6fa03e050473752f382e23f7a978c22300694bbe2798034a5db182c32552eb82ce48ea974c41d09a241024bfc50512fd4b9e1e588e2a5cb163c6b04e6d808239b48f94ddd812237728bac0b300ce10da09ac7770746)))) (q (q (q (ReplayFast.packedGroup 6 0x22fa03ec0f106060c3c12c825300920c3415b85a505d60bb4179840900fa020c2fc849d222e2374225886485e70c3c078830d056e0bcc24ec93716460a8455642f386060c3c12980f10fba1694292859905e627245098a1104121272179c1ef05ce1a2433d86710d0e281c5048a17142a283419182f28a4b164c14e84f594222724509856d093b14a450743ff8536101c87a42c38cae196450c429f8092468a143c2e705da376a10fc29306ed0546078830f061a0a647e582b1130a267c6f5856f0dc6267432d82c281e316340a885a5061e0c0c07882870b22163c12c8e4716c62c7411f81b38bde22e2078c59102a203c42c78303061e09642db85a5036643bc28b8aef24b6140445a41b386061694723830f04b243bc2db85a5061e08d428b8525075d054607885b70b4a0c0c0a885910b1a163c10f8b1d1c8e358428a8b0709fe497a0b4ca37123e233c49082d50a5a0eba0a9c78d21ea01643df415182a6029c15c830f01e20c34181858d1eea087c0d9825302ba05a40a882af1ff63dd409c823b15e62b5c57d872b1591087e86a85b70b4a0a7a0a9c0f10b6e16942c6858f1eea43540a9821f053f45541f4851704123864045421f958a2b042db85a50a2a2ad427f815d06d223c41d38aa282a70c0c2d2858f1c8e43547ba858d008a023c729815300c20da42c28b630f7e1e543dc865f0f6103c62c8858d0b1e03c414f8d61150e2c7410f80990d561c4c357874d1ef614f458383c18ab213f48aa421f963a0c0c2d28e470b66010458383e90b3617bc10f429f81e2163c2c6829f167e0ffc1e082370b06127414b82c50dca1b8c35486d91b7613d224ecac515463fcc1d38abf12e201046618ab487830a7c2c6858f01e20ffc59f82eb05ce0f04024919b04320fa427e83e1093a160e54f8a7d1502171c784449d8a462b145518ff3084e2afa1e0c29f0b1a03c459f85a50b6e145c8aa83c115522a0c51b8522878316340788b3f0b4a16dc28b91550b2208ec1e043ff85ce0bb40238115072f056407040f18b1a164414f80f107fe2a5c143839715810ffe181830f04b20ffc24e8a5514b2148e6e387450e9e36ec6f586b109eb44bc859449d893a29f43f590fb0d5d127611f82971b8e3ef416243ff88de0ffc238c4fd0a0213fc52d835514c511be27e850109fe2aa41aa8ab487ff13f428084ff07fe0d541cb8a8a87ff2a0c1cbc2970f6d03c6181830f0b2209642c68b1d150e03c43f086af0d561d343898de9160e14f4817855915de13f41aac05723450a7e187830305d60b9c14f85910b1a2c74543853d205e2bbc1aa80f104b200e47098099160e1abc02b874d1d0a08621aacb1d0b6e16943868e6b0a2a467c583429f8b1a0ae4187830306aa0a7c1ff825923360e5a1ffc5b7061e0a7c29283550b4a1454181858f1c8e024403087bf0f561ea429487b0853f16942db83550a2a2cfc15c829f00920a4c51b88ce853f005c14f43c1946e0a4c4c6429f86060c3c15c82590b4a16dc1aa85150b1e391c6fc8583075e08fc14f8a54875f22e445b852911690d5618182b9061e1c3412c835500ae0e5a1aac70d167e0ebc29e8354875f0c0c18782b904b20bac1738219072f08d414988a486ab0c3c18182b90e1a09642d2858f1c8e1c3427e82e705da0d5452a8a790ab21d3c358809b027203a41ee90d886ab16e4188823f117222b420483dd102e25121a5d20b0bde185c52641538b1e0c3418887e30696054c352843503410d2e2d2870d1eea435418183690b5a0c44047830d05da01140308e530c0e0a542d9863902ae45ec56e8b3b1662186c1d38818853f29bc29e8de714c50a1e2c68a6e846b08fc11d8a5a809f013c8d1421f8c722c5430d8a3081e3164452f407b80f60cd4078811c83ff246448d8657123905ce09d8cdc81e30d8c1b29305077e07fc078833706c60d941b380dd05f605ca0ffc0f107fd01ee08a807a83d70194044407b85f601ea090c26f04ea309203dc0dd01e201ec835812107820cdc1b1836506ce05ce24e83e50a4504861b183650cf101ee17d807a81b301040b983da80f704842ec80dd01b201ec28d83e908dd01ee1aa836302420cd40ff8365043e032406c80dd069603c419b836705ce16a42da83d10b5e13bc279888b03d608d41cb83af053e01ec84c84bf0c2a125427a8286853f0d941b380f1092a0cdc01a87d30fb60a7c6d787e5148908d617391e71d6608d2143c49508e20a1c52244f5893a0f92255c5e509e90d2e0908335069503c60eb833502421a2c078834b84160b641e4831304a503c620480dd01b20bec090834b01e217641f0851b09de41d223ac4631fe10e3e32b88bc86971024456421fa2ae0a4428c40f1843e03c419b835511ba0974474432d80ae0f8210fc3350d16075c0ff40f186c60d94078887883ff0e4c16983c881e30d8c1b388d3066e0d8c468836306aa230c0ff8363114a17fc17085dd0b8a11d41b1832d071e0e341a586ff0e021db42e486570b7e4bfc255821f060203c420489de8b7f0d8c20489e2871f171423a83630b7e1a541c788d48d2b1c043b685c90beb195c46a45bf8d160d8c4518890871f17fc32b8a2f0ed217d4444840912f107fe34581d701ba0cdc1b18355066a26244f489d3065a17fc2df89ed0cae07fc235838f06962ca44bd813d027e0e546098b010791) (ReplayFast.packedGroup 6 0x2a0a028c03d0efa1ad435b83ad0b8205441ec404f80a2013c2ca8b3e80fb13740c6881280a30c342d980f1009e165c326805104ae0b3c16a87dd00fa0b34532827f0aa616dc2d2851715ea140411e821b137e15dc4e04257809e014416682571c0e0a0a12bc05100fa154c02782cd0b6e169412b84fd0a2e145402b923905b22994547853b007215643a786b11d6204e490742578606169402785971c8e014407887dd059a0c3c1738a5104ae0a7c14786d716090a7e4fd898f0a5627fa147c04f00a20b34187830305ce294412b830d0b6603c42cb864d12ca013c02882cd061e0c0c1738a5104ae16942cb8e4701e21f7432e828f13521024527428f86061694723884e80a301f402780f10b6e16cc2d2830d060601442ca85970fba1934723828f1d9e435428b9155053e2d2c51b89f913fa27ec2bb865f139a0b4c4eb428f809e165459f807d051e0a8455c428f809e0b54167805101e21f742cb859504fe16dc2d2851722aa28dc10dc3030b4a391c4cc8a210a5a287a0b4c7630fc10146028804f01e216cc2d2830d0606165c3268e4702d20a3c02b832d0436296453c827f00fa0cbc027432d86061694723830d0b6603c4326807d009e29f454f832d065f48e416882d90542271c4e8865f139d0cb613f804e8437013c0b4828f043613f403e85af02d20a3c02b804f060616942cb8e470b2a2d8c1e6830f062201ac19787be851f013c2ca8051051e0a7e6bb80d5152d0a3e028807d0a760a3c7098a8b1e562ad2147c04f0b2a014453180d514a905a6027859500a20a3c0b48d77053e2bfc5608f43152d05a6027830301e21f742d285971c8e16542db851702d20a3e02785950b2e0c342d980f10c9a01541e685a50b6e145c187830d06220f8c73f84091ae201ac51d84b90f7e024c3d381a70fca2d642808afc80a30c3c18880510507013c07885b70b4a0c3c18187dd050616542cb82810a2a2cd4723825715e60a1436b42838b6e169414781ef0a360c3c181828f03de095c2d282831c8e03c43ee804f0a060a14427428f809e1654147828115fd0a7e2ca8a6e851f01f4027853b1c260a0452d42838b2e013a10dc05706aa0b5471b407d809e03c42d985a5061a0c0c2ca85970c9a391c5b3807d04360a3c14f8049256a0a0a14fc30d06220c3c18192190b6e169428b8b0322aa14041a58b38851f03c4027807d059a16542db85a505aa092c86a85171536455406a8b38843701f402783030b4a0c34188830f01e2165490c85b70812086c16a824b0a2e2784581421b81e2013c2ca8597081201f418185a51c8e1f742db89a90a2e09fc767407d81e2013c2cb83030b4a391c2ca87dd0b6e0bac173807d0812086c4d48517051e145210dc0f1009e16542cb807d081229d418685b306220c3c181921905d20b9c16c82d504ae14f47098b39065a42141bb407d81e229d40278303061a0c44187859524320bac173807d05aa095c140853d1536384c59c8057043613f4803407d81e2013c1868311061e0c0c2ca921905d60b9c03e823d16060a0454d8f7916720a3e02b815384fe084a03ec0f1009e165c5b383030b4a391c18685b30c9a165403e82d71316264c32e898e80fb2d9c18685b30c9a0c441878303243216944d1846f0c2e18e48258a9b007201f413f8b030a0242e203ec98b0cd2263a027c30d01e2013c1878153061a03c4027830f051e0c0c14f85930b4a391c07887dd161a0c3c12c807d046a148c23883ae8a472c3414f8303061e096403e82350b26169472385230ada261a291c5b7061e245227ac2b1016d11c6181830f053e096420485a50b26391c18685b301e219342b6856b1316264444f8b4a80fb01f48d1446f9346270c32d86650cce292a14fc29f167d0f06264915e853f03c40278b0d21e20c3418782b11ca637e400b8a8f14ca0c3c18682b10fd61abc3a686e91b8e13f414f829916890a7e17582e7117e0b148db8292851f0ac47294153802e499a0a8c52b20cd013e0278b0c80fb15b491c404f861e0c3407882b70b66169418183110b0624dc0a9804f2432164c3268e4708de2d9a027c15301e2160c0278ab9126e0c3c18682b70b4a0c0c03e8b3f151e164c72384f524020fa4596407d82a601f418680f10b662cfc2c9828f0c9a2d2c57a896102a1054e078807d009e2ae449b830f061a0adc2a9829f080e0f04047804502a625848cd83e911b10f0623891f3165a14ec1e044718e8a1d3c94486b100020264547429f8aa60c3c18682b708e20a7c27e85b90a462a6a2dcc0451eea466c1f483e101ae022a238c5530b6e169428b8b03047614044cc404f8b0601f4187830d01e20adc2d985a50606013c2388ac114b2164c11f864d1c8e2b1424e899f09ea266c204865d132d11c603e830f061a03c415b8471047e12744534471809e160c187830d01e20adc2d985a5060629d4537829b0b2619347238a7908df13d420488db11ba197446f404f80fa03c4027846f0b7229d42388a550b7f14ec2ac87450e9e36ec3588dd7000202622dcc23f00b60ffc54d89370f6d11be5618a5908de29f42d7c7e10b5b36cc7da404f81e2154c03e830f061a0adc2db85a5062216b4027851500a301ac02845ad81e208d455c85ad0a022c0c83783fe8b5b03c42a985a50b6e145c11a89371331160e07887dc8a4b058c7ba42f38526)) (q (ReplayFast.packedGroup 6 0x1f263e487cd087e1f121fbc3f7079e10c442ec817020212f2041c0830815210e22184411085214e21e84390f9119c633888478066007c01380310f06445a041c08325c519d61fd8674824b04ec092483f859a239a300c1610c01171e1e785c68d13136c344482988ae462a411c04107b11f661f487d88867104c21945158c2e1452408c13b1f35202e08b91d88e5701a47214701827a1caa322c4db0c8907e602181f88ccb493475b45818f6a14561fc8515131200cc00f802700621ec433191168a2b0db42c0851510a6202a2c0c3f90a2a204228dc177195514561fc83a50a2a1c0428a83f90812208a28ac51510a620a228ac66507f2199c4c488471c0a160441e85150a3516063fb85810a5620fa28ac56d0a291fd61e887f490a725f497148158bca180c0278df28a2b0f441e685149023205433188110812202a332c66507f11dde09090cf1aa912be2578776909b2bdc6bb458187a21602423c84d10ba1984423484d8cce196c42648239046214c3348846904f404465b42b587460ad228dd1710a35199633287b09047199433388428feb208c72687f48b03160429048218bca180c6f9451b87a20f34019801f1c3e173428d4529904214a441347019016209c33288288db705c46de43f9a1e20f346238d7b07f23de46ce43f993060f346bd90f1188e2f545a68b4b0db60fe42ca8d610e0215c427e895e9307260c4c4c4090f31260e4c1897d0f070f3c3d8844b087e1e0c84c87a0930700cc00f80270062445a36dc6db21e2311a36dcb4d169609a44c183f707a20f3c733841b0db6364c71f91f68db71b6c4c1474780721d1a4c3c23f093926161f58e0a93070f346bd497d803e009c883497b883a0baa4bac975222d0496007800b1b6e36ec09249798122118497a420f84e642e2101c203041e00d24bbc063102d05d6184817492e3137475c496f81ca476c070424f80a60bec1468159049d04960b6812492d3016c5f4496784da3d0223bc451098e11da4b2c4532161258623090be92bf09b47b1495987a24bba4a7c337134a039a4a2c40508a236b249bc27b07fe0a6c0008df08a2b173428a492184de301248fc5dd19fd245e745802f231d03160498063018924562319282921709d47468eb48e3b42ac38e440f881e10b21c9c395072602da37ac0ed070e1bd2248c457092102e696e89aa80533e5c05c40198052006407048fd821e01ea478c42108523a3a475cd7d0a0234c2474c27b052e477429e8005000209846da875691cf394c112905c8e7b09a486a84f790a213dc39e8c1e8fb3012c1f047d38fb21f4a24dc49b1201237e20e8476919f010429e87c68c5b18b417d828d2189216611d88589187140c11d85ef06970d2c1ed476589fe469a1f3cecb1c460f9c3b248b7808242ca451c1e3236d227e1468ed691373b2c2e48ed88927116c302849291170bec90887628c4b18943198f1d0a22108c44d876291130bec146837e8c0313a430048879236246433288ee90cb37dc89a8e7e8467149c11882331bf1216614b8df4909f3aac7af48498c6e20663178598902744d43f2c5ef0996437a3f1cebf1d511f761348b12883f3aac20f8e511ea51f6e184830503491f663ec89db0cae27623ecc65f0cb628023e9ca0513ba199450147a9910e038a3d3c05525211e3623290be8edb0cc419c82188ed314f413985588ec70a3489247018c4a18cc6f946ff88a2186c7bb46fd847200ec24e46fb86260c1412c44b38a7a09bc3cf4433896610ca36bc39503491a96228840320291a561a983788d13115c7c6413188c604c233cc53b205d16fe13d85be80a31df435d87590a860a8420380510af119de0a7845d101a10540d245ff84f208e487945dd84d209b4607826b1c3633ca2e4c0c300a6059c17d842101d1171e22f84008b7305548a983fb1f0a3ea22dbc23f21e516ce93781a08b5f016c4244583852e45ea291c8591f95127602d90670d66375a238c4511e02186c263846fa0261d2a1aac27d0fc10d2e7ae8716865f3fe4793870e865b0f2c90d430d84da49847a342eb808204fc2299040853f0cfc3a8428f867a391a141c2fb00a646ca12bc103144908d617d80e6843714ec203867684270a8413890fe83e70a848c441f184fa42920a8c13b02da21d2078cb01151d013e027815104da03c4586415182a207c410980f1009e09a4187830304de2a1c0f98aee842703c40278269061e0c0c57f8a9703e7084c86a825883e305440f880f1150e028c57741f182a22a3c18185a50b26391c186858d01e2013c134830f0562435412c80a316062c1411a82990bde266a0a8c15103e649440f841f381e2013c1358a8683e30c0c0a88593061a1634078804f04d20c3c15887dd03de094c17482e707920ddc2b581f104ae12720f8c2e7043607c40f9899484af05442c687dd01e20c0c18781ef04a616942c98e47061a0ac4729925b075d0546078804f02a209ac58e415184e6013a078c04f0b2a2c04078815104e62a5a0a8c04f0b2a03c40f78a9281e316942cb85b30b2a013c13482e905ce03c457f821305b20ddc1ba81670c7103c62cb85950b6616940a8863916021654027826901e2084c16c804f04d20ba4173816706e905462ca804f04d20ba4173815104260b641bb42138b6e169417582e70426085402b851482a32c0402780f184ea) (ReplayFast.packedGroup 6 0x27d63a28deb1f9527b608a88e68d9b140411d803f0d9927ae27f841d1f620f524f4c3a712870a64136830d1285279e7ee8e3921351836976864b0c1a10024e1c455036915ee14c857a92c311441e581b5880606d22bdc5430af63f2a36fc63d0a860a847ad857b8dbe15ea4adc66b08761282495d1351e39242e0ac8115241920d69198834879f02541e747fb82764652312c92b0c491e6618787fa82571e64095423580a608d2311c04f0c4521462a98850900714f4485455d84e6157237ac3290de91fee18c895a8ff31ec40d347f386160c6c12c47cda3221f344d047f181a217b23f7c5ed20c917d646885f511a50b0611f8c26857b0bd41bb42bb85760b043f782bd0fe10b0616082bf0ff10aee3fd87f30576200a28dc51b191e341c0b68cc88a37146c635816f18c1249e2d88e0120fd1ece22f896087030e043d9463b9d2618ec9398669124d006e00d916a92e7112446448f3a2d2122493a88f2871f22ec1c788b88587286c1618a1c92db270c97d89b887470e8c1e8496380822be23eac7d512c625b44b946579206240432b890493cb18ec8b449e38182014c96d80e88d670a5c02d840520ce1acc05649bb937626823eec7dd0fc126f67fc8ebf216d26ee4dd865b1379278600590b693bf1aac2e0906693bb3c2c3f049dba0222e4a4ebd0e720391f4609f84530fa1274e0f2826b04bd00c602d803093a3016c6ef45b38b6602ca4e6c453132d0f063568de318621a9c38f814102e210141e08aa69393011c4c943c19f4e0f024e3d12f0131043e02982fb02b2043c78a45158a0614524e2c22704a52706229813f20bd26fe024811522c20514712818324f526ae02392368a3705c428d402b805620924d1c1810a41267e1d384d5037d2676935901d1955266e76f8e7e9333106c4cbc1411cf9260e4c1823b16d5265606180c108d1264e04980c100690be60f4805301221cac8f882190f56033406882f8931b008c09749898bde43824c1c23f114125f60f38e1c92f3024c060804f00ae09fc17d885323e2142c8194975827e2e4a4afc26d177900a61178028925b38fc2dd831f069e0df2417c427105d249613f922a91cf0bec0ac9064905f09fc4174853a1523b7c8bf46259e3a10ac2118f610a221892427d2a51bf1211e0ac876305f604548e14843822a3e8a41ec0fd128120e62148fa8906b17248bf90a9232d20be8ad816705f64842415c4270926226a1c8c63702ce0a3417d837d06fe0e441a942e3851a48fa132c2e304c91fd622189008be30bec0ac906501ca00bc20d91b10ec504ce0a38351026517b600d90908a97152c3fa4413882610c210ec5f10bda087216dc3a505b5208622d8400903f40445b4481da07a3aca322c41d1905136e26d8644902b115c3ef8e7088332ea42808bc6882f105c20c42e185c232fa17cc2f91fed19fe27f867e8fef40445c747f588c210023e6c2bb14151f26146916e8f8b11842a784008f83078c89244c1863a0c5c0ce84c089f713ec755413781fa04da170c0c1026235aa132c2e104c91efe06e82188417082c07342038c0a11a200fc01f0405031600f80c48f73007c4bc4567803e159a249c01f09251ed600f884e8173007c05c47b1803e3c1a117c01f045d095e00f825680ff007c03f4227803e089a079c01f01e51eae00f91488f4b007c6ee47a1803e4aa23cec01f1f051e6600f8e6a8f2b007c7aa4587803e161a06dc01f01b51e0e00f87be8c0b007c3024753803e40b2303c01f0c0d1c9600f8f8e8db7007c6e9457d803e15f2258c01f0961083600f820c8803007c20040d3803e034a01ac01f00691a1e09f8caa8c4b0a3431285708d0b12d41e8430d8d521b641864683804a3a2a33fc41d07a919c605b806707460682327c34708e91916322848e87e3004c1f88ebd03ed0e7e1cf8e5f056d190e13785dc8bb7186c3354581807200f4603452988a61c72291c299047209ac2914217842e08540f485db0b7514860a29126836b150c14c87531d7506c677c8ec682ef05dc202813f1b7906ae0d581b5036206b449644898cb6197c49243f98912121c1bf43d1803e395c96e864e879f0f3c09d8b2a879f1c9465543238646448a041c091056500ce01c864324fd00c60a086da804f3f9c7078f72803f1e64204801f07f2020c33d8846803f007c0188795004e1e92018c0830b961e9400f87950106198440a87b8804f19a43d8401f81061a0c041804f003e175441085290f71007e3ce8033003e009c01885211312445c04186030bca0f441e7804f0b76172c3c145218f721484294c52913121e92294c3f90106197489087b08a43020c019801f004e00c4342867f12e90f362b5859881071604041801f004e14a404291190a4219c434383cd0f424bc43fb852b10791e86041801f004e14a40428671221a1e72338c6710f6114862c087ab07a2163c29046718ce2020c29480330062007c0139117010a446421f87a08ce3020c00f80270a5210240444529a5c61e620ebc1d71b9114560208fac879b173400f80270a3a0212041c7b5046e0f3c28a85930106102426f84310a2a1a1c3d885150d0e0f441e687f5103e10ec40e8e210a510fde184831904b1020e28a80830f8219c41fb47c18f9226943e687c510a61f023e6c7cd10a6110441747cd906a111c41547c98f92210c41a844b1071))) (q (q (ReplayFast.packedGroup 6 0x2fbe5d3924b17512fae5d38a59175d21ce31e887288332f1c20c827d1f6a1d146f58f5a973f4b0c38b4b3f84fa2cfc6a8411380960fa40d885a902252d9e70680b086032c042038301196d2d2e20385430542079494580ae967f010c90e420b80b6082a59ad17b1869282e203830180b62d2a058c0b1187d07ce1508dd5130102c624e81f317da0c040588b3f14162d9c0858b9f1e4a2cd25cfc10b147a4af46154b6796da2dd497986bb0e762d645b1c59316f52d662668b58967f1654058c0b117d9113626b844c966b4af4612420ba3ae3baa058c301016228a46eb86b70b8239e45b840b1984e082c18090b50161082e6138301041602c65148597016120be079811c84170c041f58057035215cc4178597166a03f46ff842704163b2a59ac4d908ae0ad42138f9e905f0c0441783ea941b1394732430186022fb2453c171167d0c064538301141a2cd25acc3a70bde18f43364b358b26309c6208c4725e613341d385ef0c7a1aec39d866c941b229c1808a0b8ae613641598593184e311c14d83a709ae17bc5058a0d06da437a453c3011986309c6218b2718650c062ca8cc3060102c62038c431882311c29d82a102e23aec7e080b08603092c41541f3893a07cc5f6830116b22d8c0858255114e00ec5b3883716692d9e12a84d90b261bf44508d6109ae22ca453c573182a08fc14d82b3114d2d8e5b68af716d52d661808bed16b230645aec6fd184d2d665bb8b6d04f22daa180c30117d92cfe0b68bfa86032cfc1804b4ba1a6442a59fcb7102162cfc58acb1518312cfe085840709b2306401d876f02da3d945fb430186022fb258ac03b106e31021ffcb771bc22dba180c5970602306209bc60f026d0c065148b711886311c085803b162907ce0f98b0284f308ec13c830100020ffa59dcc27183230cc7d08c42860308ec14d8279060107ce5f68cc30b2a30cc0f98c188923136424841f383e6310a59cceeb02164aea2ffcb9f1a1217fc67542b5856a12ea59acc2b0dfa307224ec49d166a3432491d10d12452cd60ab849d187d1dae8aa83e921ba23fa24ec49d0ed52cc62fc868c965b09a45d085b719f11dae7068c088d071dac387449d82ae2cb42738683184e2fb45b88a91151e08fc37e849d183200f41f38c328d07056c2738eb9022a0a1c1d281db02d60e546138bed022a011c203829b1fbe3ffc54886bb04d21ba4164823704763a64778868318312cb6595815b09ce41142cb8feb165a0fac48085ef188d2cb62cb815b09ce15cc2138e03223a18341df863b188d2cae2738b129653132c47d430187fe0b1400583010dc92c9e14d917a9647292c420860c963b0f2c29d8de10e2e1c3c3a686f72426113c90a434b8476140c1a542b5856a12e258ac5ef162914ce281823b0a660f6a3b4c4ff0ed2378258ac23d0a0201cc85d85368313136422b90f9097206246b8915c96270efc75c418f959e063a50ac14d12490c063678a148443088418047318e6219fa4f1c14d13c5063e0278047031d20ae0b38924903b059c41545fd8f8a3b7a0c7c3bf255a056408a818f103a17f2583c16d1ed12c161258e88903b008c40e4b0398322bdc6134aff95ee34e2485c27f12152ad61388a0088f337ac23c49e180aa035c1f049db827e276a22fc4bd097e117c2308ab483ef27840fb4afd9b8e2bee20d927095f3118c2004af7847607941358a7e901702cc00b880a95eb492c5c34af382762e4a53aca750a412bbe7e885b295bb0a9c8184ad78a0632ca569c5c121112b260c78352958b090c9814587827204f474e8bf680fb024422b91810b0e01f2556c54315592b0e72d80ac8d7305b435c8fbe943317bc50c4ac1884e47d255fc41b1e392ad66b8907a955b0a8475d46c18d521b048d0901c8c270d1c34746118c22184a554c10b181d2a9e1ba833503c12a7e071922d146a1d42549c27521492a2e18b8352950f48448924a83846e483216dc29505b52a060a6887c94fb11449674a75869a1dfa532c03f258a3d12531c6791a5d184e30984008c670bec146917f029a278c93d92df1e760d34319837c93c70bec4f14a4582c2115c38584dd0fbe38fa10dc453043518ae0ac8a4489d318ac2748a5f884e47b252dc049233202123b4ce0f0ed111b62368fe6948b0454522469581ba116c34a40c9819217b252cc27b0af20262529cf6b081e038a528c68121c515ee31e857a8af315e43574a4f9bfa1d747028df7211d29368a39130948b0bec3f74a2387760ec418f47619e0639fa250c185028f051c0ee442f883a258a10ec45308a2333a0bdc03f225105e6250817b02f210bc10e430d8536101c2a1826d061a1d8435a8a22947b00f47c44a399c2a1c3a2bcc7590af128de7b38d3c945f059c141415588ba0554406841522ce3e8a512c50523523f9a013c53b004d26ae18e89aa944700046eb49bf937e3342510c41d1f89287e24e8a1d8d6a001c38d4031880a00c250dc14503b5271e13689c6806300e40184a178a022df250ac23b0a024b22509c5011f6928467db9174941f09b45004a098f0247140744a078b464b2a502c10b0cf907ae71a8fed03d527d613c89f49407089c1284a0188a2265a4ffc40511d127f62808d328f6b10a421087b48af314ec14d84070b7e24dc295857893eb27d47da49fb866e269410c49f9821635bc36986a300e9) (ReplayFast.packedGroup 6 0x18e2015c1d1030a4afc12b802a81e716742d1859f24a500ae2b9805717aa17bc16c802b1d420f8427e90dd083644b430680f285b3102435241d1830a13842ca8597257e0b6483c851303a10b6621581d183a2095e2358257077e480c616868e84af101c1348cac83a340445ea84d10bde25d40e6c15912d503ce0798768820744d46fb907881e7101c28f406b81e601aa00dc057003609fc12b907907c23c742898597257e07346c9840903a210c43c080f9086e16c407381030c72081c1c08034839b139c0ad81cd23da0f9c88e8605077e2a2c347425784fe109c12b83dd0b2e4b4c6c94257884e44b42158ea111c217e4204859503a324ec13a8d8e8037061402b84070ae613848728e030b2e14cc1ee827f179a15041da82d904ae23f40e8801b01d1095e95f8057107a250429f80cd038e081c22f81030f36095a22fc5e9102e355c22f4541a4b2041c60f815923f914fe4a080fd01cd14ce701805720f209fc4708ac5077e496408380d703ba05ac3a88c1f14d1147e47f890111f2241422185770e8d11b6150874684f301cc13c8a910c4909e613c80b108da309c6218c41094a28a44a244a587d20d2a236cc43250e404405882790a76101c6138bf716e23bac11f8453143d0d2e4f680231a0109e62ca80f1016211ac13f83bf24061a3c2cb86090c7216742d185d520f506161f48b04826f061423181368267119c09941f98796101c29d8b1280e701cc0138a6519d901ce604802784f201cc5ae88c3004d05e61e5803f0a7609f4282846c804f2d8c0bc830d004d05e65b18179258e07e4697841d1d021c3c6dd8fdf02d64a5c59d41f983f23d9c69c41f9a58e34c20bcc0b11866107460c8c4108a2131402183cb080e08ec28181f907b61c74299834b0e1e14fc2a085e10a3e15d438f817909492d8e6138d5116c634945cf8ee296c7354459fc2131a4d230e5ae807304f2230c59f402781622fbc65980430dfa10740138b77069617bc5b14bef982e10745f74cb38dfa2dba5f7cc1712d22daa461c8c320224b1c59dcd2f196242bc69c48c38162306459d85931866107402188c3188d2cfe5ae807304f2309c6ac8b3f0b26358426890111aa225ec65c483d97e220f40714b3f967e34925aec07316ba0c340398b5d072e2fae6928f2d176d256e4ad86fe96bb30641cb8b5d16e10fc600383f0872f012c1f481151a023bfc0458021138a0ccc1cb4737853605a613681688bb73ca493543ffa50e2dc20c7c039130d01ce13c807307fe063c5f5859517de03546ba8cb30b2e35dc262853b04fa14047da90070e962f2c39b85ef0c7a176a659c4c5196635dc6bd85010bde18f430d8dc520c619aa659c11509d64962656c2a102d12fae2ca8bea831f16545f58bef01aa165401f90111aee14ec13e85011f6a401c3a786b1013a04fc0c7897497df03546974beb97d619e406a8d7c97d735147bc8d30963b35cc7bc8d8e87ff01cc027827907fd1da65e88bd5163a2f3a25ec7c31b890ffe1ff8595097914a6286842b1cc112f62cb92bf097a102448085ef0a52350239fc5ef21bd1a962b98bd5179e13442f7863d1645199629d86a4897b12f488785298cf2367225ed10f1a810ffe1ff8d391e5a2f321ffc59517d5044e010842302264a346fd83170cca11a42004073809e09e42ca80b118322fbc656807307fe2ddc61c823d1ff24a6438b86930b2e14dc2f78c5887ff101c29d850107fe08f439f87690b2e30f21ffcb6f16ea0f2c20e84bc80e74044270852916ee30e402d803b047a0f2c1ff869d00e6041c92c4529880e14ec2808cb3047a1cfc2cb8c3d18020f2c20e85288e7f17bc39f4cb396de0f2c6594cc78a760f2c8f043ff875a331c1ff8ff91871331e1d684070a7632cc8008ff917e932ce5b78b69083a14142944cad816230642038c8f188211446218c330a7614041e5841d0e39323e08a84e124b12fbe5f58bef18312c7658e8dc497df2dc411e8597188e17bc62185010e7f1cfc6e24beb80aa045494383e9251a044c7b881b1062e00845d4c665245e100225ec4510e3904de823813709791a9630d86a4963b1f0c37f41f3880e07ca589d11b1fcd296601c92fc88332edc52c8bd084f309e4235849d08323cb4676441988d6127467682130832340a36fc0d51a0510666618ba084f311ac24e84190dbe09e47968039130e014469142798dbe09e45898b1d15ee084c5da4b1d89ce056c02381151d720e6c0ed8593074a05ac5f88dd90862250420d8ba91ac2354474087170e7617bc6ad863d099619b2589cbef09ce056c08a8eb903b60e940b58d2505363f7c82d8d2f0d6a09a480442798dbe056c5898beb163a3d9c13c8bc6963b101c5da8bbd0a062c725f5c4e702b6045475c81db074a05ac59f8ba9853609dc82d4b3f967e3572595c70b14a21662589c6df16262ea40208bea9627139c2b98eb90786166236fc4e702b60154213859b1d96330c711911d14761b7c01c89871a4a2c4c5888f3e962719e46ae46df89ce297c765856b19863b2c27e8bb70b7e2f4220cc4e702b611ac24e84070b2a10641df925903ba041c0b58c1e88332cac36f8b1301aa1062589c4e7256e2c4c5d446df89ce056c8228407084e330c7018e2308b2165c7f58431077e19040ee816b183e2eac2038bd50dbe2f3a60fc0390edd2fc63ae913501c9)) (q (ReplayFast.packedGroup 6 0xc74185811c80d7024c03589928587009c20380a7016200ac08584d304af063c5fb4247804e101c05380b100e6042c269818f17ee2c540a680c108ea04c41a3816b169630620c7c13d0d71054e433840910d9009e0a9802705022dc2013c59502a6092c0c780a7050202c401383d30e0228545fb418f82a60a0401541539602009c053807301621c0460c8f0d0e2e1c3c36e8bf70a860a840f292e704ce193c6204027804e0a04619802705022dc4062c05304961f641f4808b003a03740a9402b80363022013cb01004e30cc580802b16e101be09e816d1e26414a015c5951602015401587d907d24554078846b00363bdc2d484f3018a0146123834d08ea4b04205402b87d21654053807309a630646218bf70a862604139813d08a611e2013c0a7160202c200dc0a70352063c028801b012a009c12b80410056016c7fc8719011a1f3c0378237020e093a015c01b0c660b0c015425780360c3431981a9014e006c04a862a84873c3c77d401b80a2063c0d480a70c660b6412b80a30036090c19691bd1dd61aec3ac862d155a30f2196c32d1849090e0d480a7031e095c051801b05b201b431980510486182461b42d98c6601440c782430352029c12b80a300360b0c5b78b7516da0f2c22881b50c5a2dea161c257031e028c02981a9014e006c028846b022a0bec42381590a1e25ba12bc1a9014e055c039405185b20144161863304ae0b640d480a7093a492c5dc42c3831e029c0d4849d05b20b0c212c77d0d6a18dc21242c3814e06a424e82d92496029c12181a9093a0b6412b86330ae6063c273815b0c820acc2c982a1240235842a08269099618dc31082c28c832bd45dd452d8a5a22b2319c595031d0b660c781a9014e127412b8595012a0b6401c8987014e06a4315c01b1aa10b6605381a9012a006c5e042578352029c24e8095004e006c0c78115051a210c4f682fb021e211c127815905da030c2e180e50a12143c126842d125a169c1c8418f82ae063c320924b0c66090c0c782d90d06190412b862b065a2ef212bc0a717be095c06a8d6a8d070b640d480a7004e063c1e982430c6611ac20e86411b2a131417589be8c830b6462146338c560b640d480a7031e12749258d5c8c570b64053818f01aa310a304cb75237a30aa16cc18f0a7606a405383cb04863de424e8c4122561c3c33f418f82ae063a0aec15d2091063e0d480a7003635dc29d81a9014e006c16c8243031e18243198a590c5518ce2038c3716de30942288eeb143a261a315c30d176918260c7846b0352029c01385db877e09fc2cb815924060bec34786090c7217542e98a8688331dec3d7871a831f06a4053801b05b215cc24e8419031e16640b084e70352029c01382430ae60f0c317906d0c0247e422d82fb08520de41a98f1b060a2cc20c7cbc3031e354a252c63d099617bc59144198832029c0d4849d00360b641f58597163a35ec2738b288833029c0d4849d00360b641218a5917890b660ab81a9014e006c6bb84190352029c013801b18660b646a844198352029c013824b1215090e0ab8242841f140401d823d041d095e0208986848706a40538243061a1064252841d0352029c121804100e63a0438c808d0bb6106425281a9014e090c3158595215e095c3fb462b814e06a4121825708324adc252841d008201cc7408719011a18ac2edc05b1ce6399c03787cf0272176a315cbbd04ea487a252c0a70352090c00d8257094a01ca309c80f1ac917c602084e108ae056c8ae875508361a74733806f0f9e176e1348107150510660d480a700e6090c00d841904af06a4053815704ad169631286328af30eec5534577821e3b022bac311135515066fe8bf08a7f0ff434240f38b4a03ca299c3070f31109635487dc883f109420f4217a346085a28fc3cb0e390be62d482f8894b106495b805100822ee46ec8bbd04ea487220cc41908be2ed401c90110bb632da22fc4e1202209fc1df920302b21a3c3048ac903b910661f58e0b1ae5095e121830d04ad0b662df893709fa08dc31542578486006c16c8257256e40448578cb885b3090c00d857304ae4adc6ac82c9822a056c6ec8b2a84af323c6a84243803601cc12180b104ae0a6c20382c9083a46f48bd8b77103e150c1e582b908a61bdc38e870f09fa1d8c2f8897d0f910b2612b829b16de08fc2db89871dd609a400286b50d761b6437482c9074a150c309826684af0ae40588573056630cc270804905362c9c6218593149e311c2688a188487006c039804f04ae090a13cc6831ff1090e0588407048630945b683cb1ff21c3c2a186f708a6473a121d0110b2a02c42038243079609e45bb8bfd1ff2114c7984279816213fc33f87170e9a484c30b9202848716542708a8d077e056492c892503ba4114121875084af323c613401b80e609e400d825705b20c341c042d980ae0b6421b841909ce388c22c8a3b0862117a16cc4a505b110660c7829b080e2f3c5e68bd1083211442df8937000e14ac37c445f886e0a6c20384e71d96109c1f384fd0bc616fc320874714e510de1f49155022a022c10491e2876b139c58883e684af4a1c12b8381031e00aa1c0cb110c49095e701928704ae0b665db8039080e47fc6ae4257831e2f344ed8bd104f615e404d402b861a2eda00dc27900e6013c00d859701e6165401541d18c0a) (ReplayFast.packedGroup 6 0x3424e830d00dd0036058829101621494058806f000200ac013801b174a00340628caa801b101c229816321da00345ce40c5809a052c596809e801b474400681f2816301bc000801b061a3022037c381000301bc1488001014e02c410e80b10002134c20e821b05c22fdc03782e1000211ac058829b07a60f2c00d80a7012603040a68809020a40f4062813508c611d457c8131082a278c1a3853902d63f7c35a86d91696099c54281e30601031600083cb0a86031209ac407152a169460e826b23a248d440341058ae6009c053814d05660304170800109a602c414d83cb0056236c2a180c50c12118c23a813109be10541a3816b16f62d2c1d38b6b11ae075c7d140c5880e3b5497940b180de0004013801b014e031402381f9016204d4109863702ce12440cf8169051a0bec1c889170b8628241be834f020a38ba0b4c20b13e205a2109c40719760a840b68e5d213504d658680a70182053481e8135162e169459f4135829a11744068f650c6e105427284d91ac204d41e485cf11e5082e1098cae83f30b8412340c5804e2c340378001005615cc0538b6d14c245045dc80c5174e0acc150920104d20a240b3850910f620d457940c584260002037c0a704160254062820b03f200ac037852517b101be161806e8417000403780a7041611ac10e420b80de0004053820b043b492c058420b83f201bc00084d3083a086c105924b17f9082e105821d00020f4c00d80a701820bec4f1814d22fe42a47d1903d08c6119483e8809247a4b7c2dd81110baa0c7c1a691270dae0de2105c0a70ae6009c105806e843b07e403780010056492c5bb41f980022c9c037c2f31c1a009c00082f300de00ac5de8f751aca1c040a58cbe80df0bcc04a80a7018a0bcc000802b004e01bc20e8525177101be179852505e607e402680010a76009c0778b0d07a600ac00d84070ae629845dc84d300de2e3c0a590230182118c54f84011c024b7c2a841f9812a029c10e80c50272000401580271eea2eec5dc8451083a07e48768ba6843b38340008027043a10746ac421d880e009c000853b079600ac1978f75029613fc6ac821d0a3d0cbe5dd8fc717710bce17980271ab90bce05382f308d602c4407800086033acc4e442f3848e0004013861305c34504000c2e10522029c00082f30161000617080010602134c14d80270ae6029c1978f4d0566102446d432f804e0c3458142e1a1e20004170830198660bce186800085c300ac05382c301620bcc27e85bf05c200ac5e842f39d9645545e642e19986363a161c4d30536009c2b980a70566236c20488d8843705b48298fc31fbd082e14d818f856613dc1794073a1aa15b48aa4001a1e2009c0008d5100e6009c6618d5880e7009c0158bb68003009c613846b0002009c586802b00e6063c5da8b090a861b0c2d28cb6831f49dc530862480e7009c0398a651a4501ce01380ef161a01cc3ec841b1f8a05a47ca8a6515e105a65328d28824f03bc586812716223e52093c7d908363f146ad4073804e2faa000c247004e00046ae402b824e00ac0538073012a0cbc24e4073824e009c00d816900e600ac602818f084a33ea0c7c32f0055049e505802a80e701cc09381698056101c053829b237a05a424e412780e600ac1e580270036101c0538cff0a76049c04a818f0939049e015801b00e6009c67f803d25fa3012039c02b00b6442c34e83ad0d5200f4203810b0ede05b40b58a3d2482082c0138073024e20348118d62824f00ac105803d080e042c3b7816d07a60c02039c03d014e02c481a87e1027209a4170812710a100ae10d801b058600ac0398291180d086e00d82c3004e00ac67b8073180e01b487785fe805700ac10d846d05861bf4051801b19d9086e2368eeb0d7a00ac05380730586127400d89870b6e3b2400385dd043632aa236c2c30703009c00d8cf880570b0c039802a858743c459c8073048f009c61340c588d62d9a039c0270036101c23680730e6e33da039c095014e01cc01c8027018a261c1c040ada2822f02013c027048e0b0c2ca8bd0804f009c056846d8216101c23644f38216134c7374279812a050417e424780da09e412344798b5a026a13cc2790586165401380a701aa35da13cc24b0ae645541f485130116147413c42c3804e000620382a125fa09d4002800115850a2691f883925d5091e2ca8289004e091c02a80270ae6330c8aa87d907d2281c77b928d09e601fc1618a651a7901fe1f487d90196443413c879700fd0b0e01380ad0cf214ec00d808b010e251c0108977127234e42cb84010d8613b42318cb08513029c01380d51aee298c013427987d222b449e876a848f2f4433c8baa815b16540568027014e006c36f40ad8b2a009c05680c58036296468840ad80362e840138095014e03140394027960202b401380a70162091c9208c32815b0b0c14480ac848f2c0412380a7093a009c02d801b080e09e46034247815a0a2401540ad960202b20c7cff90e1e36ec37b844f08a632ac7e69020815b009c00d8407014e02c412380ad1552303c54c84d32482063c61c897917f902b601380a7016211e492082c3080e042c269818f17ea091c02d82a1015a285456986b688f3006c01380a701620b0c6038ff90e2e1d3460384ff1b8a165c60942c3848e009c036801b05860cb64bc8fa305b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1440b3801b05160abe81b88288517029c0cf815119be28f45cc414b940a2e42092c01b02960a2c6258d7d00823d9c6a2829704da3d1c73386af0d4e106c36e8dbb22fe33640b681251b7e02ba145cc431aee029c028816700360ae4157845709b20a2a157ccd113e236520d5c1251fb1052e0a5801b187e09ec3a08d728297006c15c80a702ce01440a584c30356115c145c82909220a2c26084210c4e092c32482af097645cc6b8831102ea35a447842af8c4e059c02382b90f1638240ce8311063202fc08888f1055e038417d837104a60aea0d5c4cd003606ac13d87411ae906ae26b84cd0b1e31520a5c01b0572029c02881670296115c26c882909220a2c26084210c4e092c32482c309760b548b98d7102ea06aa161c05102ce011c0ce82c3017e044439e82fb01c10b562108457008e12ec3f389770f0623c2161c62702ce011c0ce8311017e044447880e106e21ffa150c4091139052e0538051014e067c0a5816d053d052e00d80a70296067c14fc89d03f7102444c41e5886203e41cd414b82e207ec28d405188ba48cc0a581e500a10a6e14b887a8517115c26d427391e612bc443426789a6054a12bc4d71d45092e26c84571cb243e2123ca8f15223b6211ac27b140907ee5fd913d19bd079626c87de8037006c706823503f506965b88a3d1881052e049845d029e20347888415034a0d448b3831d11e203941ae915280a31364049805081e3042c42f409f8a0209cc6b7401b846a356400d8235184e14940789241003608d46138bbd009a49043808b8f0296027c0f2828b174d0796026814b013e09a46f087170e1e1b7429e81e514fa40e43278bba846b2c0400d80010b22311210ecc410dfe311a078d0f101e1086e10692b484271f0c7e940f181e207ee00d8c268393358495f898881e3006c07880011602164462640f1803600040788b010b22315a078c0f1003607220f8c54f0a9a266a0e4cb01186600042c8915507d2165c6fb8c5b01e7186c2f78a31104a181472040f1960203c400d8c4281e3006c07880f3160230d2079cb0101e2006c0278b6f021603cc61b8405228a114435a8fe1000e20da079cb6f0216016c54684d300062fd407984631f463b3450a8a35053d03ce60b929b0076377c11e81c881e32c0400d8c3f1602006c5b8810b03e2134c00d80f301e207ec196800317ed07ee08584d300b6029c5488c1900d6377c5fb86a102da04f482841f180362dc4269801b021607c41968c41080a095a0f8cc1900763dfc11e850103931a743678e4a81e72c0403cc001188901463e280508037006c6ae801b0b2200046cd405188ba024c478929480632e6474b8cd8804f363c5e880311b29007609d8f7c80373de400e801b0b22354200dc01d00a2006c01385910fb2455466180790a163564077841b009e3f146ad8b110bf901e63ec841b0b223564269813b08a607c469240278b222b3407787d9083645542eb804f1986108c65d83cf1ca2134c7e28401197a113c23090a51db209f4657401b809e01440138ecb003601e4079850b02760314213805514ce3aac13a853d01361abc353874d039248c43b0407982760314213805502762eac13e902b0d5e1a9c3a681c9179e115c26c853d0ec1006e00d8b92804f07ec03c8026841b163c276407980f204d45e6407982da04ec269845300de041c13a882d00f24292013c13b004e03145e6420b8276042c01c9225160d009e0b6813b09a6114c360806f0d96042c5d5803f04fa40ac28090b10d5e1a9c30d861d0da6009a0fdc05103f6006c5ca41fb9d2e2e4a00ec051003a07ce0008d78803b07cc3ec841b0002330c0fd801d0276082c6b384d308a62a4a105c3e90496022c4f0887c803b0fa400e8cc083f707cc66187d9083600040fd8cc1079e359c69684d308a607c20fdccc30fb2106c1f48001014e4a340fd816d1dce05b420584c30416041c7b8808b00420b5420084a904ea2242105c16d027601bc031827d1a8d07ee0008cb519b609f44cb8797089e10020f9c27503e507e600084cd19a62f4c08587fa83e700045028bd2826b04ec062c03924a901e605d841b0469018e71d809a80a30314028806300f204d46a8416988d602548bf89e30eee106c2278996826b01e41258a1480f316448aa83e9198603cc6ac850b009e030404981411f460534429851d0bce185403c820c80c70144062809300c6164494f8d2320561abc36e81351aa63c4422e8401068e14e487b41359a46050428c8501029a2212031c047009e0304049859122aa1f64661842b0846018c6938b1720561c9472886a71ac610046dd8f3b1f0e01644ac40638fb210ac8aa83e90b22011c06080930282053481e81b1138a17e4277861480a3031400080511af2013c8aa850b00c62c94429406387d20076125808b003a01fa028c0c5000235e40278093000245543ec8cc3083601446b38fc51ada2d8457c405199860fa48aa80470182024c0d885a912b2018c02840c5818a006c5db4105940a2f32035c09300d61b6c3e2854d1dbd03162c880c481cf0f045e7406b9cc2015406086db0a9a145c2ec80e7146a4b8403540c5800235e405887a71b2102c60008e9717a501be0b686c10d962c1a015cde52209009e0a08db7007e05b486b8125037e12dc0fd401b82161bca006c3551d4e2742000c001014e) (ReplayFast.packedGroup 6 0x1fc0a8c0010fb2106c106414fa5260412098c45d0126100441c9158820b041403f807903e601fc00091411b21041622e801b0126029c2008549029e3c448ac8f851012108441c8855063a092c33b41018522006a03fc58d003501be5658c32804f00046c8401ba1e201bc013810100fe0004054801b02ca054426981050262082c5e9413189a600046718b9b1fe6042c7c58ce710da137c670410589a6000462b8bff16f205b40858f8b020a04c44364151800205420b2c101004e00046c884d30002006c013810100fe364403c8cd30002114c4bd81f31b361f6413d89988263314c26f8c5a815302a409e814117fd02a65b28c4c80df04c403f8101004e006c00080a70152425c88f806f09a605466268bdb03562812037c00102a201bc6718bff046a2e6a0a8c151031d02a6098807f0202009c00d8001022205c406b87d902ca06740c9806f82da04e4083806f074a0d641b480a9112a0974448419d99b62ffc8a08cca80df227444b84df074e316c673806f1b510596098811102e2035c3ec807f0202009c00d82b90002029c1cf819d072a05940c9c4d31b4a31340d587411afd05c603f8101004e006c000817102a2336c269818e82a305b40a88875027a31320c7cce319b62ffc0a08ff31106137c673417180fe0404013801b05720004053839f033a0e540b284d3189a336c09d829a82cb0a5c46d88d7074e0592098c001004e01fc07380a7033e006c15c80a70566037614b889280ff053470b807f1f46009c0db801a80ff053485480c10126009c00d80a700fe037423a813103261d0c08e878505ee05c40298af90aa21744278821882e30ae414984f7031e23140a5c2bf11490376053802700360ae403f9097146a0adc0a6810122ce0a5c000889310f605c40d68da318a613cc5f0407fa152024c01381b922aa01fc5638af880ff06e4080802700360ae400087d9029603741f49155029a166447d868b0d020dfc149820500fd06e685480930202009c0dc92df0436154457c421b88360004106c0791b223f146cb41b9804e006c8bf81b78572029c14b818e8357369413d8c4c82cb137c6cf415587d2219a0a5c4cd09a6368a080ce0d004e006c15c80a70202052c0cf800101ce059c0b2815102aa33820b2cc5302ab133414f414b82ce2064248412599ce36ac4f88d8a8203059c00d82b9014e3c444068a0d02020d6c70484910fb504068548f110126059c013801b0572040426c8af9092215442e8836109e2449427b8879119a06e44624101804e006c15c80a70566059c22e8415141a20340aa867722ce1f6c27b82930202173c092814b036e0a5c4ab414b93aa110c4ec41258572029c15982971269039e0b6817119c1031620e8a248063135c2698bdc804f43c400d80c508d6134c092814b0282009c2c780e7058600c40b6820b0d820aec5f240e79fe63a5c5ea4027828211ac00d8e97004e09ec073809a8297006c15c812502960314269858f257e05945bb8c59021608fc2f781ab1201059600d812502960314106858f0436098c0b2810b09a6000c600426396d22dec0b681048437029c060814d08ea04c41a3816b00d6098c52b420d80360ae4269846b04e62dc4085823f0357054c51a8e1d1dd1052e00d8125018a06ac106814b05aa134c23580310416086a16ac14109a60b0e15c826d00c5052e0a084d3057209ec0318ff304f645040a581350b1e2f2a031c0c1029a04c443c816b0526488c031420d818a06ac0a08125041a0b0c5e38a2117bd0b0e9208f8b1b05086e8a08bc6841b03140d58141024a006c13d809b0782083410d8cc924822e5a10dc4d3041625ec5e2420d835603140a084d308d6053410688828357006c09280c5043605942c781aa843730e49208b7683572dec9208c3c82d310244414125818a006c09287d9083605a40a081ab0436163c668816d0d82367415dc6cb133d086e13d899707da23a20d5c3e9150105a609280c508d6006c0b48c430b1e06ac0b68105188d06ae0b28c0082d31f64211842b014e0534404821b15221c92092c0c5003604940b481411ce635dc0a08e73028209ec04d86af0dba1a9c0d58cc482d30314092801b029a050423582b902d2118c4f184f705170a4c43c41698182053481e8093008e0ae48a081690a3227146bb814104f6026c1e08d3313fa08ec4aa41a59fc630ca092c01b1866160c6214105827a3ee4396899e818b006c09280c5187e04146c7406b8db615340a6880910a601aa082c27b020903c62a68852818b031400d80a7024a1e9c0b384271d3e067c078815119a208d45c940f1814e067c15c8b71114e03c411f8a351c3a223a092c0c51986363c00d80c5024a1f641f48cc3034a163c89a840b0986126c0b6813b20b21ab46c98c31191509ce106840a834b330c61f41258fb2108c8aa85d707d2330c15c80a701820534404903d0bf242a40a680c10816130c2c78e4109da11d409887251c1209cc5ab40c5803604940d2828b05762f64625847301890aee15d913d16e62fe484f816d0d3636ec71e428b85162f646258d7d1ece016c6a28f1717d10a2e14582bb986a08d45e1428ba27a2dcc01e909f1fea1a7460d83ad1e0a45fa0d2c01b014e059c02892d50586069415d828a8587029c0cf851b10ea30cc09d8cc48577069413d8a05179e27c45c9428b814e)) (q (ReplayFast.packedGroup 6 0x40c0b2412181d61014474812081e7012c1f480f3251a06c408a8d0101160084032825308020ccc927922e82cb015c8aa83e903d6231c48088ff041214b2090c0eb0b2200640908165098a163c0e44165801a05946ac41718bde132c48c41658006013c1da8d2482432edc001858f1ac21f64079841b1ab2186c37f92090e6503ae6208121145203ac22884050b2236b4613412181d600642c891550fb213f420d8c27024209bc23841218b1e311a075c0eb188103ce1f48e0a81d7006400180eb16e230fc00c85910006139c0798c271d96109c0ad8e23188e243c24984cb024208fc12a88b28243116412340f380060064213906c81d70fa47058c3e815714f413a87c6805f14f413a861b0f8d00660178d77005e02ac00c859101e6000c2c7812102e2163c27080eb179504d626880af8c3602ba090c00302ca0484357874d010604d46a94165976a2f0c14b818f0d5e1d340b2418f84f6026c40181391bd61c2c3a291b882e304843568de30106000c6b08dc3104d048609087e082cb393c718413582b604d200cc02f1aee000c079858f09c200bc00c8d731af603ae26880ea8033000c079816502b604544b8870b06ce0062079c02f1aee1644055802f02e203cc0418d5082e300bc0b88d730326163c6c384d10c36063a0c9c58f1af6186c262818f8bde442420480ae82e3000c2738e0b0b1e056c08a804703ca15040928d870bde444448941258fca35ea079cbb513fe2f12075c61b0bde02be48d8e33123101fe14b807e815730cc017c02f015e4ae4055802f015e029c06a80032272404465f80eb215e3592075c05b0be205c2055c02f015e063c07980eb015647ac09240ab81d6365405586b50d5247ac3f040ab927e02ac0b5880d19a103ae075826d024903ce01e80030d2209ec8598e6705be1a9c20d8dbb01e634ec69c893f09ce409c65840f3807a42cc35585c120ce08dc13d8e670cfa1a9c6dd81071ec613f420d82df000603cc6c68053127e3b6c666418f814e035489c8d5c83131a7411f906681d7000c273800300a6056c07587191d02106c247845904da19f408380e301ca02fc91040f38006139c029909302b60e6c19b80f301c505c67a18d2a815f310c01785af015d05462c7821c81e702fc83f402f805e03cc0a880a701aa28dc6ae416d8c3638b20b2c4570afa0622057c591184d00be079802f02a2010400180a701aa02bc5de8bdf04da3d1c35587131d020b7c20d915d17b102be20280410006029c06a8bbd04da0a5c7a386af0d4e1b746dd87571eda02bc0058b9902d6097c1a3852082a33de40794135a3de1c2a092c2df1b1d00be0178073000500be00180a7005d03ce62185910b06309a039c11500a6056408782fb11ce498c072896f004648f42ea8a5b07624634956402f822a139c0ad8eb903b60e540ad8287022a014c1cd82fb11ce210c00c802f0ff21d4c2a68a448037056481d40038002000c689858d01e6000c00d812500e5049e86f8a30824b049467c82851c0d049602d823f052e190c16286e50dc61b9c36c8dbb0b8244bc038408380721fac11f89de8037000c2c88d110106163c001801b17423024686803919f209d468a88e90c360fba079c0031742020e2c690f1010503766e18caa810701cc1f491550036000c2c7812501063444001801b00e645541f485910b1e03743ec841b09fa000c68a88e91b8e134430d83ed08dd03766fb8cff01e63582041cdf7181e03cc609407f858a1b9437186e70db236ec2e0912f20cd01ce04180730522037403f80030b06344206ecb0100e7000c68180dd00e6000c092841d1d021c64358914f19f103762ca8003014e0372092c00300363432073c61b0aad037636f8c08816308fc359401b9c1a006c00080031a25006e00d91030b1a01cc058859101ba016c00180e7195633e411f87cf0d3a1a6c3548dbb0fd624fc68f40e78f4e006a06ec003174102c6661801a8153024c22e84008037163400d40838006340a03fc00319f101ce0018c088037000c2c880730036340c22b84d900060abc0208cff09fe14f413a91c8803701cc2c88003003633dc68489ff1a0d006e0398591003601fc1368e8309fe000c688407f8796000c6558cff19fa13fc20284551472208a039c5910006303c60385831809006e05380508007006c14880b100fe01cc04180030152000409a8bd28153000466d8e971735000e0008bff16f2000c62640839c1a03742138829016201fc0398083000207e46cb408380fe01e2039c0dd003601cc07380dd003601fc0588001015249dc3ec841b024a05442c9816502da020c0b881270d82114c3658997133e09dc6a741718b2649dc6a38d671b5209dc1d3829720b5020e2c992bf00022a7454d8c2f18b63e542f78083052e20120b2cbff1982216465a41258b2a006a073ccc301b9000e08584d30005037600d8291016201fc07380dd2502006a073c1f3000202a40738e731b21039e0008bff0e02313206ec125016201fc053819f1602029c159800101ce03740804125803602c403f800101ce029c0cf81650b2604920b2c0b100fe000407380a7033e07ea092c12509ae2272092c12518b5053e1018400820b00045e941018002357a058c10100fe053c03c80b100fe009c3d38104829f006c082807f012600040a78b4516923e520a7c14f020a) (ReplayFast.packedGroup 6 0x234221bc31b16a10a2614681f783ee0a242e4850f0f29109604887528003000450b44218002191220ac0012101103e0008a3e85470004151440780022e22202c00117150ffe0008ca087df0004557417d800205f21f6c00119350f5e0008c908783000464343b1800231ca1d6c00119050e7e0008b7e873700045584397800232721c8c00118c10e060008c5e86df00046314367800231721aec00117d90d660008ab886ab00045c1435180022aea1a7c00115790d360008c74869700045c2432f800231da196c00116f90c360008c688603000463542fd80023192179c00119110b860008c6e85ab000464a42c98002324a161c00117010afe0008c7e8577000464c42b780023212159c00118e10abe0008b86854b0004651429f8002323214dc00118d90a5e0008c9e850b00046524279800231f2139c00118cd098e0008c7884bf000463d425d8002329a127c0011719091e0008aaa846b0004552421d80022aca10dc001156d08360008aa28417100c2bd42099106233448e836f06d218fc47288ef0ee61bbc191406389a6018a102d1e5103a0a4a092d01f0d5a30c409242038046005c07041f980023202063c0c71ab200045e682cd192d03260008bdd170a00c42658ba310762f5a063cbcd019207e40fd806101222bfc02482b90ae6394c9378295107e3f441588089010a0c6c183822b07d2181c3d580c70432028427e8b351d0635ca0fdc001192d03265e681f91b1e07ec03082b90ae6394c41f926f1fa20ac457f8e5304560c3c18d806124de1fa4048804914b600d41018205080215a4064420594b603243d98e99237d080e02492d083f700046508001057215cc1598af718f60a3414c88be83f307e4136826921aa30fa0fcc26921b609b45b941d983b210020fbc5b50b42142444f41f383a2181465441eb897a3f4a0ecc675037212e20e4c5b108c206e442e84b8837311843058400836f16d42a885c6833b38440ce41ad8a763aea0d5c7c308f9067627f9212831338e44cf410580aa04147e4417788a241320aad0290d1902ae13a80aa826f00fc13e85010b5a027209ac181054a05141df8a7503b10496269869e82430a643a686e90dba3ed41628dd109fa228a014c0910051001611f8121000a29fa090c299047e0b1453f86e70227002c2fd403b847200ec2e086d103ed004e1368039080611447ac8f4700263c82082c42307c104062808bb280071bd400140eb8a02308a055c53d1fd1020e13f887722b501e674883f301cd016e04a82fd04f21a1a013c1410d0d00664c188a0801b0f2c77240038e0a28aa000c0270002016c01c8003047e3ce2001c01900f20402000c01900022f4c006808300060fa43ec9287022a164c89692bf02aa029e3fa88f88107067405380ab010600e47fc87190d623d1c0008003003200340558083014e00e47fc8719011a3b440839067046e01e412786b11e7a34b2055c0190006000405580a70106016c00c8003000201e40758157184226f461740eb80f2029c041841d001a006400080a312d230ba053c0790106029c01c81051e6e0622055c1571875029e05380830032000c000807902ae30846e08c2e814f003400c80030002029c0518c4d0b2a30bc0ad859305660a5c62d85410bde2372041c0190006055c000808316f22f240558bb1001a16547b38bbe810700640008d79004e020c03c80ab083a03ac74087190d62440408240eb8032000469f408380f2011c0018115001a006400080831afe139c0ad82c90b2615040f28d85024a24e2041c02700f2011c04140ab803200045e98003015611ac03940ab803201e40298001004e35e4041c003022a003400c800100823644273815b0b2620f420d83d70e2e1c3c38c86dd1b761ac44e3810480f3165400640278006055c03c400d835600640008d9b00f2003407580830209003600680ab000601e401c801909c2165c09b8001004e334c0908d9e804f04d40018e03004d02ae00c8003001a04d42708597026e01e4089800117ce17bc70192bf17b625d426881cc801b01e409a8019000203ac0558d97004e016c01c8177000200640068b4919a625e469f40ab826a01e407580030072139c52f8617015503ae07581138226000c09a83e906960e5a089c003026a06b402783e9250e1f648aa8185022634020d6ccc3026b04d40d5c157000504d609a819d803207ca09ac0190002366c7bc8078820b006408040eb80320412013c019004d01e603c80198b1a0062058ce1d0f7d01fe2ea840e8033000c0ab819d01d6006409a803900b602c4001807f202208fc3e7869d0d5233449358d8e833b01fc2c88d5c826b01fc6214019803202c4001928717a201fe058800301d601fc0ce858f0b2213840418d610bde04d46ac419d816203ac00c8003250e1644808807f176e06745e6819f84f625d430d84d101361abc356874d1bc63b7477a419d80064a1c2c78bd4832722cc45c8445087e112c45788b122e6218203fc1930b22309c11f826f00fd064e058801907fe000a0c7ca4912d60dcc4f941658b46485a090c13f0c3603ce268896481d702c400c8e03000502c60758d9501e603ac0908591007202c46ae412181d6310a079c0eb0b22006462180031aba2f4421b80f281d703ac2c881211ab6020c0908bcf003203ac2c881211ab609ec001858f01e6))) (q (q (ReplayFast.packedGroup 6 0x5760cf815d005a11ac0c681cd07820afc8088381084205f409f82fd84ea258a0e6d011031a073417e818d033e0e444f5802c839b06340cf829f031a055c1ae81cd04f600b4142c13f085d07360c6819f07ae00b40ab835d027e10741eb81571cd20d720cfc18d02fa4a1c0cf84ef056a07340c68967072d07362c6819f82ba06340fc84e3005a07348089287031a0a140cf82d78b1e093a142c4e3039a00b40c6858f005d073616b818d039a05741e0896705090b5e16b818d072d0b5e0e682b504f6001215ac15d031a07e20e6d287031a0d520aec18d02ba07349438354839b06340be8595031a035414f415d8b2a06340ae835d039a035415a41cd831a16541f684e10b2e06340ae835d005a0efc25082d702060dbc09f829709a217bc0e642d786de00e409f82971b861cd413186b122a10ad60c6815d06ba00b427083bf09420e4409f859507ae1644164813708be0cba016c2b50d1200b415ac18d03f500b60c6802d02fb055c1ae402d8a4a13e40be82b504ea00b215ac4dd0b2213e422b82d71c920ad40b0917322390b5e16b84dd1c4d00b626e84610f7a13743ff802d22ba44d4400843f1ae21ff20bec52504ea13e46ec809509ba115c0d487890f460a4c0b0915d03de19cc89a836106e20dac3d687910f1e1e4c1958327070619a434b40ed81da05f227cc54908ae100427c854d0a59152622b84f909ba15f425c452d89ba05848ae84bf062235c227cc4dd1bb2115c0ec84010a5a154427c915d222a036c92c81548a5b18147244315808200e45e041b788ae07640e481b7062914966ec84e2897f115c3ef84be89c706341f644bf9d3e10347e74315902e092c18a864c894f05842bc418d831a20ea110c5e104410ede09b8baa831b063427191d3094e4bdc0cc92a3076e206c865877e894f165c80784e3031a12fc32384a721d24602253c58f10750d9629e87ba865b172c31c42c78a02140c6c44215898a410a03bc0770d5504161fd8f32807f154c205821517822f447a682550b2600fc1cf832d049e17bc11d83a711720db4455403f97a208545e0859317260a4416380910a962dc45db8593009e00fc1d38a7b020900fe2618f4d009e00fc52e8104858f06a42cd84ec807f04ec01f8277058e027210ac2150b262f4210ac52d176e0854203835d049e16341d38943080908562968bb7172606a42538b7717ca149409d83a7144e21f447684fd06ca0da41c983c906720852253cbd50b1a08cc0d483a711da0e4c1e4833d0672102c2c68091135215842b58401094e195a296cbb7052243bc292c3d304aa14648348baf0a06269a291d141132e2afc5e0452194022f32277c4ef06aa164c41d8bce8a3f060405b903f00d2008c2ca8db90561146e53d8a770a2f132c25b448d8122188c24645138b2a2eda277c4970b1a0d5404884ee89eb139c41844ef8b2618342c6804f0b2613bc26584c514f62f9c8f280c689df2f4c25b8bd489b713f43b844c1877605643bf84bb09d6078225ec27f0c7512ee1dd81590efe0bdc7dd81e101ca080c7008df9210a1c1a25bc63d07d50e767cc8197122a0e7405b92f7056112be13d86a90376027483081392035127618c8067109d11f67cc860f1229066e0cd8b20869b19340cd834c87d724742048904858f1abc35686e918620b1c80681be83bb2e8c7698bdc805f00e401782968317004c0fc415f804a1db412c875b06c63e4203ec15f00fa055c04f407d8e06013c03e415f8e06139c027826902be13dc0ee8a8903150776134815f09ee1c0c273804f04ea2c7c0c5c16102aa4b3415683bb0af20bd41a9862706fd01f627381550b1e07e403e82ad01220f446b08b11055a058496683bb0af209fc95787d282ab0584273859910920554300409f809e027c0c581dc876b100c6af41dd8526139c205866f076a09fc0ee83678b320fac588812a84ff058476281e11bfa443483641dd8c5e18042c783c30d1a116c1b3418b809e027c273840b08fa0b3c16b8df9016e008c0c58951219a07741b8907283bb058427386730d2a47b204fc26906ba077413f83ed0b223de424e84b7065e12bc36a809e896f139c5608617041e098a24ecf79093912be16484151f69127614f8cc306a90ade1cb8a1304c507761ae829302c2139c15b862f0c02163c0aacffd078641b422d81dd03c244340aa42b787820e6c1348e0b056e185c313889b119e0afa15bcd6102c2139c24891ed10260ada23ec4e7029211741b08ff087430e841e8446d95de37e21b3d0290ca60d361d080b6851f25b414789ba8343213c03381a109e90b0e0638bda811f023c048835c85030a041a68523050207bc1a6846d0a4a0d9c27e85050dc20b0a1b3c28113ea0d3658081f8850311f42378525069a12dc24e84af05020cbc8e08366850312bc29284b7093a0d3423e846f05020afc8e08380895f49f425784b7a1de0d34292832f21860cb21a6c525069a43bc236832d0dc213f413782991b8e1d3c375823f05890d3658090ef069912be580834c893b0e7c140832c8937430c180447d82ae0a6a23ac7e31bd111be706846f21de097a237cb0103de38341d68af704c511b623683e906aa148c131446d84c63e8414f44658e3e1de2093c12703a22094204884088c741e47508409108229242ea81d088c344d47198f9e8427084c23e44558886) (ReplayFast.packedGroup 6 0x5a45dc8bdd074e17bc88981dd06da43820b4c02d1742020c031858f02fa2f040188177012215cc05684970282063c7f9809b0d5a378c0d58169036a23341b9835f12363e6495f8619172624641049017087612c448841b5881206ae0168ba10282026c3568de30106018c2c7817702fa2f0401888c710fa0d7c7cc8055172640641f0418f805a2e840a0808300c6163c0be8bc1006202b401b803f1ac2186c2f792bf031e049e02a8409024e10ac1f0417d8e8202b20bbc08300c602b40168ba1006e0e7c1a58ff305ad020e031802d1742163c2308177216a020c127417780c610942a6809108ae1364027857d0972059c25f4063806e2edc056802d1742018c20287411782431c5798b9301361abc356874d1bc6440c16184d315fa405a031c02d174202b40318af3172639b423c8bc109fa3b2c73082c308362732031c0ad0a7605dc357874d0ab6185c0be82c3005a2e840a08037007e43c4031417d89b247e20bbc02d174202b445b910517821e9c161415d884e2f02041c4d70e7d00de01f8bd10b222f4c01b8bcf21e22dc4533804f02ba031c1aa8533012205f40118017004a019c0bb80b7054e08bc1dc91791742050404183b682ef057406384c5080605ac2cb8bd50c3618f42f7817708ca19aa0bec15d018e1314228853b06aa1ce431e859717a905768788b7106aa05f4154859702ba0b4c1678037108a0a5413a8f7917824afc5ea87d30c2e38a43a28721035a2f3a0bec59117a600dc5e7859717aa05f45d084cf0c7a00dc1aa85970b220e346fc80170bde3de45e0886502662c8a0bec35521e237e400b8b7102ba16442cb803706aa024430684e71ef22f044328bcf17aa18f426585ef149505762c88bd2826710242cd4037806e0d52082c61106a500de2c88036815b00fc5e84037807e024404780ad08122f442cb82c3005a2e848788b7117a62f540ae82751ef20d941098bc1006e106c1f040ad8b2e00fc048808f058600b45d090f108fa2e4c5e88b7117a62f5413a81ab1f71023e2cb84d90b2206da01fc03f051a023a01fc03f011f0e6c5d5403f871a16545db808f053200fc0828ba10b1a0b0c13692690d5e1b746e881e3020a2e8405681050b1a3c74288805724da27ec1fb86fb1caa1e146b889cf126a110c4e5408f820a2e84047803f0b2a16341618bb721e22de4202826d0a46114c0be8b92811f00fc0828ba10b2a16341618bb721e2023c5bc8be104da1144291408f807e04145d085950b1a0b0c5db808f17823c7420d8bcf141e0e32047c595176e00fc0828ba10b1a0b0c87883cb011e238c353926916e1023e01f81051742163416190f122822dd201fc595020a2e845db858d0b2604cc01f83a7049e29e453d8be7065602440fb403f976e16342c98133007e43c452a8a57011e0a2201fcbb7020a2e842c68593036a2f04099826d008241c44a186af0d562f9c37486930e260b2c1ec852f0a5604142c6803f0a622342099c10517420e6c8788132836b2edc0828ba10b1a164c1cd90f11e4a04ce5b58bb313d22ec2082c02d073643c40828b75055e2eb45358a6d09de164c048828d1b322f041448bd705f6107426882eb172e060481f81331e661e348194105805a164c08284f507f6116422d858d0c9606d48f482e30a3642fa0dac10509ea16542c68bb7089e164c2778bc107960e6c5d981b5176104161cd8bab0b1a164c082851309de2f0416182b9077e147c16184c708a20ad40e641058a26164c5f382c3020a15ac2c9828d09de2f0420190f116f611441e5829904da150c3e08eee820b0a342c984ef178243c4210858d0ae20b0c2ca83bf176e04142178b7b17ce01041f5442f858625845e941cda1e20732210c59309de2f0487885950b1a2edc161842116f225845bd44218b26163401684ef1782165416183bf012218342b0819f176e013c2878509084210bc0c08f3b25ee02dc18b82b0885f25d45e9863d02b22232210c04114f62f9c79d83eb84da4b9c4ba8f1e877f2edc127896108090e6e1df858d17a500fe5d08bb70aca0e6c01f80a915e50efe2ca8af7176d0e368788b70831b18f426589f68127060405b92f722da268a01fcbb70b1a15941c684211742024c2028be10122133c20083bf081200fc22e84ec81272edc2c6838d084243c40498b750c7a023c30688f706d22232049c38d176e16342108ba104d210bc16184d5220a1ab4618818d0c7a3f745c980930c1a0faa217c38d176e16342b28421174209a404d86ad186202a45c98fdd031910865f390f112862dea1c6c58d176e0e342b2856f0b1a2edc2108457084a11842488401080a0da414c8774884300b45d085650db600fc204858d058613541dfc8ef06d2220a1cdc3a7071b2f9c195c28d15ee2eca193ce67178100ae0a0802b08f50ad60208975208507364b08b78833f0244200418d93d22f8a0bec79d250905760a08586825308f411f8ce8821b08f411f8d2481df1654084835502120434077829106ba0a7c93b915509b6098a077c02d057e0e7c1868b0d073603bc7ca410d85220d74016914105be09b41864109821216540fc4109852200b411f835d053603b6873901e805b00b40cf818d053d002601c926b0d5617043538db7027e08fc75487cf0fa20434084800900be04a41c686c701d900b60c6815d05220d7415a92ab0059)) (q (ReplayFast.packedGroup 6 0xe42080c0c900620d7406f803f006e000401c901d0d5a378c35585c10282098c1a7821b024a13cc73b8e9512f20e1c12080bb1b860dba06fc03703f10326018835d007e19e41cb40bba4860ea2056c1410249004e1cb80ad00620d740098000815b0e5c01f803106ba00040fc80ad0176098c13e8501047a0adc1f891c70e8902ee05d80bd8b2e0a5a05dc655020618f4263861b0806114429d85ef083219aa056ccc70806114426280ad0d5e1a9c356873b0e3e378c2cb82d50c3618f44ad40ad88d6154c80f83010bb60cbc056859705a902b630d820e807f024c000839700620d740c5803e812716541f6403f807e0fb2041c16b024900fe0008109057500de018835d072e09b40008f4106b900c60b18eed02c60e5c140829100020f5c580815707820ec47fc8719011a43b473b823904f1001e706835c80030d54003814d000100a693786071bf1000600380c1000200c491680e905ce00a2018c101071a00dc0038a6700562e840a08083007e43c40184029800e00045338029032a0644080838d006e00ac5d081410182020c048803f21e23ab40348df90c0e00c6029828a8053030405980b7224e005c03382e9073248b4014402b812649940c0814510164b32003ca67000d003e0ac84eb1105001e080838d12ea000401b800f02b2043c015805305f603a4072802305da045c9378df9259a39542bb84fd015a2f4c1c6810112ea00dc201803107962edc0038bc0806304040188aed071a020c779402b82b20e3404190f1006e00fc145400f871a04044ba8083000200c401b803f17422e4c0078bdf177614f493486af0e9a00ac09b8bc0805700c401b8bbb02020e3474d9268801f2e845c9810100622bb41c689750106024401b803f21e213240b7815d052603249348a0100561abc35386ad105a185c2e286dd1b6e30c405d800f05ca02f40918fdd037e0d1c1a483a506ee0dec17b80df1406052c7eb826114e2187c2a2869882bb2e845c9838d0202000401b805305f62edc26492690d4e1ab46db8c31102104065e681690a7a0e34041810102ee00dc000800d1ac229840b6815d1742059c1c68083012243c43d392bf040a2bcc4ae410182da2e840ae8001001a00dc080830b062e178c2f28a7b07920e9c73d863a82bb0004173831106060474843410182da05e484b803702ba02d40bc8e1d01ee05b4000800d02ce0e340b48083012200c401f90f107a20c7c2a082f706760404149805322fe48b401185b28203000490888d111aa456c1ba837f118a197c1a38617020215745d9417982ba02d40b68ba102ce0e340418001006e00fc8789131210e0a4c17b887922fa2bca0b6c037007e01f40b4838d010614f40b6817797820c543cf416d8002139c8f68617071a05a471887451bd614f40b38091001a00c40ae82ad07a21c0c082804f204a02d4041803721e2398471a8589052a3bf47ed81e302da299c102416d816a00dc2bc92cd04b2456c52e4169807e00dc5de838d010600040b487031e22454c5068ba11c660d841ad8be5074e17bc4ec4169807e2e640188bdf14e629bc01b8bbd071a02440008167001a124c5f2816917422bcc4f38fdd17821b2c44d86a902f62eba0b4c001007e059c5398a6f02ba139c966848f04fe202c08b84331281057601b8bb7071a2f4c0ae8ba112860e9c000800d17a9057601b803f02a9051e0c08146826f3a1473041278e62452a003c27b000200c409b8bab20f213f47da87450e9e1ac4003809c81e3114410a4007800e2f3a006c4e520d50006078815d02da00040938bc0800343c41ae80f1007e2ddc0188b7500022de429d816907963ebc5b487031742003420d84ff07aa1c5c39d8b59141a2dea0b4d0f1083600fc5bb812717821c3c27f83d4824f109c0784007800e471a078c38d00020b0c078814112ea2e841aa8037012503c601f8bd1001a09ec00082c3083603c404e86ad1bc63bec087c031179d03c60788001058600c40038bcf0a76106c2018fc681e300045e9400d8002106c0188037007e43c45dd839f14c22db45868bbd177e14ec20180f1058605a40938bc102f200345d381390282014c5d080c1030236e40878176824f00dc1cf8b0d21e22db45308127027205045d080c100aa40fc0c08db900ce05de405802882d300c401b8bbb080600fc5de853b21e22db44ba8127a1e200dc5b6803117763f1c0038242801b1144201853b0796010400691c707ea1ac4387809d0aaa0f6a078c41b006e109c5e090f102ee2db2000c127084e00045d0838d024e0d54041841b0a422e840418169006229ac5368bd7132e0fcc2278aed205e067c0788bac82db106c0bb4127871a020c20d832680030004064c037176d00062c78001055a02d401f80c9130a48f493c84c1259903265ea812709a2109c06441278bde00c489a838d0106106c01f842702da102c0be8bdf17ae186c093417d807e2f345e8913308e105b62f7803f08120f745218bd1179a140430d8463175500061c680010696057401f913d080d00061c6803f080e00c41578083083611442c7824f02da11c4397871309fa00fc203824f0c3600c415784c508d644d4000867f0bde118c5e041778106399a0b4c031007e2f7c5008bd8810700dc01f827512bd018e13482bd09ed00c68788b71015a09d40418063005a2e8401b858f0062) (ReplayFast.packedGroup 6 0x11ac01884d908ae18dc8fd4031804200be00984d902ce124431781b680430084017803107a64b52018c435000d00be0178031007e33f42c6913d1a3d00fe2ca8f791a3d00c60098007006237e414a80b3030e163c6cc82ad07a2139c2c680b50b22014401f8001000e45ec5658b5b0256352a028c07d000d00fe01f90c316b500fe0278a23097900c60038e0b07a6398a017c591000e16347068c51185614f41378e1322f62c6400040218042345c0178157189100be0038b4f005e358c2c68da104f613fc7b180010256373c6a1402f9ef216546d04021805a00846058b0119f600bc2c68d18805f14f43af90ef19dd0086016858d1ef23462009c091000f001c2c68397000e0a441ae85530ae6004c010802f03f600fc07787d924ee106c131829b156a0aea017c0210026001c148835d03f60a6c14f814101de10740208fd5057500860108359005d0086018802d002615cc003829106ba154c0fd81f9007e164c1f49155022a49dc95f82971a02022c131802100ca3dbc13b83cd0ada18343e940318b2a001a017c02d0352004c2b9800705220d742a981fb069e0aec14f803f08a2131402080c9208605740874013800e1654009815b09ce00b4003802f00aa14a479284e91986109c0f285f304aa052c000402f8026139c0168007057607e414f83cb0b263d9414b89c306dd004e003829106ba0a6c2ca81f90b2627a414b4007805e004c661859b00020144018800700d6042c0a282bb212e459c266880d054205bc1b7406b8536001e01783ed009e004c0038051072e139c1a783e70cf2098a028c3ed00a216440fc4051805e004c76584fd19860004003827b0fd61abc355874d0b8239e42af829b0c2e139c52f4013802607ea003c013000e07ea017c013005e0a7c02883ff05c2055c1ae80d502d9014614f802f00a238341ae80c901aa01ac03980990c2e0fb4020827b0ec902662738eb902b604540ed8395050e00b402391ed029219cc38881a707fa15d418e80bf01fe1ed48f88f6e80e738341ae80d503f101ae706835d01aa0ec41868e0d026d014614f802f0002048c0b1802d09ce056c02882a500d609742a0817080d7055c1ae8123078209b4733841b001901460ab835d22720002017c1a9002600bc14f806b06ba03541d683c1003a0e040288275243e0bca035c02f00262c0470683ac805f01ac1ae802f227a0a7a035c0131c1a07ea017c01307fe0f5c706801307fe0d747b3804104f209b404c8e670d5e1aac20d86e90e26208c27e802f046e28ba017c41b00260ffc165800d04b9004e00990f106b9004e03580130b2200ba035c3ed00d601cc0178047005a11ac1f481851a0206c494680210b522ea2039c3ed053601cc0739155005e164427e87d9083605041cb81eb0179039e14d8001203e1aac2e086af0dba004c2b9802f057209d429e8265022501ce039829e81271b742e0810080e70354017406b9ef20a7a017c06b005e039c03981210002024c15f832f04721054084412182420a7a0aec159022a011c0609297249e36e481e817f10663bc2090c1210192098c20e8115008e11ac4bf8139021e498c060929722c2493c0c1817f247a20cc00d8ef082430c0418680c504e501ce035802f01ce09d403982df060101ce01780e704ea11ac03980010026277415f87eb0a7a1abc3a68ef50b1e0b52073c02f07ae024e20e815d1ccd00be1f68093000201ac0fc87eb0d56170413d80391bde08fc75487b7065201c41c2802f0caa086c1a890a32299024e03587d922aa106c211842b09fa024c32a861b09a2039c106830d046a09b478084710e960acc6f1847f004e1c942cc40e7a2aa0fa408a808b03f208dc27e827b1e021d243938ec281270a5c035805507d21f6414d802d022a13ac0458eff225a253c49c406ba2820574073806b07ae14f404991050d5e1d342ac841500a60bec090858f059101ae073815d00d60fb427e91050d5e1d3435585c102ee1f6420d899707e615620bbce79000101ae88286ad1bc6134c0d491551cc2004c20d8a0120a60d3c15d806b06dd039e0ae91050d56170435786dd22820f0415f83ef048e14f407384fd22aa000400985730201039e29e91050d5e1d347da80e725ca0bca091cb01024505b689e83ac82d313444e041638762126c186415d84ea09b41e0414b936208fc0fc4145857613340a94137a27a0d72091c0d506b9044e1a88100821309f401c902b1b62044c355410184ea00e474a8e770016017c02e8241207209841c582a28193032414d84e7005a0194189831902b6045474c81db044627240d340c982020f4c03289c90212088c20e8e99256e0322080c1010212043e09f836e8213011c0328313061e0c6c18c82e1022a3c8c52d83ad1ece097a080c06506260c3c18d8319144e39cc28182e104be045452d40df804e39ca064c30d22c60c02049c2d51fe60f5a018c013072e00c4237835c8063004c0fd8397000200c44b381f88063024c88183970cf2136422b8001005a03240188f7906020cbc80186ab0b8239dc11b85531055032601c913d047e12bc180869d1ced00c604a8275081d004e1a88013057600b4018829a806f09d41b2403180020324018835d007240743568de30d5617040a080df007e00dc7bc855302020cbc10e812509e639dc74a8387046e090405d8a151b86)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2478c40378026001c0418011026a04142738591005a165c30682b9009e14cc033810f012a09d404f808f031a2cf401b408f800e2d3401bc4a71e310046009809300ce00442cb808f1a2a001c1668001021e00e404180371a19004604b80930022164400380830b2e03740d188650612005c2d940dd8026183406e8d0f094a345206ecd0f1a2a17bc31e8099881228ca04bc0930b22344a01bc027006d024e0038591021e019c166800100720ae404b8b470a7a2d0c75a86af01261aaa04bc011000e0b34000810b0a6615cc293810f00ce00e4041809704ea3ad433c86af0d5632c43a685c11f6a39dc27e852b0a5e41e4491886e812f001c00982cd0002042c033853b0ae6043c01c813b0202025c35586ad0b8230c474a8059016605ac09281bd0986135c2cb8d99036e364a008c597021e019c04a80830022026402d8d7301de001c08782cd000200e475880830d5a378c06e8fb919890376087808301b902667bc810e8023019c0878f7901063314003801300ce02640b580b70552023c0088d070226342a008c10f0276004204cc00700ce0b3409192d5000e043c1668001007202546cc92290131048e0898123099a16446854123800e0b34000810f0072340c09d810b244d044e29d8d030203001c1668001021e00e47ab40afa1ce49fa033c067015e00b46ca40af800e048c1668001021e00e408086ab0b82344409d80af024a44dc74a4101800e048c1668001021e00e487e8d10815f004c03380af1b1d037e00984d908ae0762057c08f1b29019e2c88d9b0026125c0338d11026a165c1e885171b39019e00382cd00ce35dc091810f000204ec266816f1cea04943648d8f1d96166c213871f0b2e37dc04884a280cf001c29980af01be013c033819903360c7c2d585e504962d4a033cb41000e013c05785910a66044c153831f00ce02cc0808597210504060038533009e02bc08982a7063e03dc78c81008227001c02780af0a66020c16680b70f0e38ac09581018b2e36540038591059a000468881011b3902f6273815b208902be00380af0b2e0c14183830b009e0f4c25d800700260c1404184e71c16398c6fc82cf020a129a057c0070b2e0b340008083015e32ac672810b09ae17bc0a9834321c102be003810f059a000406f83d3015e34648058cf3049220aa057c0070b2e0b3400083d3021e04ec84d810b144e1aac27e85c1236a442c05e805909ae02cc0b580ae81bf020c08780df0226048e0418cd08227001c087813f005a11ac02783d3026a14cc0898b5b09823c62089c007059a0004087803901e10046003810f059a000401c8083198a35d46bc853b0021043e580810f0b2a310a087c113005a2c046208597021e17bc2c88b01188a044c2cb810f005a164458081350ca204dc27384c30a76100c31e8123187e186c335877b2002216c7198856826f3104265891d0c7a311209acadd000d04262d385a90b5611a4084413397ee30240d28c3e8257001c04186711bf1048e0418bf68227001c58082cd0002164409a811318660f2c622853b02561c3c6f441138026001c09b8591026a044c2cb81230c1a2c041668c45000218f460484cb0bde042c0998b5e826f165c08741359602048c620412b81062fdc7d78c448247004c08984d90b2e16442a981b682272c0461f80071602044c2c88083059a2fdc622861b000214ec0ce8c0918663ee4399872f0e9a1c8c085855715f61132089c597188d04262a8819e81ff0c247ce40d58026194c3058820815f4b5c0de40838b2e020a04cc1091a3d020e2c8809901aa014432885950106044c2ce85a70c7204ac091800714220b3400080af01fd048e2768d0f02462d3a095c007030202dc16985e311e5044e00380e70a66013c06a831f00a2284404180990ca216541668001022602bc09a80ff899613b4689863d01fe17bc5af40ff820e132c31e8a4101fe212c21e86651a1902be00384cb059a00040d4810b09da17bc5af863d1b2202bc6cd4113810602640288595022613b46878d8d024717bc26b80af1b29048652389488227001c1e281131f76001c0c0903f004646b42338409016e0b3c16885330a4e02646fe833503a62d5472089a88227051c00340838106043e5808c468107001c04c80511422035432882cd0002020c003804f169a04d468a40839b3206a42768d9309320504041409981322c042ca87a701de367204cc7a7000e1c0c06a80510ca2165404c8d9b1b2a427425b4099800e043c26580a90a722c0438180e70b2a0b3400081131ef2145c04c810b205e054c69a87851055044e00385ef099602a429c8b010e0616540898c33000e18f41668001240a13fc6f482690e2e1d64349873b035a14dc16d866c8227001c1668001013230ec08584ff1bd21c5c38a874d0e52155c2268617251d043e00380a90a722c04381805101ce16546208007059a00047bc8d070216135c0a9902f0f0a20ac6994109981a3de46834101821621cc6cd40ff8c7a25340858d108133026460840ef9af63de462340e7800e019c0c880b281ab001c1538195016d032647584ff0a06351205ec0bd058e353205ec4ff0a0234da04ccd0b1ef23482048c4090122437c21c890c812310ec21f890880fb10e44984073820a0dda035c199102d019648f8275124101468638006807f0b740034031892e) (ReplayFast.packedGroup 6 0x1f5c05540bd8022356a031c0110aa6166202bc0111ab1006621e89b280130064004401f8466001a00dc01116210026008801b16220044003915500361fcc2f180090466000411f83ae8037001c0088009003645542c98057003e02f4032892b0466000411f83af0df600cc0318833051a40ca05ec0070022164c119800104aa08fc45988bd075e0cdc1b681a30be638cc45488ab064216f445d83890645007e00880090036164c02b8d61003e02f202bc013000e18340e4834c803f004c00380110036002483c85931256015c8aa80ef01ba1fc4068801f0ade01a40af89e481a3001c00880d081df0044004801b00ca164c495805722aa1bec01980631066057c819856f13c902f68aa80bd0022043400040bd81de02f473040ef800e00448aa82550036164c004823301de44d41d740ef800e004412a8e7f002e213c18381a31361033e13b88a4817b001c6b88199225901ce039893280fb111c22089ac80e701f4497401b80aa004c00380110012019473f8d71003601cc6fc884f04560c1c01a9177019e028405e4073800e004400980690012006c0328d7101de0c1415880b70b320ef487882f70526040433d812d00e5040600880bc81df00448bb90f10179006e0048057003603ae17d80dc8053001c009802881bb001c00882191f22079c42740d1a6061d6c4274065800e004424e401b802241e402b800922aa00cc00d825880c7004400380330012213a019c00700d208946fc401b800e004c00890ef07ee35c44d286fb046e0004183833906660cfc427802300b240cc134801b00ca0e74082803306e6018a019c379027200ca058c011184d00ce01980b10187042c6044065800e00447d181a08013001c00891550032019405a800904aa387412c805720f20ce40f080cf0035002600480110186163c00c810322aa00040688b108013001c00980c300ae01942c78019020641e4027858d055a002496682f5077608647c8814723aa07a40598df9020a071420f857f06f205940a740d1847e064a061c0110b1a43c427b800900ca00642c790f1000e28442c680c3000e004c008858d055a0cdc6fe836d1c66077c0c08105043d030e00882931275025e00882c080ef0044183831307910196009800721e200640049155016a163c2c68ecb1cc210ac95f81d101ae019408380f723be279403b8d9880cb004c003801101ae1634730842b03a24afc00080c301a208dc06e89e503fe0e4c1e4833109ae019404b85f506d21fba06ec011047e3582068c0071422001c008810b1a2a2794068839307920ce422584411369035e009800707460e8405b40d1800e00444f2828f072643aa061c007142202c205ec29309ee24ea058c87110da10fc4354077802235840008d93098a08fc0c98e1d10d9018e00882551c3a20cc83240098012006602a840907c5002673080130b1e00240278814801343c40098011000e45547a883df0856108c89a87b9005a000403180b102ea477c2c681d1001201dc06180eb002203748b7801880ef09a40684009802200b42c68051092e455400080bd1ac2035c03b8cab1a3a2ba45738008817b00448aa802d016205d48ef8063017a03ae1b483630fde0a4a05ec007002645547a883df085607440588063084644d420d87b90002034405e823f01bb262c4c88663131d03460168011000e0e4c1e4830b042e13da058c013000e10ac89a80d10b1a074405880d713ca15f42c286490a7e02da06bc01104da3582058c00700220344134858d00c645547a883df08461ee40168001016235846098c4f1542316411f84d3042e03ac4db40b1802600447a883df085603442c681d100c644d401680b113ca302c602858509a21f32068c01100c645540288f5107be44d420d802d0002034406b80b1181630142f784d1047e26e2058d1550002135c0858011226a45542f789b91486252c00c852b146a02c4116812081af00446b08c13189e3004085823f027a134c4a980d712650346028802d0002034468a80778022358401c810b00ee02744ce817281a300e4028802d017a0344013899d0d5a30c406e81c31955037601c816881a300b468683a709ae08fc4d040bd802200e4028802d079e49fc35586ad0e46378c05e8cfb0216113205ec0110026014401680bd09aa3f4c85389c1089e151c65f40bd82d232aa031c007002600448aa80511ea20f7c2158423226a1ee40168001046e09541fb86fb0fe61e1405e8139019e163411381d1020a0964181833903e216ec03191bb23e2016412d89e50066030e6098c4f0216099a05ec011000e00b48aa83f70f0a1fcc37d82550f7206bc0f885bb237608a44198203013f001c1188df8812f0044094409380220a4a047c0070022004c386804b00c2415c8aa87d90636021c6e6820101b5020e0098288802316540084067890207144a04037822e006a008c0070022013c299813500ce043c7bc8037165e3c6405e84c0806f001c0088135009e14cc2cb92bf011e3c643bf8309078a00dc43b91d4806f001c0098083002204d4027802d011e14cc0828f19078a165c01b85910126030c04b8e610856034406781d106f1025e0038dfb16c211a40cf4093800e0044299804f011e04d43bf8f1900aa006a047c007002200dc2c8802d0106042201bc007006e00442738591026a013c299815b208a)) (q (ReplayFast.packedGroup 6 0x6e0dc8216800f02c400e802d00f2006c0b88163000e060409f80af005a05cc0b88163000e060409f806f083a0bf2057c02d02c6001c0c0845300de00f42c992e90355015e04b8a1a803701e400e806f007a01bc00d8057000e03c409f817e80f30074705806f00da4b6200ec06d00de02bc00d809900f202ac348810f003a05fc40680a901ce06147d18835146a1e1427881dc803b01bc057809900f2007405540af80de015c8a0809880f3042c037801b009e04c42c9817f035604ec26b8e6913de106c41480bc80df002409a40638352076c0ae813d028d01566238f671af5012e0da82148057002401590f100dd00ae8458001031e0a543e54019820a0de2008c065020608540d292a106360c1c06e80cd03910036004800d0a7a02aa006c0ab1c2604d2004d0f1001a02c402580010022048c11f8009003222ba004c04b0002004411f812300120f7445640198836012c0008011047e048c03181a9003203dc08e8055068601e41f040118096000411f80630352002427e810b1d521a8c349801109a614dc0a985eb146a061c0158e1900f310240c9402b801213f4025800100c6042c754869d037614446e3800d18850066025800100c6042c0048019128e219c43883dd10d211140a9401980960004031810b047e2182008d0ef001a30fc031804b0002042c754869d0376002427e8dc7001214440068a97153207fa006c04b0002003411f800d00c6012c0008039001213f40bc817d0482043428880ab0022015c00c814109e6049435786ab0d5a0e1c3a685c11bc601e405d8e9480230024025800100c60034086850b0022440c05e40118036013c00881ff00ad004600d804f028204940b7885302fd0036031804b000200e44eb8011001a015a00cc0010072407475a817680230034031804b0022109c0258009024600ac00c84e51bee06cc0d54011884e013c0d481ff05b244c2006c01100c6012c0008427001a3a7c09c80ae801b03e4008842700c6012c0008039035200240f580e3020e01d434e86a30d521ba485982d9248a065469e800d0f4e09dc0bd82cb027633920cac4270a0e14347558f4f0329038e0088055084e1d9c03181a902ce038c05fc023017e077a0f5c011084e07ac1029130815f09b4057420580aa018c0d4804b040a0c2c18181fe83d70024008842700aa018c0d4804b004a081c85092491c5602ca07cc011084e0154004802b043a07ac07c820721410876881801080570024076814b09e200ac2138a071f663e7c21840ed88ae104a015c427001207647cf820880230024008851100c6012c00084fd005634e413b89f88057018c02580ed0001004600880630096000401c8e770d3a1aa480e8d8e8023012c00087eb0d56170473b8062800f001c008802a843700442368006821b0044086401380261842082c013020908660088367000d085e1a68006842b0044427800682ab00440aa42138982001a107cad5000d083624680068373004c0dc41f3802607ca104ca11000d053e009814e840b004c417420180261d4a0ffc013103907ee00891ca83f3004c00889c483ef00447b741f1802618320f5c0130f4107a600987b483cb4b3400341e39346001a0efc5b3000d077617c800683b700441e741d78022075a0bac01102e90766009856683a7004442440b9802602e20e8c393000d073600987b08393004c11741c380220f920ded03f000d06de00987aa836b1e9400341b18026188a0d7d175000d06b697b8006835700446b041a7a566001a07bc0f7000d069693780068333066400341a18e56001a0cfcfa5000d06767d5800683373c6400341979cc6001a0cac0130f2906463818006831f394c00340db8026036a0c6c0130c0902d605a800683171e1c0034187802238720c2c195000d060e00885988303004465e406980d2001a0bfc011197105f60088b0a82f300445874177802235920b9c0111ad505c60088d6282db004467e416980222a220b1c0111635057e0088d6682bb0044614414b80261002069c01301a5052600882b0828f00445f941458556001a09bc011079104d60088d50825b0044129412b80220962094c01104a1018603080068247004412a41218022305208bc0111a51044e0088d26821f00446924109802233a201ac013006902de05b8006816702cc00341039bf2001a080c197000d025e0c0800680fb0044615407380223012031c10302ae012c0008063012e040c0258100803326c42e6851d00e601f400c89ae80d7001c0358a108207012c000806301df43c4604408f80261a0424381d08097001c03083e90096023c044406380c603bc036823f020102460488911120e11144894101800e00440168a11001204044568033128e3874053c0a710cd04060038011005a284400483dd020200cc4a38e1d08122502080c8b1115e10e421e843b1166218445c84eb1bf903be031800909fa03bc288826d0fc2040435540ef81de3442080c03b19d903be03187eb0d5e1d348c9800880c7018c004858d015600e427e82750a7a4012055c0111ab902660088cf880c7004467c8063002202642c98d5c8133004401680ab001237dc6ad8011005a035c6b0863d099617bc04c8b22815700446af40638022154c0aa8011001213f403184eb1ab2001c008802d0786051c05e83b508a2131465c813f02b2) (ReplayFast.packedGroup 6 0x21e406a88c108d60c9417786f10d8a050c08f80df06fe18d40768e4711a2112c46683f912e503b603380ed114a0d0446884430896232c46684d901fe06ba076c2370be60d1206fc06701560cf4468844b0886112446688cb1192136489640d582160002053c8630117007c058406782f200060238001005a01842738129016606947db80d50116029c042803301be03b40f0868d00ce054a076c01f0002029c0428033013e04740fb40df814e0004016806101663edc273808b1282021401981290906122c5288152814f043c000408b8002018405984e702aa022c88681c50929022e00080810b1e382c0948085068203e48e640819bfa3814042400180c204a405380f70002102c08280810116085410d80dd8456264a053c0a709b2082427280610166007c87880df0126037402480f503bd037e00f80b110c6232c09b845481bb007c8788fa30125000627284d900c206940598129003e102400081830afe02a2053c12900c20694059801f21e2102c0458209014e024c02480f5010a041495040a78162233443184411195022e00f82010afe00ba035c26d0765007e0358009227e164c045858d009e42d41048065003e029c185813101fd029e0d1913b014d007e004806b227e42d410488f90b26163400d8905003e06b405b80b3113205240fd812b004a127c18b88ed034603742448d98811705e4035c06b00c20694094858d25420362035c0610b1a013c31b8593042a01ac18d85b9015101ae2c680b3043601ac06f4001a35e03fc000808b00924732035c5e9095a03b4035840d041905760ae812882d30cf40554161847e0e3a0aec12b0345056e034806120661d6c199806c802b005457141558cf638ca09bc1a3226a38cc8a980fe820b002489f8197025215fc10080a903bd02ae0e88136801b0744006409f8012028427380ab00c2027c087804702b60784042803303ee013c0d28339033605545a040f98012061a04fc0ab00c20694094858d2542027a06cc0470309027e05080ab00c2027c2c68215063604a411580dd034a064408280f901b241da07cc0a10156018404f84e70b1a085418d81290456013c2b691a502c207a492e40dd809e18c42b1856b09f606c206cc0610166072c057c047010902ae0bc80a1815602bc2c680a1018e3642050c02d0156164c0578061037a02cc06b858d014203642688009008e043c04280330096113c06e8041208604e452989950b4e167c0d3896e81bb00b403081bd01b2134462284b7188103666cc8c47098a10741758cd4815f02ac0d4800702ae00f47b392ab005a164c06b804f01ba17bc06c85e30b1a44d40d18e051bee0c1c18280af1a8e145c6a140dd8b26163406e8da881b3002489f8900815743c40558c430156363c06c815d00c206f4058828501f2046c02481b482bb10740d480b102b9036620e80b101b1028603080b3034a04a4022817f014105461e1810d821e0782055c0ab0366001c08640ab8aa643c405581690366001c024811b036a05420b4c1b3000e046c2a990f1009e05a40f2818e836706a40a8841d21e206cc8ce8128836b01840de81a5083a013c08780850066258c0cd813f15a106ce01e827b02b904362a9804f00120184023810f034a0214019810d02590576733803c82a306a40a8815d21e200f20aed13902a3154c0a880b10e810546094829521e245ec0ae40af8efe46aa041c2c50f9e0a5402c8102807b00140038c09015e00f404180b1243a310a041c0af0b26311c0278a91188225841058c3f01063062057c1b302a205e42c680af189506ce0a88179189905466228ff9083a1c542c68de302a2310a018c03d0043134446f4005800a00b46044005805a001c1368e670062125c20e8021000a346a0cac1d1078e066a0c9c03300d9063e05890bd00c204a402481a5254206120aac1551c16061e0cb8103034a4a8489f8049030b043c04241558b1e04740aa80411c1612cc10c41559c1643c40aa804f227e046c54881e4823b013c0bc8155023601340f2411b8092046a06ac58501a9046e08d811c83034a84044417fa5420714042417d8232047608e808482f3002489f8e0a816309a486d80ab816209d4055417184da001a055c0b104da02aa0b7c061023200a209ec4531fc604f40b58fef00c202ca058c0b104de310a0b1d03301f7004c10740f5861203ec07a81cd010a07f40fc41538296012c2bf8182828f039c05a831e82670024099413b8b82038a09ac33b227503ae02980ea82570c1c1828148825301840814125a5420342036c06d0255048e0368128810f01b40914001810e0002044c0890001021604280008117022c000411b82360002088c1110001046608c8000823b09340004115848a0002040c0810001043e08a8000808b01140004047808e0002024c049000101860308000821b0c2c109409188120242033c48500cd033e0678006811f175404741018f6e001a002c005000d03e627f8ad681e311d400340bf818202fa00dc01b03e1038e03c8e7681bb259c00340cd84da01ba05ec26b00dd02ee754800680ff120c03f40afa186001a043c061010d02260308088810b01840424095805a04046554079847e001a026c009165d007604a8e691099003619c8136800f001c0268ded04d20074051800c803b001c0268ded04d201bc087810d15b1))) (q (q (ReplayFast.packedGroup 6 0x2400a87e10d561abc36e86d315b62b7c01c800319d608e47a5908b0076002c19481f505e21bb48518383070a274a001c001000a0054004809904da006468287e10d56170456d8adf00f202ec3e781070652017c7d18cab00061f4200ac0190042001404c826d20e21aac2e086af0d2600e49028079020202ec00a8e6700e20e14194805d07561c241108534804300140008099003209b483886ab0e2637a47fc8d1d1a32162c68d4019803200142c98d148033005c00080190132010401084b31a31008695580988033302402286be802f0024681400d86260c1403640058caa0014058858d001a057400280170046003400c8128801b195400280a70042005c0118007001a001c0028021002e008c13490db00e60e9c32a80a71cf602da006c00d02d20582012c0ab001a0cec05740238002002405080b10522012a00bc00504d2005c058858d02b6040c0d2803680330084002865501621634053812b015623ca00bc00504d2008432a80b10b1a143c05380250046005c108810301660854095803100ee071c0de8018806319547238030804b195400280b1014e00842c68033053a08540308193067223ca011c00504d202c42c680650caa009410a80231d0e1d74021833100f6239c05540438caa029c018c02111e50096002826903ce4322010c00504d20084058804300d20c6c05a8033004a079c02b80d0804b195402183071c8a009403b8005014e00c413480211c360124003863b08123a946044057831a013c02990bf082e0762021c001000a02c40c6865504d20084720858d02b60852018c00502e2001406680050062010c02b858d0161010e13680048063010403080b3000a009430b803104da107426882eb08ee02540b640318c2e022a010c001004a001400480810096070c0188061016605ac0398021008605040c490348087020460c802104d60012010c001004a0014040807303860024025861701160484021850300021354856802100c61144028807c811713540208141083a413c7704073811601cc1388108811709b41358c028063000404080050386002402580b10c2e158c0a5844f0061020600282910161015e00080c702bd00960008005001202840ab8025009701bc05e826d182d009600280b10ad6001413480b1004a040c0d2858d006f014c0924025800a09a40308025002e008c8ad80370325006e03c88ac800b000400d808b0caa0d8c00280a10012055c02580570aa60dac1b4835703c602042f185e516662a34567813f0fa9020600083bb02ae07440278009033600cc0d681cb012603942bb80530bae25ba02bc3690caa07441b1804b009e015c0e5833b01ee02cc0d68023063e0dac1ab812f0955015e00080a1005a002407280571c023abc6bb85650295012e0e881d5039e075c10180b28037006c002802d0caa035c47980050036012c2cf85a30caa00b406b80811206241432d88ec810300040168009032e068c08181bd060e11a40a9404b8caa17ca00dc655000a00b4045837306c2025c00d8129000215bc0b2814f0afe07ca00dc001000a1954045837306c2025c00490f10ade02846bb8165005a185c037814f0a72156c3a786b10fd630ca002d0f10152022c05c80510036012c0028007074e095a002c00100120014604858119563414516805b01e5012e04580a9010202e432a80a5016e23cc0d18307068644d404780b30952012a047c023002e1ea2040c001001219541b98371010217dc72280e504060c1c700807f00960cb2040c0010caa02e4040837106e6006c0cc863b0ade023c0c680e51c8244ec19f828301250206000837106e6066402785e5014a180c10b8639016a19242ea85d3063e024c072833f0505006e32a801b0caa020403080b30252066402780d501d2163402380df012605f40ce40e993ca12a42bf814a81ab1954040804701aa03a44f24081808e0202074c061034a04a4204818081bf00042ce85a70c71035632a856f030502e605c80010caa13b4004863b016e172c2fb875d1c8a0dcc1b0830901ca080c0ef84110859033e0308047006a08ac10a40b98caa035a05bc0b711ee23d432c88ee816f02dc4948667123902de32d8661123502a632a808b001a0dac055833d067602a40578079071d02a600d800101560cec19e8175001213b449381ec8117022c32a80a781ae006e00d86490172161425a80b6814b163400d408b811610244634097812e26340de408b919a235432e86610cb22344462912111a5019e0048d76805f04ec355401f84f637ba000c1670001006607d837c8003019c000801f011603dc89d833f003202c403c88a48033022c000806701ee44ec19a8305061604d4706801f01261724029802f00323a7c05f80e88033013c2148e51029602a42418018805f000403380f722760cfc18283070616007c0a48215034202dc01791af015213c441a408b814a0004085808b00ce007c7068093014e15cc7d182fb0406086c0e98490814f007c706808b0126019c6048269149a007c706808b0126013c00480671a162b8417d91310b9241942148e51040202fa052c009000244fc433408b8002022c05282f7014e229401982fb0245029e03c8000814b000403380a5014e030c003808b01be03540f78239010e033a06fc4e50c5e23341bf8ec50896234206ac0a70116) (ReplayFast.packedGroup 6 0x1abc36e801f00f2461402a401f800200240098041013a1ab46f1841d22962b9408b850502e5006e073800a80270144005400f8016001c0de400b8006001400584eb001e04e40a8400f8016004c0048005013e00b4011800e80270014009800b013e00b400b801b00be1314007401b80420004005809f00de461c0bd4017800201bc3668062801743c400480010042004c005806f003e016c00b80630476434200bd0f100120004005805b0026005600f80170023000401784d30022026a009c00b009a007400c80070006000400580490026016c0be8015063204540a2822b011e021407580fd01a6036c2ef9094802b001c02b80048027000c00d811b010e045406c400b8016004c3a0800080270024058400b801202c400480670012000404f808912c610740224001a1e2001c017800b007e00b4000400ba1e2002c010800900fa00cc8bd8c508017002c0038019000600bc004801d00d2027c02380bf006a08ac548800d015e000462180e7024e20cc82a40119c72020a004c593000b010c04f8011000a43c403f4005801200440218005002643c40408053018a01da009c0090522004402180051596014a004c019000600bc008804902fa004c051802b002a0022009c0210022010c00290f122f60202008c0430022004c021809f000a2b2c03240118032000c0238043013e00140be801100ea00e4136841d002a009c4b140118032000c023817d0086027c01280050022005401d828d04da01ea018c4d3010500be0b5801a80430a5400c401d800e069200dc007016500660018128800f0184001c0070032000c00e801b1ff21c640468021013e038c0774021800e3cbc00d401da1e2002a00dd0f10032154c00d8021021600c200dc0070006006600d8019052200dc00e810b09a600bc7fc87150e3230c4046806d221605ac02c80b2806f0a4401e802f8b2600ba00ac04f0029002600480368063002401840238012008a00fc0091099000e001801e80030004099405b8002002402d408f809e0722045c0010fd9001600281aa811300042394087809e062a041c003037d02060028c5880ff0014609407b8006231203cc00102ed01de0008005189d01d600280011a3901ce0008d4280e300040048d7c80db000c0e04069800230fa032c00519e9018e00480011a61017e0048d3280ab00040894053800a308a025c00119dd00e60028aea8067002461b402f8012001461e402b800a2a82010c009000200f461a401d8002007404f8007187e3434051810b005634e200ec0090041006600280010012006c00c801d0b26360200ec001013e34340038f490d3a038a00cc0071e5e006c0018009003213cc68140198002002400285930031006e0008003003a027c00d8d1109e6363a00ec001000a0024001804f00f2006c6c48b371afa13cc684802d09d6008c47788b30066065200dd0f118850036023811102dd000e000800d0012000c878801b005e001c043823f0b26146445a929d0192407c0a086af0d561ba42e080830002032494e884d083a0072017c061008e04a400d800d00a600bc02580850072034a025c061034a012c094405385ee014c05780330259014e0308129036e00e61158056805f00040178061034a011c094801b21e200340278009074a25bc08c80390b26024c9584039808e01844c98437002900be023859d05fe00bc060814d01ce05bc070402f85fe0034314859f00c2006c87883a5041e0ddc2c98092803743c400181a9005e00e4061805310ce03dc89d833f0035014e004913f0073003417d805300c204a402a81a500724a8406780850bda03f406585df012100e62c7800c802b01840d28014805f0034029804f000600bc030812902fa069401c805d00be00560a3801480bf050403080b3034a014c0be8129009e017c26f81990b1e067c01492a1045603f404280d30196220c43f84391101017e03081a90b1e086a02ec0610636015e2c7821480ab01840d2812900a60224025c58f254100e6000802f001a164c0638039008b02c43a080011b1d00e600080090b1e35fa017c009005e0084001901f0d56170401c80ad02d6450c059402f80060114058802f20e101162c9800d800a43c462380050356000c00490f1001a004c02a8d368027001400081ab22823d9c6a44011800a2d32006c04b008a0bec1d280111fca004c006401180ae01142b5828d05f6014c02790331116163400840578002012c022828d05f6014c0278009074a38042c6800d00fe076402b9033002100367f2828d01f60d4c030800d1d0d015e14682fb11120dd40ec81628097011400483a5029a45fc444807f0ac6052a022c0050002000c02990f1001201140288fa322fe3664058841b247a012c5008e671b01012e00280b10182002461e8c5901ce14f4709816e808b00ec0014043800a00246bd403b800a43c4004803b1af6001400081ab228244f46d3403b800200140048c3d189e04f460040378002001461e8c4f1fc63002018c001186a03c46254021800235ca00ac06101ba0852001c003002a00040028009003302846bd401580060564001801509d60e940864015800600541d2801900f20082011c0011b0613146be402189d6078408380390b2601d40588f348033056400140158006055c00080030142002e0048c32800703bc04c826d0032)) (q (ReplayFast.packedGroup 2 0x6000801121e20024007801480230024000801700e1000600090350d5a30c400f80110a2a004c007802f00e6012c26680828023007c00080090026003c81a86ad1bc6004420e914b15ca347c2828cf0803f003c00490f1000200bc00f90350d5a30c403580310115007e00480b1000200240108041013a) (ReplayFast.packedGroup 1 0x1d0036002c00c8003000a000402480c102fa01740474001800204e4001800b000e011c4c984370016006c0038003008e0304006903b0051))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28822 : (runProg 6 (evenMask 217) (s28822,get4 s28822 0) p28822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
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
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h52 h72 h74 h85 h94 h99 h102 h103 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4358,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z913,Z5506,Z913,Z913⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6931,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u57 Z3118 57)⟩,⟨⟨Z182,(R (R Z4760 u8 8) u72 72),Z182,Z182⟩,⟨Z1133,Z6042,Z1133,Z1133⟩,⟨Z2359,(R (R Z7109 u35 35) u99 99),Z2359,Z2359⟩,(R u120 Z3304 120)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z6392,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u52 Z2554 52),Z7433,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3596⟩,⟨⟨Z752,Z5221,Z752,Z752⟩,⟨Z1553,Z6738,Z1553,Z1553⟩,⟨(R u120 Z2837 120),Z7758,(R u120 Z2837 120),(R u120 Z2837 120)⟩,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4568 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z954 27),Z5574,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u74 Z2150 74),Z6957,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R Z3181 u30 30)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4782 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1164 21),Z6100,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2403,Z7160,Z2403,Z2403⟩,Z3355⟩,⟨⟨Z621,(R (R Z4891 u8 8) u72 72),Z621,Z621⟩,⟨Z1394,Z6485,Z1394,Z1394⟩,⟨(R (R Z2641 u99 99) u116 116),Z7486,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3666⟩,⟨⟨Z773,Z5366,Z773,Z773⟩,⟨(R u91 Z1597 91),(R (R Z6784 u35 35) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2932 121),Z7834,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4662,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 Z1009 52),Z5822,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u44 Z2230 44),(R (R Z7004 u35 35) u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3234⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4800 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1212,Z6158,Z1212,Z1212⟩,⟨(R Z2434 u103 103),Z7341,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3443⟩,⟨⟨Z686,Z5022,Z686,Z686⟩,⟨(R u91 Z1429 91),(R (R Z6592 u35 35) u99 99),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2714 37),(R (R Z7538 u35 35) u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3795⟩,⟨⟨(R Z802 u8 8),Z5407,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1647 94),(R (R Z6839 u35 35) u99 99),(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u57 Z2949 57),Z4088⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4735 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5984,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z2316 101),Z7058,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3274⟩,⟨⟨(R u74 Z506 74),(R (R Z4826 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6312,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u104 Z2470 104),Z7390,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3539⟩,⟨⟨(R u94 Z713 94),Z5141,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1535 94),Z6704,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u120 Z2780 120),(R (R Z7659 u35 35) u99 99),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3854⟩,⟨⟨(R Z829 u72 72),(R Z5467 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1760 u102 102),Z6876,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 (R u27 Z3014 27) 57),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z5532 u36 36),Z922,Z922⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z6937 u35 35) u99 99),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z190 u72 72),(R (R Z4765 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1137,Z6056,Z1137,Z1137⟩,⟨Z2368,Z7116,Z2368,Z2368⟩,(R u120 Z3308 120)⟩,⟨⟨(R u44 Z574 44),(R (R Z4869 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1381 91),Z6456,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2574,Z7450,Z2574,Z2574⟩,Z3616⟩,⟨⟨Z757,Z5318,Z757,Z757⟩,⟨(R u27 Z1560 27),Z6745,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2858 u103 103),Z7767,(R Z2858 u103 103),(R Z2858 u103 103)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4584 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z971 91),(R Z5771 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u74 Z2162 74),Z6976,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u94 Z3197 94)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4786 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1184,Z6114,Z1184,Z1184⟩,⟨Z2412,Z7293,Z2412,Z2412⟩,Z3373⟩,⟨⟨(R Z643 u5 5),(R (R Z4903 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1400 27),Z6491,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u52 Z2649 52),Z7507,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3729⟩,⟨⟨Z777,(R Z5377 u36 36),Z777,Z777⟩,⟨(R Z1628 u30 30),Z6796,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u121 Z2936 121),Z7842,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,Z5850,Z1026,Z1026⟩,⟨(R u44 Z2239 44),Z7022,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3257⟩,⟨⟨(R u74 Z488 74),(R (R Z4804 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6238,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2439,Z7357,Z2439,Z2439⟩,Z3469⟩,⟨⟨Z701,Z5037,Z701,Z701⟩,⟨(R u21 Z1467 21),(R (R Z6596 u35 35) u99 99),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2732 101),Z7556,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3813⟩,⟨⟨Z807,(R Z5421 u36 36),Z807,Z807⟩,⟨Z1657,Z6846,Z1657,Z1657⟩,(R u57 Z2955 57),Z4096⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4742 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z6008,Z1095,Z1095⟩,⟨Z2325,Z7070,Z2325,Z2325⟩,Z3283⟩,⟨⟨(R u74 Z510 74),(R (R Z4846 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6347,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2477,Z7399,Z2477,Z2477⟩,Z3550⟩,⟨⟨(R u94 Z717 94),Z5172,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1540 94),Z6715,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2786,Z7677,Z2786,Z2786⟩,Z3873⟩,⟨⟨(R u65 Z866 65),Z5478,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u104 Z1857 104),Z6889,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 (R u91 Z3041 91) 121),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4528,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,(R Z5546 u36 36),Z929,Z929⟩,⟨(R u121 Z2100 121),Z6944,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4769 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u94 Z1141 94),(R (R Z6068 u35 35) u99 99),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z2379 u102 102),Z7134,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3322⟩,⟨⟨(R u74 Z593 74),(R (R Z4876 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1385 91),(R (R Z6460 u35 35) u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2586,(R (R Z7458 u35 35) u99 99),Z2586,Z2586⟩,Z3633⟩,⟨⟨Z761,Z5325,Z761,Z761⟩,⟨(R u91 Z1580 91),Z6769,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z7785 u35 35) u99 99),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R Z5786 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6981,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,Z3201⟩,⟨⟨(R Z326 u5 5),(R (R Z4791 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1196 u85 85),Z6124,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2420,(R (R Z7311 u35 35) u99 99),Z2420,Z2420⟩,Z3380⟩,⟨⟨Z666,Z4944,Z666,Z666⟩,⟨(R u91 Z1421 91),Z6546,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),Z7525,(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3746⟩,⟨⟨Z783,Z5387,Z783,Z783⟩,⟨(R u94 Z1635 94),Z6804,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u121 Z2940 121),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1036,Z5890,Z1036,Z1036⟩,⟨(R u37 Z2278 37),Z7028,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3262⟩,⟨⟨(R u74 Z495 74),(R (R Z4810 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u120 Z1234 120),(R (R Z6260 u35 35) u99 99),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 Z2447 44),(R (R Z7367 u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3491⟩,⟨⟨(R u94 Z705 94),(R Z5078 u36 36),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1483 94),Z6662,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2748 u85 85),(R (R Z7643 u35 35) u99 99),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3818⟩,⟨⟨Z815,Z5430,Z815,Z815⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6853 u35 35) u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2976 121),Z4122⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4748 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1101 21),Z6019,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2342,Z7077,Z2342,Z2342⟩,(R u120 Z3295 120)⟩,⟨⟨(R u27 Z531 27),(R (R Z4853 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1330 u10 10) u30 30),Z6356,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u121 Z2519 121),Z7406,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3569⟩,⟨⟨Z733,Z5181,Z733,Z733⟩,⟨(R u94 Z1544 94),(R (R Z6722 u35 35) u99 99),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2804 u102 102),Z7686,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3881⟩,⟨⟨Z896,Z5487,Z896,Z896⟩,⟨(R u37 Z1883 37),Z6918,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u52 (R u44 Z3072 44) 52),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z5569,Z933,Z933⟩,⟨Z2112,(R (R Z6950 u35 35) u99 99),Z2112,Z2112⟩,Z3166⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1152 21),Z6092,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2388,(R (R Z7140 u35 35) u99 99),Z2388,Z2388⟩,Z3341⟩,⟨⟨(R u74 Z605 74),(R (R Z4886 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1390 91),Z6473,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2590 u116 116),Z7476,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3641⟩,⟨⟨Z768,Z5334,Z768,Z768⟩,⟨(R u91 Z1590 91),Z6776,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7790 u35 35) u99 99),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4640,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z5796,Z1001,Z1001⟩,⟨(R u44 Z2224 44),Z6998,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3205⟩,⟨⟨(R Z352 u103 103),(R (R Z4796 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1201,(R (R Z6134 u35 35) u99 99),Z1201,Z1201⟩,⟨(R Z2429 u103 103),(R (R Z7334 u35 35) u99 99),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3386⟩,⟨⟨Z671,(R Z5013 u36 36),Z671,Z671⟩,⟨(R u91 Z1425 91),Z6562,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2700,(R (R Z7533 u35 35) u99 99),Z2700,Z2700⟩,Z3754⟩,⟨⟨Z793,Z5400,Z793,Z793⟩,⟨(R u94 Z1643 94),Z6823,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u121 Z2944 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4730,Z88,Z88⟩,⟨(R Z1040 u116 116),Z5958,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z2307 101),Z7035,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3267⟩,⟨⟨(R u74 Z499 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u120 Z1245 120),Z6301,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u104 Z2463 104),Z7385,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3519⟩,⟨⟨(R u94 (R u74 Z709 74) 94),Z5093,(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u94 Z1529 94),Z6678,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7654 u35 35) u99 99),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3824⟩,⟨⟨(R Z824 u72 72),Z5461,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6871,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2981 121),Z4178⟩⟩,⟨⟨⟨Z175,(R (R Z4753 u8 8) u72 72),Z175,Z175⟩,⟨Z1108,Z6026,Z1108,Z1108⟩,⟨(R Z2351 u38 38),(R (R Z7086 u35 35) u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3300⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1347 74),Z6377,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u121 Z2532 121),(R (R Z7425 u35 35) u99 99),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3575⟩,⟨⟨Z742,(R Z5212 u36 36),Z742,Z742⟩,⟨(R u94 Z1549 94),Z6729,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2829 u56 56),(R (R Z7739 u35 35) u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3887⟩,⟨⟨Z907,Z5494,Z907,Z907⟩,⟨(R u101 Z1899 101),Z6926,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z3102 u108 108) u116 116),Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4378,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z914,Z5507,Z914,Z914⟩,⟨(R u37 Z1972 37),Z6932,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z187,(R (R Z4761 u8 8) u72 72),Z187,Z187⟩,⟨Z1134,Z6046,Z1134,Z1134⟩,⟨Z2361,Z7112,Z2361,Z2361⟩,(R u120 Z3305 120)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z6394,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u52 Z2557 52),(R (R Z7444 u35 35) u99 99),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3613⟩,⟨⟨Z753,Z5279,Z753,Z753⟩,⟨(R u27 Z1554 27),(R (R Z6739 u35 35) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u120 Z2839 120),Z7760,(R u120 Z2839 120),(R u120 Z2839 120)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4572 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z5674,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u74 Z2152 74),Z6958,(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z3192⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4783 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1173,Z6110,Z1173,Z1173⟩,⟨Z2404,Z7164,Z2404,Z2404⟩,Z3357⟩,⟨⟨(R Z639 u5 5),(R (R Z4895 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1395 27),Z6486,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2642 u116 116),Z7502,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3668⟩,⟨⟨Z774,Z5370,Z774,Z774⟩,⟨(R u91 Z1598 91),Z6787,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2933 121),Z7835,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4664,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z5840,Z1016,Z1016⟩,⟨(R u44 Z2233 44),(R (R Z7006 u35 35) u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3236⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4801 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1223 u56 56),Z6162,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2435,Z7342,Z2435,Z2435⟩,Z3446⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z5026,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u91 Z1430 91),(R (R Z6593 u35 35) u99 99),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7552,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3799⟩,⟨⟨(R Z803 u8 8),Z5415,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1648 94),Z6842,(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u57 Z2950 57),Z4090⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4736 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5990,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z2317 101),(R (R Z7059 u35 35) u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3276⟩,⟨⟨(R u74 Z507 74),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6337,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2471,Z7395,Z2471,Z2471⟩,Z3545⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R Z5152 u36 36),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u94 Z1537 94),Z6706,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u120 Z2781 120),Z7673,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3861⟩,⟨⟨Z830,(R Z5472 u36 36),Z830,Z830⟩,⟨(R Z1761 u102 102),Z6877,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 (R u91 Z3029 91) 121),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4516 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z5535,Z924,Z924⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6940,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z192 u72 72),(R (R Z4766 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u94 Z1138 94),Z6062,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2374,Z7117,Z2374,Z2374⟩,(R u120 Z3310 120)⟩,⟨⟨(R u44 Z583 44),(R (R Z4870 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),(R (R Z6457 u35 35) u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2577,Z7451,Z2577,Z2577⟩,Z3619⟩,⟨⟨Z758,Z5320,Z758,Z758⟩,⟨(R u27 Z1564 27),Z6746,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u120 Z2887 120),Z7768,(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4592,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z973 91),(R Z5774 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u74 Z2163 74),Z6977,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3198⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4788 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,Z6121,Z1193,Z1193⟩,⟨Z2414,(R (R Z7298 u35 35) u99 99),Z2414,Z2414⟩,Z3375⟩,⟨⟨(R Z644 u5 5),Z4910,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1401 27),Z6492,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u52 Z2651 52),Z7509,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3742⟩,⟨⟨Z778,(R Z5379 u36 36),Z778,Z778⟩,⟨(R Z1629 u30 30),(R (R Z6797 u35 35) u99 99),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u121 Z2937 121),Z7848,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4671,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,Z5851,Z1027,Z1027⟩,⟨(R u44 Z2242 44),Z7024,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3258⟩,⟨⟨(R u74 Z489 74),(R (R Z4805 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6245,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2441 44),Z7360,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3470⟩,⟨⟨(R u74 Z702 74),Z5039,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1470 u30 30),(R (R Z6598 u35 35) u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 Z2734 101),Z7558,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3814⟩,⟨⟨Z809,Z5423,Z809,Z809⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6847,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2973 121),Z4110⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4743 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u21 Z1096 21),Z6010,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2329,Z7072,Z2329,Z2329⟩,(R Z3285 u56 56)⟩,⟨⟨(R u74 Z511 74),(R (R Z4847 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6348,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u104 Z2481 104),Z7401,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3551⟩,⟨⟨Z724,Z5175,Z724,Z724⟩,⟨(R u94 Z1541 94),Z6717,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u120 Z2790 120),Z7679,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3875⟩,⟨⟨(R u65 Z872 65),Z5479,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z6891,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,Z3052,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4542,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z930,(R Z5548 u36 36),Z930,Z930⟩,⟨(R u121 Z2102 121),Z6945,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4770 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1144 u85 85),Z6082,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2380 u102 102),Z7135,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3326⟩,⟨⟨Z596,(R (R Z4880 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1387 91),Z6469,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2587,(R (R Z7459 u35 35) u99 99),Z2587,Z2587⟩,Z3635⟩,⟨⟨Z763,Z5326,Z763,Z763⟩,⟨(R u91 Z1584 91),(R (R Z6770 u35 35) u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z7786 u35 35) u99 99),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4622,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z5787 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2219 u108 108),(R (R Z6992 u35 35) u99 99),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u94 Z3202 94)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4792 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1197 u85 85),Z6129,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2421,Z7317,Z2421,Z2421⟩,Z3382⟩,⟨⟨Z668,Z4945,Z668,Z668⟩,⟨(R u91 Z1422 91),Z6548,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z7526,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3747⟩,⟨⟨Z784,Z5390,Z784,Z784⟩,⟨(R u94 Z1636 94),Z6805,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R u121 Z2941 121),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4724,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1037 u116 116),Z5906,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z2285 37),Z7029,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3263⟩,⟨⟨(R u74 Z496 74),(R (R Z4811 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u120 Z1236 120),Z6276,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 Z2448 44),(R (R Z7368 u35 35) u99 99),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3495⟩,⟨⟨Z706,Z5081,Z706,Z706⟩,⟨(R Z1499 u85 85),Z6664,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2753,Z7646,Z2753,Z2753⟩,Z3820⟩,⟨⟨Z816,Z5445,Z816,Z816⟩,⟨Z1712,(R (R Z6854 u35 35) u99 99),Z1712,Z1712⟩,(R u121 Z2977 121),Z4154⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4750 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 Z1102 21),Z6020,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2345,Z7079,Z2345,Z2345⟩,Z3297⟩,⟨⟨(R u91 Z541 91),(R (R Z4856 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1331 u10 10),Z6362,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u121 Z2523 121),Z7408,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3570⟩,⟨⟨Z735,Z5190,Z735,Z735⟩,⟨(R u94 Z1546 94),Z6725,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2806,(R (R Z7735 u35 35) u99 99),Z2806,Z2806⟩,Z3882⟩,⟨⟨Z901,Z5491,Z901,Z901⟩,⟨(R u37 Z1885 37),Z6920,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z3099 u108 108) u116 116),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z5570,Z934,Z934⟩,⟨Z2117,Z6953,Z2117,Z2117⟩,Z3172⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4776 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1158,Z6094,Z1158,Z1158⟩,⟨Z2389,(R (R Z7142 u35 35) u99 99),Z2389,Z2389⟩,Z3351⟩,⟨⟨Z608,(R (R Z4887 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1391 91),Z6476,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2591 u116 116),Z7477,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3661⟩,⟨⟨Z770,Z5337,Z770,Z770⟩,⟨(R u91 Z1591 91),Z6777,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2929 57),(R (R Z7794 u35 35) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4646,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z1002 52),Z5799,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u44 Z2226 44),Z6999,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3211⟩,⟨⟨Z406,(R (R Z4797 u8 8) u72 72),Z406,Z406⟩,⟨Z1202,(R (R Z6135 u35 35) u99 99),Z1202,Z1202⟩,⟨(R Z2430 u103 103),Z7337,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3388⟩,⟨⟨Z673,(R Z5014 u36 36),Z673,Z673⟩,⟨(R u91 Z1426 91),Z6566,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2703 37),(R (R Z7534 u35 35) u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3756⟩,⟨⟨Z796,Z5401,Z796,Z796⟩,⟨(R u94 Z1644 94),Z6824,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u121 Z2945 121),Z4054⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4731,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u116 116),Z5974,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z2310 101),Z7036,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3268⟩,⟨⟨(R u74 Z500 74),(R (R Z4819 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1248 u72 72),Z6309,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2464,Z7386,Z2464,Z2464⟩,Z3521⟩,⟨⟨(R u74 Z710 74),Z5095,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u94 Z1530 94),Z6680,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7655 u35 35) u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3825⟩,⟨⟨(R Z825 u72 72),Z5462,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1737 u38 38),Z6872,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2982 121),Z4182⟩⟩,⟨⟨⟨Z176,(R (R Z4754 u8 8) u72 72),Z176,Z176⟩,⟨Z1111,Z6028,Z1111,Z1111⟩,⟨(R Z2353 u38 38),Z7089,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 (R u74 Z1350 74) 94),Z6378,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2537,Z7428,Z2537,Z2537⟩,Z3589⟩,⟨⟨Z744,Z5213,Z744,Z744⟩,⟨(R u94 Z1550 94),Z6730,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2830 u56 56),(R (R Z7740 u35 35) u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3888⟩,⟨⟨Z908,Z5496,Z908,Z908⟩,⟨(R u101 Z1901 101),Z6927,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3103 u108 108) u116 116),Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4410,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z5508,Z916,Z916⟩,⟨(R u37 Z1973 37),Z6934,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z188 u72 72),(R (R Z4762 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u94 Z1135 94),Z6048,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2362,Z7113,Z2362,Z2362⟩,Z3306⟩,⟨⟨Z560,(R (R (R Z4867 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R u91 Z1379 91),Z6398,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2560,Z7447,Z2560,Z2560⟩,Z3614⟩,⟨⟨Z754,Z5313,Z754,Z754⟩,⟨(R u27 Z1558 27),Z6742,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u120 Z2841 120),Z7761,(R u120 Z2841 120),(R u120 Z2841 120)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4578 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),(R Z5761 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2160,Z6972,Z2160,Z2160⟩,(R u94 Z3193 94)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4784 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1180,Z6112,Z1180,Z1180⟩,⟨Z2406,Z7170,Z2406,Z2406⟩,Z3359⟩,⟨⟨(R Z640 u5 5),(R (R Z4901 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1397 27),Z6488,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z7503 u35 35) u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3670⟩,⟨⟨Z775,Z5372,Z775,Z775⟩,⟨Z1606,Z6790,Z1606,Z1606⟩,⟨(R u121 Z2934 121),Z7840,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z5841,Z1018,Z1018⟩,⟨(R u44 Z2235 44),(R (R Z7007 u35 35) u99 99),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3245⟩,⟨⟨(R u65 Z443 65),(R (R Z4802 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6166,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2436 44),(R (R Z7353 u35 35) u99 99),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3456⟩,⟨⟨(R u74 Z698 74),Z5029,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1446,(R (R Z6594 u35 35) u99 99),Z1446,Z1446⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7554,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3810⟩,⟨⟨Z804,Z5417,Z804,Z804⟩,⟨Z1649,Z6843,Z1649,Z1649⟩,(R u57 Z2952 57),Z4092⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4737 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5994 u35 35) u99 99),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z2320 101),Z7065,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3277⟩,⟨⟨(R u74 Z508 74),(R (R Z4831 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6341,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u104 Z2475 104),Z7396,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3546⟩,⟨⟨(R u74 Z715 74),(R Z5154 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u94 Z1538 94),Z6708,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u120 Z2783 120),Z7675,(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3866⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5473,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1762,Z6882,Z1762,Z1762⟩,(R u121 (R u91 Z3038 91) 121),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4522,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z925,(R Z5544 u36 36),Z925,Z925⟩,⟨(R u121 Z2093 121),Z6941,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z193 u72 72),(R (R Z4767 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 Z1139 94),Z6064,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2376 u102 102),(R (R Z7128 u35 35) u99 99),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3313⟩,⟨⟨(R u44 Z585 44),(R (R Z4873 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1383 91),(R (R Z6458 u35 35) u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2584,(R (R Z7455 u35 35) u99 99),Z2584,Z2584⟩,Z3620⟩,⟨⟨Z759,Z5321,Z759,Z759⟩,⟨(R u27 Z1565 27),Z6747,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z7782 u35 35) u99 99),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z977 91),(R Z5776 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2164 u108 108),Z6979,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u94 Z3199 94)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,Z6122,Z1194,Z1194⟩,⟨Z2415,Z7304,Z2415,Z2415⟩,Z3376⟩,⟨⟨Z647,Z4914,Z647,Z647⟩,⟨(R u27 Z1403 27),(R (R Z6534 u35 35) u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u52 Z2656 52),Z7510,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3743⟩,⟨⟨Z780,Z5382,Z780,Z780⟩,⟨Z1631,Z6801,Z1631,Z1631⟩,(R u121 Z2938 121),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4672,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1029,Z5860,Z1029,Z1029⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7025,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3259⟩,⟨⟨(R u74 Z491 74),(R (R Z4806 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1228,Z6248,Z1228,Z1228⟩,⟨(R u44 Z2442 44),(R (R Z7364 u35 35) u99 99),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3472⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z5041,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 Z1476 94),(R (R Z6600 u35 35) u99 99),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u101 Z2738 101),Z7565,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3816⟩,⟨⟨Z810,Z5425,Z810,Z810⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6850 u35 35) u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2974 121),Z4112⟩⟩,⟨⟨⟨Z141,(R (R Z4744 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1098 21),Z6012,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2339,(R (R Z7073 u35 35) u99 99),Z2339,Z2339⟩,(R Z3289 u56 56)⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6353,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2484 u108 108),(R (R Z7402 u35 35) u99 99),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3563⟩,⟨⟨Z726,Z5176,Z726,Z726⟩,⟨(R u94 Z1542 94),Z6719,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u120 Z2792 120),Z7680,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3879⟩,⟨⟨(R Z878 u85 85),Z5480,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1879 37),(R (R Z6892 u35 35) u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u52 (R u44 Z3066 44) 52),Z4250⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4544,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,(R Z5549 u36 36),Z931,Z931⟩,⟨(R u121 Z2106 121),Z6947,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3155⟩,⟨⟨Z247,(R (R Z4772 u8 8) u72 72),Z247,Z247⟩,⟨Z1148,Z6084,Z1148,Z1148⟩,⟨(R Z2381 u102 102),Z7136,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3327⟩,⟨⟨(R u74 Z602 74),(R (R Z4882 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1388 91),Z6470,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2588 u116 116),(R (R Z7460 u35 35) u99 99),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3637⟩,⟨⟨Z764,Z5327,Z764,Z764⟩,⟨(R u91 Z1585 91),Z6773,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z7788 u35 35) u99 99),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4624,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z5789,Z985,Z985⟩,⟨(R (R Z2220 u99 99) u108 108),Z6995,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u94 Z3203 94)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4793 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1198 u85 85),Z6130,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2424,Z7318,Z2424,Z2424⟩,Z3384⟩,⟨⟨Z669,Z4952,Z669,Z669⟩,⟨(R u91 Z1423 91),Z6558,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z7529,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,Z3749⟩,⟨⟨Z787,Z5394,Z787,Z787⟩,⟨Z1640,Z6819,Z1640,Z1640⟩,(R u121 Z2942 121),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4726,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1038 u116 116),Z5954,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z2291 37),Z7030,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3264⟩,⟨⟨(R u74 Z497 74),(R (R Z4812 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u120 Z1240 120),Z6285,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2451,(R (R Z7369 u35 35) u99 99),Z2451,Z2451⟩,Z3496⟩,⟨⟨(R u94 Z707 94),Z5082,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1527 94),Z6665,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2771,Z7649,Z2771,Z2771⟩,Z3822⟩,⟨⟨Z819,Z5456,Z819,Z819⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6855 u35 35) u99 99),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2978 121),Z4162⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4751 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1105 21),Z6022,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2348,Z7083,Z2348,Z2348⟩,(R u120 Z3298 120)⟩,⟨⟨(R u91 Z544 91),(R (R Z4857 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1344 94),(R (R Z6366 u35 35) u99 99),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u121 Z2525 121),Z7410,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3572⟩,⟨⟨Z738,Z5191,Z738,Z738⟩,⟨(R u94 Z1547 94),Z6726,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2817,(R (R Z7736 u35 35) u99 99),Z2817,Z2817⟩,Z3883⟩,⟨⟨Z904,Z5492,Z904,Z904⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6922,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z3100 u116 116),(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4556 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z5571,Z935,Z935⟩,⟨(R u44 Z2128 44),Z6954,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3175⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4777 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1160 21),Z6096,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2392,(R (R Z7143 u35 35) u99 99),Z2392,Z2392⟩,Z3352⟩,⟨⟨(R Z616 u108 108),(R (R Z4888 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),Z6482,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2593 u116 116),Z7478,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3663⟩,⟨⟨Z771,Z5338,Z771,Z771⟩,⟨(R u91 Z1592 91),Z6779,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2930 121),(R (R Z7795 u35 35) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z1005 52),Z5805,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u44 Z2227 44),Z7000,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3219⟩,⟨⟨(R u1 Z424 1),(R (R Z4798 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1203,(R (R Z6136 u35 35) u99 99),Z1203,Z1203⟩,⟨(R Z2432 u103 103),Z7338,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3390⟩,⟨⟨Z675,(R Z5018 u36 36),Z675,Z675⟩,⟨(R u91 Z1427 91),(R (R Z6584 u35 35) u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7536 u35 35) u99 99),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3763⟩,⟨⟨(R Z799 u8 8),Z5402,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1645 94),Z6826,(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2946,Z4062⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4732,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),Z5976,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z2311 101),Z7054,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3270⟩,⟨⟨(R u74 Z501 74),(R (R Z4823 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1254,Z6310,Z1254,Z1254⟩,⟨Z2465,Z7387,Z2465,Z2465⟩,Z3524⟩,⟨⟨(R u94 Z711 94),Z5099,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1533 94),Z6688,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2778 u38 38),(R (R Z7657 u35 35) u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3833⟩,⟨⟨(R Z827 u72 72),Z5463,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1752,Z6873,Z1752,Z1752⟩,(R u57 (R u27 Z3003 27) 57),Z4202⟩⟩,⟨⟨⟨Z177,(R (R (R Z4758 u8 8) u36 36) u72 72),Z177,Z177⟩,⟨Z1114,Z6030,Z1114,Z1114⟩,⟨(R Z2354 u38 38),Z7092,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3302⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1351 94),Z6382,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2541,Z7429,Z2541,Z2541⟩,Z3591⟩,⟨⟨Z749,Z5214,Z749,Z749⟩,⟨(R u94 Z1551 94),Z6734,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u120 Z2834 120),Z7756,(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3890⟩,⟨⟨Z910,Z5498,Z910,Z910⟩,⟨(R u101 Z1902 101),Z6929,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z3106 57),Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4414,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z918,(R Z5511 u36 36),Z918,Z918⟩,⟨(R u37 Z1974 37),Z6936,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z189 u72 72),(R (R Z4763 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u94 Z1136 94),Z6054,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2367,Z7115,Z2367,Z2367⟩,(R u120 Z3307 120)⟩,⟨⟨Z565,(R (R Z4868 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1380 91),Z6454,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2573,Z7448,Z2573,Z2573⟩,Z3615⟩,⟨⟨Z755,(R Z5317 u36 36),Z755,Z755⟩,⟨(R u27 Z1559 27),Z6743,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2847,Z7762,Z2847,Z2847⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4580 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),(R Z5765 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u74 Z2161 74),(R (R Z6973 u35 35) u99 99),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u94 Z3194 94)⟩,⟨⟨Z300,(R (R Z4785 u8 8) u72 72),Z300,Z300⟩,⟨Z1182,Z6113,Z1182,Z1182⟩,⟨Z2411,Z7171,Z2411,Z2411⟩,Z3372⟩,⟨⟨(R Z642 u5 5),(R (R Z4902 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1398 27),Z6489,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7506,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3727⟩,⟨⟨Z776,(R Z5376 u36 36),Z776,Z776⟩,⟨Z1626,Z6794,Z1626,Z1626⟩,⟨(R u121 Z2935 121),Z7841,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4668,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1021,Z5844,Z1021,Z1021⟩,⟨(R u44 Z2236 44),(R (R Z7008 u35 35) u99 99),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3247⟩,⟨⟨(R u74 Z486 74),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6237,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2438,Z7356,Z2438,Z2438⟩,Z3463⟩,⟨⟨(R u94 Z700 94),Z5033,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1447,(R (R Z6595 u35 35) u99 99),Z1447,Z1447⟩,⟨(R u101 Z2729 101),Z7555,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3811⟩,⟨⟨Z806,Z5420,Z806,Z806⟩,⟨Z1651,Z6845,Z1651,Z1651⟩,(R u57 Z2953 57),Z4094⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5996 u35 35) u99 99),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z2322 101),Z7068,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3280⟩,⟨⟨(R u74 Z509 74),(R (R Z4842 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6345,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u104 Z2476 104),Z7397,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3547⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z5159,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u94 Z1539 94),Z6710,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2784,Z7676,Z2784,Z2784⟩,Z3868⟩,⟨⟨(R u65 Z859 65),Z5474,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1763 u102 102),Z6883,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 (R u91 Z3040 91) 121),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4526,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R Z5545 u36 36),Z926,Z926⟩,⟨(R u121 Z2096 121),Z6943,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4768 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1140,(R (R Z6066 u35 35) u99 99),Z1140,Z1140⟩,⟨(R Z2377 u102 102),Z7132,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3317⟩,⟨⟨(R u74 Z592 74),(R (R Z4874 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1384 91),(R (R Z6459 u35 35) u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2585,(R (R Z7456 u35 35) u99 99),Z2585,Z2585⟩,Z3632⟩,⟨⟨Z760,Z5324,Z760,Z760⟩,⟨(R u27 Z1566 27),Z6767,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z7784 u35 35) u99 99),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z5780 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z2171 44),Z6980,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u94 Z3200 94)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4790 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z6123,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2418,Z7308,Z2418,Z2418⟩,Z3378⟩,⟨⟨Z665,Z4943,Z665,Z665⟩,⟨(R u27 Z1404 27),(R (R Z6536 u35 35) u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u52 Z2662 52),(R (R Z7522 u35 35) u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3745⟩,⟨⟨Z781,Z5383,Z781,Z781⟩,⟨(R u94 Z1634 94),Z6803,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2939 121),(R (R Z4039 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z5861,Z1032,Z1032⟩,⟨Z2276,Z7026,Z2276,Z2276⟩,Z3260⟩,⟨⟨(R u74 Z492 74),(R (R Z4807 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u120 Z1231 120),Z6256,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2445,(R (R Z7365 u35 35) u99 99),Z2445,Z2445⟩,Z3489⟩,⟨⟨(R u74 Z704 74),Z5067,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u94 Z1477 94),Z6656,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u101 Z2740 101),Z7566,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3817⟩,⟨⟨Z813,Z5428,Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6851 u35 35) u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2975 121),Z4114⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4746 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1099 21),Z6018,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2341,Z7076,Z2341,Z2341⟩,(R u120 Z3292 120)⟩,⟨⟨(R u27 Z522 27),(R (R Z4852 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1328 u10 10) u30 30),Z6354,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u121 Z2516 121),Z7405,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3564⟩,⟨⟨Z728,Z5177,Z728,Z728⟩,⟨(R u94 Z1543 94),Z6721,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u120 Z2794 120),Z7681,(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3880⟩,⟨⟨Z883,Z5481,Z883,Z883⟩,⟨(R u37 Z1880 37),Z6917,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u52 (R u44 Z3069 44) 52),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z5550 u36 36),Z932,Z932⟩,⟨(R u121 Z2109 121),Z6949,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3158⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4773 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1151 21),Z6090,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2382,(R (R Z7139 u35 35) u99 99),Z2382,Z2382⟩,Z3339⟩,⟨⟨(R u74 Z603 74),(R (R Z4883 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1389 91),Z6472,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2589 u116 116),Z7474,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3639⟩,⟨⟨Z765,Z5333,Z765,Z765⟩,⟨(R u91 Z1586 91),Z6774,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z7789 u35 35) u99 99),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z35,Z4638,Z35,Z35⟩,⟨Z989,Z5793,Z989,Z989⟩,⟨(R (R Z2221 u99 99) u108 108),Z6996,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u94 Z3204 94)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4794 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1199,(R (R Z6133 u35 35) u99 99),Z1199,Z1199⟩,⟨Z2427,Z7333,Z2427,Z2427⟩,Z3385⟩,⟨⟨Z670,Z5005,Z670,Z670⟩,⟨(R u91 Z1424 91),Z6560,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z7530,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,Z3750⟩,⟨⟨Z789,Z5397,Z789,Z789⟩,⟨Z1642,(R (R Z6820 u35 35) u99 99),Z1642,Z1642⟩,(R u121 Z2943 121),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4727,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u116 116),Z5956,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z2304 101),Z7034,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3265⟩,⟨⟨(R u74 Z498 74),(R (R Z4815 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u120 Z1242 120),Z6294,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u44 Z2454 44),Z7383,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3517⟩,⟨⟨(R u74 Z708 74),Z5088,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u94 Z1528 94),Z6672,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7651,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3823⟩,⟨⟨Z822,Z5458,Z822,Z822⟩,⟨(R (R Z1734 u36 36) u38 38),Z6869,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2980 121),Z4163⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4752 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1107,Z6024,Z1107,Z1107⟩,⟨(R Z2350 u38 38),Z7085,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u91 Z546 91),(R (R Z4858 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R (R Z6368 u35 35) u99 99),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨(R u121 Z2529 121),Z7424,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3574⟩,⟨⟨Z739,Z5192,Z739,Z739⟩,⟨(R u94 Z1548 94),Z6728,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2824,(R (R Z7738 u35 35) u99 99),Z2824,Z2824⟩,Z3886⟩,⟨⟨Z906,Z5493,Z906,Z906⟩,⟨(R u101 Z1898 101),(R (R Z6923 u35 35) u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z3101 u108 108),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4560 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z5572,Z936,Z936⟩,⟨Z2148,Z6956,Z2148,Z2148⟩,(R Z3180 u30 30)⟩,⟨⟨(R Z294 u72 72),(R (R Z4781 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1162 21),Z6098,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2401,(R (R Z7144 u35 35) u99 99),Z2401,Z2401⟩,Z3353⟩,⟨⟨Z618,(R (R Z4889 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1393 91),Z6484,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u52 Z2601 52),Z7480,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3665⟩,⟨⟨Z772,Z5339,Z772,Z772⟩,⟨(R u91 Z1596 91),Z6783,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2931 121),(R (R Z7796 u35 35) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z1008 52),Z5820,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u44 Z2229 44),(R (R Z7003 u35 35) u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3232⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4799 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1206,Z6146,Z1206,Z1206⟩,⟨(R Z2433 u103 103),Z7340,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3441⟩,⟨⟨Z680,Z5021,Z680,Z680⟩,⟨(R u91 Z1428 91),(R (R Z6590 u35 35) u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2712 37),(R (R Z7537 u35 35) u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3794⟩,⟨⟨(R Z801 u8 8),Z5403,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1646 94),Z6827,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u57 Z2947 57),Z4078⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4734 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5982,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z2313 101),Z7056,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3271⟩,⟨⟨(R u74 Z502 74),(R (R Z4825 u8 8) u72 72),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6311,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u104 Z2469 104),Z7389,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3525⟩,⟨⟨Z712,Z5100,Z712,Z712⟩,⟨(R u94 Z1534 94),Z6702,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7658 u35 35) u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3835⟩,⟨⟨(R Z828 u72 72),(R Z5465 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1753,Z6875,Z1753,Z1753⟩,(R u57 (R u27 Z3012 27) 57),Z4206⟩⟩,⟨⟨⟨Z181,(R (R Z4759 u8 8) u72 72),Z181,Z181⟩,⟨(R u94 Z1132 94),Z6038,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2355 u38 38),Z7108,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3303⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z6390,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R u52 Z2553 52),Z7431,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3593⟩,⟨⟨Z751,Z5215,Z751,Z751⟩,⟨(R u94 Z1552 94),Z6736,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u120 Z2836 120),Z7757,(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3891⟩,⟨⟨Z911,Z5500,Z911,Z911⟩,⟨(R u101 Z1903 101),Z6930,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z3112 57),Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28822 ok28822)
